import Nucleus.Hol.Ethane.Arena.OneBased.Layout

/-!
# Checked-prefix theorem transport

The executable kernel may copy a theorem between forks of one immutable
checked prefix when their imports and assumptions agree and every theorem
literal lies in that prefix.  This file isolates the semantic argument: a
source completion can be patched outside the finite theorem support, while
agreement on the supported prefix preserves the theorem's truth.

The userspace init compiler is intentionally absent.  It may arrange the
forks and select theorem rows, but this theorem mentions only arena semantics,
partial interpretations, and the checked theorem table.
-/

namespace Nucleus.Hol.Ethane.ClassicalMatrix

set_option relaxedAutoImplicit true

/-- Every atom occurring in a literal satisfies a predicate. -/
def Lit.SupportedBy (literal : Lit Atom) (supported : Atom → Prop) : Prop :=
  supported literal.1

/-- Every atom occurring in a clause satisfies a predicate. -/
def Clause.SupportedBy (clause : Clause Atom) (supported : Atom → Prop) : Prop :=
  ∀ literal ∈ clause.literals, literal.SupportedBy supported

/-- Every atom occurring in a CNF satisfies a predicate. -/
def Cnf.SupportedBy (cnf : Cnf Atom) (supported : Atom → Prop) : Prop :=
  ∀ clause ∈ cnf.clauses, clause.SupportedBy supported

/-- Every atom occurring in a cube satisfies a predicate. -/
def Cube.SupportedBy (cube : Cube Atom) (supported : Atom → Prop) : Prop :=
  ∀ literal ∈ cube.literals, literal.SupportedBy supported

/-- Every atom occurring in a DNF satisfies a predicate. -/
def Dnf.SupportedBy (dnf : Dnf Atom) (supported : Atom → Prop) : Prop :=
  ∀ cube ∈ dnf.cubes, cube.SupportedBy supported

/-- Every atom occurring on either side of a sequent satisfies a predicate. -/
def Sequent.SupportedBy (sequent : Sequent Atom) (supported : Atom → Prop) : Prop :=
  sequent.left.SupportedBy supported ∧ sequent.right.SupportedBy supported

theorem Lit.holds_congr {left right : Valuation Atom} {literal : Lit Atom}
    (same : left literal.1 ↔ right literal.1) :
    literal.Holds left ↔ literal.Holds right := by
  cases literal with
  | mk atom polarity => cases polarity <;> simp_all [Lit.Holds]

theorem Clause.holds_congr {left right : Valuation Atom} {clause : Clause Atom}
    {supported : Atom → Prop} (support : clause.SupportedBy supported)
    (same : ∀ atom, supported atom → (left atom ↔ right atom)) :
    clause.Holds left ↔ clause.Holds right := by
  constructor
  · rintro ⟨literal, member, holds⟩
    exact ⟨literal, member,
      (Lit.holds_congr (same literal.1 (support literal member))).mp holds⟩
  · rintro ⟨literal, member, holds⟩
    exact ⟨literal, member,
      (Lit.holds_congr (same literal.1 (support literal member))).mpr holds⟩

theorem Cnf.holds_congr {left right : Valuation Atom} {cnf : Cnf Atom}
    {supported : Atom → Prop} (support : cnf.SupportedBy supported)
    (same : ∀ atom, supported atom → (left atom ↔ right atom)) :
    cnf.Holds left ↔ cnf.Holds right := by
  constructor <;> intro holds clause member
  · exact (Clause.holds_congr (support clause member) same).mp
      (holds clause member)
  · exact (Clause.holds_congr (support clause member) same).mpr
      (holds clause member)

theorem Cube.holds_congr {left right : Valuation Atom} {cube : Cube Atom}
    {supported : Atom → Prop} (support : cube.SupportedBy supported)
    (same : ∀ atom, supported atom → (left atom ↔ right atom)) :
    cube.Holds left ↔ cube.Holds right := by
  constructor <;> intro holds literal member
  · exact (Lit.holds_congr (same literal.1 (support literal member))).mp
      (holds literal member)
  · exact (Lit.holds_congr (same literal.1 (support literal member))).mpr
      (holds literal member)

theorem Dnf.holds_congr {left right : Valuation Atom} {dnf : Dnf Atom}
    {supported : Atom → Prop} (support : dnf.SupportedBy supported)
    (same : ∀ atom, supported atom → (left atom ↔ right atom)) :
    dnf.Holds left ↔ dnf.Holds right := by
  constructor
  · rintro ⟨cube, member, holds⟩
    exact ⟨cube, member, (Cube.holds_congr (support cube member) same).mp holds⟩
  · rintro ⟨cube, member, holds⟩
    exact ⟨cube, member, (Cube.holds_congr (support cube member) same).mpr holds⟩

theorem Sequent.holds_congr {left right : Valuation Atom}
    {sequent : Sequent Atom} {supported : Atom → Prop}
    (support : sequent.SupportedBy supported)
    (same : ∀ atom, supported atom → (left atom ↔ right atom)) :
    sequent.Holds left ↔ sequent.Holds right := by
  constructor <;> intro holds premise
  · apply (Dnf.holds_congr support.2 same).mp
    apply holds
    exact (Cnf.holds_congr support.1 same).mpr premise
  · apply (Dnf.holds_congr support.2 same).mpr
    apply holds
    exact (Cnf.holds_congr support.1 same).mp premise

end Nucleus.Hol.Ethane.ClassicalMatrix

namespace Nucleus.Hol.Ethane.OneBased.Layout

open Nucleus.Hol.Ethane.ClassicalMatrix
open Nucleus.Hol.Ethane.OneBased

set_option relaxedAutoImplicit true

/-- Every literal in a serialized theorem lies in an immutable one-based
prefix of the given length. -/
def WireSequent.SupportedByPrefix (fact : WireSequent) (length : Nat) : Prop :=
  fact.semantic.SupportedBy fun reference => reference.value.toNat ≤ length

/-- Agreement of two partial HOL interpretations on one immutable prefix. -/
def PrefixInterpretationAgreement (length : Nat)
    (source destination : PartialValuation Ref) : Prop :=
  ∀ reference, reference.value.toNat ≤ length →
    source reference = destination reference

/-- A theorem whose finite support lies in a shared prefix transfers between
partial interpretations agreeing on that prefix.  Values outside the theorem
are completed from the source interpretation and are therefore irrelevant. -/
theorem WireSequent.holds_of_prefix_agreement
    {fact : WireSequent} {length : Nat}
    {source destination : PartialValuation Ref}
    (support : fact.SupportedByPrefix length)
    (agreement : PrefixInterpretationAgreement length source destination)
    (sourceSound : ∀ valuation, valuation.Completes source →
      fact.semantic.Holds valuation)
    (valuation : Valuation Ref) (completion : valuation.Completes destination) :
    fact.semantic.Holds valuation := by
  let patched := source.complete valuation
  have patchedCompletion : patched.Completes source :=
    source.complete_completes valuation
  have same : ∀ reference, reference.value.toNat ≤ length →
      (patched reference ↔ valuation reference) := by
    intro reference inPrefix
    have interpretations := agreement reference inPrefix
    cases sourceFound : source reference with
    | none =>
        have destinationFound : destination reference = none := by
          rw [← interpretations, sourceFound]
        simp [patched, sourceFound]
    | some proposition =>
        have destinationFound : destination reference = some proposition := by
          rw [← interpretations, sourceFound]
        have completed := completion reference proposition destinationFound
        simpa [patched, PartialValuation.complete, sourceFound] using completed.symm
  exact (Sequent.holds_congr support same).mp
    (sourceSound patched patchedCompletion)

/-- Semantic rule implemented by `Kernel::copy_prefix_theorem_from`.

The executable checks establish the finite-prefix support and equality of the
ambient assumption data.  Prefix resolution supplies interpretation agreement;
the `admissions` premise records the consequence needed here without baking a
particular serialization or userspace init compiler into the theorem. -/
theorem Arena.holTheorem_of_shared_prefix
    {trusted : Arena → Prop} {resolve : Resolver}
    {sourceArena destinationArena : Arena}
    {sourceInterpretation destinationInterpretation : PartialValuation Ref}
    (sourceValid : sourceArena.KernelValid trusted resolve sourceInterpretation)
    {fact : WireSequent} (member : fact ∈ sourceArena.hol.thm)
    {length : Nat} (support : fact.SupportedByPrefix length)
    (agreement : PrefixInterpretationAgreement length sourceInterpretation
      destinationInterpretation)
    (admissions : ∀ ambientValuation,
      destinationArena.ambientTheory.Admits
        (destinationArena.ImportOk trusted resolve)
        (destinationArena.ImportSort resolve) ambientValuation →
      sourceArena.ambientTheory.Admits
        (sourceArena.ImportOk trusted resolve)
        (sourceArena.ImportSort resolve) ambientValuation) :
    ∀ ambientValuation,
      destinationArena.ambientTheory.Admits
        (destinationArena.ImportOk trusted resolve)
        (destinationArena.ImportSort resolve) ambientValuation →
      ∀ valuation, valuation.Completes destinationInterpretation →
        fact.semantic.Holds valuation := by
  intro ambientValuation destinationAdmitted valuation completion
  exact fact.holds_of_prefix_agreement support agreement (by
    intro sourceValuation sourceCompletion
    exact sourceValid.holTheorems ambientValuation
      (admissions ambientValuation destinationAdmitted) fact member
      sourceValuation sourceCompletion) valuation completion

end Nucleus.Hol.Ethane.OneBased.Layout
