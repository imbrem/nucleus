import Nucleus.Hol.Ethane.Arena.OneBased.FrozenInit
import Nucleus.Hol.Ethane.Arena.OneBased.NaturalPackageSemantics

/-!
# Exact semantic boundary for the frozen natural package

The generated evidence required here consists only of production-decoder
identity, checked resolution and intrinsic lowering at the three declaration
roots, and exact premise-free theorem rows at the three law roots.  Evaluator
values are selected canonically by deterministic HolE semantics.

The userspace S-expression compiler and its name dictionary are deliberately
absent.
-/

namespace Nucleus.Hol.Ethane.OneBased.Layout

open Nucleus.Hol.Ethane.ClassicalMatrix
open Nucleus.Hol.Ethane.OneBased
open Nucleus.HolE

set_option relaxedAutoImplicit true

/-- Representation-only evidence for the exact six frozen natural roots.

Unlike `FrozenNaturalPackageRows`, this structure stops before intrinsic HolE
typing and semantic decoding.  It is therefore straightforward for generated
proof automation to construct by reducing the committed arena, while still
retaining no S-expression parser state or userspace name dictionary. -/
structure FrozenNaturalSyntaxRows (resolve : Resolver) (arena : Arena) where
  decoded : FrozenInit.arena? = some arena
  carrierSyntax : EmptyTy
  zeroSyntax : EmptyTm
  successorSyntax : EmptyTm
  carrierResolves : Resolves (coreResolver resolve) arena.holCore
    FrozenInit.naturalCarrier (.family .star carrierSyntax)
  zeroResolves : Resolves (coreResolver resolve) arena.holCore
    FrozenInit.naturalZero (.term carrierSyntax zeroSyntax)
  successorResolves : Resolves (coreResolver resolve) arena.holCore
    FrozenInit.naturalSuccessor
      (.term (.arr carrierSyntax carrierSyntax) successorSyntax)
  successorInjective : ClosedAssertionAt resolve arena
    FrozenInit.naturalSuccessorInjective
  zeroNeSuccessor : ClosedAssertionAt resolve arena
    FrozenInit.naturalZeroNeSuccessor
  induction : ClosedAssertionAt resolve arena FrozenInit.naturalInduction

namespace FrozenNaturalSyntaxRows

/-- Checked arena validity supplies the deterministic denotation of the three
declaration roots.  The only remaining package-specific work is to decode the
three already identified Boolean theorem formulas. -/
noncomputable def toDeclarationCertificate
    {trusted : Arena → Prop} {resolve : Resolver} {arena : Arena}
    (rows : FrozenNaturalSyntaxRows resolve arena)
    (valid : arena.KernelValid trusted resolve
      (closedEvaluationInterpretation resolve arena))
    (ambientValuation : Valuation Ref)
    (admitted : arena.ambientTheory.Admits (arena.ImportOk trusted resolve)
      (arena.ImportSort resolve) ambientValuation) :
    NaturalDeclarationCertificate resolve arena
      (closedEvaluationInterpretation resolve arena) := by
  let core := valid.coreKernel ambientValuation admitted
  have carrierWellFormed :
      Value.WellFormed (.family .star rows.carrierSyntax) :=
    resolvedWellFormed core.valid rows.carrierResolves
  let carrier := Classical.choose
    (classicallyDenotesFamily_exists rows.carrierSyntax carrierWellFormed)
  have carrierDenotes : ClassicallyDenotesFamily rows.carrierSyntax carrier :=
    Classical.choose_spec
      (classicallyDenotesFamily_exists rows.carrierSyntax carrierWellFormed)
  have zeroWellFormed :
      Value.WellFormed (.term rows.carrierSyntax rows.zeroSyntax) :=
    resolvedWellFormed core.valid rows.zeroResolves
  let zero := Classical.choose
    (classicallyEvaluates_exists rows.zeroSyntax rows.carrierSyntax carrier
      zeroWellFormed)
  have zeroEvaluates :
      ClassicallyEvaluates rows.zeroSyntax rows.carrierSyntax carrier zero :=
    Classical.choose_spec
      (classicallyEvaluates_exists rows.zeroSyntax rows.carrierSyntax carrier
        zeroWellFormed)
  have successorWellFormed : Value.WellFormed
      (.term (.arr rows.carrierSyntax rows.carrierSyntax)
        rows.successorSyntax) :=
    resolvedWellFormed core.valid rows.successorResolves
  let functionSpace : CPointed :=
    ⟨carrier.carrier → carrier.carrier, fun _ => carrier.point⟩
  let successor := Classical.choose
    (classicallyEvaluates_exists rows.successorSyntax
      (.arr rows.carrierSyntax rows.carrierSyntax) functionSpace
      successorWellFormed)
  have successorEvaluates : ClassicallyEvaluates rows.successorSyntax
      (.arr rows.carrierSyntax rows.carrierSyntax) functionSpace successor :=
    Classical.choose_spec
      (classicallyEvaluates_exists rows.successorSyntax
        (.arr rows.carrierSyntax rows.carrierSyntax) functionSpace
        successorWellFormed)
  exact {
    agreement := closedEvaluationInterpretation_agrees resolve arena
    carrierRef := FrozenInit.naturalCarrier
    zeroRef := FrozenInit.naturalZero
    successorRef := FrozenInit.naturalSuccessor
    carrierSyntax := rows.carrierSyntax
    zeroSyntax := rows.zeroSyntax
    successorSyntax := rows.successorSyntax
    carrier := carrier
    zero := zero
    successor := successor
    carrierResolves := rows.carrierResolves
    carrierDenotes := carrierDenotes
    zeroResolves := rows.zeroResolves
    zeroEvaluates := zeroEvaluates
    successorResolves := rows.successorResolves
    successorEvaluates := successorEvaluates
  }

end FrozenNaturalSyntaxRows

/-- Non-vacuous representation certificate for the six frozen natural roots.
Unlike `IntrinsicNaturalPackageCertificate`, this structure does not assume
semantic evaluator witnesses or an already assembled natural certificate. -/
structure FrozenNaturalPackageRows (resolve : Resolver) (arena : Arena) extends
    IntrinsicNaturalPackageRows resolve arena
      (closedEvaluationInterpretation resolve arena)
      FrozenInit.naturalCarrier FrozenInit.naturalZero
      FrozenInit.naturalSuccessor FrozenInit.naturalSuccessorInjective
      FrozenInit.naturalZeroNeSuccessor FrozenInit.naturalInduction where
  decoded : FrozenInit.arena? = some arena

namespace FrozenNaturalPackageRows

/-- Exact decoded frozen rows certify a classical natural-number model using
only the checked arena invariant and its explicit ambient assumptions. -/
noncomputable def certify {trusted : Arena → Prop} {resolve : Resolver}
    {arena : Arena} (rows : FrozenNaturalPackageRows resolve arena)
    (valid : arena.KernelValid trusted resolve
      (closedEvaluationInterpretation resolve arena))
    (ambientValuation : Valuation Ref)
    (admitted : arena.ambientTheory.Admits (arena.ImportOk trusted resolve)
      (arena.ImportSort resolve) ambientValuation) :
    Nucleus.HolE.Infinity.CNatModel :=
  rows.toIntrinsicNaturalPackageRows.toCertificate.certify valid
    ambientValuation admitted

@[simp] theorem certify_declaration {trusted : Arena → Prop}
    {resolve : Resolver} {arena : Arena}
    (rows : FrozenNaturalPackageRows resolve arena)
    (valid : arena.KernelValid trusted resolve
      (closedEvaluationInterpretation resolve arena))
    (ambientValuation : Valuation Ref)
    (admitted : arena.ambientTheory.Admits (arena.ImportOk trusted resolve)
      (arena.ImportSort resolve) ambientValuation) :
    (rows.certify valid ambientValuation admitted).declaration =
      rows.toIntrinsicNaturalPackageRows.toCertificate.toCertificate.declaration := by
  exact IntrinsicNaturalPackageCertificate.certify_declaration _ _ _ _

end FrozenNaturalPackageRows

end Nucleus.Hol.Ethane.OneBased.Layout
