import Nucleus.Hol.Ethane.Arena.OneBased.FrozenNaturalDeclRows

/-! # Generated theorem-root certificate for the frozen naturals -/

namespace Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalLawRows

open Nucleus.Hol.Ethane.ClassicalMatrix
open Nucleus.Hol.Ethane.OneBased

set_option maxRecDepth 100000

def resolve : Resolver := fun _ => none

private noncomputable def termSyntaxAt (reference : Ref) : EmptyTy × EmptyTm :=
  match resolveAt? 1000 (coreResolver resolve)
      FrozenInit.arena.holCore reference with
  | some (.term type expression) => (type, expression)
  | _ => (.boolTy, .bool true)

noncomputable abbrev inductionRow : EmptyTy × EmptyTm :=
  termSyntaxAt FrozenInit.naturalInduction

noncomputable abbrev successorInjectiveRow : EmptyTy × EmptyTm :=
  termSyntaxAt FrozenInit.naturalSuccessorInjective

noncomputable abbrev zeroNeSuccessorRow : EmptyTy × EmptyTm :=
  termSyntaxAt FrozenInit.naturalZeroNeSuccessor

def assertionFact (reference : Ref) : WireSequent := {
  left := { rows := [] }
  right := { rows := [some ⟨[(reference, false)]⟩] }
}

set_option maxHeartbeats 0 in
-- Kernel reduction checks the generated induction root.
theorem inductionResolves :
    Resolves (coreResolver resolve) FrozenInit.arena.holCore
      FrozenInit.naturalInduction (.term .boolTy inductionRow.2) := by
  refine ⟨1000, ?_⟩
  unfold inductionRow termSyntaxAt resolve
  with_unfolding_all rfl

set_option maxHeartbeats 0 in
-- Kernel reduction checks the generated successor-injectivity root.
theorem successorInjectiveResolves :
    Resolves (coreResolver resolve) FrozenInit.arena.holCore
      FrozenInit.naturalSuccessorInjective
        (.term .boolTy successorInjectiveRow.2) := by
  refine ⟨1000, ?_⟩
  unfold successorInjectiveRow termSyntaxAt resolve
  with_unfolding_all rfl

set_option maxHeartbeats 0 in
-- Kernel reduction checks the generated zero/successor-separation root.
theorem zeroNeSuccessorResolves :
    Resolves (coreResolver resolve) FrozenInit.arena.holCore
      FrozenInit.naturalZeroNeSuccessor
        (.term .boolTy zeroNeSuccessorRow.2) := by
  refine ⟨1000, ?_⟩
  unfold zeroNeSuccessorRow termSyntaxAt resolve
  with_unfolding_all rfl

set_option maxHeartbeats 0 in
-- Kernel computation checks the exact induction theorem row.
theorem inductionMember :
    assertionFact FrozenInit.naturalInduction ∈ FrozenInit.arena.hol.thm := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Kernel computation checks the exact successor-injectivity theorem row.
theorem successorInjectiveMember :
    assertionFact FrozenInit.naturalSuccessorInjective ∈
      FrozenInit.arena.hol.thm := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Kernel computation checks the exact separation theorem row.
theorem zeroNeSuccessorMember :
    assertionFact FrozenInit.naturalZeroNeSuccessor ∈
      FrozenInit.arena.hol.thm := by
  decide +kernel

end Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalLawRows
