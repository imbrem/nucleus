import Nucleus.Hol.Ethane.Arena.OneBased.FrozenNaturalPackageSemantics

/-! # Generated declaration-root certificate for the frozen naturals -/

namespace Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalDeclRows

open Nucleus.Hol.Ethane.OneBased

set_option maxRecDepth 100000

def resolve : Resolver := fun _ => none

private noncomputable def familySyntaxAt (reference : Ref) : EmptyTy :=
  match resolveAt? 1000 (coreResolver resolve)
      FrozenInit.arena.holCore reference with
  | some (.family .star expression) => expression
  | _ => .boolTy

private noncomputable def termSyntaxAt (reference : Ref) : EmptyTy × EmptyTm :=
  match resolveAt? 1000 (coreResolver resolve)
      FrozenInit.arena.holCore reference with
  | some (.term type expression) => (type, expression)
  | _ => (.boolTy, .bool true)

noncomputable abbrev carrierSyntax : EmptyTy :=
  familySyntaxAt FrozenInit.naturalCarrier

noncomputable abbrev zeroRow : EmptyTy × EmptyTm :=
  termSyntaxAt FrozenInit.naturalZero

noncomputable abbrev successorRow : EmptyTy × EmptyTm :=
  termSyntaxAt FrozenInit.naturalSuccessor

set_option maxHeartbeats 0 in
-- Kernel reduction checks the generated carrier root against 1,330 rows.
theorem carrierResolves :
    Resolves (coreResolver resolve) FrozenInit.arena.holCore
      FrozenInit.naturalCarrier (.family .star carrierSyntax) := by
  refine ⟨1000, ?_⟩
  unfold carrierSyntax familySyntaxAt resolve
  with_unfolding_all rfl

set_option maxHeartbeats 0 in
-- Kernel reduction checks that zero has the frozen carrier classifier.
private theorem zeroType : zeroRow.1 = carrierSyntax := by
  unfold zeroRow carrierSyntax termSyntaxAt familySyntaxAt resolve
  with_unfolding_all rfl

set_option maxHeartbeats 0 in
-- Kernel reduction checks the generated zero root.
theorem zeroResolves :
    Resolves (coreResolver resolve) FrozenInit.arena.holCore
      FrozenInit.naturalZero (.term carrierSyntax zeroRow.2) := by
  rw [← zeroType]
  refine ⟨1000, ?_⟩
  unfold zeroRow termSyntaxAt resolve
  with_unfolding_all rfl

set_option maxHeartbeats 0 in
-- Kernel reduction checks the frozen successor classifier.
private theorem successorType :
    successorRow.1 = .arr carrierSyntax carrierSyntax := by
  unfold successorRow carrierSyntax termSyntaxAt familySyntaxAt resolve
  with_unfolding_all rfl

set_option maxHeartbeats 0 in
-- Kernel reduction checks the generated successor root.
theorem successorResolves :
    Resolves (coreResolver resolve) FrozenInit.arena.holCore
      FrozenInit.naturalSuccessor
        (.term (.arr carrierSyntax carrierSyntax) successorRow.2) := by
  rw [← successorType]
  refine ⟨1000, ?_⟩
  unfold successorRow termSyntaxAt resolve
  with_unfolding_all rfl

end Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalDeclRows
