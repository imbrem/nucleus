import Nucleus.Hol.Ethane.Builtin
import Nucleus.HolE.ClassicalEmptyConnectiveRealization
import Nucleus.HolE.Named.Equivalence

/-!
# Classical realization of the fixed Ethane Boolean builtins

The compact logical opcodes elaborate to applications of the closed terms in
`Nucleus.Hol.Ethane.Builtin.Init`.  This file gives those exact opcode-free
terms checked `HolE Empty` presentations.  It is independent of arenas and of
the userspace S-expression frontend.
-/

namespace Nucleus.HolE.Empty.Builtin

open Nucleus.HolE

set_option relaxedAutoImplicit true

/-- The exact checked presentation of `Builtin.Init.truth`. -/
def truth (Γ : Ctx types depth) : BoolTm Γ :=
  let extended := Γ.extend FamK.boolTy
  let value := Term.bv extended 0
  let identity := Term.lam FamK.boolTy value
  Term.eq (FamK.boolTy.arr FamK.boolTy) identity identity

/-- The exact checked presentation of `Builtin.Init.falsehood`. -/
def falsehood (Γ : Ctx types depth) : BoolTm Γ :=
  let extended := Γ.extend FamK.boolTy
  let value := Term.bv extended 0
  let identity := Term.lam FamK.boolTy value
  let constantTrue := Term.lam FamK.boolTy (truth extended)
  Term.eq (FamK.boolTy.arr FamK.boolTy) identity constantTrue

/-- The exact checked function used by the compact negation opcode. -/
def notFunction (Γ : Ctx types depth) :
    Term Γ (FamK.boolTy.arr FamK.boolTy) :=
  let extended := Γ.extend FamK.boolTy
  let proposition := Term.bv extended 0
  Term.lam FamK.boolTy
    (Term.eq FamK.boolTy proposition (falsehood extended))

/-- Extensional conjunction using an explicitly supplied true proposition. -/
def andWithTruth {types : List Kind} {depth : Nat}
    {Γ : Ctx types depth} (truthTerm left right : BoolTm Γ) : BoolTm Γ := by
  let functionType : Ty types := FamK.boolTy.arr (FamK.boolTy.arr FamK.boolTy)
  let extended := Γ.extend functionType
  let function : Term extended functionType := Term.bv extended 0
  let lhsBody := Term.app (Term.app function (left.weaken functionType))
    (right.weaken functionType)
  let lhs := Term.lam functionType lhsBody
  let rhsBody := Term.app (Term.app function (truthTerm.weaken functionType))
    (truthTerm.weaken functionType)
  let rhs := Term.lam functionType rhsBody
  exact Term.eq (functionType.arr FamK.boolTy) lhs rhs

@[simp] theorem Term.toIntrinsic_andWithTruth
    {types : List Kind} {depth : Nat} {Γ : Ctx types depth}
    (truthTerm left right : BoolTm Γ) :
    (andWithTruth truthTerm left right).toIntrinsic =
      InfinityTm.andWithTruth truthTerm.toIntrinsic left.toIntrinsic
        right.toIntrinsic := by
  rw [InfinityTm.mk.injEq]
  simp [andWithTruth, InfinityTm.andWithTruth, InfinityTm.bv,
    InfinityTm.weaken, InfinityTm.app, InfinityTm.lam, InfinityTm.eq,
    Term.toIntrinsic, Term.eq, Term.lam, Term.app, Term.bv, Term.weaken,
    HolE.weaken]

/-- The exact checked function used by the compact conjunction opcode. -/
def andFunction (Γ : Ctx types depth) :
    Term Γ (FamK.boolTy.arr (FamK.boolTy.arr FamK.boolTy)) :=
  let leftContext := Γ.extend FamK.boolTy
  let left := Term.bv leftContext 0
  let context := leftContext.extend FamK.boolTy
  let right := Term.bv context 0
  let left := left.weaken FamK.boolTy
  let body := andWithTruth (truth context) left right
  Term.lam FamK.boolTy (Term.lam FamK.boolTy body)

/-- The exact checked function used by the compact implication opcode. -/
def impFunction (Γ : Ctx types depth) :
    Term Γ (FamK.boolTy.arr (FamK.boolTy.arr FamK.boolTy)) :=
  let leftContext := Γ.extend FamK.boolTy
  let left := Term.bv leftContext 0
  let context := leftContext.extend FamK.boolTy
  let right := Term.bv context 0
  let left := left.weaken FamK.boolTy
  let notRight := Term.app (notFunction context) right
  let counterexample := Term.app (Term.app (andFunction context) left) notRight
  let body := Term.app (notFunction context) counterexample
  Term.lam FamK.boolTy (Term.lam FamK.boolTy body)

/-- Compact negation after opcode lowering. -/
def not (proposition : BoolTm Γ) : BoolTm Γ :=
  Term.app (notFunction Γ) proposition

/-- Compact conjunction after opcode lowering. -/
def and (left right : BoolTm Γ) : BoolTm Γ :=
  Term.app (Term.app (andFunction Γ) left) right

/-- Compact implication after opcode lowering. -/
def imp (left right : BoolTm Γ) : BoolTm Γ :=
  Term.app (Term.app (impFunction Γ) left) right

/-- The builtin truth definition evaluates to Boolean truth. -/
theorem truth_value (Γ : Ctx types depth) (env : CTypeEnv types)
    (bound : CBoundEnv depth) : Eval (truth Γ) env bound cBool true := by
  let functionType : Ty types := FamK.boolTy.arr FamK.boolTy
  let identityTerm := Term.lam FamK.boolTy
    (Term.bv (Γ.extend FamK.boolTy) 0)
  let identity := Infinity.iValue identityTerm.toIntrinsic env bound
    (functionType.denote env)
  have identityEval : Eval identityTerm env bound
      (functionType.denote env) identity := Eval.canonical _ _ _ _
  have equality : Eval
      (Term.eq (FamK.boolTy.arr FamK.boolTy)
        identityTerm identityTerm)
      env bound cBool true := by
    have evaluated := Eval.eq functionType identityTerm identityTerm
      env bound identity identity identityEval identityEval
    simpa [Infinity.classicalEqBool] using evaluated
  simpa [truth, functionType, identityTerm] using equality

/-- Extensional conjunction computes conjunction whenever its distinguished
truth term evaluates to true. -/
theorem Eval.andWithTruth_value {types : List Kind} {depth : Nat}
    {Γ : Ctx types depth} (truthTerm left right : BoolTm Γ)
    (env : CTypeEnv types) (bound : CBoundEnv depth)
    (leftValue rightValue : Bool)
    (truthEval : Eval truthTerm env bound cBool true)
    (leftEval : Eval left env bound cBool leftValue)
    (rightEval : Eval right env bound cBool rightValue) :
    Eval (andWithTruth truthTerm left right) env bound cBool
      (leftValue && rightValue) := by
  let functionType : Ty types := FamK.boolTy.arr (FamK.boolTy.arr FamK.boolTy)
  have functionSemanticEq : functionType.denote env = cSem
      (CChecks.arr (types := types) CChecks.boolTy
        (CChecks.arr CChecks.boolTy CChecks.boolTy)) env := by
    exact cSem_certificate_coherent functionType.kinded.certificate
      (CChecks.arr CChecks.boolTy (CChecks.arr CChecks.boolTy CChecks.boolTy)) env
  have weakenEvaluation (term : BoolTm Γ) (value : Bool)
      (evaluation : Eval term env bound cBool value) :
      ∀ f : (cSem
        (CChecks.arr (types := types) CChecks.boolTy
          (CChecks.arr CChecks.boolTy CChecks.boolTy)) env).carrier,
        Infinity.IEval (term.toIntrinsic.weaken
          (C := .arr .boolTy (.arr .boolTy .boolTy))) env
          (extendCBoundEnv (cSem
            (CChecks.arr CChecks.boolTy
              (CChecks.arr CChecks.boolTy CChecks.boolTy)) env)
            f bound) cBool value := by
    rw [← functionSemanticEq]
    intro f
    have result := Eval.weaken term functionType env bound f cBool value evaluation
    unfold Eval at result
    rw [Term.toIntrinsic_weaken] at result
    simpa [functionType, FamK.arr, Ctx.extend] using result
  have truthWeakened := weakenEvaluation truthTerm true truthEval
  have leftWeakened := weakenEvaluation left leftValue leftEval
  have rightWeakened := weakenEvaluation right rightValue rightEval
  unfold Eval
  rw [Term.toIntrinsic_andWithTruth]
  exact Infinity.IEval.andWithTruth_value truthTerm.toIntrinsic
    left.toIntrinsic right.toIntrinsic env bound leftValue rightValue
    truthWeakened leftWeakened rightWeakened

private theorem Eval.lamBool2
    {types : List Kind} {depth : Nat} {Γ : Ctx types depth}
    (body : BoolTm ((Γ.extend FamK.boolTy).extend FamK.boolTy))
    (env : CTypeEnv types) (bound : CBoundEnv depth)
    (function : Bool → Bool → Bool)
    (bodyEval : ∀ left right,
      Eval body env
        (extendCBoundEnv cBool right
          (extendCBoundEnv cBool left bound))
        cBool (function left right)) :
    Eval (Term.lam FamK.boolTy (Term.lam FamK.boolTy body)) env bound
      (cArrow cBool (cArrow cBool cBool)) function := by
  unfold Eval
  have inner : ∀ left,
      Infinity.IEval (Term.lam FamK.boolTy body).toIntrinsic env
        (extendCBoundEnv cBool left bound) (cArrow cBool cBool)
        (function left) := by
    intro left
    unfold Term.toIntrinsic
    convert Infinity.IEval.lam .boolTy body.toIntrinsic CChecks.boolTy
      CChecks.boolTy env (extendCBoundEnv cBool left bound)
      (function left) (bodyEval left) using 1
    constructor <;> intro evaluation <;> exact evaluation
  unfold Term.toIntrinsic
  convert Infinity.IEval.lam .boolTy
    (Term.lam FamK.boolTy body).toIntrinsic CChecks.boolTy
    (CChecks.arr CChecks.boolTy CChecks.boolTy) env bound function inner using 1
  constructor <;> intro evaluation <;> exact evaluation

/-- The fixed opcode-free conjunction definition denotes Boolean conjunction. -/
theorem andFunction_value (Γ : Ctx types depth) (env : CTypeEnv types)
    (bound : CBoundEnv depth) :
    Eval (andFunction Γ) env bound
      (cArrow cBool (cArrow cBool cBool)) (fun left right => left && right) := by
  unfold andFunction
  apply Eval.lamBool2
  intro left right
  let leftContext := Γ.extend FamK.boolTy
  let context := leftContext.extend FamK.boolTy
  let leftTerm := Term.bv leftContext 0
  let rightTerm := Term.bv context 0
  let leftBound := extendCBoundEnv cBool left bound
  let currentBound := extendCBoundEnv cBool right leftBound
  have leftEvalAtOuter : Eval leftTerm env leftBound cBool left := by
    apply Eval.bv
    dsimp [leftBound]
    rw [extendCBoundEnv_zero, alignCValue_self]
  have leftEval : Eval (leftTerm.weaken FamK.boolTy) env currentBound cBool left := by
    exact Eval.weakenAt leftTerm FamK.boolTy env leftBound cBool right _ _
      leftEvalAtOuter
  have rightEval : Eval rightTerm env currentBound cBool right := by
    apply Eval.bv
    dsimp [currentBound]
    rw [extendCBoundEnv_zero, alignCValue_self]
  exact Eval.andWithTruth_value (truth context)
    (leftTerm.weaken FamK.boolTy) rightTerm env currentBound left right
    (truth_value context env currentBound) leftEval rightEval

end Nucleus.HolE.Empty.Builtin

namespace Nucleus.Hol.Ethane.Builtin.Init

open Nucleus.HolE
open Nucleus.HolE.Empty

set_option relaxedAutoImplicit true

@[simp] theorem lower_truth :
    Named.lowerTm (.nil : Named.TyScope [])
      (.nil : Named.TmScope ClassicalSig 0) truth.toHolE =
      some (Empty.Builtin.truth Ctx.empty).raw := by
  simp [truth, Empty.Builtin.truth, Nucleus.Hol.Ethane.Expr.toHolE,
    Named.lowerTm, Named.lowerFam, boolToBool, Term.eq, Term.lam, Term.bv,
    FamK.arr, FamK.boolTy, Ctx.extend, Ctx.empty]

@[simp] theorem lower_falsehood :
    Named.lowerTm (.nil : Named.TyScope [])
      (.nil : Named.TmScope ClassicalSig 0) falsehood.toHolE =
      some (Empty.Builtin.falsehood Ctx.empty).raw := by
  simp [falsehood, truth, Empty.Builtin.falsehood, Empty.Builtin.truth,
    Nucleus.Hol.Ethane.Expr.toHolE, Named.lowerTm, Named.lowerFam,
    boolToBool, Term.eq, Term.lam, Term.bv, FamK.arr, FamK.boolTy,
    Ctx.extend, Ctx.empty]

@[simp] theorem lower_not :
    Named.lowerTm (.nil : Named.TyScope [])
      (.nil : Named.TmScope ClassicalSig 0) not.toHolE =
      some (Empty.Builtin.notFunction Ctx.empty).raw := by
  simp [not, falsehood, truth, Empty.Builtin.notFunction,
    Empty.Builtin.falsehood, Empty.Builtin.truth,
    Nucleus.Hol.Ethane.Expr.toHolE, Named.lowerTm, Named.lowerFam,
    boolToBool, Term.eq, Term.lam, Term.bv, FamK.arr, FamK.boolTy,
    Ctx.extend, Ctx.empty]

@[simp] theorem lower_and :
    Named.lowerTm (.nil : Named.TyScope [])
      (.nil : Named.TmScope ClassicalSig 0) and.toHolE =
      some (Empty.Builtin.andFunction Ctx.empty).raw := by
  simp [and, Empty.Builtin.andFunction, Nucleus.Hol.Ethane.Expr.toHolE,
    Named.lowerTm, Named.lowerFam, Named.lookupTm_cons_of_name_ne,
    boolBinopToBool, boolToBoolToBool, boolToBool,
    truth, Empty.Builtin.truth, Empty.Builtin.andWithTruth,
    Term.eq, Term.lam, Term.app, Term.bv,
    Term.weaken, FamK.arr, FamK.boolTy, Ctx.extend, Ctx.empty,
    HolE.weaken, HolE.rename, HolE.liftRen]

@[simp] theorem lower_imp :
    Named.lowerTm (.nil : Named.TyScope [])
      (.nil : Named.TmScope ClassicalSig 0) imp.toHolE =
      some (Empty.Builtin.impFunction Ctx.empty).raw := by
  simp [imp, and, not, falsehood, truth, Empty.Builtin.impFunction,
    Empty.Builtin.andFunction, Empty.Builtin.andWithTruth,
    Empty.Builtin.notFunction,
    Empty.Builtin.truth, Empty.Builtin.falsehood,
    Nucleus.Hol.Ethane.Expr.toHolE, Named.lowerTm, Named.lowerFam,
    Named.lookupTm_cons_of_name_ne, boolBinopToBool, boolToBoolToBool,
    boolToBool, Term.eq, Term.lam, Term.app, Term.bv, Term.weaken,
    FamK.arr, FamK.boolTy, Ctx.extend, Ctx.empty, HolE.weaken,
    HolE.rename, HolE.liftRen]

end Nucleus.Hol.Ethane.Builtin.Init
