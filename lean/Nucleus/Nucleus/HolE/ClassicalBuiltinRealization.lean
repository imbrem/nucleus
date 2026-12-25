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

/-- The exact checked function used by the compact conjunction opcode. -/
def andFunction (Γ : Ctx types depth) :
    Term Γ (FamK.boolTy.arr (FamK.boolTy.arr FamK.boolTy)) :=
  let leftContext := Γ.extend FamK.boolTy
  let left := Term.bv leftContext 0
  let context := leftContext.extend FamK.boolTy
  let right := Term.bv context 0
  let left := left.weaken FamK.boolTy
  let functionType := FamK.boolTy.arr (FamK.boolTy.arr FamK.boolTy)
  let extended := context.extend functionType
  let function := Term.bv extended 0
  let lhsBody := Term.app (Term.app function (left.weaken functionType))
    (right.weaken functionType)
  let lhs := Term.lam functionType lhsBody
  let rhsBody := Term.app (Term.app function (truth extended)) (truth extended)
  let rhs := Term.lam functionType rhsBody
  let body := Term.eq (functionType.arr FamK.boolTy) lhs rhs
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
    truth, Empty.Builtin.truth, Term.eq, Term.lam, Term.app, Term.bv,
    Term.weaken, FamK.arr, FamK.boolTy, Ctx.extend, Ctx.empty,
    HolE.weaken]

@[simp] theorem lower_imp :
    Named.lowerTm (.nil : Named.TyScope [])
      (.nil : Named.TmScope ClassicalSig 0) imp.toHolE =
      some (Empty.Builtin.impFunction Ctx.empty).raw := by
  simp [imp, and, not, falsehood, truth, Empty.Builtin.impFunction,
    Empty.Builtin.andFunction, Empty.Builtin.notFunction,
    Empty.Builtin.truth, Empty.Builtin.falsehood,
    Nucleus.Hol.Ethane.Expr.toHolE, Named.lowerTm, Named.lowerFam,
    Named.lookupTm_cons_of_name_ne, boolBinopToBool, boolToBoolToBool,
    boolToBool, Term.eq, Term.lam, Term.app, Term.bv, Term.weaken,
    FamK.arr, FamK.boolTy, Ctx.extend, Ctx.empty, HolE.weaken]

end Nucleus.Hol.Ethane.Builtin.Init
