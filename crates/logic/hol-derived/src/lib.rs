//! Untrusted derived constructions over the checked HOL kernel.
//!
//! This crate contains traversal, package assembly, and proof orchestration
//! which can be replaced without changing the trusted kernel. Every result is
//! admitted only through public checked [`Kernel`](covalence_logic_hol::Kernel)
//! operations.

mod coproduct;
mod equality;
mod exists;
mod forall;
mod infinity;
mod lambda_seq;
mod model;
mod natural;
mod natural_arithmetic;
mod natural_rec;
mod subtype;
mod syntax;

/// Recognizes a fully applied Boolean primitive without depending on row layout.
fn boolean_args<const N: usize>(
    kernel: &covalence_logic_hol::Kernel,
    reference: covalence_logic_hol::Ref,
    op: covalence_logic_hol::literals::BoolOp,
) -> Option<[covalence_logic_hol::Ref; N]> {
    let (actual, arguments) = kernel.arena().builtin_application(reference)?;
    if actual != covalence_logic_hol::literals::Builtin::Bool(op) {
        return None;
    }
    arguments.try_into().ok()
}

pub use coproduct::{
    Coproduct, CoproductBranch, CoproductCandidate, CoproductCandidateLaws, CoproductCases,
    CoproductComputation, CoproductEliminator, CoproductError, CoproductExhaustiveness,
    CoproductExt, CoproductFixedCodomain, CoproductLaws, CoproductOpenedCases, CoproductSchema,
    CoproductSchemaProof, CoproductUniqueness, CoproductUniversal,
};
pub use equality::{
    EqualityError, ProvedEquality, equality_symmetry, equality_transitivity,
    function_extensionality,
};
pub use exists::{
    ExistsError, OpenedExists, OpenedExistsDecl, introduce_exists, open_exists, open_exists_at,
};
pub use forall::{ForallError, ProvedTerm, forall_elim};
pub use infinity::{
    Infinity, InfinityAxiomDecl, InfinityDecl, InfinityError, InfinityExt, InfinityProof,
};
pub use lambda_seq::{
    Binding as LambdaSeqBinding, Denotation as LambdaSeqDenotation, Equation as LambdaSeqEquation,
    EquationalLaw as LambdaSeqEquationalLaw, FiniteMonadModel as LambdaSeqFiniteMonadModel,
    Instruction as LambdaSeqInstruction, LambdaSeqError, MonadModel as LambdaSeqMonadModel,
    NamedContext as LambdaSeqNamedContext, NamedTerm as LambdaSeqNamedTerm, Term as LambdaSeqTerm,
    TypedTerm as LambdaSeqTypedTerm, equation as lambda_seq_equation,
};
pub use model::{
    ChosenModel, ChosenModelDecl, ChosenModelProof, ModelError, ModelExt, Substitution,
    eta_expand_at, substitute,
};
pub use natural::{
    NaturalError, NaturalExt, NaturalInduction, Naturals, NaturalsDecl, NaturalsProof,
};
pub use natural_arithmetic::{
    NaturalArithmetic, NaturalArithmeticDecl, NaturalArithmeticExt, NaturalArithmeticProof,
};
pub use natural_rec::{
    NaturalNameSupply, NaturalRecExt, NaturalRecGraph, NaturalRecGraphDecl, NaturalRecGraphProof,
    NaturalRecSchemas, NaturalRecursor, NaturalRecursorDecl, NaturalRecursorProof,
};
pub use subtype::{Subtype, SubtypeAxiomDecl, SubtypeDecl, SubtypeError, SubtypeExt, SubtypeProof};
pub use syntax::{SyntaxError, join_alpha_equivalent, join_alpha_equivalents, join_same_syntax};
