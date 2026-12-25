import Nucleus.Hol.Ethane.Arena.OneBased.FrozenNaturalDeclRows
import Nucleus.Hol.Ethane.Arena.OneBased.FrozenNaturalLawRows

/-! # Exact six-root certificate for the frozen natural package -/

namespace Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalRows

open Nucleus.Hol.Ethane.OneBased

/-- Exact root and theorem-row evidence recovered from the decoded artifact. -/
noncomputable def rows :
    FrozenNaturalSyntaxRows FrozenNaturalDeclRows.resolve FrozenInit.arena where
  decoded := FrozenInit.decoded
  carrierSyntax := FrozenNaturalDeclRows.carrierSyntax
  zeroSyntax := FrozenNaturalDeclRows.zeroRow.2
  successorSyntax := FrozenNaturalDeclRows.successorRow.2
  carrierResolves := FrozenNaturalDeclRows.carrierResolves
  zeroResolves := FrozenNaturalDeclRows.zeroResolves
  successorResolves := FrozenNaturalDeclRows.successorResolves
  successorInjective := {
    expression := FrozenNaturalLawRows.successorInjectiveRow.2
    fact := FrozenNaturalLawRows.assertionFact
      FrozenInit.naturalSuccessorInjective
    resolves := FrozenNaturalLawRows.successorInjectiveResolves
    member := FrozenNaturalLawRows.successorInjectiveMember
    assertion := rfl
  }
  zeroNeSuccessor := {
    expression := FrozenNaturalLawRows.zeroNeSuccessorRow.2
    fact := FrozenNaturalLawRows.assertionFact
      FrozenInit.naturalZeroNeSuccessor
    resolves := FrozenNaturalLawRows.zeroNeSuccessorResolves
    member := FrozenNaturalLawRows.zeroNeSuccessorMember
    assertion := rfl
  }
  induction := {
    expression := FrozenNaturalLawRows.inductionRow.2
    fact := FrozenNaturalLawRows.assertionFact FrozenInit.naturalInduction
    resolves := FrozenNaturalLawRows.inductionResolves
    member := FrozenNaturalLawRows.inductionMember
    assertion := rfl
  }

end Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalRows
