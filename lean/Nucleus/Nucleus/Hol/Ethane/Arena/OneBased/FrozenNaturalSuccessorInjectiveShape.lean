import Nucleus.Hol.Ethane.Arena.OneBased.FrozenNaturalLawRows

/-! # Exact successor-injectivity shape in the frozen natural package -/

namespace Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalSuccessorInjectiveShape

open Nucleus.Hol.Ethane.OneBased

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
-- Kernel reduction checks the opcode-shaped proposition constructor for constructor.
theorem exact :
    FrozenNaturalLawRows.successorInjectiveRow.2 =
      OpcodeNaturalLaw.successorInjective 37 38
        FrozenNaturalDeclRows.carrierSyntax
        FrozenNaturalDeclRows.successorRow.2 := by
  unfold FrozenNaturalLawRows.successorInjectiveRow
    FrozenNaturalDeclRows.carrierSyntax FrozenNaturalDeclRows.successorRow
    OpcodeNaturalLaw.successorInjective
  with_unfolding_all rfl

end Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalSuccessorInjectiveShape
