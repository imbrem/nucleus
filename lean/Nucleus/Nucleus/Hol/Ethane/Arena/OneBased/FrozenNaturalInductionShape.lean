import Nucleus.Hol.Ethane.Arena.OneBased.FrozenNaturalLawRows

/-! # Exact induction shape in the frozen natural package -/

namespace Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalInductionShape

open Nucleus.Hol.Ethane.OneBased

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
-- Kernel reduction checks the opcode-shaped proposition constructor for constructor.
theorem exact :
    FrozenNaturalLawRows.inductionRow.2 = OpcodeNaturalLaw.induction 37 38
      FrozenNaturalDeclRows.carrierSyntax FrozenNaturalDeclRows.zeroRow.2
      FrozenNaturalDeclRows.successorRow.2 := by
  unfold FrozenNaturalLawRows.inductionRow FrozenNaturalDeclRows.carrierSyntax
    FrozenNaturalDeclRows.zeroRow
    FrozenNaturalDeclRows.successorRow OpcodeNaturalLaw.induction
  with_unfolding_all rfl

end Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalInductionShape
