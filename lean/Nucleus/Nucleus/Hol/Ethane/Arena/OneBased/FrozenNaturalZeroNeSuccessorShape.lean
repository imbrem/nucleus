import Nucleus.Hol.Ethane.Arena.OneBased.FrozenNaturalLawRows

/-! # Exact zero/successor-separation shape in the frozen natural package -/

namespace Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalZeroNeSuccessorShape

open Nucleus.Hol.Ethane.OneBased

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
-- Kernel reduction checks the opcode-shaped proposition constructor for constructor.
theorem exact :
    FrozenNaturalLawRows.zeroNeSuccessorRow.2 =
      OpcodeNaturalLaw.zeroNeSuccessor 37
        FrozenNaturalDeclRows.carrierSyntax FrozenNaturalDeclRows.zeroRow.2
        FrozenNaturalDeclRows.successorRow.2 := by
  unfold FrozenNaturalLawRows.zeroNeSuccessorRow
    FrozenNaturalDeclRows.carrierSyntax FrozenNaturalDeclRows.zeroRow
    FrozenNaturalDeclRows.successorRow OpcodeNaturalLaw.zeroNeSuccessor
  with_unfolding_all rfl

end Nucleus.Hol.Ethane.OneBased.Layout.FrozenNaturalZeroNeSuccessorShape
