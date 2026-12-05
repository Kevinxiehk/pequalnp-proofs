import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160288_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [4, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_160288_aux

theorem PEqualNP.Outside.L_meta_160288 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027773439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_160288_aux.witness, PEqualNP.Outside.L_meta_160288_aux.h_fan, by decide,
    by decide +kernel⟩
