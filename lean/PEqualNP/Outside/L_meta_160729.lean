import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160729_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.and, [10, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_160729_aux

theorem PEqualNP.Outside.L_meta_160729 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640450076762112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_160729_aux.witness, PEqualNP.Outside.L_meta_160729_aux.h_fan, by decide,
    by decide +kernel⟩
