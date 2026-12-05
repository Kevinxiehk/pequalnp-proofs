import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159132_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159132_aux

theorem PEqualNP.Outside.L_meta_159132 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958922048638734 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159132_aux.witness, PEqualNP.Outside.L_meta_159132_aux.h_fan, by decide,
    by decide +kernel⟩
