import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160642_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_160642_aux

theorem PEqualNP.Outside.L_meta_160642 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (252316170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_160642_aux.witness, PEqualNP.Outside.L_meta_160642_aux.h_fan, by decide,
    by decide +kernel⟩
