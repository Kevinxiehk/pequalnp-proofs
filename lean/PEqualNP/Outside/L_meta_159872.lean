import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159872_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159872_aux

theorem PEqualNP.Outside.L_meta_159872 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336698820427775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159872_aux.witness, PEqualNP.Outside.L_meta_159872_aux.h_fan, by decide,
    by decide +kernel⟩
