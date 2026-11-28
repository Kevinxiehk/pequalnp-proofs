import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_1794_aux

open PEqualNP.CircuitLowerBounds

theorem foldl_pre (gs : List Gate) (x : List Bool) :
    ∃ ys, gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      = x ++ ys := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨ys, hys⟩ := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ ys,
      by rw [List.foldl_cons, hys, List.append_assoc]⟩

theorem wires_input (C : Circuit) (x : List Bool) (t : ℕ) (ht : t < x.length) :
    (C.wires x).getD t false = x.getD t false := by
  obtain ⟨ys, hys⟩ := foldl_pre C.gates x
  unfold Circuit.wires
  rw [hys, List.getD_append _ _ _ _ ht]

theorem foldl_shallow (gs : List Gate) (x y : List Bool)
    (h : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < x.length) :
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (x ++ y) =
      x ++ y ++ gs.map (fun g => g.op.eval (g.inputs.map fun i => x.getD i false)) := by
  induction gs generalizing y with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons]
    have hg : (g.inputs.map fun i => (x ++ y).getD i false) =
        (g.inputs.map fun i => x.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact List.getD_append _ _ _ _ (h g (List.mem_cons_self ..) i hi)
    rw [hg, List.append_assoc x y,
      ih (y ++ _) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    simp

theorem wires_shallow (C : Circuit) (x : List Bool)
    (h : ∀ g ∈ C.gates, ∀ i ∈ g.inputs, i < x.length) :
    C.wires x = x ++ C.gates.map (fun g => g.op.eval (g.inputs.map fun i => x.getD i false)) := by
  have := foldl_shallow C.gates x [] h
  simp only [List.append_nil] at this
  exact this

theorem main (n k : ℕ) (code : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k))
    (clash : Fin n → Finset (Fin k) → Fin n → Finset (Fin k) → Prop)
    (word : Fin n → Finset (Fin k) → Finset (Fin k × Bool))
    (dec : Fin k × Bool → Finset (Fin k × Bool) → Bool)
    (hclash : ∀ i A z B, clash i A z B ↔ ∃ j ∈ A, j ∈ B ∧ code i j ≠ code z j)
    (hword : ∀ i A l, l ∈ word i A ↔ l.1 ∈ A ∧ l.2 = code i l.1)
    (hdec : ∀ l T, dec l T = true ↔ l ∈ T)
    (H1 : ∀ i z, i ≠ z → clash i (keep false i) z (keep true z))
    (H2 : ∀ i j, (∀ z, z ≠ i → code z j ≠ code i j) → j ∈ keep false i ∨ j ∈ keep true i)
    (stock : List (Finset (Fin k × Bool)))
    (hstock : ∀ T, T ∈ stock ↔ (∃ l : Fin k × Bool, T = {l}) ∨ ∃ b i, T = word i (keep b i))
    (d : ℕ) :
    (∃ (m : Fin n → Finset (Fin k)) (C : Circuit),
      (∀ i z, i ≠ z → clash i (m i) z (m z)) ∧ C.size ≤ d ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack stock.length C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ i : Fin n, ∃ w < stock.length + C.size, ∀ l : Fin k × Bool,
        (C.wires (stock.map (fun T => dec l T))).getD w false = dec l (word i (m i))) ↔
    ∃ (D : Finset (Fin n)) (side : Fin n → Bool), D.card ≤ d ∧
      ∀ i ∉ D, ∀ z ∉ D, i ≠ z → side i = side z →
        clash i (keep (side i) i) z (keep (side z) z) := by
  have hbits : ∀ l t (h : t < stock.length),
      (stock.map (fun T => dec l T)).getD t false = dec l stock[t] := by
    intro l t h
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
  constructor
  · rintro ⟨m, C, hcl, hsize, -, -, hout⟩
    choose w hw hval using hout
    have hinj : ∀ i z, w i = w z → i = z := by
      intro i z hiz
      by_contra hne
      obtain ⟨j, hj1, hj2, hj3⟩ := (hclash _ _ _ _).1 (hcl i z hne)
      have h1 : ((j, code i j) : Fin k × Bool) ∈ word i (m i) := (hword _ _ _).2 ⟨hj1, rfl⟩
      have h2 : ((j, code i j) : Fin k × Bool) ∈ word z (m z) := by
        rw [← hdec, ← hval z, ← hiz, hval i, hdec]; exact h1
      exact hj3 ((hword _ _ _).1 h2).2
    have hsurv : ∀ i, ∃ b : Bool, w i < stock.length → m i ⊆ keep b i := by
      intro i
      by_cases hi : w i < stock.length
      swap
      · exact ⟨false, fun h => absurd h hi⟩
      have hT : stock[w i] ∈ stock := List.getElem_mem hi
      have heq : ∀ l, l ∈ word i (m i) ↔ l ∈ stock[w i] := by
        intro l
        rw [← hdec, ← hval i l, wires_input C _ _ (by simpa using hi), hbits l _ hi, hdec]
      rcases (hstock _).1 hT with ⟨l0, hl0⟩ | ⟨b, z, hz⟩
      · have hl0m : l0 ∈ word i (m i) := by rw [heq, hl0]; exact Finset.mem_singleton_self _
        have hsub : m i ⊆ {l0.1} := by
          intro j hj
          have : ((j, code i j) : Fin k × Bool) ∈ stock[w i] :=
            (heq _).1 ((hword _ _ _).2 ⟨hj, rfl⟩)
          rw [hl0, Finset.mem_singleton] at this
          rw [Finset.mem_singleton, ← this]
        have hu : ∀ z, z ≠ i → code z l0.1 ≠ code i l0.1 := by
          intro z hz
          obtain ⟨j, hj1, hj2, hj3⟩ := (hclash _ _ _ _).1 (hcl i z (Ne.symm hz))
          have hj := hsub hj1
          rw [Finset.mem_singleton] at hj
          subst hj
          exact fun h => hj3 h.symm
        rcases H2 i l0.1 hu with h | h
        · exact ⟨false, fun _ => hsub.trans (Finset.singleton_subset_iff.2 h)⟩
        · exact ⟨true, fun _ => hsub.trans (Finset.singleton_subset_iff.2 h)⟩
      · refine ⟨b, fun _ => ?_⟩
        intro j hj
        have hmem : ((j, code i j) : Fin k × Bool) ∈ word z (keep b z) := by
          rw [← hz, ← heq]; exact (hword _ _ _).2 ⟨hj, rfl⟩
        obtain ⟨hjk, -⟩ := (hword _ _ _).1 hmem
        by_cases hzi : z = i
        · subst hzi; exact hjk
        · exfalso
          obtain ⟨j', hj1, -, hj3⟩ := (hclash _ _ _ _).1 (hcl i z (Ne.symm hzi))
          have hmem' : ((j', code i j') : Fin k × Bool) ∈ word z (keep b z) := by
            rw [← hz, ← heq]; exact (hword _ _ _).2 ⟨hj1, rfl⟩
          exact hj3 ((hword _ _ _).1 hmem').2
    choose side hside using hsurv
    classical
    refine ⟨Finset.univ.filter (fun i => stock.length ≤ w i), side, ?_, ?_⟩
    · calc (Finset.univ.filter (fun i => stock.length ≤ w i)).card
          ≤ (Finset.Ico stock.length (stock.length + C.size)).card := by
            apply Finset.card_le_card_of_injOn w
            · intro i hi
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
              exact Finset.mem_Ico.2 ⟨hi, hw i⟩
            · intro i _ z _ h
              exact hinj i z h
        _ = C.size := by simp
        _ ≤ d := hsize
    · intro i hi z hz hiz _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hz
      obtain ⟨j, hj1, hj2, hj3⟩ := (hclash _ _ _ _).1 (hcl i z hiz)
      exact (hclash _ _ _ _).2 ⟨j, hside i hi hj1, hside z hz hj2, hj3⟩
  · rintro ⟨D, side, hD, hside⟩
    have Hopp : ∀ i z, i ≠ z → ∀ b c : Bool, b ≠ c → clash i (keep b i) z (keep c z) := by
      intro i z hiz b c hbc
      cases b <;> cases c
      · exact absurd rfl hbc
      · exact H1 i z hiz
      · obtain ⟨j, hj1, hj2, hj3⟩ := (hclash _ _ _ _).1 (H1 z i (Ne.symm hiz))
        exact (hclash _ _ _ _).2 ⟨j, hj2, hj1, Ne.symm hj3⟩
      · exact absurd rfl hbc
    have mono : ∀ i A A' z B B', A ⊆ A' → B ⊆ B' → clash i A z B → clash i A' z B' := by
      intro i A A' z B B' hA hB h
      obtain ⟨j, hj1, hj2, hj3⟩ := (hclash _ _ _ _).1 h
      exact (hclash _ _ _ _).2 ⟨j, hA hj1, hB hj2, hj3⟩
    classical
    obtain ⟨m, hmdef⟩ : ∃ m : Fin n → Finset (Fin k),
        ∀ i, m i = if i ∈ D then keep false i ∪ keep true i else keep (side i) i :=
      ⟨_, fun _ => rfl⟩
    have hmD : ∀ i ∈ D, ∀ b, keep b i ⊆ m i := by
      intro i hi b
      rw [hmdef, if_pos hi]
      cases b
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hmN : ∀ i ∉ D, m i = keep (side i) i := fun i hi => by rw [hmdef, if_neg hi]
    have hmS : ∀ i, keep (side i) i ⊆ m i := by
      intro i
      by_cases hi : i ∈ D
      · exact hmD i hi _
      · rw [hmN i hi]
    have hcl : ∀ i z, i ≠ z → clash i (m i) z (m z) := by
      intro i z hiz
      by_cases hi : i ∈ D
      · exact mono _ _ _ _ _ _ (hmD i hi (!side z)) (hmS z)
          (Hopp i z hiz _ _ (by cases side z <;> simp))
      by_cases hz : z ∈ D
      · exact mono _ _ _ _ _ _ (hmS i) (hmD z hz (!side i))
          (Hopp i z hiz _ _ (by cases side i <;> simp))
      by_cases hs : side i = side z
      · rw [hmN i hi, hmN z hz]; exact hside i hi z hz hiz hs
      · exact mono _ _ _ _ _ _ (hmS i) (hmS z) (Hopp i z hiz _ _ hs)
    have hex : ∀ i b, ∃ t, ∃ h : t < stock.length, stock[t] = word i (keep b i) :=
      fun i b => List.mem_iff_getElem.1 ((hstock _).2 (Or.inr ⟨b, i, rfl⟩))
    choose pos hposlt hposeq using hex
    obtain ⟨L, hLmem, hLlen⟩ : ∃ L : List (Fin n), (∀ i, i ∈ L ↔ i ∈ D) ∧ L.length = D.card :=
      ⟨D.toList, fun i => Finset.mem_toList, Finset.length_toList D⟩
    obtain ⟨g, hg⟩ : ∃ g : Fin n → Gate, ∀ i, g i = ⟨GateOp.or, [pos i false, pos i true]⟩ :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨C, hCg⟩ : ∃ C : Circuit, C.gates = L.map g := ⟨⟨L.map g, 0⟩, rfl⟩
    have hCsize : C.size = D.card := by simp [Circuit.size, hCg, hLlen]
    have hgates : ∀ gt ∈ C.gates, gt.op = GateOp.or ∧ gt.inputs.length = 2 ∧
        ∀ t ∈ gt.inputs, t < stock.length := by
      intro gt hgt
      rw [hCg, List.mem_map] at hgt
      obtain ⟨i, -, rfl⟩ := hgt
      rw [hg]
      refine ⟨rfl, rfl, ?_⟩
      intro t ht
      rw [List.mem_cons, List.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hposlt _ _
      · exact hposlt _ _
    have hwires : ∀ l, C.wires (stock.map (fun T => dec l T)) =
        stock.map (fun T => dec l T) ++ (L.map g).map (fun gt => gt.op.eval
          (gt.inputs.map fun t => (stock.map (fun T => dec l T)).getD t false)) := by
      intro l
      rw [wires_shallow, hCg]
      intro gt hgt t ht
      rw [List.length_map]
      exact (hgates gt hgt).2.2 t ht
    have hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack stock.length C := by
      intro j hj t ht
      have hmem : PEqualNP.MetaComplexity.NestedCover.gateAt C j ∈ C.gates := by
        unfold PEqualNP.MetaComplexity.NestedCover.gateAt
        rw [List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj
      have := (hgates _ hmem).2.2 t ht
      omega
    refine ⟨m, C, hcl, hCsize ▸ hD, hrb,
      fun gt hgt => ⟨(hgates gt hgt).1, (hgates gt hgt).2.1⟩, ?_⟩
    intro i
    by_cases hi : i ∈ D
    · obtain ⟨p, hp, hLp⟩ := List.mem_iff_getElem.1 ((hLmem i).2 hi)
      refine ⟨stock.length + p, by rw [hCsize, ← hLlen]; omega, fun l => ?_⟩
      rw [hwires l, List.getD_append_right _ _ _ _ (by simp), List.length_map,
        Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hp),
        List.getElem_map, List.getElem_map, hLp, hg]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        Bool.or_false, id]
      rw [hbits l _ (hposlt i false), hbits l _ (hposlt i true), hposeq, hposeq,
        hmdef, if_pos hi, Bool.eq_iff_iff, Bool.or_eq_true, hdec, hdec, hdec, hword, hword, hword,
        Finset.mem_union, or_and_right]
    · refine ⟨pos i (side i), by have := hposlt i (side i); omega, fun l => ?_⟩
      rw [wires_input C _ _ (by rw [List.length_map]; exact hposlt _ _),
        hbits _ _ (hposlt _ _), hposeq, hmN i hi]

end PEqualNP.Outside.L_lib_1794_aux

theorem PEqualNP.Outside.L_lib_1794 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, let I := Fin n
  let V := Fin k
  ∀ (code : I → V → Bool) (keep : Bool → I → Finset V),
  let clash := fun (i : I) (A : Finset V) (z : I) (B : Finset V) =>
    ∃ j ∈ A, j ∈ B ∧ code i j ≠ code z j
  let word := fun (i : I) (A : Finset V) => Finset.univ.filter
    (fun l : V × Bool => l.1 ∈ A ∧ l.2 = code i l.1)
  let supplied := fun (T : Finset (V × Bool)) =>
    (∃ l : V × Bool, T = {l}) ∨ ∃ b i, T = word i (keep b i)
  (∀ i z, i ≠ z → clash i (keep false i) z (keep true z)) →
  (∀ i j, (∀ z, z ≠ i → code z j ≠ code i j) → j ∈ keep false i ∨ j ∈ keep true i) →
  ∀ stock : List (Finset (V × Bool)), (∀ T, T ∈ stock ↔ supplied T) →
  ∀ d : Nat, (∃ (m : I → Finset V) (C : PEqualNP.CircuitLowerBounds.Circuit),
    (∀ i z, i ≠ z → clash i (m i) z (m z)) ∧ C.size ≤ d ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack stock.length C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ i : I, ∃ w < stock.length + C.size, ∀ l : V × Bool,
      (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false = decide (l ∈ word i (m i))) ↔
  ∃ (D : Finset I) (side : I → Bool), D.card ≤ d ∧
    ∀ i ∉ D, ∀ z ∉ D, i ≠ z → side i = side z →
      clash i (keep (side i) i) z (keep (side z) z) := by
  intro n k I V code keep clash word supplied H1 H2 stock hstock d
  exact PEqualNP.Outside.L_lib_1794_aux.main n k code keep clash word
    (fun l T => @decide (l ∈ T) (Classical.propDecidable (l ∈ T)))
    (fun _ _ _ _ => Iff.rfl)
    (fun i A l => by simp only [word, Finset.mem_filter, Finset.mem_univ, true_and])
    (fun l T => @decide_eq_true_iff (l ∈ T) (Classical.propDecidable (l ∈ T))) H1 H2 stock hstock d
