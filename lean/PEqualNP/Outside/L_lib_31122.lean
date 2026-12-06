import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31122_aux

theorem extra2 (l : List ℕ) (n1 n2 : ℕ) (h : 3 ≤ l.toFinset.card) : ∃ a ∈ l, a ≠ n1 ∧ a ≠ n2 := by
  by_contra hc
  push_neg at hc
  have hsub : l.toFinset ⊆ {n1, n2} := by
    intro a ha
    rw [List.mem_toFinset] at ha
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : a = n1
    · exact Or.inl h1
    · exact Or.inr (hc a ha h1)
  have h2 := Finset.card_le_card hsub
  have h3 : ({n1, n2} : Finset ℕ).card ≤ 2 := by
    calc ({n1, n2} : Finset ℕ).card ≤ ({n2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  omega

theorem memL (a v V n1 n2 : ℕ) (h1 : a < V) (h2 : a ≠ v) (h3 : a ≠ n1) (h4 : a ≠ n2) :
    a ∈ (List.range V).filter (fun w => w ≠ v ∧ w ≠ n1 ∧ w ≠ n2) := by
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨h1, h2, h3, h4⟩

theorem walks (M : List (List ℕ)) (s t : ℕ) (X Y : List ℕ) (hs : s ∈ X) (ht : t ∈ Y)
    (hd : ∀ x ∈ X, x ∉ Y)
    (cX : ∀ v ∈ X, ∃ w ∈ M.getD v [], w ∈ X) (cY : ∀ v ∈ Y, ∃ w ∈ M.getD v [], w ∈ Y) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  let f : ℕ → ℕ := fun v => if h : v ∈ X then Classical.choose (cX v h) else v
  let g : ℕ → ℕ := fun v => if h : v ∈ Y then Classical.choose (cY v h) else v
  have fX : ∀ v ∈ X, f v ∈ M.getD v [] ∧ f v ∈ X := by
    intro v hv
    have e : f v = Classical.choose (cX v hv) := dif_pos hv
    rw [e]
    exact Classical.choose_spec (cX v hv)
  have gY : ∀ v ∈ Y, g v ∈ M.getD v [] ∧ g v ∈ Y := by
    intro v hv
    have e : g v = Classical.choose (cY v hv) := dif_pos hv
    rw [e]
    exact Classical.choose_spec (cY v hv)
  have pX : ∀ i, f^[i] s ∈ X := by
    intro i
    induction i with
    | zero => simpa using hs
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fX _ ih).2
  have qY : ∀ i, g^[i] t ∈ Y := by
    intro i
    induction i with
    | zero => simpa using ht
    | succ i ih => rw [Function.iterate_succ_apply']; exact (gY _ ih).2
  refine ⟨fun i => f^[i] s, fun i => g^[i] t, rfl, rfl, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show f^[i + 1] s ∈ M.getD (f^[i] s) []
      rw [Function.iterate_succ_apply']; exact (fX _ (pX i)).1
    · show g^[i + 1] t ∈ M.getD (g^[i] t) []
      rw [Function.iterate_succ_apply']; exact (gY _ (qY i)).1
  · intro i j h
    have h' : f^[i] s = g^[j] t := h
    have hy : g^[j] t ∈ Y := qY j
    rw [← h'] at hy
    exact hd _ (pX i) hy

end PEqualNP.Outside.L_lib_31122_aux

set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_31122_aux in
theorem PEqualNP.Outside.L_lib_31122 :
    let N : List (List ℕ) := [[3, 4], [6, 7], [15, 16], [1, 4, 5], [1, 2, 5], [1, 2], [2, 7, 8], [0, 8, 9], [2, 9, 10], [0, 10, 11], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 2, 14], [0, 2], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 1, 34], [0, 1]]
  ∀ M : List (List ℕ), M.length = 35 →
    (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 16 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen h

  obtain ⟨a0, ha0, ha0n1, ha0n2⟩ := extra2 (M.getD 0 []) 3 4 (h 0 (by norm_num)).2.2
  have m0 : a0 ∈ ((List.range 35).filter (fun w => w ≠ 0 ∧ w ≠ 3 ∧ w ≠ 4)) := memL a0 0 35 3 4 ((h 0 (by norm_num)).2.1 a0 ha0).1 ((h 0 (by norm_num)).2.1 a0 ha0).2 ha0n1 ha0n2
  obtain ⟨a1, ha1, ha1n1, ha1n2⟩ := extra2 (M.getD 1 []) 6 7 (h 1 (by norm_num)).2.2
  have m1 : a1 ∈ ((List.range 35).filter (fun w => w ≠ 1 ∧ w ≠ 6 ∧ w ≠ 7)) := memL a1 1 35 6 7 ((h 1 (by norm_num)).2.1 a1 ha1).1 ((h 1 (by norm_num)).2.1 a1 ha1).2 ha1n1 ha1n2
  obtain ⟨a2, ha2, ha2n1, ha2n2⟩ := extra2 (M.getD 2 []) 15 16 (h 2 (by norm_num)).2.2
  have m2 : a2 ∈ ((List.range 35).filter (fun w => w ≠ 2 ∧ w ≠ 15 ∧ w ≠ 16)) := memL a2 2 35 15 16 ((h 2 (by norm_num)).2.1 a2 ha2).1 ((h 2 (by norm_num)).2.1 a2 ha2).2 ha2n1 ha2n2
  obtain ⟨a5, ha5, ha5n1, ha5n2⟩ := extra2 (M.getD 5 []) 1 2 (h 5 (by norm_num)).2.2
  have m5 : a5 ∈ ((List.range 35).filter (fun w => w ≠ 5 ∧ w ≠ 1 ∧ w ≠ 2)) := memL a5 5 35 1 2 ((h 5 (by norm_num)).2.1 a5 ha5).1 ((h 5 (by norm_num)).2.1 a5 ha5).2 ha5n1 ha5n2
  obtain ⟨a14, ha14, ha14n1, ha14n2⟩ := extra2 (M.getD 14 []) 0 2 (h 14 (by norm_num)).2.2
  have m14 : a14 ∈ ((List.range 35).filter (fun w => w ≠ 14 ∧ w ≠ 0 ∧ w ≠ 2)) := memL a14 14 35 0 2 ((h 14 (by norm_num)).2.1 a14 ha14).1 ((h 14 (by norm_num)).2.1 a14 ha14).2 ha14n1 ha14n2
  obtain ⟨a34, ha34, ha34n1, ha34n2⟩ := extra2 (M.getD 34 []) 0 1 (h 34 (by norm_num)).2.2
  have m34 : a34 ∈ ((List.range 35).filter (fun w => w ≠ 34 ∧ w ≠ 0 ∧ w ≠ 1)) := memL a34 34 35 0 1 ((h 34 (by norm_num)).2.1 a34 ha34).1 ((h 34 (by norm_num)).2.1 a34 ha34).2 ha34n1 ha34n2
  have key : (∀ x0 ∈ ((List.range 35).filter (fun w => w ≠ 5 ∧ w ≠ 1 ∧ w ≠ 2)), ((x0 ∈ ([0, 3, 5] : List ℕ)) ∨ (x0 ∈ ([3, 4, 5] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 6, 8, 10, 12, 14] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 7] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 9] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 11] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 13] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 15] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 18, 19] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 20, 21] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 17] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 22, 23] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 24, 25] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 26, 27] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 28, 29] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 30, 31] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 32, 33] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 34] : List ℕ))) ∨ (∀ x1 ∈ ((List.range 35).filter (fun w => w ≠ 14 ∧ w ≠ 0 ∧ w ≠ 2)), ((x1 ∈ ([1, 3, 6, 8, 10, 12, 14] : List ℕ)) ∨ (x1 ∈ ([1, 4, 6, 8, 10, 12, 14, 16] : List ℕ)) ∨ (x1 ∈ ([1, 5, 7, 9, 10, 12, 14, 16] : List ℕ)) ∨ (x1 ∈ ([1, 3, 7, 9, 11, 13, 14] : List ℕ)) ∨ (x1 ∈ ([1, 7, 9, 11, 13, 14, 16, 17, 18] : List ℕ)) ∨ (x1 ∈ ([1, 3, 6, 8, 10, 12, 14, 19, 20] : List ℕ)) ∨ (x1 ∈ ([1, 7, 9, 11, 12, 14, 16, 21, 22] : List ℕ)) ∨ (x1 ∈ ([1, 7, 9, 11, 13, 14, 16, 23, 24] : List ℕ)) ∨ (x1 ∈ ([1, 6, 8, 10, 12, 14, 16, 25, 26] : List ℕ)) ∨ (x1 ∈ ([1, 6, 8, 10, 12, 14, 16, 27, 28] : List ℕ)) ∨ (x1 ∈ ([1, 3, 6, 8, 10, 12, 14, 29, 30] : List ℕ)) ∨ (x1 ∈ ([1, 7, 9, 11, 13, 14, 16, 31, 32] : List ℕ)) ∨ (x1 ∈ ([1, 6, 8, 10, 12, 14, 16, 33] : List ℕ)) ∨ (x1 ∈ ([1, 3, 7, 9, 11, 13, 14, 34] : List ℕ))) ∨ (∀ x2 ∈ ((List.range 35).filter (fun w => w ≠ 2 ∧ w ≠ 15 ∧ w ≠ 16)), ((x1 ∈ ([1, 6, 8, 10, 12, 14, 15, 16] : List ℕ) ∧ x2 ∈ ([0, 2, 3, 4] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 7, 8] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 9, 10] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 11, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 14] : List ℕ)) ∨ (x1 ∈ ([1, 6, 8, 10, 12, 14, 15, 16] : List ℕ) ∧ x2 ∈ ([0, 2, 3, 5, 17] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 18] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 19, 20] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 21, 22] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 23, 24] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 25, 26] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 27, 28] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 29, 30] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 31, 32] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 33] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 16, 17] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 6, 34] : List ℕ))) ∨ (∀ x3 ∈ ((List.range 35).filter (fun w => w ≠ 1 ∧ w ≠ 6 ∧ w ≠ 7)), ((x3 ∈ ([1, 16, 34] : List ℕ)) ∨ (x3 ∈ ([1, 16, 33] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 7, 8] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 16] : List ℕ))) ∨ (∀ x4 ∈ ((List.range 35).filter (fun w => w ≠ 34 ∧ w ≠ 0 ∧ w ≠ 1)), ((x4 ∈ ([2, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 31, 33, 34] : List ℕ) ∧ x4 ∈ ([2, 3, 5, 31, 33, 34] : List ℕ))) ∨ (∀ x5 ∈ ((List.range 35).filter (fun w => w ≠ 0 ∧ w ≠ 3 ∧ w ≠ 4)), ((x2 ∈ ([2, 3, 4] : List ℕ) ∧ x5 ∈ ([0, 1, 7, 16] : List ℕ))))))))) := by
    set_option maxRecDepth 100000 in
    set_option synthInstance.maxSize 10000000 in
    set_option synthInstance.maxHeartbeats 0 in
    decide +kernel
  rcases key a5 m5 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [3, 4, 5] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 6, 8, 10, 12, 14] [1, 2, 7, 9, 11, 13, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨0, (h 14 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨9, (h 7 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨11, (h 9 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨13, (h 11 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨2, (h 13 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 7] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 9] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨0, (h 9 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 11] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨0, (h 11 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 13] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨0, (h 13 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 15] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 18, 19] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨19, (h 18 (by norm_num)).1 19 (by decide), by decide⟩
        · exact ⟨0, (h 19 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 20, 21] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨21, (h 20 (by norm_num)).1 21 (by decide), by decide⟩
        · exact ⟨0, (h 21 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 17] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 22, 23] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨23, (h 22 (by norm_num)).1 23 (by decide), by decide⟩
        · exact ⟨0, (h 23 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 24, 25] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨25, (h 24 (by norm_num)).1 25 (by decide), by decide⟩
        · exact ⟨0, (h 25 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 26, 27] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨27, (h 26 (by norm_num)).1 27 (by decide), by decide⟩
        · exact ⟨0, (h 27 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 28, 29] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨29, (h 28 (by norm_num)).1 29 (by decide), by decide⟩
        · exact ⟨0, (h 29 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 30, 31] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨31, (h 30 (by norm_num)).1 31 (by decide), by decide⟩
        · exact ⟨0, (h 31 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 32, 33] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨33, (h 32 (by norm_num)).1 33 (by decide), by decide⟩
        · exact ⟨0, (h 33 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 3, 5, 34] [1, 2, 6, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨0, (h 34 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
  rcases key a14 m14 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · have r0 := hq
      refine walks M 3 16 [1, 3, 6, 8, 10, 12, 14] [0, 2, 4, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 5, 15] [1, 4, 6, 8, 10, 12, 14, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 4 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 4, 15] [1, 5, 7, 9, 10, 12, 14, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 7 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨10, (h 9 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [1, 3, 7, 9, 11, 13, 14] [0, 2, 4, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 7 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨11, (h 9 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨13, (h 11 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨14, (h 13 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 4, 15] [1, 7, 9, 11, 13, 14, 16, 17, 18] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨9, (h 7 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨11, (h 9 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨13, (h 11 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨14, (h 13 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨18, (h 17 (by norm_num)).1 18 (by decide), by decide⟩
        · exact ⟨1, (h 18 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [1, 3, 6, 8, 10, 12, 14, 19, 20] [0, 2, 4, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨20, (h 19 (by norm_num)).1 20 (by decide), by decide⟩
        · exact ⟨1, (h 20 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 5, 15] [1, 7, 9, 11, 12, 14, 16, 21, 22] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨9, (h 7 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨11, (h 9 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨12, (h 11 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨22, (h 21 (by norm_num)).1 22 (by decide), by decide⟩
        · exact ⟨1, (h 22 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 4, 15] [1, 7, 9, 11, 13, 14, 16, 23, 24] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨9, (h 7 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨11, (h 9 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨13, (h 11 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨14, (h 13 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨24, (h 23 (by norm_num)).1 24 (by decide), by decide⟩
        · exact ⟨1, (h 24 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 4, 15] [1, 6, 8, 10, 12, 14, 16, 25, 26] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨26, (h 25 (by norm_num)).1 26 (by decide), by decide⟩
        · exact ⟨1, (h 26 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 4, 15] [1, 6, 8, 10, 12, 14, 16, 27, 28] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨28, (h 27 (by norm_num)).1 28 (by decide), by decide⟩
        · exact ⟨1, (h 28 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [1, 3, 6, 8, 10, 12, 14, 29, 30] [0, 2, 4, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨30, (h 29 (by norm_num)).1 30 (by decide), by decide⟩
        · exact ⟨1, (h 30 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 4, 15] [1, 7, 9, 11, 13, 14, 16, 31, 32] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨9, (h 7 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨11, (h 9 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨13, (h 11 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨14, (h 13 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨32, (h 31 (by norm_num)).1 32 (by decide), by decide⟩
        · exact ⟨1, (h 32 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 5, 15] [1, 6, 8, 10, 12, 14, 16, 33] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨1, (h 33 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [1, 3, 7, 9, 11, 13, 14, 34] [0, 2, 4, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 7 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨11, (h 9 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨13, (h 11 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨14, (h 13 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨1, (h 34 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
  rcases key a2 m2 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [0, 2, 3, 4] [1, 6, 8, 10, 12, 14, 15, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨16, (h 15 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [2, 3, 5] [0, 1, 4, 7, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨a2, ha2, r0⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 4 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 7, 8] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [2, 3, 5, 9, 10] [0, 1, 4, 7, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨a2, ha2, r0⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 9 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨2, (h 10 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 4 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [2, 3, 5, 11, 13] [0, 1, 4, 7, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨a2, ha2, r0⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨13, (h 11 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨2, (h 13 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 4 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [2, 3, 5, 12] [0, 1, 4, 7, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨a2, ha2, r0⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨2, (h 12 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 4 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [2, 3, 5, 14] [0, 1, 4, 7, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨a2, ha2, r0⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨2, (h 14 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 4 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [0, 2, 3, 5, 17] [1, 6, 8, 10, 12, 14, 15, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨8, (h 6 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨10, (h 8 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨12, (h 10 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨14, (h 12 (by norm_num)).1 14 (by decide), by decide⟩
        · exact ⟨a14, ha14, r0⟩
        · exact ⟨16, (h 15 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 18] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 18 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 19, 20] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨20, (h 19 (by norm_num)).1 20 (by decide), by decide⟩
        · exact ⟨1, (h 20 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 21, 22] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨22, (h 21 (by norm_num)).1 22 (by decide), by decide⟩
        · exact ⟨1, (h 22 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 23, 24] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨24, (h 23 (by norm_num)).1 24 (by decide), by decide⟩
        · exact ⟨1, (h 24 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 25, 26] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨26, (h 25 (by norm_num)).1 26 (by decide), by decide⟩
        · exact ⟨1, (h 26 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 27, 28] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨28, (h 27 (by norm_num)).1 28 (by decide), by decide⟩
        · exact ⟨1, (h 28 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 29, 30] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨30, (h 29 (by norm_num)).1 30 (by decide), by decide⟩
        · exact ⟨1, (h 30 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 31, 32] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨32, (h 31 (by norm_num)).1 32 (by decide), by decide⟩
        · exact ⟨1, (h 32 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 33] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 33 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [1, 2, 3, 6, 34] [0, 4, 5, 16, 17] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, (h 1 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a2, ha2, r1⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨1, (h 34 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨17, (h 16 (by norm_num)).1 17 (by decide), by decide⟩
        · exact ⟨0, (h 17 (by norm_num)).1 0 (by decide), by decide⟩
  rcases key a1 m1 with hq | key
  · rcases hq with hq | hq | hq
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 5, 15] [1, 16, 34] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨1, (h 34 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 3 16 [0, 2, 3, 5, 15] [1, 16, 33] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨15, (h 2 (by norm_num)).1 15 (by decide), by decide⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨0, (h 15 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨1, (h 33 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [2, 3, 5, 7, 8] [0, 1, 4, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨a2, ha2, r0⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨1, (h 4 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
  rcases key a34 m34 with hq | key
  · rcases hq with hq | hq
    · have r0 := hq
      refine walks M 3 16 [0, 1, 3, 7] [2, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 0 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 3 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨16, (h 2 (by norm_num)).1 16 (by decide), by decide⟩
        · exact ⟨18, (h 16 (by norm_num)).1 18 (by decide), by decide⟩
        · exact ⟨20, (h 18 (by norm_num)).1 20 (by decide), by decide⟩
        · exact ⟨22, (h 20 (by norm_num)).1 22 (by decide), by decide⟩
        · exact ⟨24, (h 22 (by norm_num)).1 24 (by decide), by decide⟩
        · exact ⟨26, (h 24 (by norm_num)).1 26 (by decide), by decide⟩
        · exact ⟨28, (h 26 (by norm_num)).1 28 (by decide), by decide⟩
        · exact ⟨30, (h 28 (by norm_num)).1 30 (by decide), by decide⟩
        · exact ⟨32, (h 30 (by norm_num)).1 32 (by decide), by decide⟩
        · exact ⟨34, (h 32 (by norm_num)).1 34 (by decide), by decide⟩
        · exact ⟨a34, ha34, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 3 16 [2, 3, 5, 31, 33, 34] [0, 1, 4, 7, 16] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨a2, ha2, r0⟩
        · exact ⟨5, (h 3 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨33, (h 31 (by norm_num)).1 33 (by decide), by decide⟩
        · exact ⟨34, (h 33 (by norm_num)).1 34 (by decide), by decide⟩
        · exact ⟨a34, ha34, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, (h 0 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 4 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
  have hq := key a0 m0
  obtain ⟨r0, r1⟩ := hq
  refine walks M 3 16 [2, 3, 4] [0, 1, 7, 16] (by decide) (by decide) (by decide) ?_ ?_
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨a2, ha2, r0⟩
    · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
    · exact ⟨2, (h 4 (by norm_num)).1 2 (by decide), by decide⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨a0, ha0, r1⟩
    · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
    · exact ⟨0, (h 7 (by norm_num)).1 0 (by decide), by decide⟩
    · exact ⟨1, (h 16 (by norm_num)).1 1 (by decide), by decide⟩
