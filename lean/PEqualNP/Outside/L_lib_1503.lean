import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_1503_aux

open Finset

theorem inter_mem {q : ℕ} [inst : DecidableEq (Fin q)]
    (F : Finset (Finset (Fin q) × Finset (Fin q)))
    (hs : ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ F)
    (P : Finset (Finset (Fin q) × Finset (Fin q))) (hP : P ⊆ F) (hne : P.Nonempty) :
    ∃ y ∈ F, (∀ c, c ∈ y.1 ↔ ∀ x ∈ P, c ∈ Prod.fst x) ∧
      (∀ c, c ∈ y.2 ↔ ∀ x ∈ P, c ∈ Prod.snd x) := by
  induction P using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | insert a P ha ih =>
    have haF : a ∈ F := hP (mem_insert_self a P)
    rcases P.eq_empty_or_nonempty with h | h
    · subst h
      refine ⟨a, haF, ?_, ?_⟩ <;> intro c <;> simp
    · obtain ⟨y, hyF, h1, h2⟩ := ih (fun z hz => hP (mem_insert_of_mem hz)) h
      refine ⟨(a.1 ∩ y.1, a.2 ∩ y.2), hs a haF y hyF, ?_, ?_⟩
      · intro c
        simp only [mem_inter, h1, mem_insert, forall_eq_or_imp]
      · intro c
        simp only [mem_inter, h2, mem_insert, forall_eq_or_imp]

theorem I_eq {q : ℕ} [inst : DecidableEq (Fin q)]
    (F : Finset (Finset (Fin q) × Finset (Fin q)))
    (hs : ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ F)
    (hr : ∀ x ∈ F, x.1.card = x.2.card)
    (P : Finset (Finset (Fin q) × Finset (Fin q))) (hP : P ⊆ F) :
    (univ.filter (fun c => ∀ x ∈ P, c ∈ Prod.fst x)).card =
      (univ.filter (fun c => ∀ x ∈ P, c ∈ Prod.snd x)).card := by
  rcases P.eq_empty_or_nonempty with h | h
  · subst h; simp
  · obtain ⟨y, hyF, h1, h2⟩ := inter_mem F hs P hP h
    have e1 : univ.filter (fun c => ∀ x ∈ P, c ∈ Prod.fst x) = y.1 := by
      ext c; simp only [mem_filter, mem_univ, true_and]; exact (h1 c).symm
    have e2 : univ.filter (fun c => ∀ x ∈ P, c ∈ Prod.snd x) = y.2 := by
      ext c; simp only [mem_filter, mem_univ, true_and]; exact (h2 c).symm
    rw [e1, e2]; exact hr y hyF

theorem fiber_sum {q : ℕ} [inst : DecidableEq (Fin q)]
    (F : Finset (Finset (Fin q) × Finset (Fin q)))
    (s : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (P : Finset (Finset (Fin q) × Finset (Fin q))) (hP : P ⊆ F) :
    (univ.filter (fun c => ∀ x ∈ P, c ∈ s x)).card =
      ∑ Q ∈ F.powerset.filter (fun Q => P ⊆ Q),
        (univ.filter (fun c => F.filter (fun x => c ∈ s x) = Q)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun c => F.filter (fun x => c ∈ s x))
    (t := F.powerset.filter (fun Q => P ⊆ Q))]
  · apply sum_congr rfl
    intro Q hQ
    rw [mem_filter] at hQ
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      intro x hx
      have hx' : x ∈ F.filter (fun x => c ∈ s x) := h ▸ hQ.2 hx
      exact (mem_filter.1 hx').2
  · intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset]
    refine ⟨filter_subset _ _, ?_⟩
    intro x hx
    exact mem_filter.2 ⟨hP hx, hc x hx⟩

theorem atoms_eq {q : ℕ} [inst : DecidableEq (Fin q)]
    (F : Finset (Finset (Fin q) × Finset (Fin q)))
    (hs : ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ F)
    (hr : ∀ x ∈ F, x.1.card = x.2.card)
    (P : Finset (Finset (Fin q) × Finset (Fin q))) :
    (univ.filter (fun c => F.filter (fun x => c ∈ Prod.fst x) = P)).card =
      (univ.filter (fun c => F.filter (fun x => c ∈ Prod.snd x) = P)).card := by
  by_cases hPF : P ⊆ F
  swap
  · have h1 : univ.filter (fun c => F.filter (fun x => c ∈ Prod.fst x) = P) = ∅ := by
      apply filter_eq_empty_iff.2
      intro c _ h; exact hPF (h ▸ filter_subset _ _)
    have h2 : univ.filter (fun c => F.filter (fun x => c ∈ Prod.snd x) = P) = ∅ := by
      apply filter_eq_empty_iff.2
      intro c _ h; exact hPF (h ▸ filter_subset _ _)
    rw [h1, h2]
  suffices H : ∀ n, ∀ P ⊆ F, F.card - P.card = n →
      (univ.filter (fun c => F.filter (fun x => c ∈ Prod.fst x) = P)).card =
      (univ.filter (fun c => F.filter (fun x => c ∈ Prod.snd x) = P)).card from
    H _ P hPF rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hP hn
  have hI := I_eq F hs hr P hP
  rw [fiber_sum F Prod.fst P hP, fiber_sum F Prod.snd P hP] at hI
  have hPmem : P ∈ F.powerset.filter (fun Q => P ⊆ Q) :=
    mem_filter.2 ⟨mem_powerset.2 hP, subset_refl _⟩
  rw [← add_sum_erase _ _ hPmem, ← add_sum_erase _ _ hPmem] at hI
  have hrest : ∑ Q ∈ (F.powerset.filter (fun Q => P ⊆ Q)).erase P,
      (univ.filter (fun c => F.filter (fun x => c ∈ Prod.fst x) = Q)).card =
      ∑ Q ∈ (F.powerset.filter (fun Q => P ⊆ Q)).erase P,
      (univ.filter (fun c => F.filter (fun x => c ∈ Prod.snd x) = Q)).card := by
    apply sum_congr rfl
    intro Q hQ
    rw [mem_erase, mem_filter, mem_powerset] at hQ
    obtain ⟨hne, hQF, hPQ⟩ := hQ
    have hlt : P.card < Q.card := card_lt_card (ssubset_of_subset_of_ne hPQ (Ne.symm hne))
    have hQle : Q.card ≤ F.card := card_le_card hQF
    exact ih (F.card - Q.card) (by omega) Q hQF rfl
  rw [hrest] at hI
  exact Nat.add_right_cancel hI

theorem part1 {q : ℕ} [inst : DecidableEq (Fin q)]
    (F : Finset (Finset (Fin q) × Finset (Fin q)))
    (hs : ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ F)
    (hr : ∀ x ∈ F, x.1.card = x.2.card) :
    ∃ e : Equiv.Perm (Fin q), ∀ x ∈ F, x.1.image e = x.2 := by
  classical
  let p1 : Fin q → Finset (Finset (Fin q) × Finset (Fin q)) :=
    fun c => F.filter (fun x => c ∈ Prod.fst x)
  let p2 : Fin q → Finset (Finset (Fin q) × Finset (Fin q)) :=
    fun c => F.filter (fun x => c ∈ Prod.snd x)
  have hfib : ∀ P, Fintype.card {c // p1 c = P} = Fintype.card {c // p2 c = P} := by
    intro P
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact atoms_eq F hs hr P
  let e : Fin q ≃ Fin q := Equiv.ofFiberEquiv (fun P => Fintype.equivOfCardEq (hfib P))
  have he : ∀ c, p2 (e c) = p1 c := fun c => Equiv.ofFiberEquiv_map _ c
  refine ⟨e, ?_⟩
  intro x hx
  have key : ∀ c, c ∈ x.1 ↔ e c ∈ x.2 := by
    intro c
    have h : x ∈ p2 (e c) ↔ x ∈ p1 c := by rw [he c]
    simp only [p1, p2, mem_filter] at h
    exact ⟨fun hc => (h.2 ⟨hx, hc⟩).2, fun hc => (h.1 ⟨hx, hc⟩).2⟩
  ext b
  rw [mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact (key a).1 ha
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    rw [key, e.apply_symm_apply]; exact hb

theorem part2 {q : ℕ} [inst : DecidableEq (Fin q)] (M : ℕ) :
    (∃ U : Fin M → Finset (Finset (Fin q) × Finset (Fin q)),
      (∀ i, (∀ x ∈ U i, ∀ y ∈ U i, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ U i) ∧
        (∀ x ∈ U i, x.1.card = x.2.card)) ∧
      ∀ A B : Finset (Fin q), A.card = B.card → ∃ i, (A, B) ∈ U i) ↔
    ∃ e : Fin M → Equiv.Perm (Fin q),
      ∀ A B : Finset (Fin q), A.card = B.card → ∃ i, A.image (e i) = B := by
  constructor
  · rintro ⟨U, hU, hcov⟩
    choose e he using fun i => part1 (U i) (hU i).1 (hU i).2
    refine ⟨e, ?_⟩
    intro A B hAB
    obtain ⟨i, hi⟩ := hcov A B hAB
    exact ⟨i, he i (A, B) hi⟩
  · rintro ⟨e, he⟩
    refine ⟨fun i => univ.image (fun A => (A, A.image (e i))), ?_, ?_⟩
    · intro i
      constructor
      · intro x hx y hy
        simp only [mem_image, mem_univ, true_and] at hx hy ⊢
        obtain ⟨A, rfl⟩ := hx
        obtain ⟨B, rfl⟩ := hy
        exact ⟨A ∩ B, by rw [image_inter _ _ (e i).injective]⟩
      · intro x hx
        simp only [mem_image, mem_univ, true_and] at hx
        obtain ⟨A, rfl⟩ := hx
        exact (card_image_of_injective _ (e i).injective).symm
    · intro A B hAB
      obtain ⟨i, hi⟩ := he A B hAB
      exact ⟨i, mem_image.2 ⟨A, mem_univ _, by rw [hi]⟩⟩

end PEqualNP.Outside.L_lib_1503_aux

theorem PEqualNP.Outside.L_lib_1503 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ q : Nat,
    let V := Finset (Fin q)
    let stable := fun (F : Finset (V × V)) =>
      ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1,x.2 ∩ y.2) ∈ F
    let ranked := fun (F : Finset (V × V)) => ∀ x ∈ F, x.1.card=x.2.card
    (∀ F : Finset (V × V), stable F → ranked F →
      ∃ e : Equiv.Perm (Fin q), ∀ x ∈ F, x.1.image e=x.2) ∧
    ∀ M : Nat,
    (∃ U : Fin M → Finset (V × V), (∀ i, stable (U i) ∧ ranked (U i)) ∧
      ∀ A B : V, A.card=B.card → ∃ i, (A,B) ∈ U i) ↔
    ∃ e : Fin M → Equiv.Perm (Fin q), ∀ A B : V, A.card=B.card → ∃ i, A.image (e i)=B := by
  intro q V stable ranked
  exact ⟨fun F hs hr =>
      @PEqualNP.Outside.L_lib_1503_aux.part1 q (fun a b => Classical.propDecidable (a = b)) F hs hr,
    fun M => @PEqualNP.Outside.L_lib_1503_aux.part2 q (fun a b => Classical.propDecidable (a = b)) M⟩
