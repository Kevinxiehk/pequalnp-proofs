import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1518_aux

open PEqualNP.CircuitLowerBounds

/-! ## Wires of a gate list -/

def evalOn (w : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w = wiresFrom gs (w ++ [evalOn w g]) := rfl

theorem evalOn_congr (w w' : List Bool) (g : Gate)
    (h : ∀ i ∈ g.inputs, w'.getD i false = w.getD i false) : evalOn w' g = evalOn w g := by
  unfold evalOn
  congr 1
  exact List.map_congr_left h

theorem wiresFrom_par (G : List Gate) : ∀ (w : List Bool),
    (∀ g ∈ G, ∀ i ∈ g.inputs, i < w.length) → wiresFrom G w = w ++ G.map (evalOn w) := by
  induction G with
  | nil => intro w _; simp [wiresFrom]
  | cons g G ih =>
    intro w h
    rw [wiresFrom_cons, ih]
    · simp only [List.map_cons, List.append_assoc, List.singleton_append]
      congr 2
      apply List.map_congr_left
      intro g' hg'
      apply evalOn_congr
      intro i hi
      exact List.getD_append _ _ _ _ (h g' (List.mem_cons_of_mem _ hg') i hi)
    · intro g' hg' i hi
      have := h g' (List.mem_cons_of_mem _ hg') i hi
      simp only [List.length_append, List.length_singleton]
      omega

/-- A layer of `m` gates, all reading earlier wires only. -/
def lay (m : ℕ) (f : ℕ → Gate) : List Gate := (List.range m).map f

theorem lay_length (m : ℕ) (f : ℕ → Gate) : (lay m f).length = m := by simp [lay]

theorem wiresFrom_lay (m : ℕ) (f : ℕ → Gate) (w : List Bool)
    (h : ∀ r < m, ∀ i ∈ (f r).inputs, i < w.length) :
    wiresFrom (lay m f) w = w ++ (List.range m).map (fun r => evalOn w (f r)) := by
  rw [wiresFrom_par]
  · simp [lay]
  · intro g hg
    simp only [lay, List.mem_map, List.mem_range] at hg
    obtain ⟨r, hr, rfl⟩ := hg
    exact h r hr

theorem getD_range_map (w : List Bool) (m : ℕ) (f : ℕ → Bool) (r : ℕ) (hr : r < m) :
    (w ++ (List.range m).map f).getD (w.length + r) false = f r := by
  rw [List.getD_append_right w _ false (w.length + r) (by omega)]
  simp [hr]

theorem getD_pre {w w' z : List Bool} (h : w' = w ++ z) {i : ℕ} (hi : i < w.length) :
    w'.getD i false = w.getD i false := by
  rw [h]; exact List.getD_append _ _ _ _ hi

theorem evalOn_and2 (w : List Bool) (a b : ℕ) :
    evalOn w ⟨GateOp.and, [a, b]⟩ = (w.getD a false && w.getD b false) := by
  simp [evalOn, GateOp.eval]

theorem evalOn_or2 (w : List Bool) (a b : ℕ) :
    evalOn w ⟨GateOp.or, [a, b]⟩ = (w.getD a false || w.getD b false) := by
  simp [evalOn, GateOp.eval]

/-! ## Reading back and monotone gates -/

def RB (base : ℕ) (G : List Gate) : Prop :=
  ∀ j (h : j < G.length), ∀ i ∈ (G[j]).inputs, i < base + j

theorem RB_nil (base : ℕ) : RB base [] := by
  intro j h; simp at h

theorem RB_append (base base2 : ℕ) (G1 G2 : List Gate) (h1 : RB base G1)
    (hb : base2 = base + G1.length) (h2 : RB base2 G2) : RB base (G1 ++ G2) := by
  intro j hj i hi
  by_cases hj1 : j < G1.length
  · rw [List.getElem_append_left hj1] at hi
    exact h1 j hj1 i hi
  · rw [List.getElem_append_right (by omega)] at hi
    have := h2 (j - G1.length) (by simp at hj; omega) i hi
    omega

theorem RB_lay (base m : ℕ) (f : ℕ → Gate) (h : ∀ r < m, ∀ i ∈ (f r).inputs, i < base) :
    RB base (lay m f) := by
  intro j hj i hi
  simp only [lay, List.getElem_map, List.getElem_range] at hi
  have := h j (by simpa [lay_length] using hj) i hi
  omega

def Mono (g : Gate) : Prop := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem mono_lay (m : ℕ) (f : ℕ → Gate) (h : ∀ r, Mono (f r)) : ∀ g ∈ lay m f, Mono g := by
  intro g hg
  simp only [lay, List.mem_map, List.mem_range] at hg
  obtain ⟨r, _, rfl⟩ := hg
  exact h r

theorem mono_and2 (a b : ℕ) : Mono ⟨GateOp.and, [a, b]⟩ := ⟨Or.inl rfl, by simp⟩

theorem mono_or2 (a b : ℕ) : Mono ⟨GateOp.or, [a, b]⟩ := ⟨Or.inr rfl, by simp⟩

/-! ## Majority-closed families -/

abbrev Lit (k : ℕ) := Fin k × Bool

def sat {k : ℕ} (X : Finset (Fin k)) (l : Lit k) : Prop := (l.1 ∈ X ↔ l.2 = true)

def neg {k : ℕ} (l : Lit k) : Lit k := (l.1, !l.2)

def perm {k : ℕ} (I O : Finset (Fin k)) (l : Lit k) : Prop :=
  (l.2 = true → l.1 ∈ I) ∧ (l.2 = false → l.1 ∈ O)

def present {k : ℕ} (F : Finset (Finset (Fin k))) (l : Lit k) : Prop := ∃ X ∈ F, sat X l

def incompat {k : ℕ} (F : Finset (Finset (Fin k))) (l l' : Lit k) : Prop :=
  ¬ ∃ X ∈ F, sat X l ∧ sat X l'

def cand {k : ℕ} (F : Finset (Finset (Fin k))) (I O : Finset (Fin k)) (l : Lit k) : Prop :=
  present F l ∧ ∀ l', incompat F l l' → perm I O (neg l')

def feas {k : ℕ} (F : Finset (Finset (Fin k))) (I O : Finset (Fin k)) : Prop :=
  F.Nonempty ∧ ∀ i : Fin k, cand F I O (i, true) ∨ cand F I O (i, false)

def MC {k : ℕ} (F : Finset (Finset (Fin k))) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, ∀ Z ∈ F, ∃ M ∈ F,
    ∀ i, i ∈ M ↔ (i ∈ X ∧ i ∈ Y) ∨ (i ∈ Y ∧ i ∈ Z) ∨ (i ∈ Z ∧ i ∈ X)

def liveP {k : ℕ} (I O X : Finset (Fin k)) : Prop := ∀ l, sat X l → perm I O l

def forced {k : ℕ} (I O : Finset (Fin k)) (l : Lit k) : Prop := ¬ perm I O (neg l)

theorem sat_neg {k : ℕ} (X : Finset (Fin k)) (l : Lit k) : sat X (neg l) ↔ ¬ sat X l := by
  obtain ⟨i, v⟩ := l
  cases v <;> simp [sat, neg]

theorem neg_neg' {k : ℕ} (l : Lit k) : neg (neg l) = l := by
  obtain ⟨i, v⟩ := l
  simp [neg]

theorem med_iff (a b c v : Prop)
    (h : ((a ↔ v) ∧ (b ↔ v)) ∨ ((b ↔ v) ∧ (c ↔ v)) ∨ ((c ↔ v) ∧ (a ↔ v))) :
    ((a ∧ b) ∨ (b ∧ c) ∨ (c ∧ a)) ↔ v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun hx => hx.elim (fun hy => h1.mp hy.1)
      (fun hx => hx.elim (fun hy => h2.mp hy.1) (fun hy => h1.mp hy.2)),
      fun hv => Or.inl ⟨h1.mpr hv, h2.mpr hv⟩⟩
  · exact ⟨fun hx => hx.elim (fun hy => h1.mp hy.2)
      (fun hx => hx.elim (fun hy => h1.mp hy.1) (fun hy => h2.mp hy.1)),
      fun hv => Or.inr (Or.inl ⟨h1.mpr hv, h2.mpr hv⟩)⟩
  · exact ⟨fun hx => hx.elim (fun hy => h2.mp hy.1)
      (fun hx => hx.elim (fun hy => h1.mp hy.2) (fun hy => h1.mp hy.1)),
      fun hv => Or.inr (Or.inr ⟨h1.mpr hv, h2.mpr hv⟩)⟩

theorem helly {k : ℕ} (F : Finset (Finset (Fin k))) (hF : MC F) (hne : F.Nonempty) :
    ∀ n (S : Finset (Lit k)), S.card = n →
      (∀ l ∈ S, ∀ l' ∈ S, ∃ X ∈ F, sat X l ∧ sat X l') → ∃ X ∈ F, ∀ l ∈ S, sat X l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hp
  by_cases h3 : 2 < S.card
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
    have sub : ∀ x ∈ S, ∃ X ∈ F, ∀ l ∈ S.erase x, sat X l := fun x hx =>
      ih _ (by rw [← hS]; exact Finset.card_erase_lt_of_mem hx) (S.erase x) rfl
        (fun l hl l' hl' => hp l (Finset.mem_of_mem_erase hl) l' (Finset.mem_of_mem_erase hl'))
    obtain ⟨X1, hX1, h1⟩ := sub a ha
    obtain ⟨X2, hX2, h2⟩ := sub b hb
    obtain ⟨X3, hX3, h3'⟩ := sub c hc
    obtain ⟨M, hM, hMi⟩ := hF X1 hX1 X2 hX2 X3 hX3
    refine ⟨M, hM, fun l hl => ?_⟩
    have key : (sat X1 l ∧ sat X2 l) ∨ (sat X2 l ∧ sat X3 l) ∨ (sat X3 l ∧ sat X1 l) := by
      by_cases hla : l = a
      · rw [hla] at hl ⊢
        right; left
        exact ⟨h2 _ (Finset.mem_erase.mpr ⟨hab, hl⟩), h3' _ (Finset.mem_erase.mpr ⟨hac, hl⟩)⟩
      · by_cases hlb : l = b
        · rw [hlb] at hl ⊢
          right; right
          exact ⟨h3' _ (Finset.mem_erase.mpr ⟨hbc, hl⟩),
            h1 _ (Finset.mem_erase.mpr ⟨fun e => hab e.symm, hl⟩)⟩
        · left
          exact ⟨h1 _ (Finset.mem_erase.mpr ⟨hla, hl⟩), h2 _ (Finset.mem_erase.mpr ⟨hlb, hl⟩)⟩
    unfold sat at key ⊢
    rw [hMi]
    exact med_iff _ _ _ _ key
  · push_neg at h3
    by_cases hS0 : S = ∅
    · obtain ⟨X, hX⟩ := hne
      exact ⟨X, hX, by simp [hS0]⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      by_cases hall : ∀ l ∈ S, l = a
      · obtain ⟨X, hX, hs, -⟩ := hp a ha a ha
        exact ⟨X, hX, fun l hl => by rw [hall l hl]; exact hs⟩
      · push_neg at hall
        obtain ⟨b, hb, hba⟩ := hall
        obtain ⟨X, hX, hsa, hsb⟩ := hp a ha b hb
        refine ⟨X, hX, fun l hl => ?_⟩
        by_cases hla : l = a
        · rw [hla]; exact hsa
        · by_cases hlb : l = b
          · rw [hlb]; exact hsb
          · exfalso
            have : 2 < S.card :=
              Finset.two_lt_card_iff.mpr ⟨a, b, l, ha, hb, hl, fun e => hba e.symm,
                fun e => hla e.symm, fun e => hlb e.symm⟩
            omega

theorem cand_perm {k : ℕ} {F : Finset (Finset (Fin k))} {I O : Finset (Fin k)} {l : Lit k}
    (h : cand F I O l) : perm I O l := by
  have := h.2 (neg l) (by rintro ⟨X, _, h1, h2⟩; exact (sat_neg X l).mp h2 h1)
  rwa [neg_neg'] at this

theorem cand_of_live {k : ℕ} {F : Finset (Finset (Fin k))} {I O X : Finset (Fin k)} {l : Lit k}
    (hX : X ∈ F) (hl : liveP I O X) (hs : sat X l) : cand F I O l :=
  ⟨⟨X, hX, hs⟩, fun l' hi => hl _ ((sat_neg X l').mpr (fun h' => hi ⟨X, hX, hs, h'⟩))⟩

theorem cand_of_forced {k : ℕ} {F : Finset (Finset (Fin k))} {I O : Finset (Fin k)} {l : Lit k}
    (hf : feas F I O) (h : forced I O l) : cand F I O l := by
  obtain ⟨i, v⟩ := l
  rcases hf.2 i with hc | hc
  · cases v
    · exact absurd (cand_perm hc) h
    · exact hc
  · cases v
    · exact hc
    · exact absurd (cand_perm hc) h

theorem compat {k : ℕ} {F : Finset (Finset (Fin k))} {I O : Finset (Fin k)} {l l' : Lit k}
    (hc : cand F I O l) (hf : forced I O l') : ∃ X ∈ F, sat X l ∧ sat X l' := by
  by_contra h
  exact hf (hc.2 l' h)

theorem key {k : ℕ} {F : Finset (Finset (Fin k))} {I O : Finset (Fin k)} (hF : MC F)
    (hf : feas F I O) (o : Finset (Lit k)) (ho : ∀ l ∈ o, cand F I O l)
    (ho1 : ∀ l ∈ o, ∀ l' ∈ o, l = l') :
    ∃ X ∈ F, liveP I O X ∧ ∀ l ∈ o, sat X l := by
  classical
  let S := o ∪ Finset.univ.filter (fun l => forced I O l)
  have mem_S : ∀ l ∈ S, l ∈ o ∨ forced I O l := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mp h).2
  have hcS : ∀ l ∈ S, cand F I O l := by
    intro l hl
    rcases mem_S l hl with h | h
    · exact ho l h
    · exact cand_of_forced hf h
  obtain ⟨X, hX, hXS⟩ := helly F hF hf.1 _ S rfl (by
    intro l hl l' hl'
    by_cases hf' : forced I O l'
    · exact compat (hcS l hl) hf'
    · by_cases hfl : forced I O l
      · obtain ⟨X, hX, h1, h2⟩ := compat (hcS l' hl') hfl
        exact ⟨X, hX, h2, h1⟩
      · have h1 : l ∈ o := (mem_S l hl).resolve_right hfl
        have h2 : l' ∈ o := (mem_S l' hl').resolve_right hf'
        rw [ho1 l h1 l' h2]
        obtain ⟨X, hX, hs⟩ := (ho l' h2).1
        exact ⟨X, hX, hs, hs⟩)
  refine ⟨X, hX, ?_, fun l hl => hXS l (Finset.mem_union_left _ hl)⟩
  intro l hs
  by_contra hp
  have hfo : forced I O (neg l) := by unfold forced; rwa [neg_neg']
  exact (sat_neg X l).mp
    (hXS _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfo⟩))) hs

theorem feas_iff {k : ℕ} {F : Finset (Finset (Fin k))} {I O : Finset (Fin k)} (hF : MC F) :
    (∃ X ∈ F, liveP I O X) ↔ feas F I O := by
  constructor
  · rintro ⟨X, hX, hl⟩
    refine ⟨⟨X, hX⟩, fun i => ?_⟩
    by_cases hi : i ∈ X
    · left; exact cand_of_live hX hl (by simp [sat, hi])
    · right; exact cand_of_live hX hl (by simp [sat, hi])
  · intro hf
    obtain ⟨X, hX, hl, -⟩ := key hF hf ∅ (by simp) (by simp)
    exact ⟨X, hX, hl⟩

theorem tap_iff {k : ℕ} {F : Finset (Finset (Fin k))} {I O : Finset (Fin k)} (hF : MC F)
    (l : Lit k) : (∃ X ∈ F, liveP I O X ∧ sat X l) ↔ feas F I O ∧ cand F I O l := by
  constructor
  · rintro ⟨X, hX, hl, hs⟩
    exact ⟨(feas_iff hF).mp ⟨X, hX, hl⟩, cand_of_live hX hl hs⟩
  · rintro ⟨hf, hc⟩
    obtain ⟨X, hX, hl, hs⟩ := key hF hf {l} (by simpa using hc) (by simp)
    exact ⟨X, hX, hl, hs l (by simp)⟩


/-! ## Generic facts about wires -/

theorem wiresFrom_length (G : List Gate) : ∀ w, (wiresFrom G w).length = w.length + G.length := by
  induction G with
  | nil => intro w; simp [wiresFrom]
  | cons g G ih =>
    intro w
    rw [wiresFrom_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem wiresFrom_prefix (G : List Gate) : ∀ w, ∃ z, wiresFrom G w = w ++ z := by
  induction G with
  | nil => intro w; exact ⟨[], by simp [wiresFrom]⟩
  | cons g G ih =>
    intro w
    obtain ⟨z, hz⟩ := ih (w ++ [evalOn w g])
    exact ⟨evalOn w g :: z, by rw [wiresFrom_cons, hz]; simp⟩

theorem getD_wiresFrom (G : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (wiresFrom G w).getD i false = w.getD i false := by
  obtain ⟨z, hz⟩ := wiresFrom_prefix G w
  rw [hz]
  exact List.getD_append _ _ _ _ hi

/-! ## Literal positions and masks -/

def posOf {k : ℕ} (l : Lit k) : ℕ := if l.2 = true then (l.1 : ℕ) else k + l.1

theorem posOf_t {k : ℕ} (i : Fin k) : posOf ((i, true) : Lit k) = i := rfl

theorem posOf_f {k : ℕ} (i : Fin k) : posOf ((i, false) : Lit k) = k + i := rfl

theorem posOf_lt {k : ℕ} (l : Lit k) : posOf l < 2 * k := by
  obtain ⟨i, v⟩ := l
  have := i.isLt
  cases v
  · rw [posOf_f]; omega
  · rw [posOf_t]; omega

theorem posOf_inj {k : ℕ} {l l' : Lit k} (h : posOf l = posOf l') : l = l' := by
  obtain ⟨i, v⟩ := l
  obtain ⟨j, w⟩ := l'
  have hi := i.isLt
  have hj := j.isLt
  cases v <;> cases w
  · have h' : k + (i : ℕ) = k + j := h
    have h'' : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext h'') rfl
  · have h' : k + (i : ℕ) = j := h
    omega
  · have h' : (i : ℕ) = k + j := h
    omega
  · have h' : (i : ℕ) = j := h
    exact Prod.ext (Fin.ext h') rfl

open Classical in
noncomputable def mask {k : ℕ} (F : Finset (Finset (Fin k))) (r : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun l' : Lit k => ∃ l, posOf l = r ∧ incompat F l l')).image
    (fun l' => posOf (neg l'))

def presentAt {k : ℕ} (F : Finset (Finset (Fin k))) (r : ℕ) : Prop :=
  ∃ l : Lit k, posOf l = r ∧ present F l

theorem mask_lt {k : ℕ} (F : Finset (Finset (Fin k))) (r : ℕ) : ∀ p ∈ mask F r, p < 2 * k := by
  intro p hp
  simp only [mask, Finset.mem_image] at hp
  obtain ⟨l', _, rfl⟩ := hp
  exact posOf_lt _

def candVal {k : ℕ} (F : Finset (Finset (Fin k))) (x : List Bool) (r : ℕ) : Prop :=
  presentAt F r ∧ ∀ p ∈ mask F r, x.getD p false = true

def feasVal {k : ℕ} (F : Finset (Finset (Fin k))) (x : List Bool) : Prop :=
  F.Nonempty ∧ ∀ i < k, candVal F x i ∨ candVal F x (k + i)

theorem candVal_iff {k : ℕ} {F : Finset (Finset (Fin k))} {I O : Finset (Fin k)} {x : List Bool}
    (hperm : ∀ l : Lit k, x.getD (posOf l) false = true ↔ perm I O l) (l : Lit k) :
    candVal F x (posOf l) ↔ cand F I O l := by
  unfold candVal cand presentAt mask
  constructor
  · rintro ⟨⟨l0, h0, hp⟩, hm⟩
    refine ⟨posOf_inj h0 ▸ hp, fun l' hi => ?_⟩
    rw [← hperm]
    apply hm
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨l', ⟨l, rfl, hi⟩, rfl⟩
  · rintro ⟨hp, hm⟩
    refine ⟨⟨l, rfl, hp⟩, fun p hpm => ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hpm
    obtain ⟨l', ⟨l0, h0, hi⟩, rfl⟩ := hpm
    rw [hperm]
    exact hm l' (posOf_inj h0 ▸ hi)

theorem feasVal_iff {k : ℕ} {F : Finset (Finset (Fin k))} {I O : Finset (Fin k)} {x : List Bool}
    (hperm : ∀ l : Lit k, x.getD (posOf l) false = true ↔ perm I O l) :
    feasVal F x ↔ feas F I O := by
  unfold feasVal feas
  refine and_congr Iff.rfl ⟨fun h i => ?_, fun h i hi => ?_⟩
  · rw [← candVal_iff hperm, ← candVal_iff hperm, posOf_t, posOf_f]
    exact h i i.isLt
  · have := h ⟨i, hi⟩
    rw [← candVal_iff hperm, ← candVal_iff hperm, posOf_t, posOf_f] at this
    exact this

/-! ## The table of block conjunctions -/

def wireOf (k p : ℕ) : ℕ := if p < 2 * k then p else 2 * k + 1

theorem wireOf_lt (k p : ℕ) : wireOf k p < 2 * k + 2 := by
  unfold wireOf
  split <;> omega

def tabGates (k base : ℕ) : List ℕ → List Gate
  | [] => [⟨GateOp.and, []⟩]
  | p :: L => tabGates k base L ++
      lay (2 ^ L.length) (fun r => ⟨GateOp.and, [base + r, wireOf k p]⟩)

def idx : List ℕ → Finset ℕ → ℕ
  | [], _ => 0
  | p :: L, S => if p ∈ S then 2 ^ L.length + idx L S else idx L S

theorem tabGates_length (k base : ℕ) (L : List ℕ) :
    (tabGates k base L).length = 2 ^ L.length := by
  induction L with
  | nil => simp [tabGates]
  | cons p L ih => simp [tabGates, ih, pow_succ, lay_length]; ring

theorem tabGates_mono (k base : ℕ) (L : List ℕ) : ∀ g ∈ tabGates k base L, Mono g := by
  induction L with
  | nil =>
    intro g hg
    simp only [tabGates, List.mem_singleton] at hg
    subst hg
    exact ⟨Or.inl rfl, by simp⟩
  | cons p L ih =>
    intro g hg
    simp only [tabGates, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · exact mono_lay _ _ (fun r => mono_and2 _ _) g hg

theorem tab_spec (k base : ℕ) (L : List ℕ) (w : List Bool) (hw : w.length = base)
    (hk : 2 * k + 2 ≤ base) :
    RB base (tabGates k base L) ∧
    ∀ S, idx L S < 2 ^ L.length ∧
      ((wiresFrom (tabGates k base L) w).getD (base + idx L S) false = true ↔
        ∀ p ∈ L, p ∈ S → w.getD (wireOf k p) false = true) := by
  induction L with
  | nil =>
    refine ⟨?_, fun S => ⟨by simp [idx], ?_⟩⟩
    · intro j hj i hi
      simp only [tabGates, List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [tabGates] at hi
    · simp [tabGates, wiresFrom, GateOp.eval, idx, ← hw]
  | cons p L ih =>
    obtain ⟨hrb1, hv1⟩ := ih
    obtain ⟨w1, hw1⟩ : ∃ w1, w1 = wiresFrom (tabGates k base L) w := ⟨_, rfl⟩
    have hl1 : w1.length = base + 2 ^ L.length := by
      rw [hw1, wiresFrom_length, tabGates_length, hw]
    have hin : ∀ r < 2 ^ L.length, ∀ i ∈ (⟨GateOp.and, [base + r, wireOf k p]⟩ : Gate).inputs,
        i < base + 2 ^ L.length := by
      intro r hr i hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      have := wireOf_lt k p
      rcases hi with rfl | rfl <;> omega
    have hw2 : wiresFrom (tabGates k base (p :: L)) w = w1 ++ (List.range (2 ^ L.length)).map
        (fun r => evalOn w1 ⟨GateOp.and, [base + r, wireOf k p]⟩) := by
      rw [tabGates, wiresFrom_append, ← hw1, wiresFrom_lay]
      intro r hr i hi
      rw [hl1]
      exact hin r hr i hi
    have hpre : w1.getD (wireOf k p) false = w.getD (wireOf k p) false := by
      rw [hw1]
      exact getD_wiresFrom _ _ _ (by have := wireOf_lt k p; omega)
    refine ⟨RB_append _ _ _ _ hrb1 (by rw [tabGates_length]) (RB_lay _ _ _ hin), fun S => ?_⟩
    obtain ⟨hlt, hval⟩ := hv1 S
    rw [← hw1] at hval
    have hpow : 2 ^ (p :: L).length = 2 ^ L.length + 2 ^ L.length := by
      rw [List.length_cons, pow_succ]; ring
    by_cases hp : p ∈ S
    · have hidx : idx (p :: L) S = 2 ^ L.length + idx L S := by simp [idx, hp]
      refine ⟨by rw [hidx, hpow]; omega, ?_⟩
      rw [hw2, hidx, show base + (2 ^ L.length + idx L S) = w1.length + idx L S by omega,
        getD_range_map _ _ _ _ hlt, evalOn_and2, Bool.and_eq_true, hval, hpre,
        List.forall_mem_cons]
      exact ⟨fun ⟨a, b⟩ => ⟨fun _ => b, a⟩, fun ⟨a, b⟩ => ⟨b, a hp⟩⟩
    · have hidx : idx (p :: L) S = idx L S := by simp [idx, hp]
      refine ⟨by rw [hidx, hpow]; omega, ?_⟩
      rw [hw2, hidx, List.getD_append w1 _ false (base + idx L S) (by omega), hval,
        List.forall_mem_cons]
      exact ⟨fun a => ⟨fun h => absurd h hp, a⟩, fun ⟨_, b⟩ => b⟩

def blk (b j : ℕ) : List ℕ := List.range' (j * b) b

def tabAll (k b : ℕ) : ℕ → List Gate
  | 0 => []
  | j + 1 => tabAll k b j ++ tabGates k (2 * k + 2 + j * 2 ^ b) (blk b j)

def tabWire (k b j : ℕ) (S : Finset ℕ) : ℕ := 2 * k + 2 + j * 2 ^ b + idx (blk b j) S

theorem tabAll_length (k b j : ℕ) : (tabAll k b j).length = j * 2 ^ b := by
  induction j with
  | zero => simp [tabAll]
  | succ j ih => simp [tabAll, ih, tabGates_length, blk]; ring

theorem tabAll_mono (k b j : ℕ) : ∀ g ∈ tabAll k b j, Mono g := by
  induction j with
  | zero => intro g hg; simp [tabAll] at hg
  | succ j ih =>
    intro g hg
    simp only [tabAll, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · exact tabGates_mono _ _ _ g hg

theorem tabAll_spec (k b : ℕ) (x : List Bool) (hx : x.length = 2 * k + 2) : ∀ j,
    RB (2 * k + 2) (tabAll k b j) ∧
    ∀ j' < j, ∀ S, tabWire k b j' S < 2 * k + 2 + j * 2 ^ b ∧
      ((wiresFrom (tabAll k b j) x).getD (tabWire k b j' S) false = true ↔
        ∀ p ∈ blk b j', p ∈ S → x.getD (wireOf k p) false = true) := by
  intro j
  induction j with
  | zero => exact ⟨RB_nil _, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨hrb, hv⟩ := ih
    have hl1 : (wiresFrom (tabAll k b j) x).length = 2 * k + 2 + j * 2 ^ b := by
      rw [wiresFrom_length, tabAll_length, hx]
    obtain ⟨hrb2, hv2⟩ := tab_spec k (2 * k + 2 + j * 2 ^ b) (blk b j)
      (wiresFrom (tabAll k b j) x) hl1 (by omega)
    have hblk : (blk b j).length = b := by simp [blk]
    rw [hblk] at hv2
    refine ⟨RB_append _ _ _ _ hrb (by rw [tabAll_length]) hrb2, fun j' hj' S => ?_⟩
    have hsucc : (j + 1) * 2 ^ b = j * 2 ^ b + 2 ^ b := by ring
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
    · obtain ⟨hlt, hval⟩ := hv j' hj' S
      have h2b := Nat.one_le_two_pow (n := b)
      refine ⟨by rw [hsucc]; omega, ?_⟩
      have hlt' : tabWire k b j' S < (wiresFrom (tabAll k b j) x).length := by
        rw [hl1]; exact hlt
      rw [tabAll, wiresFrom_append, getD_wiresFrom _ _ _ hlt']
      exact hval
    · obtain ⟨hlt, hval⟩ := hv2 S
      refine ⟨by unfold tabWire; rw [hsucc]; omega, ?_⟩
      rw [tabAll, wiresFrom_append]
      unfold tabWire
      rw [hval]
      apply forall_congr'; intro p; apply forall_congr'; intro _; apply forall_congr'; intro _
      have hp' : wireOf k p < x.length := by rw [hx]; exact wireOf_lt k p
      rw [getD_wiresFrom _ _ _ hp']

theorem cover (k b q : ℕ) (hb : 0 < b) (hq : 2 * k ≤ q * b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p < 2 * k) (x : List Bool) :
    (∀ j < q, ∀ p ∈ blk b j, p ∈ S → x.getD (wireOf k p) false = true) ↔
      (∀ p ∈ S, x.getD p false = true) := by
  constructor
  · intro h p hp
    have hp2 := hS p hp
    have hj : p / b < q := by
      rw [Nat.div_lt_iff_lt_mul hb]
      exact lt_of_lt_of_le hp2 hq
    have hm : p ∈ blk b (p / b) := by
      simp only [blk, List.mem_range'_1]
      exact ⟨Nat.div_mul_le_self p b, Nat.lt_div_mul_add hb⟩
    have := h (p / b) hj p hm hp
    simpa [wireOf, hp2] using this
  · intro h j _ p _ hp
    have hp2 := hS p hp
    simpa [wireOf, hp2] using h p hp

/-! ## One family -/

open Classical in
noncomputable def candW (k : ℕ) (F : Finset (Finset (Fin k))) (B : ℕ) : ℕ → ℕ → ℕ
  | 0, r => if presentAt F r then 2 * k + 1 else 2 * k
  | j + 1, r => B + j * (2 * k) + r

noncomputable def candLayers (k b : ℕ) (F : Finset (Finset (Fin k))) (B : ℕ) : ℕ → List Gate
  | 0 => []
  | j + 1 => candLayers k b F B j ++
      lay (2 * k) (fun r => ⟨GateOp.and, [candW k F B j r, tabWire k b j (mask F r)]⟩)

theorem candLayers_length (k b : ℕ) (F : Finset (Finset (Fin k))) (B j : ℕ) :
    (candLayers k b F B j).length = j * (2 * k) := by
  induction j with
  | zero => simp [candLayers]
  | succ j ih => simp only [candLayers, List.length_append, ih, lay_length]; ring

theorem candLayers_mono (k b : ℕ) (F : Finset (Finset (Fin k))) (B j : ℕ) :
    ∀ g ∈ candLayers k b F B j, Mono g := by
  induction j with
  | zero => intro g hg; simp [candLayers] at hg
  | succ j ih =>
    intro g hg
    simp only [candLayers, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · exact mono_lay _ _ (fun r => mono_and2 _ _) g hg

theorem candLayers_spec (k b q : ℕ) (F : Finset (Finset (Fin k))) (x w : List Bool) (B : ℕ)
    (hx0 : x.getD (2 * k) false = false) (hx1 : x.getD (2 * k + 1) false = true)
    (hxw : ∀ i < 2 * k + 2, w.getD i false = x.getD i false) (hB : w.length = B)
    (hBk : 2 * k + 2 ≤ B)
    (htab : ∀ j < q, ∀ S, tabWire k b j S < B ∧ (w.getD (tabWire k b j S) false = true ↔
        ∀ p ∈ blk b j, p ∈ S → x.getD (wireOf k p) false = true)) :
    ∀ j ≤ q, RB B (candLayers k b F B j) ∧ ∀ r < 2 * k, candW k F B j r < B + j * (2 * k) ∧
      ((wiresFrom (candLayers k b F B j) w).getD (candW k F B j r) false = true ↔
        presentAt F r ∧ ∀ j' < j, ∀ p ∈ blk b j', p ∈ mask F r →
          x.getD (wireOf k p) false = true) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨RB_nil _, fun r _ => ?_⟩
    by_cases hp : presentAt F r
    · simp only [candW, if_pos hp]
      refine ⟨by omega, ?_⟩
      rw [show candLayers k b F B 0 = [] from rfl, show wiresFrom [] w = w from rfl,
        hxw (2 * k + 1) (by omega), hx1]
      simp [hp]
    · simp only [candW, if_neg hp]
      refine ⟨by omega, ?_⟩
      rw [show candLayers k b F B 0 = [] from rfl, show wiresFrom [] w = w from rfl,
        hxw (2 * k) (by omega), hx0]
      simp [hp]
  | succ j ih =>
    intro hj
    obtain ⟨hrb, hv⟩ := ih (by omega)
    obtain ⟨w1, hw1⟩ : ∃ w1, w1 = wiresFrom (candLayers k b F B j) w := ⟨_, rfl⟩
    have hl : w1.length = B + j * (2 * k) := by
      rw [hw1, wiresFrom_length, candLayers_length, hB]
    have hin : ∀ r < 2 * k, ∀ i ∈ (⟨GateOp.and, [candW k F B j r, tabWire k b j (mask F r)]⟩ :
        Gate).inputs, i < B + j * (2 * k) := by
      intro r hr i hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact (hv r hr).1
      · have := (htab j (by omega) (mask F r)).1
        omega
    have hw2 : wiresFrom (candLayers k b F B (j + 1)) w = w1 ++ (List.range (2 * k)).map
        (fun r => evalOn w1 ⟨GateOp.and, [candW k F B j r, tabWire k b j (mask F r)]⟩) := by
      rw [candLayers, wiresFrom_append, ← hw1, wiresFrom_lay]
      intro r hr i hi
      rw [hl]
      exact hin r hr i hi
    refine ⟨RB_append _ _ _ _ hrb (by rw [candLayers_length]) (RB_lay _ _ _ hin),
      fun r hr => ?_⟩
    have hsucc : (j + 1) * (2 * k) = j * (2 * k) + 2 * k := by ring
    have e : candW k F B (j + 1) r = w1.length + r := by simp only [candW]; rw [hl]
    refine ⟨by rw [e, hl, hsucc]; omega, ?_⟩
    have hv' := (hv r hr).2
    rw [← hw1] at hv'
    have htw : w1.getD (tabWire k b j (mask F r)) false =
        w.getD (tabWire k b j (mask F r)) false := by
      rw [hw1]
      exact getD_wiresFrom _ _ _ (by rw [hB]; exact (htab j (by omega) (mask F r)).1)
    rw [hw2, e, getD_range_map _ _ _ _ hr, evalOn_and2, Bool.and_eq_true, hv', htw,
      (htab j (by omega) (mask F r)).2, Nat.forall_lt_succ_right]
    exact and_assoc

open Classical in
noncomputable def feasW (k : ℕ) (F : Finset (Finset (Fin k))) (B2 : ℕ) : ℕ → ℕ
  | 0 => if F.Nonempty then 2 * k + 1 else 2 * k
  | i + 1 => B2 + i

noncomputable def feasGates (k : ℕ) (F : Finset (Finset (Fin k))) (B1 B2 : ℕ) : ℕ → List Gate
  | 0 => []
  | i + 1 => feasGates k F B1 B2 i ++ lay 1 (fun _ => ⟨GateOp.and, [feasW k F B2 i, B1 + i]⟩)

theorem feasGates_length (k : ℕ) (F : Finset (Finset (Fin k))) (B1 B2 i : ℕ) :
    (feasGates k F B1 B2 i).length = i := by
  induction i with
  | zero => simp [feasGates]
  | succ i ih => simp [feasGates, ih, lay_length]

theorem feasGates_mono (k : ℕ) (F : Finset (Finset (Fin k))) (B1 B2 i : ℕ) :
    ∀ g ∈ feasGates k F B1 B2 i, Mono g := by
  induction i with
  | zero => intro g hg; simp [feasGates] at hg
  | succ i ih =>
    intro g hg
    simp only [feasGates, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · exact mono_lay _ _ (fun r => mono_and2 _ _) g hg

theorem feasGates_spec (k : ℕ) (F : Finset (Finset (Fin k))) (w : List Bool) (B1 B2 : ℕ)
    (P : ℕ → Prop) (hB : w.length = B2) (hB1 : 2 * k + 2 ≤ B1) (hB12 : B1 + k = B2)
    (hx0 : w.getD (2 * k) false = false) (hx1 : w.getD (2 * k + 1) false = true)
    (hP : ∀ i < k, (w.getD (B1 + i) false = true ↔ P i)) :
    ∀ i ≤ k, RB B2 (feasGates k F B1 B2 i) ∧ feasW k F B2 i < B2 + i ∧
      ((wiresFrom (feasGates k F B1 B2 i) w).getD (feasW k F B2 i) false = true ↔
        F.Nonempty ∧ ∀ i' < i, P i') := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨RB_nil _, ?_⟩
    by_cases hF : F.Nonempty
    · simp only [feasW, if_pos hF]
      refine ⟨by omega, ?_⟩
      rw [show feasGates k F B1 B2 0 = [] from rfl, show wiresFrom [] w = w from rfl, hx1]
      simp [hF]
    · simp only [feasW, if_neg hF]
      refine ⟨by omega, ?_⟩
      rw [show feasGates k F B1 B2 0 = [] from rfl, show wiresFrom [] w = w from rfl, hx0]
      simp [hF]
  | succ i ih =>
    intro hi
    obtain ⟨hrb, hlt, hv⟩ := ih (by omega)
    obtain ⟨w1, hw1⟩ : ∃ w1, w1 = wiresFrom (feasGates k F B1 B2 i) w := ⟨_, rfl⟩
    have hl : w1.length = B2 + i := by rw [hw1, wiresFrom_length, feasGates_length, hB]
    have hin : ∀ r < 1, ∀ j ∈ (⟨GateOp.and, [feasW k F B2 i, B1 + i]⟩ : Gate).inputs,
        j < B2 + i := by
      intro r _ j hj
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> omega
    have hw2 : wiresFrom (feasGates k F B1 B2 (i + 1)) w = w1 ++ (List.range 1).map
        (fun _ => evalOn w1 ⟨GateOp.and, [feasW k F B2 i, B1 + i]⟩) := by
      rw [feasGates, wiresFrom_append, ← hw1, wiresFrom_lay]
      intro r hr j hj
      rw [hl]
      exact hin r hr j hj
    refine ⟨RB_append _ _ _ _ hrb (by rw [feasGates_length]) (RB_lay _ _ _ hin), by
      simp only [feasW]; omega, ?_⟩
    have e : feasW k F B2 (i + 1) = w1.length + 0 := by simp only [feasW, hl, Nat.add_zero]
    rw [← hw1] at hv
    have hpre : w1.getD (B1 + i) false = w.getD (B1 + i) false := by
      rw [hw1]
      exact getD_wiresFrom _ _ _ (by omega)
    rw [hw2, e, getD_range_map _ _ _ 0 Nat.zero_lt_one, evalOn_and2,
      Bool.and_eq_true, hv, hpre, hP i (by omega), Nat.forall_lt_succ_right]
    exact and_assoc

def famSize (k q : ℕ) : ℕ := q * (2 * k) + 6 * k + 1

noncomputable def famGates (k b q : ℕ) (F : Finset (Finset (Fin k))) (B outP : ℕ)
    (tapP : ℕ → ℕ) : List Gate :=
  candLayers k b F B q ++
  lay k (fun i => ⟨GateOp.or, [candW k F B q i, candW k F B q (k + i)]⟩) ++
  feasGates k F (B + q * (2 * k)) (B + q * (2 * k) + k) k ++
  lay (2 * k) (fun r => ⟨GateOp.and, [feasW k F (B + q * (2 * k) + k) k, candW k F B q r]⟩) ++
  lay 1 (fun _ => ⟨GateOp.or, [outP, feasW k F (B + q * (2 * k) + k) k]⟩) ++
  lay (2 * k) (fun r => ⟨GateOp.or, [tapP r, B + q * (2 * k) + 2 * k + r]⟩)

def outIdx (k q B : ℕ) : ℕ := B + q * (2 * k) + 4 * k

def tapIdx (k q B r : ℕ) : ℕ := B + q * (2 * k) + 4 * k + 1 + r

theorem famGates_length (k b q : ℕ) (F : Finset (Finset (Fin k))) (B outP : ℕ)
    (tapP : ℕ → ℕ) : (famGates k b q F B outP tapP).length = famSize k q := by
  simp only [famGates, famSize, List.length_append, candLayers_length, feasGates_length,
    lay_length]
  ring

theorem famGates_mono (k b q : ℕ) (F : Finset (Finset (Fin k))) (B outP : ℕ)
    (tapP : ℕ → ℕ) : ∀ g ∈ famGates k b q F B outP tapP, Mono g := by
  intro g hg
  simp only [famGates, List.mem_append] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
  · exact candLayers_mono _ _ _ _ _ g hg
  · exact mono_lay _ _ (fun r => mono_or2 _ _) g hg
  · exact feasGates_mono _ _ _ _ _ g hg
  · exact mono_lay _ _ (fun r => mono_and2 _ _) g hg
  · exact mono_lay _ _ (fun r => mono_or2 _ _) g hg
  · exact mono_lay _ _ (fun r => mono_or2 _ _) g hg


theorem fam_spec (k b q : ℕ) (hb : 0 < b) (hq : 2 * k ≤ q * b) (F : Finset (Finset (Fin k)))
    (x w : List Bool) (B outP : ℕ) (tapP : ℕ → ℕ)
    (hx0 : x.getD (2 * k) false = false) (hx1 : x.getD (2 * k + 1) false = true)
    (hxw : ∀ i < 2 * k + 2, w.getD i false = x.getD i false) (hB : w.length = B)
    (hBk : 2 * k + 2 ≤ B)
    (htab : ∀ j < q, ∀ S, tabWire k b j S < B ∧ (w.getD (tabWire k b j S) false = true ↔
        ∀ p ∈ blk b j, p ∈ S → x.getD (wireOf k p) false = true))
    (hout : outP < B) (htap : ∀ r < 2 * k, tapP r < B) :
    RB B (famGates k b q F B outP tapP) ∧
    ((wiresFrom (famGates k b q F B outP tapP) w).getD (outIdx k q B) false = true ↔
      w.getD outP false = true ∨ feasVal F x) ∧
    ∀ r < 2 * k, ((wiresFrom (famGates k b q F B outP tapP) w).getD (tapIdx k q B r) false =
      true ↔ w.getD (tapP r) false = true ∨ (feasVal F x ∧ candVal F x r)) := by
  obtain ⟨hrbC, hvC⟩ := candLayers_spec k b q F x w B hx0 hx1 hxw hB hBk htab q le_rfl
  -- stage 1: candidates
  obtain ⟨w1, hw1⟩ : ∃ w1, w1 = wiresFrom (candLayers k b F B q) w := ⟨_, rfl⟩
  have hl1 : w1.length = B + q * (2 * k) := by
    rw [hw1, wiresFrom_length, candLayers_length, hB]
  have hw1w : ∀ i < B, w1.getD i false = w.getD i false := fun i hi => by
    rw [hw1]; exact getD_wiresFrom _ _ _ (by omega)
  have hc : ∀ r < 2 * k, candW k F B q r < B + q * (2 * k) ∧
      (w1.getD (candW k F B q r) false = true ↔ candVal F x r) := by
    intro r hr
    obtain ⟨h1, h2⟩ := hvC r hr
    refine ⟨h1, ?_⟩
    rw [hw1, h2, candVal, cover k b q hb hq (mask F r) (mask_lt F r) x]
  -- stage 2: ports
  have hinP : ∀ i < k, ∀ j ∈ (⟨GateOp.or, [candW k F B q i, candW k F B q (k + i)]⟩ :
      Gate).inputs, j < B + q * (2 * k) := by
    intro i hi j hj
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact (hc i (by omega)).1
    · exact (hc (k + i) (by omega)).1
  obtain ⟨w2, hw2⟩ : ∃ w2, w2 = wiresFrom (lay k (fun i =>
      ⟨GateOp.or, [candW k F B q i, candW k F B q (k + i)]⟩)) w1 := ⟨_, rfl⟩
  have hw2' : w2 = w1 ++ (List.range k).map (fun i =>
      evalOn w1 ⟨GateOp.or, [candW k F B q i, candW k F B q (k + i)]⟩) := by
    rw [hw2, wiresFrom_lay]
    intro r hr i hi
    rw [hl1]
    exact hinP r hr i hi
  have hl2 : w2.length = B + q * (2 * k) + k := by
    rw [hw2', List.length_append, hl1]
    simp only [List.length_map, List.length_range]
  have hw21 : ∀ i < B + q * (2 * k), w2.getD i false = w1.getD i false := fun i hi => by
    rw [hw2']; exact List.getD_append _ _ _ _ (by omega)
  have hp : ∀ i < k, (w2.getD (B + q * (2 * k) + i) false = true ↔
      candVal F x i ∨ candVal F x (k + i)) := by
    intro i hi
    rw [hw2', show B + q * (2 * k) + i = w1.length + i by omega, getD_range_map _ _ _ _ hi,
      evalOn_or2, Bool.or_eq_true, (hc i (by omega)).2, (hc (k + i) (by omega)).2]
  -- stage 3: the feasibility chain
  have hw2x0 : w2.getD (2 * k) false = false := by
    rw [hw21 (2 * k) (by omega), hw1w (2 * k) (by omega), hxw (2 * k) (by omega), hx0]
  have hw2x1 : w2.getD (2 * k + 1) false = true := by
    rw [hw21 (2 * k + 1) (by omega), hw1w (2 * k + 1) (by omega), hxw (2 * k + 1) (by omega),
      hx1]
  obtain ⟨hrbF, hfl, hfv⟩ := feasGates_spec k F w2 (B + q * (2 * k)) (B + q * (2 * k) + k)
    (fun i => candVal F x i ∨ candVal F x (k + i)) hl2 (by omega) rfl hw2x0 hw2x1 hp k le_rfl
  obtain ⟨w3, hw3⟩ : ∃ w3, w3 = wiresFrom
      (feasGates k F (B + q * (2 * k)) (B + q * (2 * k) + k) k) w2 := ⟨_, rfl⟩
  have hl3 : w3.length = B + q * (2 * k) + 2 * k := by
    rw [hw3, wiresFrom_length, feasGates_length, hl2]; omega
  have hw32 : ∀ i < B + q * (2 * k) + k, w3.getD i false = w2.getD i false := fun i hi => by
    rw [hw3]; exact getD_wiresFrom _ _ _ (by omega)
  have hfeas : w3.getD (feasW k F (B + q * (2 * k) + k) k) false = true ↔ feasVal F x := by
    rw [hw3]; exact hfv
  -- stage 4: support of each literal
  have hinT : ∀ r < 2 * k, ∀ j ∈ (⟨GateOp.and, [feasW k F (B + q * (2 * k) + k) k,
      candW k F B q r]⟩ : Gate).inputs, j < B + q * (2 * k) + 2 * k := by
    intro r hr j hj
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · omega
    · have := (hc r hr).1; omega
  obtain ⟨w4, hw4⟩ : ∃ w4, w4 = wiresFrom (lay (2 * k) (fun r =>
      ⟨GateOp.and, [feasW k F (B + q * (2 * k) + k) k, candW k F B q r]⟩)) w3 := ⟨_, rfl⟩
  have hw4' : w4 = w3 ++ (List.range (2 * k)).map (fun r =>
      evalOn w3 ⟨GateOp.and, [feasW k F (B + q * (2 * k) + k) k, candW k F B q r]⟩) := by
    rw [hw4, wiresFrom_lay]
    intro r hr i hi
    rw [hl3]
    exact hinT r hr i hi
  have hl4 : w4.length = B + q * (2 * k) + 4 * k := by
    rw [hw4', List.length_append, hl3]
    simp only [List.length_map, List.length_range]
    omega
  have hw43 : ∀ i < B + q * (2 * k) + 2 * k, w4.getD i false = w3.getD i false :=
    fun i hi => by rw [hw4']; exact List.getD_append _ _ _ _ (by omega)
  have htv : ∀ r < 2 * k, (w4.getD (B + q * (2 * k) + 2 * k + r) false = true ↔
      feasVal F x ∧ candVal F x r) := by
    intro r hr
    have hcr := (hc r hr).1
    rw [hw4', show B + q * (2 * k) + 2 * k + r = w3.length + r by omega,
      getD_range_map _ _ _ _ hr, evalOn_and2, Bool.and_eq_true, hfeas, hw32 (candW k F B q r) (by omega),
      hw21 _ hcr, (hc r hr).2]
  -- stage 5: the output of this family
  have hinO : ∀ r < 1, ∀ j ∈ (⟨GateOp.or, [outP, feasW k F (B + q * (2 * k) + k) k]⟩ :
      Gate).inputs, j < B + q * (2 * k) + 4 * k := by
    intro r _ j hj
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> omega
  obtain ⟨w5, hw5⟩ : ∃ w5, w5 = wiresFrom (lay 1 (fun _ =>
      ⟨GateOp.or, [outP, feasW k F (B + q * (2 * k) + k) k]⟩)) w4 := ⟨_, rfl⟩
  have hw5' : w5 = w4 ++ (List.range 1).map (fun _ =>
      evalOn w4 ⟨GateOp.or, [outP, feasW k F (B + q * (2 * k) + k) k]⟩) := by
    rw [hw5, wiresFrom_lay]
    intro r hr i hi
    rw [hl4]
    exact hinO r hr i hi
  have hl5 : w5.length = B + q * (2 * k) + 4 * k + 1 := by
    rw [hw5', List.length_append, hl4]
    simp only [List.length_map, List.length_range]
  have hw54 : ∀ i < B + q * (2 * k) + 4 * k, w5.getD i false = w4.getD i false :=
    fun i hi => by rw [hw5']; exact List.getD_append _ _ _ _ (by omega)
  have hov : w5.getD (outIdx k q B) false = true ↔ w.getD outP false = true ∨ feasVal F x := by
    rw [hw5', show outIdx k q B = w4.length + 0 by unfold outIdx; omega,
      getD_range_map _ _ _ 0 Nat.zero_lt_one, evalOn_or2, Bool.or_eq_true,
      hw43 outP (by omega), hw32 outP (by omega), hw21 outP (by omega), hw1w _ hout,
      hw43 (feasW k F (B + q * (2 * k) + k) k) (by omega), hfeas]
  -- stage 6: the supports accumulated over families
  have hinTO : ∀ r < 2 * k, ∀ j ∈ (⟨GateOp.or, [tapP r, B + q * (2 * k) + 2 * k + r]⟩ :
      Gate).inputs, j < B + q * (2 * k) + 4 * k + 1 := by
    intro r hr j hj
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    have := htap r hr
    rcases hj with rfl | rfl <;> omega
  obtain ⟨w6, hw6⟩ : ∃ w6, w6 = wiresFrom (lay (2 * k) (fun r =>
      ⟨GateOp.or, [tapP r, B + q * (2 * k) + 2 * k + r]⟩)) w5 := ⟨_, rfl⟩
  have hw6' : w6 = w5 ++ (List.range (2 * k)).map (fun r =>
      evalOn w5 ⟨GateOp.or, [tapP r, B + q * (2 * k) + 2 * k + r]⟩) := by
    rw [hw6, wiresFrom_lay]
    intro r hr i hi
    rw [hl5]
    exact hinTO r hr i hi
  have htv2 : ∀ r < 2 * k, (w6.getD (tapIdx k q B r) false = true ↔
      w.getD (tapP r) false = true ∨ (feasVal F x ∧ candVal F x r)) := by
    intro r hr
    have ht := htap r hr
    rw [hw6', show tapIdx k q B r = w5.length + r by unfold tapIdx; omega,
      getD_range_map _ _ _ _ hr, evalOn_or2, Bool.or_eq_true,
      hw54 (tapP r) (by omega), hw43 (tapP r) (by omega), hw32 (tapP r) (by omega),
      hw21 (tapP r) (by omega), hw1w _ ht,
      hw54 (B + q * (2 * k) + 2 * k + r) (by omega), htv r hr]
  have hfin : wiresFrom (famGates k b q F B outP tapP) w = w6 := by
    rw [hw6, hw5, hw4, hw3, hw2, hw1]
    simp only [famGates, wiresFrom_append]
  -- reading back
  have hrb : RB B (famGates k b q F B outP tapP) := by
    unfold famGates
    refine RB_append _ (B + q * (2 * k) + 4 * k + 1) _ _ ?_ ?_ (RB_lay _ _ _ hinTO)
    · refine RB_append _ (B + q * (2 * k) + 4 * k) _ _ ?_ ?_ (RB_lay _ _ _ hinO)
      · refine RB_append _ (B + q * (2 * k) + 2 * k) _ _ ?_ ?_ (RB_lay _ _ _ hinT)
        · refine RB_append _ (B + q * (2 * k) + k) _ _ ?_ ?_ hrbF
          · exact RB_append _ (B + q * (2 * k)) _ _ hrbC (by rw [candLayers_length])
              (RB_lay _ _ _ hinP)
          · simp only [List.length_append, candLayers_length, lay_length] <;> omega
        · simp only [List.length_append, candLayers_length, lay_length, feasGates_length] <;>
            omega
      · simp only [List.length_append, candLayers_length, lay_length, feasGates_length] <;>
          omega
    · simp only [List.length_append, candLayers_length, lay_length, feasGates_length] <;>
        omega
  refine ⟨hrb, ?_, fun r hr => ?_⟩
  · rw [hfin, hw6', List.getD_append w5 _ false (outIdx k q B) (by unfold outIdx; omega), hov]
  · rw [hfin]
    exact htv2 r hr

/-! ## All families -/

def famBase (k b q a : ℕ) : ℕ := 2 * k + 2 + q * 2 ^ b + a * famSize k q

def outW (k b q : ℕ) : ℕ → ℕ
  | 0 => 2 * k
  | a + 1 => outIdx k q (famBase k b q a)

def tapW (k b q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2 * k
  | a + 1, r => tapIdx k q (famBase k b q a) r

noncomputable def famAll (k b q : ℕ) (Fam : ℕ → Finset (Finset (Fin k))) : ℕ → List Gate
  | 0 => []
  | a + 1 => famAll k b q Fam a ++
      famGates k b q (Fam a) (famBase k b q a) (outW k b q a) (tapW k b q a)

theorem famAll_length (k b q : ℕ) (Fam : ℕ → Finset (Finset (Fin k))) (a : ℕ) :
    (famAll k b q Fam a).length = a * famSize k q := by
  induction a with
  | zero => simp [famAll]
  | succ a ih => simp only [famAll, List.length_append, ih, famGates_length]; ring

theorem famAll_mono (k b q : ℕ) (Fam : ℕ → Finset (Finset (Fin k))) (a : ℕ) :
    ∀ g ∈ famAll k b q Fam a, Mono g := by
  induction a with
  | zero => intro g hg; simp [famAll] at hg
  | succ a ih =>
    intro g hg
    simp only [famAll, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · exact famGates_mono _ _ _ _ _ _ _ g hg

theorem exists_lt_succ_or {P : ℕ → Prop} (a : ℕ) :
    ((∃ a' < a, P a') ∨ P a) ↔ ∃ a' < a + 1, P a' := by
  constructor
  · rintro (⟨a', ha', h⟩ | h)
    · exact ⟨a', by omega, h⟩
    · exact ⟨a, by omega, h⟩
  · rintro ⟨a', ha', h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with h' | rfl
    · exact Or.inl ⟨a', h', h⟩
    · exact Or.inr h

theorem famAll_spec (k b q : ℕ) (hb : 0 < b) (hq : 2 * k ≤ q * b)
    (Fam : ℕ → Finset (Finset (Fin k))) (x : List Bool) (hx : x.length = 2 * k + 2)
    (hx0 : x.getD (2 * k) false = false) (hx1 : x.getD (2 * k + 1) false = true) : ∀ a,
    RB (2 * k + 2 + q * 2 ^ b) (famAll k b q Fam a) ∧
    outW k b q a < famBase k b q a ∧ (∀ r < 2 * k, tapW k b q a r < famBase k b q a) ∧
    ((wiresFrom (famAll k b q Fam a) (wiresFrom (tabAll k b q) x)).getD (outW k b q a) false =
      true ↔ ∃ a' < a, feasVal (Fam a') x) ∧
    ∀ r < 2 * k, ((wiresFrom (famAll k b q Fam a) (wiresFrom (tabAll k b q) x)).getD
      (tapW k b q a r) false = true ↔ ∃ a' < a, feasVal (Fam a') x ∧ candVal (Fam a') x r) := by
  obtain ⟨_, htabv⟩ := tabAll_spec k b x hx q
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = wiresFrom (tabAll k b q) x := ⟨_, rfl⟩
  rw [← hw0] at htabv
  have hl0 : w0.length = 2 * k + 2 + q * 2 ^ b := by
    rw [hw0, wiresFrom_length, tabAll_length, hx]
  have hw0x : ∀ i < 2 * k + 2, w0.getD i false = x.getD i false := fun i hi => by
    rw [hw0]; exact getD_wiresFrom _ _ _ (by omega)
  intro a
  rw [← hw0]
  induction a with
  | zero =>
    have e1 : famAll k b q Fam 0 = [] := rfl
    have e2 : outW k b q 0 = 2 * k := rfl
    have e3 : ∀ r, tapW k b q 0 r = 2 * k := fun r => rfl
    have e4 : wiresFrom [] w0 = w0 := rfl
    refine ⟨by rw [e1]; exact RB_nil _, by rw [e2]; unfold famBase; omega,
      fun r _ => by rw [e3]; unfold famBase; omega, ?_, fun r _ => ?_⟩
    · rw [e1, e2, e4, hw0x (2 * k) (by omega), hx0]
      simp
    · rw [e1, e3, e4, hw0x (2 * k) (by omega), hx0]
      simp
  | succ a ih =>
    obtain ⟨hrb, hob, htb, hov, htv⟩ := ih
    obtain ⟨w, hw⟩ : ∃ w, w = wiresFrom (famAll k b q Fam a) w0 := ⟨_, rfl⟩
    rw [← hw] at hov htv
    have hl : w.length = famBase k b q a := by
      rw [hw, wiresFrom_length, famAll_length, hl0]; unfold famBase; ring
    have hww0 : ∀ i < 2 * k + 2 + q * 2 ^ b, w.getD i false = w0.getD i false :=
      fun i hi => by rw [hw]; exact getD_wiresFrom _ _ _ (by omega)
    have hnn := Nat.zero_le (a * famSize k q)
    have hnn2 := Nat.zero_le (q * 2 ^ b)
    have hbase : 2 * k + 2 + q * 2 ^ b ≤ famBase k b q a := by unfold famBase; omega
    obtain ⟨hrbF, hovF, htvF⟩ := fam_spec k b q hb hq (Fam a) x w (famBase k b q a)
      (outW k b q a) (tapW k b q a) hx0 hx1
      (fun i hi => by rw [hww0 i (by omega), hw0x _ hi]) hl (by omega)
      (fun j hj S => by
        obtain ⟨h1, h2⟩ := htabv j hj S
        refine ⟨by omega, ?_⟩
        rw [hww0 _ h1]
        exact h2)
      hob htb
    have hsucc : famBase k b q (a + 1) = famBase k b q a + famSize k q := by
      unfold famBase; ring
    have hwnext : wiresFrom (famAll k b q Fam (a + 1)) w0 = wiresFrom
        (famGates k b q (Fam a) (famBase k b q a) (outW k b q a) (tapW k b q a)) w := by
      rw [famAll, wiresFrom_append, ← hw]
    have eo : outW k b q (a + 1) = outIdx k q (famBase k b q a) := rfl
    have et : ∀ r, tapW k b q (a + 1) r = tapIdx k q (famBase k b q a) r := fun r => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [famAll]
      exact RB_append _ _ _ _ hrb (by rw [famAll_length]; unfold famBase; ring) hrbF
    · rw [eo, hsucc]; unfold outIdx famSize; omega
    · intro r hr; rw [et, hsucc]; unfold tapIdx famSize; omega
    · rw [hwnext, eo, hovF, hov]
      exact exists_lt_succ_or a
    · intro r hr
      rw [hwnext, et, htvF r hr, htv r hr]
      exact exists_lt_succ_or a

/-! ## Assembly -/

def famOf {k t : ℕ} (R : Fin t → Finset (Finset (Fin k))) (a : ℕ) : Finset (Finset (Fin k)) :=
  if h : a < t then R ⟨a, h⟩ else ∅

theorem liveP_iff {k : ℕ} (I O X : Finset (Fin k)) :
    liveP I O X ↔ (∀ i, i ∈ X → i ∈ I) ∧ (∀ i, i ∉ X → i ∈ O) := by
  constructor
  · intro h
    exact ⟨fun i hi => (h (i, true) (by simp [sat, hi])).1 rfl,
      fun i hi => (h (i, false) (by simp [sat, hi])).2 rfl⟩
  · rintro ⟨h1, h2⟩ ⟨i, v⟩ hs
    cases v
    · have hs' : i ∉ X := by simpa [sat] using hs
      exact ⟨fun h => absurd h (by simp), fun _ => h2 i hs'⟩
    · have hs' : i ∈ X := by simpa [sat] using hs
      exact ⟨fun _ => h1 i hs', fun h => absurd h (by simp)⟩

theorem sat_iff_dec {k : ℕ} (X : Finset (Fin k)) (i : Fin k) (v : Bool) (d : Decidable (i ∈ X)) :
    sat X (i, v) ↔ @decide (i ∈ X) d = v := by
  cases d with
  | isFalse h =>
    have e : @decide (i ∈ X) (isFalse h) = false := rfl
    rw [e]
    cases v <;> simp [sat, h]
  | isTrue h =>
    have e : @decide (i ∈ X) (isTrue h) = true := rfl
    rw [e]
    cases v <;> simp [sat, h]

theorem decide_iff' (p : Prop) (d : Decidable p) : @decide p d = true ↔ p := by
  cases d with
  | isFalse h => exact ⟨fun e => absurd e Bool.false_ne_true, fun hp => absurd hp h⟩
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩

theorem word_length {k : ℕ} (fI fO : Fin k → Bool) :
    (List.ofFn fI ++ List.ofFn fO ++ [false, true]).length = 2 * k + 2 := by
  simp; ring

theorem word_getD_0 {k : ℕ} (fI fO : Fin k → Bool) :
    (List.ofFn fI ++ List.ofFn fO ++ [false, true]).getD (2 * k) false = false := by
  have h : (List.ofFn fI ++ List.ofFn fO).length = 2 * k := by simp; ring
  rw [List.getD_append_right (List.ofFn fI ++ List.ofFn fO) _ false (2 * k) (by omega), h]
  simp

theorem word_getD_1 {k : ℕ} (fI fO : Fin k → Bool) :
    (List.ofFn fI ++ List.ofFn fO ++ [false, true]).getD (2 * k + 1) false = true := by
  have h : (List.ofFn fI ++ List.ofFn fO).length = 2 * k := by simp; ring
  rw [List.getD_append_right (List.ofFn fI ++ List.ofFn fO) _ false (2 * k + 1) (by omega), h,
    show 2 * k + 1 - 2 * k = 1 by omega]
  simp

theorem word_getD_I {k : ℕ} (fI fO : Fin k → Bool) (i : Fin k) :
    (List.ofFn fI ++ List.ofFn fO ++ [false, true]).getD i false = fI i := by
  have := i.isLt
  rw [List.getD_append (List.ofFn fI ++ List.ofFn fO) _ false i
      (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getD_append (List.ofFn fI) _ false i (by simp only [List.length_ofFn]; omega)]
  simp

theorem word_getD_O {k : ℕ} (fI fO : Fin k → Bool) (i : Fin k) :
    (List.ofFn fI ++ List.ofFn fO ++ [false, true]).getD (k + i) false = fO i := by
  have := i.isLt
  rw [List.getD_append (List.ofFn fI ++ List.ofFn fO) _ false (k + i)
      (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getD_append_right (List.ofFn fI) _ false (k + i)
      (by simp only [List.length_ofFn]; omega)]
  simp

theorem perm_word {k : ℕ} (I O : Finset (Fin k)) (fI fO : Fin k → Bool)
    (hI : ∀ i, fI i = true ↔ i ∈ I) (hO : ∀ i, fO i = true ↔ i ∈ O) (l : Lit k) :
    (List.ofFn fI ++ List.ofFn fO ++ [false, true]).getD (posOf l) false = true ↔
      perm I O l := by
  obtain ⟨i, v⟩ := l
  cases v
  · rw [posOf_f, word_getD_O, hO]
    simp [perm]
  · rw [posOf_t, word_getD_I, hI]
    simp [perm]

theorem glue_out {k t : ℕ} (R : Fin t → Finset (Finset (Fin k))) (hMC : ∀ a, MC (famOf R a))
    (I O : Finset (Fin k)) (x : List Bool)
    (hperm : ∀ l : Lit k, x.getD (posOf l) false = true ↔ perm I O l) :
    (∃ a < t, feasVal (famOf R a) x) ↔ ∃ X, (∃ a, X ∈ R a) ∧ liveP I O X := by
  constructor
  · rintro ⟨a, ha, hf⟩
    rw [feasVal_iff hperm, ← feas_iff (hMC a)] at hf
    obtain ⟨X, hX, hl⟩ := hf
    rw [famOf, dif_pos ha] at hX
    exact ⟨X, ⟨⟨a, ha⟩, hX⟩, hl⟩
  · rintro ⟨X, ⟨a, hX⟩, hl⟩
    refine ⟨a.1, a.2, ?_⟩
    rw [feasVal_iff hperm, ← feas_iff (hMC a.1)]
    refine ⟨X, ?_, hl⟩
    rw [famOf, dif_pos a.2]
    exact hX

theorem glue_tap {k t : ℕ} (R : Fin t → Finset (Finset (Fin k))) (hMC : ∀ a, MC (famOf R a))
    (I O : Finset (Fin k)) (x : List Bool)
    (hperm : ∀ l : Lit k, x.getD (posOf l) false = true ↔ perm I O l) (l : Lit k) :
    (∃ a < t, feasVal (famOf R a) x ∧ candVal (famOf R a) x (posOf l)) ↔
      ∃ X, (∃ a, X ∈ R a) ∧ liveP I O X ∧ sat X l := by
  constructor
  · rintro ⟨a, ha, hf⟩
    rw [feasVal_iff hperm, candVal_iff hperm, ← tap_iff (hMC a)] at hf
    obtain ⟨X, hX, hl, hs⟩ := hf
    rw [famOf, dif_pos ha] at hX
    exact ⟨X, ⟨⟨a, ha⟩, hX⟩, hl, hs⟩
  · rintro ⟨X, ⟨a, hX⟩, hl, hs⟩
    refine ⟨a.1, a.2, ?_⟩
    rw [feasVal_iff hperm, candVal_iff hperm, ← tap_iff (hMC a.1)]
    refine ⟨X, ?_, hl, hs⟩
    rw [famOf, dif_pos a.2]
    exact hX

theorem readsBack_of_RB (n : ℕ) (C : Circuit) (h : RB n C.gates) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C := by
  intro j hj i hi
  unfold PEqualNP.MetaComplexity.NestedCover.gateAt at hi
  rw [List.getD_eq_getElem _ _ hj] at hi
  exact h j hj i hi

theorem notCount_zero (C : Circuit) (h : ∀ g ∈ C.gates, Mono g) :
    PEqualNP.NotBracket.notCount C = 0 := by
  unfold PEqualNP.NotBracket.notCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  rcases (h g hg).1 with h1 | h1 <;> simp [h1]

theorem final : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k t b : Nat), 0 < b →
  ∀ R : Fin t → Finset (Finset (Fin k)),
  (∀ a, ∀ X ∈ R a, ∀ Y ∈ R a, ∀ Z ∈ R a,
    (X ∩ Y) ∪ (Y ∩ Z) ∪ (Z ∩ X) ∈ R a) →
  let q := (2*k+b-1)/b
  let word := fun (I O : Finset (Fin k)) =>
    List.ofFn (fun i : Fin k => decide (i ∈ I)) ++
    List.ofFn (fun i : Fin k => decide (i ∈ O)) ++ [false,true]
  let live := fun (I O X : Finset (Fin k)) =>
    (∃ a, X ∈ R a) ∧ X ⊆ I ∧ Finset.univ \ X ⊆ O
  ∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Bool → Nat),
    PEqualNP.MetaComplexity.FanInTwo E ∧ PEqualNP.NotBracket.notCount E = 0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) E ∧
    E.output < 2*k+2+E.size ∧ (∀ i v, tap i v < 2*k+2+E.size) ∧
    E.size ≤ q*2^b+t*(2*k*q+6*k+2) ∧
    ∀ I O, let ws := E.wires (word I O)
      (ws.getD E.output false = true ↔ ∃ X, live I O X) ∧
      ∀ i v, (ws.getD (tap i v) false = true ↔ ∃ X, live I O X ∧ decide (i ∈ X) = v) := by
  intro k t b hb R hR q word live
  have hq : 2 * k ≤ q * b := by
    have h1 := Nat.div_add_mod (2 * k + b - 1) b
    have h2 := Nat.mod_lt (2 * k + b - 1) hb
    show 2 * k ≤ (2 * k + b - 1) / b * b
    generalize (2 * k + b - 1) / b = X at h1 ⊢
    generalize (2 * k + b - 1) % b = Y at h1 h2
    rw [Nat.mul_comm X b]
    omega
  have hMC : ∀ a, MC (famOf R a) := by
    intro a
    by_cases ha : a < t
    · rw [famOf, dif_pos ha]
      intro X hX Y hY Z hZ
      refine ⟨_, hR ⟨a, ha⟩ X hX Y hY Z hZ, fun i => ?_⟩
      simp only [Finset.mem_union, Finset.mem_inter]
      exact or_assoc
    · rw [famOf, dif_neg ha]
      intro X hX
      simp at hX
  have hlive : ∀ I O X, live I O X ↔ (∃ a, X ∈ R a) ∧ liveP I O X := by
    intro I O X
    rw [liveP_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun i hi => h2 hi, fun i hi => h3 (by simpa using hi)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun i hi => h2 i hi, fun i hi => h3 i (by simpa using hi)⟩
  have hwl : ∀ I O, (word I O).length = 2 * k + 2 := fun I O => word_length _ _
  have hw0 : ∀ I O, (word I O).getD (2 * k) false = false := fun I O => word_getD_0 _ _
  have hw1 : ∀ I O, (word I O).getD (2 * k + 1) false = true := fun I O => word_getD_1 _ _
  have hperm : ∀ I O (l : Lit k), (word I O).getD (posOf l) false = true ↔ perm I O l :=
    fun I O l => perm_word I O _ _ (fun i => decide_iff' _ _) (fun i => decide_iff' _ _) l
  have hspec := fun I O => famAll_spec k b q hb hq (famOf R) (word I O) (hwl I O) (hw0 I O)
    (hw1 I O) t
  have htab := (tabAll_spec k b (word ∅ ∅) (hwl ∅ ∅) q).1
  have hlen : (tabAll k b q ++ famAll k b q (famOf R) t).length =
      q * 2 ^ b + t * famSize k q := by
    simp only [List.length_append, tabAll_length, famAll_length]
  have hmono : ∀ g ∈ tabAll k b q ++ famAll k b q (famOf R) t, Mono g := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact tabAll_mono _ _ _ g hg
    · exact famAll_mono _ _ _ _ _ g hg
  refine ⟨⟨tabAll k b q ++ famAll k b q (famOf R) t, outW k b q t⟩,
    fun i v => tapW k b q t (posOf (i, v)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := hmono g hg
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1 <;> simp [h1]
  · exact notCount_zero _ hmono
  · apply readsBack_of_RB
    exact RB_append _ _ _ _ htab (by rw [tabAll_length]) (hspec ∅ ∅).1
  · show outW k b q t < 2 * k + 2 + (tabAll k b q ++ famAll k b q (famOf R) t).length
    rw [hlen]
    have := (hspec ∅ ∅).2.1
    unfold famBase at this
    omega
  · intro i v
    show tapW k b q t (posOf (i, v)) < 2 * k + 2 +
      (tabAll k b q ++ famAll k b q (famOf R) t).length
    rw [hlen]
    have := (hspec ∅ ∅).2.2.1 _ (posOf_lt (i, v))
    unfold famBase at this
    omega
  · show (tabAll k b q ++ famAll k b q (famOf R) t).length ≤ _
    rw [hlen]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    unfold famSize
    have : q * (2 * k) = 2 * k * q := by ring
    omega
  · intro I O
    obtain ⟨_, _, _, hov, htv⟩ := hspec I O
    have hw : Circuit.wires ⟨tabAll k b q ++ famAll k b q (famOf R) t, outW k b q t⟩ (word I O) =
        wiresFrom (famAll k b q (famOf R) t) (wiresFrom (tabAll k b q) (word I O)) :=
      wiresFrom_append _ _ _
    refine ⟨?_, fun i v => ?_⟩
    · show (Circuit.wires _ (word I O)).getD (outW k b q t) false = true ↔ _
      rw [hw, hov, glue_out R hMC I O _ (hperm I O)]
      exact exists_congr fun X => (hlive I O X).symm
    · show (Circuit.wires _ (word I O)).getD (tapW k b q t (posOf (i, v))) false = true ↔ _
      rw [hw, htv _ (posOf_lt _), glue_tap R hMC I O _ (hperm I O)]
      refine exists_congr fun X => ?_
      rw [hlive I O X, ← sat_iff_dec X i v _, and_assoc]

end PEqualNP.Outside.L_lib_1518_aux

theorem PEqualNP.Outside.L_lib_1518 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k t b : Nat), 0 < b →
  ∀ R : Fin t → Finset (Finset (Fin k)),
  (∀ a, ∀ X ∈ R a, ∀ Y ∈ R a, ∀ Z ∈ R a,
    (X ∩ Y) ∪ (Y ∩ Z) ∪ (Z ∩ X) ∈ R a) →
  let q := (2*k+b-1)/b
  let word := fun (I O : Finset (Fin k)) =>
    List.ofFn (fun i : Fin k => decide (i ∈ I)) ++
    List.ofFn (fun i : Fin k => decide (i ∈ O)) ++ [false,true]
  let live := fun (I O X : Finset (Fin k)) =>
    (∃ a, X ∈ R a) ∧ X ⊆ I ∧ Finset.univ \ X ⊆ O
  ∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Bool → Nat),
    PEqualNP.MetaComplexity.FanInTwo E ∧ PEqualNP.NotBracket.notCount E = 0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) E ∧
    E.output < 2*k+2+E.size ∧ (∀ i v, tap i v < 2*k+2+E.size) ∧
    E.size ≤ q*2^b+t*(2*k*q+6*k+2) ∧
    ∀ I O, let ws := E.wires (word I O)
      (ws.getD E.output false = true ↔ ∃ X, live I O X) ∧
      ∀ i v, (ws.getD (tap i v) false = true ↔ ∃ X, live I O X ∧ decide (i ∈ X) = v) :=
  PEqualNP.Outside.L_lib_1518_aux.final
