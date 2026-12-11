import OMAStatements.S_mo_486106

open Matrix

namespace OMA.Helper

lemma entry {r n : ℕ} (X Y : Matrix (Fin r) (Fin n) ℂ) (i j : Fin n) (p q : Fin r) :
    (X * Matrix.single i j (1:ℂ) * Y.transpose) p q = X p i * Y q j := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

lemma scalar_zero {r n : ℕ} (hr : 2 ≤ r) (X Y : Matrix (Fin r) (Fin n) ℂ) (i j : Fin n) (c : ℂ)
    (h : X * Matrix.single i j (1:ℂ) * Y.transpose = c • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    c = 0 := by
  have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
  have h11 := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
  have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  rw [entry] at h00 h11 h01
  simp only [Matrix.smul_apply, Matrix.one_apply, Fin.mk.injEq, smul_eq_mul] at h00 h11 h01
  norm_num at h00 h11 h01
  have : c * c = 0 := by
    have e1 : c * c = (X ⟨0, by omega⟩ i * Y ⟨1, by omega⟩ j) *
        (X ⟨1, by omega⟩ i * Y ⟨0, by omega⟩ j) := by
      linear_combination (-(X ⟨1, by omega⟩ i * Y ⟨1, by omega⟩ j)) * h00 + (-c) * h11
    rw [e1]
    rcases h01 with h | h <;> simp [h]
  exact mul_self_eq_zero.mp this

lemma sel {r n : ℕ} (f : Fin r ↪ Fin n) :
    (Matrix.of fun a v => if f a = v then (1:ℂ) else 0) * (1 : Matrix (Fin n) (Fin n) ℂ) *
      (Matrix.of fun a v => if f a = v then (1:ℂ) else 0).transpose = 1 := by
  ext p q
  simp [Matrix.mul_apply, Matrix.one_apply, f.injective.eq_iff, eq_comm]

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_486106.main := by
  intro n r G _ hr hrn
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨X, Y, hall, k, hk⟩
    have hXY : X * Y.transpose = 1 := by
      rcases k with _ | ⟨i, j⟩
      · simpa [OMA.S_mo_486106.graphSlice] using hk
      · by_cases hij : G.Adj i j
        · exfalso
          have h1 : X * Matrix.single i j (1:ℂ) * Y.transpose
              = (1:ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
            simpa [OMA.S_mo_486106.graphSlice, hij] using hk
          exact one_ne_zero (OMA.Helper.scalar_zero hr X Y i j 1 h1)
        · simpa [OMA.S_mo_486106.graphSlice, hij] using hk
    have hedge : ∀ i j, G.Adj i j → ∀ p q, X p i * Y q j = 0 := by
      intro i j hij p q
      obtain ⟨c, hc⟩ := hall (some (i,j))
      simp only [OMA.S_mo_486106.graphSlice, hij, if_true] at hc
      have := OMA.Helper.scalar_zero hr X Y i j c hc
      rw [← OMA.Helper.entry, hc, this, zero_smul]; rfl
    classical
    let P : Fin n → Prop := fun v => (∃ a, X a v ≠ 0) ∧ (∃ b, Y b v ≠ 0)
    let d : Fin n → ℂ := fun v => if P v then 1 else 0
    have hD : X * Matrix.diagonal d * Y.transpose = 1 := by
      rw [← hXY]
      ext p q
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hv : P v
      · simp [d, hv]
      · simp only [P, not_and_or, not_exists, not_not] at hv
        rcases hv with h | h <;> simp [h]
    have hrank : r ≤ Fintype.card {v // d v ≠ 0} := by
      calc r = (X * Matrix.diagonal d * Y.transpose).rank := by
              rw [hD, Matrix.rank_one, Fintype.card_fin]
        _ ≤ (X * Matrix.diagonal d).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (Matrix.diagonal d).rank := Matrix.rank_mul_le_right _ _
        _ = _ := Matrix.rank_diagonal d
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := {v // d v ≠ 0})
      (by simpa using hrank)
    refine ⟨e.trans (Function.Embedding.subtype _), ?_⟩
    intro a b hadj
    have ha : P (e a).1 := by
      by_contra h; exact (e a).2 (by simp [d, h])
    have hb : P (e b).1 := by
      by_contra h; exact (e b).2 (by simp [d, h])
    obtain ⟨⟨p, hp⟩, _⟩ := ha
    obtain ⟨_, ⟨q, hq⟩⟩ := hb
    exact mul_ne_zero hp hq (hedge _ _ hadj p q)
  · rintro ⟨f, hf⟩
    refine ⟨Matrix.of fun a v => if f a = v then (1:ℂ) else 0,
      Matrix.of fun a v => if f a = v then (1:ℂ) else 0, ?_, none, ?_⟩
    · intro k
      rcases k with _ | ⟨i, j⟩
      · refine ⟨1, ?_⟩
        rw [one_smul]
        exact OMA.Helper.sel f
      · by_cases hij : G.Adj i j
        · refine ⟨0, ?_⟩
          simp only [OMA.S_mo_486106.graphSlice, hij, if_true, zero_smul]
          ext p q
          rw [OMA.Helper.entry]
          simp only [Matrix.of_apply, Matrix.zero_apply]
          by_cases h1 : f p = i
          · by_cases h2 : f q = j
            · exact absurd (h1 ▸ h2 ▸ hij) (hf p q)
            · simp [h2]
          · simp [h1]
        · refine ⟨1, ?_⟩
          simp only [OMA.S_mo_486106.graphSlice, hij, if_false, one_smul]
          exact OMA.Helper.sel f
    · exact OMA.Helper.sel f
  · intro k
    have : NeZero n := ⟨by omega⟩
    rcases k with _ | ⟨i, j⟩
    · simp [OMA.S_mo_486106.graphSlice]
    · by_cases hij : G.Adj i j
      · simp only [OMA.S_mo_486106.graphSlice, hij, if_true]
        intro h
        have := congrFun (congrFun h i) j
        simp at this
      · simp [OMA.S_mo_486106.graphSlice, hij]
  · intro k a b
    rcases k with _ | ⟨i, j⟩
    · simp [OMA.S_mo_486106.graphSlice, OMA.S_mo_486106.graphBit, Matrix.one_apply]
    · by_cases hij : G.Adj i j
      · simp [OMA.S_mo_486106.graphSlice, OMA.S_mo_486106.graphBit, hij, Matrix.single_apply]
      · simp [OMA.S_mo_486106.graphSlice, OMA.S_mo_486106.graphBit, hij, Matrix.one_apply]
  · rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    ring
