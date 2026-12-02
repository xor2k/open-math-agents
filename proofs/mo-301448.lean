import OMAStatements.S_mo_301448
import Mathlib

namespace OMA.S_mo_301448.Aux

lemma arith (p c M m' : ℕ) (hp : 4 < p) (hM : M + 1 ≤ p) (hc1 : 1 ≤ c) (hc2 : c + 1 ≤ p)
    (hm1 : m' ≤ M) (hm2 : m' + M ≤ p) : c * M + (p - c) * m' + 2 * p ≤ p * p + 2 := by
  obtain ⟨e, rfl⟩ : ∃ e, p = c + e := ⟨p - c, by omega⟩
  rw [Nat.add_sub_cancel_left]
  zify at *
  rcases le_or_gt (2 * M) (c + e) with h | h
  · have : (c + e : ℤ) * M ≥ c * M + e * m' := by nlinarith
    nlinarith [sq_nonneg ((c + e : ℤ) - 2)]
  · have h3 : (e : ℤ) * m' ≤ e * ((c + e) - M) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [mul_nonneg (show (0:ℤ) ≤ (c + e) - 1 - c by linarith) (show (0:ℤ) ≤ 2 * M - (c + e) by linarith)]

lemma comb (p : ℕ) [Fact p.Prime] (hp : 4 < p) (w1 w2 : ZMod p → ℤ)
    (h1 : ∃ s t, w1 s ≠ w1 t) (h2 : ∃ s t, w2 s ≠ w2 t) :
    2 * p - 2 ≤ (Finset.univ.filter (fun st : ZMod p × ZMod p => w1 st.1 + w2 st.2 ≠ 0)).card := by
  classical
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  let b : ZMod p → ℕ := fun s => (Finset.univ.filter (fun t => w1 s + w2 t = 0)).card
  have hZ : (Finset.univ.filter (fun st : ZMod p × ZMod p => w1 st.1 + w2 st.2 = 0)).card = ∑ s, b s := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [b, Finset.card_filter]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p × ZMod p)))
    (fun st : ZMod p × ZMod p => w1 st.1 + w2 st.2 = 0)
  rw [Finset.card_univ, Fintype.card_prod, hcard] at hcompl
  have hcompl' : (Finset.univ.filter (fun st : ZMod p × ZMod p => w1 st.1 + w2 st.2 = 0)).card +
      (Finset.univ.filter (fun st : ZMod p × ZMod p => w1 st.1 + w2 st.2 ≠ 0)).card = p * p := hcompl
  have hb1 : ∀ s, b s + 1 ≤ p := by
    intro s
    by_contra hc
    have hbp : b s = Fintype.card (ZMod p) := by
      have := Finset.card_le_univ (Finset.univ.filter (fun t => w1 s + w2 t = 0))
      simp only [b] at *; omega
    have hall := Finset.eq_univ_of_card _ hbp
    obtain ⟨t0, t1, ht⟩ := h2
    have a0 : t0 ∈ Finset.univ.filter (fun t => w1 s + w2 t = 0) := by rw [hall]; simp
    have a1 : t1 ∈ Finset.univ.filter (fun t => w1 s + w2 t = 0) := by rw [hall]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at a0 a1
    exact ht (by linarith)
  have hb2 : ∀ s s', w1 s ≠ w1 s' → b s + b s' ≤ p := by
    intro s s' hne
    have hd : Disjoint (Finset.univ.filter (fun t => w1 s + w2 t = 0))
        (Finset.univ.filter (fun t => w1 s' + w2 t = 0)) := by
      rw [Finset.disjoint_filter]
      intro t _ h h'
      exact hne (by linarith)
    have := Finset.card_union_of_disjoint hd
    have h3 := Finset.card_le_univ (Finset.univ.filter (fun t => w1 s + w2 t = 0) ∪
        Finset.univ.filter (fun t => w1 s' + w2 t = 0))
    simp only [b]; omega
  have hb3 : ∀ s s', w1 s = w1 s' → b s = b s' := by
    intro s s' h
    simp only [b, h]
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ b ⟨0, Finset.mem_univ _⟩
  set M := b s0 with hMdef
  let C := Finset.univ.filter (fun s : ZMod p => w1 s = w1 s0)
  have hC1 : 1 ≤ C.card := Finset.card_pos.2 ⟨s0, by simp [C]⟩
  have hC2 : C.card + 1 ≤ p := by
    by_contra hc
    have hall : C = Finset.univ := Finset.eq_univ_of_card _ (by
      have := Finset.card_le_univ C; omega)
    obtain ⟨s, t, hst⟩ := h1
    have a0 : s ∈ C := by rw [hall]; simp
    have a1 : t ∈ C := by rw [hall]; simp
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at a0 a1
    exact hst (by rw [a0, a1])
  have hcompl2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p))) (fun s : ZMod p => w1 s = w1 s0)
  rw [Finset.card_univ, hcard] at hcompl2
  let m' := min M (p - M)
  have hsum : ∑ s, b s ≤ ∑ s, (if w1 s = w1 s0 then M else m') := by
    apply Finset.sum_le_sum
    intro s _
    by_cases h : w1 s = w1 s0
    · rw [if_pos h]; exact (hb3 s s0 h).le
    · rw [if_neg h]
      have := hs0 s (Finset.mem_univ _)
      have := hb2 s s0 h
      simp only [m', le_min_iff]; omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
  have key := arith p C.card M m' hp (hb1 s0) hC1 hC2 (min_le_left _ _) (by
    have := hb1 s0; simp only [m']; omega)
  have e0 : (Finset.univ.filter (fun x : ZMod p => w1 x = w1 s0)).card = C.card := rfl
  have e1 : (Finset.univ.filter (fun s : ZMod p => ¬ w1 s = w1 s0)).card = p - C.card := by omega
  rw [e0, e1] at hsum
  have hnz : (Finset.univ.filter (fun st : ZMod p × ZMod p => w1 st.1 + w2 st.2 ≠ 0)).card
      = p * p - ∑ s, b s := by omega
  rw [hnz]
  have := Nat.mul_comm
  omega

end OMA.S_mo_301448.Aux

open OMA.S_mo_301448 in
theorem OMA.solution : type_of% @OMA.S_mo_301448.main := by
  intro p _ hp d₁ d₂ hd w₁ w₂ h1 h2
  classical
  let φ : ZMod p × ZMod p → ZMod p × ZMod p := fun x => (lineIdx p d₁ x, lineIdx p d₂ x)
  have hinj : Function.Injective φ := by
    intro x y hxy
    simp only [φ, Prod.mk.injEq, lineIdx] at hxy
    obtain ⟨e1, e2⟩ := hxy
    have a1 : (d₁.1 * d₂.2 - d₁.2 * d₂.1) * (x.1 - y.1) = 0 := by linear_combination d₁.1 * e2 - d₂.1 * e1
    have a2 : (d₁.1 * d₂.2 - d₁.2 * d₂.1) * (x.2 - y.2) = 0 := by linear_combination d₁.2 * e2 - d₂.2 * e1
    rcases mul_eq_zero.1 a1 with h | h
    · exact absurd h hd
    rcases mul_eq_zero.1 a2 with h' | h'
    · exact absurd h' hd
    exact Prod.ext (sub_eq_zero.1 h) (sub_eq_zero.1 h')
  have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.1 hinj
  refine le_trans (Aux.comb p hp w₁ w₂ h1 h2) ?_
  apply Finset.card_le_card_of_surjOn φ
  intro st hst
  obtain ⟨x, hx⟩ := hsurj st
  refine ⟨x, ?_, hx⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hst ⊢
  have : φ x = st := hx
  simp only [φ] at this
  rw [← this] at hst
  exact hst
