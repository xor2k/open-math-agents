import OMAStatements.S_mo_315993
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_315993

lemma obstr {V : Type} [AddCommGroup V] [Module ℝ V] (B : Form V) (x : V)
    (hx : B x x = -1) : obstructed B := by
  have hs : square B ((0, x, 0, 0) : Amp V) = -1 := by simp [square, hx]
  refine ⟨(0, x, 0, 0), rfl, ?_, hs, ?_⟩
  · intro h
    simp [transv] at h
    subst h
    simp at hx
  · intro H _ _ vac ann cre hv ha hadj heq
    rw [ha, map_zero, sub_zero, hs] at heq
    have h1 := hadj vac (cre vac)
    rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at h1
    have h2 : ((-1 : ℝ) : ℂ) = ((‖cre vac‖ ^ 2 : ℝ) : ℂ) := by
      push_cast at h1 ⊢
      linear_combination h1
    have := Complex.ofReal_injective h2
    nlinarith [sq_nonneg ‖cre vac‖]

lemma neg_exists {V : Type} [AddCommGroup V] [Module ℝ V] (B : Form V) (br : V → V → V)
    (hm : metric br B) (h e : V) (he : e ≠ 0) (hbe : br h e = e) : ∃ x, B x x = -1 := by
  obtain ⟨hsym, hnd, hinv⟩ := hm
  have hee : B e e = 0 := by
    have := hinv h e e
    rw [hbe] at this
    linarith
  have : ¬ ∀ y, B e y = 0 := fun hh => he (hnd e hh)
  push_neg at this
  obtain ⟨y, hy⟩ := this
  refine ⟨(-(1 + B y y) / (2 * B e y)) • e + y, ?_⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hee,
    hsym y e]
  field_simp
  ring

end OMA_Helpers

open OMA.S_mo_315993 in
theorem OMA.solution : type_of% @OMA.S_mo_315993.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W _ _ B
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ha hb
      simp only [physical] at ha hb
      subst ha hb
      simp only [transv, shift, Prod.mk.injEq]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨b1 - a1, by abel, h2, h3, by abel⟩
      · rintro ⟨s, h1, h2, h3, h4⟩
        exact ⟨h2, h3⟩
    · intro p
      exact ⟨(0, p.1, p.2, 0), rfl, rfl⟩
    · rintro ⟨a1, a2, a3, a4⟩ ha s
      simp only [physical] at ha
      subst ha
      refine ⟨rfl, ?_⟩
      simp [square, shift]
    · constructor
      · intro h x
        have := h (0, x, 0, 0) rfl
        simpa [square] using this
      · rintro h ⟨a1, a2, a3, a4⟩ ha
        simp only [physical] at ha
        subst ha
        simp only [square]
        linarith [h a2, h a3]
    · rintro br hm ⟨h, e, he, hbe⟩
      obtain ⟨x, hx⟩ := OMA_Helpers.neg_exists B br hm h e he hbe
      exact OMA_Helpers.obstr B x hx
    · intro f g hsep
      unfold causal
      have key : ∀ p q, q.1 - p.1 = ‖q.2 - p.2‖ ∨ p.1 - q.1 = ‖q.2 - p.2‖ →
          B (f p) (g q) = 0 := by
        intro p q hq
        by_cases hf : f p = 0
        · simp [hf]
        by_cases hg : g q = 0
        · simp [hg]
        have := hsep p q hf hg
        rcases hq with hq | hq
        · rw [← hq] at this
          linarith [le_abs_self (q.1 - p.1)]
        · rw [← hq] at this
          linarith [neg_abs_le (q.1 - p.1)]
      have : ∀ p : Event, ∀ z : Space,
          (B (f p) (g (p.1 + ‖z‖, p.2 + z)) - B (f p) (g (p.1 - ‖z‖, p.2 + z))) / ‖z‖ = 0 := by
        intro p z
        rw [key p (p.1 + ‖z‖, p.2 + z) (Or.inl (by simp)),
          key p (p.1 - ‖z‖, p.2 + z) (Or.inr (by simp))]
        simp
      simp_rw [this]
      simp
  · refine ⟨LinearMap.mk₂ ℝ (fun x y : Mat => (x*y).trace) (by intros; simp [add_mul])
      (by intros; simp) (by intros; simp [mul_add]) (by intros; simp), ?_, fun x y => rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp [Matrix.trace_mul_comm x y]
    · intro x hx
      have h1 := hx !![1,0;0,0]
      have h2 := hx !![0,1;0,0]
      have h3 := hx !![0,0;1,0]
      have h4 := hx !![0,0;0,1]
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] at h1 h2 h3 h4
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> assumption
    · intro h x y
      simp only [LinearMap.mk₂_apply, S_mo_315993.comm, sub_mul, mul_sub, Matrix.trace_sub,
        Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm h (x * y)]
      simp [Matrix.mul_assoc]
  · intro B hm
    obtain ⟨x, hx⟩ := OMA_Helpers.neg_exists B S_mo_315993.comm hm !![1,0;0,0] !![0,1;0,0]
      (by intro h; have := congrFun (congrFun h 0) 1; simp at this)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [S_mo_315993.comm, Matrix.mul_apply])
    exact OMA_Helpers.obstr B x hx
