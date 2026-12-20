import OMAStatements.S_mo_445349

namespace OMA_Helpers
open OMA.S_mo_445349

lemma sigma_const (n k : ℕ) (t : ℝ) : sigma k (fun _ : Fin n => t) = (n.choose k) * t^k := by
  unfold sigma
  rw [Finset.sum_congr rfl (fun s hs => by rw [Finset.prod_const, (Finset.mem_powersetCard.1 hs).2])]
  simp [Finset.card_powersetCard]

lemma const_mem_gamma (n k : ℕ) (hk : k ≤ n) (t : ℝ) (ht : 0 < t) :
    (fun _ : Fin n => t) ∈ gamma n k := by
  unfold gamma
  have hs : IsPreconnected ((fun s : ℝ => fun _ : Fin n => s) '' Set.Ioi 0) :=
    isPreconnected_Ioi.image _ (by fun_prop : Continuous fun s : ℝ => fun _ : Fin n => s).continuousOn
  refine hs.subset_connectedComponentIn ⟨1, by norm_num, rfl⟩ ?_ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  show 0 < sigma k _
  rw [sigma_const]
  have : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  exact mul_pos this (pow_pos hs _)

lemma schouten_const (n : ℕ) (c : ℝ) (p : Sphere n) (a b : Tangent p) :
    schouten (fun _ => c) p a b = inner ℝ a b / 2 := by
  have hd : fderiv ℝ (fun _ : Ambient n => c) = fun _ => 0 :=
    funext fun y => fderiv_const_apply c
  have hd2 : fderiv ℝ (fun _ : Ambient n => (0 : Ambient n →L[ℝ] ℝ)) = fun _ => 0 :=
    funext fun y => fderiv_const_apply _
  have hn : ‖(fderiv ℝ (fun _ : Ambient n => c) p).comp (Tangent p).subtypeL‖ = 0 := by
    rw [hd]; exact ContinuousLinearMap.opNorm_zero
  simp only [schouten]
  rw [hn]
  simp only [hd, hd2, ContinuousLinearMap.zero_apply]
  ring

lemma solves_const (n k : ℕ) (hk : k ≤ n) (c : ℝ) (hc : 0 < c) :
    Solves k (fun _ : Sphere n => sigma k (fun _ : Fin n => 1 / (2 * metricScale n c)))
      (fun _ => c) := by
  have hms : 0 < metricScale n c := Real.rpow_pos_of_pos hc _
  refine ⟨fun _ => hc, fun _ => c, contDiff_const, fun _ => rfl, fun p => ?_⟩
  have hp : (p : Ambient n) ≠ 0 := by
    intro h; have := p.2; rw [h] at this; simp at this
  haveI : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp⟩
  have hfin : Module.finrank ℝ (Tangent p) = n := by
    simpa using Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := n) hp
  refine ⟨(stdOrthonormalBasis ℝ (Tangent p)).reindex (finCongr hfin),
    fun _ => 1 / (2 * metricScale n c), fun i j => ?_,
    const_mem_gamma n k hk _ (by positivity), rfl⟩
  rw [schouten_const]
  field_simp

end OMA_Helpers

open OMA.S_mo_445349 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_445349.main := by
  intro n k hn hk2 hk μ ⟨G, hG⟩
  let x : Sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := (hG _ _ (solves_const n k hk 1 one_pos) x).2
  have h2 := (hG _ _ (solves_const n k hk 2 two_pos) x).2
  simp only [MeasureTheory.integral_mul_const] at h1 h2
  have m1 : metricScale n 1 = 1 := Real.one_rpow _
  have m2 : 1 < metricScale n 2 := by
    apply Real.one_lt_rpow (by norm_num)
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    apply div_pos (by norm_num) (by linarith)
  rw [m1, sigma_const] at h1
  rw [sigma_const] at h2
  set I := ∫ y, G x y ∂μ
  have hC : 0 < I * (n.choose k : ℝ) := by
    by_contra hneg
    push_neg at hneg
    have : I * (n.choose k : ℝ) * (1 / (2 * 1)) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    linarith
  have ht : (1 / (2 * metricScale n 2)) ^ k < (1 / (2 * 1 : ℝ)) ^ k := by
    apply pow_lt_pow_left₀ _ (by positivity) (by omega)
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith
  have := mul_lt_mul_of_pos_left ht hC
  nlinarith
