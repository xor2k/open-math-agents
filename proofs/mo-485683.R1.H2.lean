import OMAReductions.R_mo_485683_R1
import Mathlib

-- Credit: @longvvy

namespace OMA.P_mo_485683_R1_H2

open OMA.S_mo_485683 Filter Topology
open scoped ENNReal InnerProductSpace

private def powAut {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (e : A ≃⋆ₐ[ℂ] A) : ℕ → (A ≃⋆ₐ[ℂ] A)
  | 0 => StarAlgEquiv.refl ℂ A
  | n + 1 => (powAut e n).trans e

private lemma powAut_zero {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (e : A ≃⋆ₐ[ℂ] A) (x : A) : powAut e 0 x = x := rfl

private lemma powAut_succ {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (e : A ≃⋆ₐ[ℂ] A) (n : ℕ) (x : A) : powAut e (n + 1) x = e (powAut e n x) := rfl

private lemma powAut_one {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (e : A ≃⋆ₐ[ℂ] A) (x : A) : powAut e 1 x = e x := rfl

private lemma powAut_add {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (e : A ≃⋆ₐ[ℂ] A) (m n : ℕ) (x : A) :
    powAut e (m + n) x = powAut e m (powAut e n x) := by
  induction m with
  | zero => simp [powAut_zero]
  | succ m ih =>
    rw [Nat.succ_add, powAut_succ, powAut_succ, ih]

private lemma powAut_mul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (e : A ≃⋆ₐ[ℂ] A) (m n : ℕ) (x : A) :
    powAut (powAut e n) m x = powAut e (m * n) x := by
  induction m with
  | zero => simp [powAut_zero]
  | succ m ih =>
    rw [Nat.succ_mul, powAut_succ, ih, add_comm (m * n) n, powAut_add]

private lemma powAut_comp_of_comm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (e f : A ≃⋆ₐ[ℂ] A) (hcomm : ∀ x, e (f x) = f (e x)) (m : ℕ) (x : A) :
    powAut (f.trans e) m x = powAut e m (powAut f m x) := by
  have hcomm_pow : ∀ k y, f (powAut e k y) = powAut e k (f y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; simp only [powAut_succ, ← hcomm, ih]
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [powAut_succ, StarAlgEquiv.trans_apply]
    rw [ih, hcomm_pow]

private lemma powAut_local_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {δ : ℝ} (_hδ : 0 < δ) (b : ℝ → (A ≃⋆ₐ[ℂ] A))
    (hb0 : ∀ x, b 0 x = x)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ x, b (s + t) x = b s (b t x))
    (u : ℝ) (k : ℕ) (hk : (k : ℝ) * |u| < δ) (x : A) :
    powAut (b u) k x = b ((k : ℝ) * u) x := by
  induction k with
  | zero => simp [powAut_zero, hb0]
  | succ k ih =>
    have hku : (k : ℝ) * |u| < δ := by
      have : ((k : ℝ) + 1) * |u| < δ := by exact_mod_cast hk
      nlinarith [abs_nonneg u]
    have hu : |u| < δ := by
      have : ((k : ℝ) + 1) * |u| < δ := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [abs_nonneg u]
    have hku_abs : |(k : ℝ) * u| < δ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      exact hku
    have hsum_abs : |u + (k : ℝ) * u| < δ := by
      have heq : u + (k : ℝ) * u = ((k + 1 : ℕ) : ℝ) * u := by push_cast; ring
      rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k + 1))]
      exact hk
    rw [powAut_succ, ih hku]
    have heq : ((k + 1 : ℕ) : ℝ) * u = u + (k : ℝ) * u := by push_cast; ring
    rw [heq, hbadd u ((k : ℝ) * u) hu hku_abs hsum_abs]

private noncomputable def extendSteps (δ t : ℝ) : ℕ :=
  Nat.floor (|t| / (δ / 2)) + 1

private noncomputable def extendAut {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (δ : ℝ) (b : ℝ → (A ≃⋆ₐ[ℂ] A)) (t : ℝ) : A ≃⋆ₐ[ℂ] A :=
  powAut (b (t / (extendSteps δ t : ℝ))) (extendSteps δ t)

private lemma extendSteps_pos (δ t : ℝ) : 0 < extendSteps δ t := Nat.succ_pos _

private lemma extendSteps_div_lt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |t / (extendSteps δ t : ℝ)| < δ := by
  have hpos : (0 : ℝ) < (extendSteps δ t : ℝ) := Nat.cast_pos.mpr (extendSteps_pos δ t)
  rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have hfl : |t| / (δ / 2) < (extendSteps δ t : ℝ) := by
    simpa [extendSteps] using Nat.lt_floor_add_one (|t| / (δ / 2))
  have hmul : |t| < (extendSteps δ t : ℝ) * (δ / 2) := (div_lt_iff₀ (by linarith)).mp hfl
  nlinarith

private lemma extendAut_eq_pow {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {δ : ℝ} (hδ : 0 < δ) (b : ℝ → (A ≃⋆ₐ[ℂ] A))
    (hb0 : ∀ x, b 0 x = x)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ x, b (s + t) x = b s (b t x))
    (t : ℝ) (m : ℕ) (hm : 0 < m) (htm : |t / (m : ℝ)| < δ) (x : A) :
    powAut (b (t / (m : ℝ))) m x = extendAut δ b t x := by
  set n := extendSteps δ t
  have hn : 0 < n := extendSteps_pos δ t
  have htn : |t / (n : ℝ)| < δ := extendSteps_div_lt hδ t
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_n : (n : ℝ) * |t / ((m * n : ℕ) : ℝ)| < δ := by
    have heq : (n : ℝ) * |t / ((m * n : ℕ) : ℝ)| = |t / (m : ℝ)| := by
      rw [Nat.cast_mul, abs_div, abs_div, abs_of_pos (mul_pos hmpos hnpos), abs_of_pos hmpos]
      field_simp [hmpos.ne', hnpos.ne']
    rwa [heq]
  have hmn_m : (m : ℝ) * |t / ((m * n : ℕ) : ℝ)| < δ := by
    have heq : (m : ℝ) * |t / ((m * n : ℕ) : ℝ)| = |t / (n : ℝ)| := by
      rw [Nat.cast_mul, abs_div, abs_div, abs_of_pos (mul_pos hmpos hnpos), abs_of_pos hnpos]
      field_simp [hmpos.ne', hnpos.ne']
    rwa [heq]
  have h1 : b (t / (m : ℝ)) = powAut (b (t / ((m * n : ℕ) : ℝ))) n := by
    ext X
    rw [powAut_local_eq hδ b hb0 hbadd _ n hmn_n]
    congr 1
    rw [Nat.cast_mul]
    field_simp [hmpos.ne', hnpos.ne']
  have h2 : b (t / (n : ℝ)) = powAut (b (t / ((m * n : ℕ) : ℝ))) m := by
    ext X
    rw [powAut_local_eq hδ b hb0 hbadd _ m hmn_m]
    congr 1
    rw [Nat.cast_mul]
    field_simp [hmpos.ne', hnpos.ne']
  change powAut (b (t / (m : ℝ))) m x = powAut (b (t / (n : ℝ))) n x
  rw [h1, h2, powAut_mul, powAut_mul, Nat.mul_comm]

private lemma extendAut_local {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {δ : ℝ} (hδ : 0 < δ) (b : ℝ → (A ≃⋆ₐ[ℂ] A))
    (hb0 : ∀ x, b 0 x = x)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ x, b (s + t) x = b s (b t x))
    (t : ℝ) (ht : |t| < δ) (x : A) :
    extendAut δ b t x = b t x := by
  have h := extendAut_eq_pow hδ b hb0 hbadd t 1 (by decide) (by simpa using ht) x
  simpa [powAut_one] using h.symm

private lemma extendAut_zero {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {δ : ℝ} (hδ : 0 < δ) (b : ℝ → (A ≃⋆ₐ[ℂ] A))
    (hb0 : ∀ x, b 0 x = x)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ x, b (s + t) x = b s (b t x))
    (x : A) :
    extendAut δ b 0 x = x := by
  rw [extendAut_local hδ b hb0 hbadd 0 (by simpa using hδ) x, hb0 x]

private lemma extendAut_add {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {δ : ℝ} (hδ : 0 < δ) (b : ℝ → (A ≃⋆ₐ[ℂ] A))
    (hb0 : ∀ x, b 0 x = x)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ x, b (s + t) x = b s (b t x))
    (s t : ℝ) (x : A) :
    extendAut δ b (s + t) x = extendAut δ b s (extendAut δ b t x) := by
  let m : ℕ := Nat.floor ((|s| + |t|) / (δ / 2)) + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfl : (|s| + |t|) / (δ / 2) < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one ((|s| + |t|) / (δ / 2))
  have hsum_lt : |s| + |t| < (m : ℝ) * (δ / 2) := (div_lt_iff₀ (by linarith)).mp hfl
  have hs_lt : |s / (m : ℝ)| < δ / 2 := by
    rw [abs_div, abs_of_pos hmpos, div_lt_iff₀ hmpos]
    nlinarith [abs_nonneg t]
  have ht_lt : |t / (m : ℝ)| < δ / 2 := by
    rw [abs_div, abs_of_pos hmpos, div_lt_iff₀ hmpos]
    nlinarith [abs_nonneg s]
  have hst_lt : |(s + t) / (m : ℝ)| < δ := by
    rw [add_div]
    calc
      |s / (m : ℝ) + t / (m : ℝ)| ≤ |s / (m : ℝ)| + |t / (m : ℝ)| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := by ring
  have hstep_eq : b ((s + t) / (m : ℝ)) = (b (t / (m : ℝ))).trans (b (s / (m : ℝ))) := by
    ext X
    simp only [StarAlgEquiv.trans_apply]
    rw [add_div, hbadd (s / (m : ℝ)) (t / (m : ℝ)) (by linarith) (by linarith) (by rwa [← add_div])]
  have hcomm : ∀ X, b (s / (m : ℝ)) (b (t / (m : ℝ)) X) = b (t / (m : ℝ)) (b (s / (m : ℝ)) X) := by
    intro X
    rw [← hbadd (s / (m : ℝ)) (t / (m : ℝ)) (by linarith) (by linarith) (by rwa [← add_div]),
      add_comm (s / (m : ℝ)),
      hbadd (t / (m : ℝ)) (s / (m : ℝ)) (by linarith) (by linarith)
        (by rw [add_comm, ← add_div]; exact hst_lt)]
  rw [← extendAut_eq_pow hδ b hb0 hbadd (s + t) m hm hst_lt x,
    ← extendAut_eq_pow hδ b hb0 hbadd s m hm (by linarith),
    ← extendAut_eq_pow hδ b hb0 hbadd t m hm (by linarith),
    hstep_eq, powAut_comp_of_comm _ _ hcomm m x]

private lemma powAut_scalesTrace {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (hpos : ∀ (e : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (T : N.toStarSubalgebra),
      (T : Op G ℕ).IsPositive → (e T : Op G ℕ).IsPositive)
    (e : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) {r : ℝ} (hr : 0 ≤ r)
    (hscale : ScalesTrace e r) (m : ℕ) :
    ScalesTrace (powAut e m) (r ^ m) := by
  induction m with
  | zero =>
    intro T _
    simp [powAut_zero]
  | succ m ih =>
    intro T hT
    rw [powAut_succ]
    have hpos_m : (powAut e m T : Op G ℕ).IsPositive := hpos (powAut e m) T hT
    rw [hscale (powAut e m T) hpos_m, ih T hT, pow_succ', ENNReal.ofReal_mul hr, mul_assoc]

private lemma lp_approx_basis {G : Type} (ξ : H G ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (G × ℕ),
      ‖ξ - ∑ v ∈ F, (ξ v) • basisVector v‖ < ε := by
  classical
  have hsum : Summable (fun v : G × ℕ => ‖ξ v‖ ^ 2) := by
    have h := lp.memℓp ξ
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h
    simpa [Real.rpow_two] using h
  have htsum : Tendsto (fun s : Finset (G × ℕ) => ∑ v ∈ s, ‖ξ v‖ ^ 2) atTop
      (nhds (∑' v : G × ℕ, ‖ξ v‖ ^ 2)) := hsum.hasSum
  rw [Metric.tendsto_atTop] at htsum
  obtain ⟨F₀, hF₀⟩ := htsum (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨F₀, ?_⟩
  let η : H G ℕ := ξ - ∑ v ∈ F₀, (ξ v) • basisVector v
  have hη_apply : ∀ v : G × ℕ, η v = if v ∈ F₀ then 0 else ξ v := by
    intro v
    simp only [η, lp.coeFn_sub, Pi.sub_apply]
    have hfin : (∑ w ∈ F₀, (ξ w) • basisVector w) v = if v ∈ F₀ then ξ v else 0 := by
      have h1 : ∀ (s : Finset (G × ℕ)),
          (∑ w ∈ s, (ξ w) • basisVector w) v = ∑ w ∈ s, ((ξ w) • basisVector w) v := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
      rw [h1]
      have hterm : ∀ w : G × ℕ, ((ξ w) • basisVector w) v = if w = v then ξ w else 0 := by
        intro w
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVector]
        by_cases hwv : w = v
        · subst hwv; simp [lp.single_apply]
        · simp [lp.single_apply, Ne.symm hwv, hwv]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq']
    rw [hfin]
    split_ifs <;> simp
  have hnorm_sq : ‖η‖ ^ 2 = ∑' v : G × ℕ, ‖η v‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) η
    simpa [Real.rpow_two] using h
  have hsum_η : Summable (fun v : G × ℕ => ‖η v‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun v => ?_) hsum
    rw [hη_apply v]
    split_ifs
    · simp
    · exact le_rfl
  have hsplit : (∑' v : G × ℕ, ‖ξ v‖ ^ 2) =
      (∑ v ∈ F₀, ‖ξ v‖ ^ 2) + (∑' v : G × ℕ, ‖η v‖ ^ 2) := by
    have hadd : ∀ v : G × ℕ,
        ‖ξ v‖ ^ 2 = (if v ∈ F₀ then ‖ξ v‖ ^ 2 else 0) + ‖η v‖ ^ 2 := by
      intro v
      rw [hη_apply v]
      split_ifs <;> simp
    have hsum_fin : Summable (fun v : G × ℕ => if v ∈ F₀ then ‖ξ v‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := F₀) (fun v hv => if_neg hv)
    have htsum_fin : (∑' v : G × ℕ, if v ∈ F₀ then ‖ξ v‖ ^ 2 else 0) = ∑ v ∈ F₀, ‖ξ v‖ ^ 2 :=
      tsum_eq_sum (s := F₀) (fun v hv => if_neg hv) |> fun h => by
        rw [h]; exact Finset.sum_congr rfl fun v hv => if_pos hv
    rw [← htsum_fin, ← hsum_fin.tsum_add hsum_η]
    exact tsum_congr hadd
  have hdist := hF₀ F₀ le_rfl
  rw [Real.dist_eq, abs_of_nonpos] at hdist
  · have hlt : ‖η‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg η]
  · have hnn : 0 ≤ ∑' v : G × ℕ, ‖η v‖ ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
    linarith

private lemma wot_tendsto_zero {G : Type} (N : VonNeumannAlgebra (H G ℕ))
    (a : ℝ → (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra))
    (hnorm : ∀ t (T : N.toStarSubalgebra), ‖(a t T : Op G ℕ)‖ ≤ ‖(T : Op G ℕ)‖)
    (hbasis : ∀ (T : N.toStarSubalgebra) (v w : G × ℕ),
      Tendsto (fun t => ⟪basisVector v, (a t T : Op G ℕ) (basisVector w)⟫_ℂ)
        (nhds 0) (nhds ⟪basisVector v, (T : Op G ℕ) (basisVector w)⟫_ℂ))
    (T : N.toStarSubalgebra) (η ξ : H G ℕ) :
    Tendsto (fun t => ⟪η, (a t T : Op G ℕ) ξ⟫_ℂ)
      (nhds 0) (nhds ⟪η, (T : Op G ℕ) ξ⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖(T : Op G ℕ)‖ + 1
  have hMpos : 0 < M := by positivity
  have hδ₁ : 0 < ε / (6 * M * (‖ξ‖ + 1)) := by positivity
  obtain ⟨F₁, hF₁⟩ := lp_approx_basis η hδ₁
  let η₀ : H G ℕ := ∑ v ∈ F₁, (η v) • basisVector v
  have hδ₂ : 0 < ε / (6 * M * (‖η₀‖ + 1)) := by positivity
  obtain ⟨F₂, hF₂⟩ := lp_approx_basis ξ hδ₂
  let ξ₀ : H G ℕ := ∑ w ∈ F₂, (ξ w) • basisVector w
  have hfin : Tendsto (fun t => ⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ)
      (nhds 0) (nhds ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ) := by
    have hrew : ∀ (S : Op G ℕ),
        ⟪η₀, S ξ₀⟫_ℂ = ∑ v ∈ F₁, ∑ w ∈ F₂,
          (starRingEnd ℂ (η v) * ξ w) * ⟪basisVector v, S (basisVector w)⟫_ℂ := by
      intro S
      simp only [η₀, ξ₀, map_sum, sum_inner, inner_sum, map_smul, inner_smul_left,
        inner_smul_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    simp_rw [hrew]
    refine tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun w _ => ?_
    exact (hbasis T v w).const_mul _
  rw [Metric.tendsto_nhds] at hfin
  filter_upwards [hfin (ε / 3) (by linarith)] with t ht
  have hbound : ∀ (S : Op G ℕ), ‖S‖ ≤ ‖(T : Op G ℕ)‖ →
      ‖⟪η, S ξ⟫_ℂ - ⟪η₀, S ξ₀⟫_ℂ‖ < ε / 3 := by
    intro S hS
    have hsplit : ⟪η, S ξ⟫_ℂ - ⟪η₀, S ξ₀⟫_ℂ =
        ⟪η - η₀, S ξ⟫_ℂ + ⟪η₀, S (ξ - ξ₀)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring
    rw [hsplit]
    have h1 : ‖⟪η - η₀, S ξ⟫_ℂ‖ ≤ ‖η - η₀‖ * (‖S‖ * ‖ξ‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (S.le_opNorm ξ) (norm_nonneg _))
    have h2 : ‖⟪η₀, S (ξ - ξ₀)⟫_ℂ‖ ≤ ‖η₀‖ * (‖S‖ * ‖ξ - ξ₀‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _))
    have h1' : ‖η - η₀‖ * (‖S‖ * ‖ξ‖) < ε / 6 := by
      have hS' : ‖S‖ ≤ M := hS.trans (by linarith)
      have hprod : ‖S‖ * ‖ξ‖ < M * (‖ξ‖ + 1) := by nlinarith [norm_nonneg S, norm_nonneg ξ]
      have hmul : ‖η - η₀‖ * (‖S‖ * ‖ξ‖) < (ε / (6 * M * (‖ξ‖ + 1))) * (M * (‖ξ‖ + 1)) := by
        have hnn : 0 ≤ ‖S‖ * ‖ξ‖ := by positivity
        nlinarith [norm_nonneg (η - η₀)]
      have hcalc : (ε / (6 * M * (‖ξ‖ + 1))) * (M * (‖ξ‖ + 1)) = ε / 6 := by
        field_simp [hMpos.ne', (by positivity : (0 : ℝ) < ‖ξ‖ + 1).ne']
      linarith
    have h2' : ‖η₀‖ * (‖S‖ * ‖ξ - ξ₀‖) < ε / 6 := by
      have hS' : ‖S‖ ≤ M := hS.trans (by linarith)
      have hprod : ‖η₀‖ * ‖S‖ < M * (‖η₀‖ + 1) := by nlinarith [norm_nonneg S, norm_nonneg η₀]
      have hmul : ‖η₀‖ * (‖S‖ * ‖ξ - ξ₀‖) < (M * (‖η₀‖ + 1)) * (ε / (6 * M * (‖η₀‖ + 1))) := by
        have hnn : 0 ≤ ‖η₀‖ * ‖S‖ := by positivity
        nlinarith [norm_nonneg (ξ - ξ₀)]
      have hcalc : (M * (‖η₀‖ + 1)) * (ε / (6 * M * (‖η₀‖ + 1))) = ε / 6 := by
        field_simp [hMpos.ne', (by positivity : (0 : ℝ) < ‖η₀‖ + 1).ne']
      linarith
    calc
      ‖⟪η - η₀, S ξ⟫_ℂ + ⟪η₀, S (ξ - ξ₀)⟫_ℂ‖
        ≤ ‖⟪η - η₀, S ξ⟫_ℂ‖ + ‖⟪η₀, S (ξ - ξ₀)⟫_ℂ‖ := norm_add_le _ _
      _ < ε / 6 + ε / 6 := by linarith
      _ = ε / 3 := by ring
  have hA := hbound (a t T : Op G ℕ) (hnorm t T)
  have hB := hbound (T : Op G ℕ) le_rfl
  rw [dist_eq_norm] at ht ⊢
  have htri : ⟪η, (a t T : Op G ℕ) ξ⟫_ℂ - ⟪η, (T : Op G ℕ) ξ⟫_ℂ =
      (⟪η, (a t T : Op G ℕ) ξ⟫_ℂ - ⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ) +
      (⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ - ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ) -
      (⟪η, (T : Op G ℕ) ξ⟫_ℂ - ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ) := by ring
  rw [htri]
  calc
    ‖(⟪η, (a t T : Op G ℕ) ξ⟫_ℂ - ⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ) +
        (⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ - ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ) -
        (⟪η, (T : Op G ℕ) ξ⟫_ℂ - ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ)‖
      ≤ ‖(⟪η, (a t T : Op G ℕ) ξ⟫_ℂ - ⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ) +
          (⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ - ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ)‖ +
        ‖⟪η, (T : Op G ℕ) ξ⟫_ℂ - ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖⟪η, (a t T : Op G ℕ) ξ⟫_ℂ - ⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ‖ +
        ‖⟪η₀, (a t T : Op G ℕ) ξ₀⟫_ℂ - ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ‖ +
        ‖⟪η, (T : Op G ℕ) ξ⟫_ℂ - ⟪η₀, (T : Op G ℕ) ξ₀⟫_ℂ‖ := by
          gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma sot_continuousAt_zero_gen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (N : VonNeumannAlgebra E)
    (a : ℝ → (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra))
    (hwot : ∀ (T : N.toStarSubalgebra) (η ξ : E),
      Tendsto (fun t => ⟪η, (a t T : E →L[ℂ] E) ξ⟫_ℂ)
        (nhds 0) (nhds ⟪η, (T : E →L[ℂ] E) ξ⟫_ℂ))
    (T : N.toStarSubalgebra) (ξ : E) :
    Tendsto (fun t => (a t T : E →L[ℂ] E) ξ) (nhds 0) (nhds ((T : E →L[ℂ] E) ξ)) := by
  have h1 := hwot (star T * T) ξ ξ
  have h2 := hwot T ((T : E →L[ℂ] E) ξ) ξ
  have hsq : ∀ t : ℝ,
      ‖(a t T : E →L[ℂ] E) ξ - (T : E →L[ℂ] E) ξ‖ ^ 2 =
        (⟪ξ, (a t (star T * T) : E →L[ℂ] E) ξ⟫_ℂ).re -
        2 * (⟪(T : E →L[ℂ] E) ξ, (a t T : E →L[ℂ] E) ξ⟫_ℂ).re +
        ‖(T : E →L[ℂ] E) ξ‖ ^ 2 := by
    intro t
    have hsub := norm_sub_sq (𝕜 := ℂ) ((a t T : E →L[ℂ] E) ξ) ((T : E →L[ℂ] E) ξ)
    have hsymm : (⟪(a t T : E →L[ℂ] E) ξ, (T : E →L[ℂ] E) ξ⟫_ℂ).re =
        (⟪(T : E →L[ℂ] E) ξ, (a t T : E →L[ℂ] E) ξ⟫_ℂ).re := by
      have h := congrArg Complex.re (inner_conj_symm ((T : E →L[ℂ] E) ξ) ((a t T : E →L[ℂ] E) ξ))
      rw [Complex.conj_re] at h
      exact h
    have hnorm_at : ‖(a t T : E →L[ℂ] E) ξ‖ ^ 2 =
        (⟪ξ, (a t (star T * T) : E →L[ℂ] E) ξ⟫_ℂ).re := by
      have hself : ‖(a t T : E →L[ℂ] E) ξ‖ ^ 2 =
          (⟪(a t T : E →L[ℂ] E) ξ, (a t T : E →L[ℂ] E) ξ⟫_ℂ).re := by
        simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) ((a t T : E →L[ℂ] E) ξ)).symm
      rw [hself]
      congr 1
      have hadj : ⟪(a t T : E →L[ℂ] E) ξ, (a t T : E →L[ℂ] E) ξ⟫_ℂ =
          ⟪ξ, (ContinuousLinearMap.adjoint (a t T : E →L[ℂ] E)) ((a t T : E →L[ℂ] E) ξ)⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [hadj]
      congr 1
      have hmul : (a t (star T * T) : E →L[ℂ] E) =
          ContinuousLinearMap.adjoint (a t T : E →L[ℂ] E) * (a t T : E →L[ℂ] E) := by
        have hm1 : a t (star T * T) = a t (star T) * a t T := map_mul (a t) (star T) T
        have hm2 : a t (star T) = star (a t T) := map_star (a t) T
        rw [hm1, hm2]
        rfl
      rw [hmul]
      rfl
    simp only [RCLike.re_to_complex] at hsub
    rw [hnorm_at, hsymm] at hsub
    linarith
  have hlim_sq : Tendsto (fun t => ‖(a t T : E →L[ℂ] E) ξ - (T : E →L[ℂ] E) ξ‖ ^ 2) (nhds 0) (nhds 0) := by
    simp_rw [hsq]
    have h1r : Tendsto (fun t => (⟪ξ, (a t (star T * T) : E →L[ℂ] E) ξ⟫_ℂ).re)
        (nhds 0) (nhds (⟪ξ, ((star T * T : N.toStarSubalgebra) : E →L[ℂ] E) ξ⟫_ℂ).re) :=
      (Complex.continuous_re.continuousAt.tendsto).comp h1
    have h2r : Tendsto (fun t => (⟪(T : E →L[ℂ] E) ξ, (a t T : E →L[ℂ] E) ξ⟫_ℂ).re)
        (nhds 0) (nhds (⟪(T : E →L[ℂ] E) ξ, (T : E →L[ℂ] E) ξ⟫_ℂ).re) :=
      (Complex.continuous_re.continuousAt.tendsto).comp h2
    have hval1 : (⟪ξ, ((star T * T : N.toStarSubalgebra) : E →L[ℂ] E) ξ⟫_ℂ).re = ‖(T : E →L[ℂ] E) ξ‖ ^ 2 := by
      have hmul : ((star T * T : N.toStarSubalgebra) : E →L[ℂ] E) ξ =
          ContinuousLinearMap.adjoint (T : E →L[ℂ] E) ((T : E →L[ℂ] E) ξ) := rfl
      rw [hmul, ContinuousLinearMap.adjoint_inner_right]
      simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) ((T : E →L[ℂ] E) ξ))
    have hval2 : (⟪(T : E →L[ℂ] E) ξ, (T : E →L[ℂ] E) ξ⟫_ℂ).re = ‖(T : E →L[ℂ] E) ξ‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) ((T : E →L[ℂ] E) ξ))
    rw [hval1] at h1r
    rw [hval2] at h2r
    have hcomb := (h1r.sub (h2r.const_mul 2)).add (tendsto_const_nhds (x := ‖(T : E →L[ℂ] E) ξ‖ ^ 2))
    have hzero : ‖(T : E →L[ℂ] E) ξ‖ ^ 2 - 2 * ‖(T : E →L[ℂ] E) ξ‖ ^ 2 + ‖(T : E →L[ℂ] E) ξ‖ ^ 2 = 0 := by ring
    rwa [hzero] at hcomb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hlim_sq
  have heq : ((fun x : ℝ => Real.sqrt x) ∘ fun t => ‖(a t T : E →L[ℂ] E) ξ - (T : E →L[ℂ] E) ξ‖ ^ 2) =
      fun t => ‖(a t T : E →L[ℂ] E) ξ - (T : E →L[ℂ] E) ξ‖ := by
    ext t
    simp [Real.sqrt_sq (norm_nonneg _)]
  rw [heq] at hsqrt
  simpa using hsqrt

private lemma main_h2 : OMA.R_mo_485683_R1.H2 := by
  intro G _ N hposnorm δ hδ b hb0 hbadd hbscale hbwot
  let a : ℝ → (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) := extendAut δ b
  have ha0 : ∀ T, a 0 T = T := extendAut_zero hδ b hb0 hbadd
  have ha_add : ∀ s t T, a (s + t) T = a s (a t T) := extendAut_add hδ b hb0 hbadd
  have ha_scale : ∀ t, ScalesTrace (a t) (Real.exp t) := by
    intro t
    have hsc := powAut_scalesTrace N (fun e X => (hposnorm e X).1)
      (b (t / (extendSteps δ t : ℝ))) (Real.exp_pos _).le
      (hbscale (t / (extendSteps δ t : ℝ)) (extendSteps_div_lt hδ t)) (extendSteps δ t)
    have hexp : Real.exp (t / (extendSteps δ t : ℝ)) ^ (extendSteps δ t) = Real.exp t := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hpos : (extendSteps δ t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (extendSteps_pos δ t)).ne'
      field_simp [hpos]
    rwa [hexp] at hsc
  have ha_wot : ∀ (T : N.toStarSubalgebra) (v w : G × ℕ),
      Filter.Tendsto (fun t => ⟪basisVector v, (a t T : Op G ℕ) (basisVector w)⟫_ℂ)
        (nhds 0) (nhds ⟪basisVector v, (T : Op G ℕ) (basisVector w)⟫_ℂ) := by
    intro T v w
    refine Filter.Tendsto.congr' ?_ (hbwot T v w)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [extendAut_local hδ b hb0 hbadd t ht T]
  refine ⟨a, ha0, ha_add, ha_scale, fun T ξ => ?_⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  have h0 := sot_continuousAt_zero_gen N a
    (fun X η' ξ' => wot_tendsto_zero N a (fun t Y => (hposnorm (a t) Y).2) ha_wot X η' ξ') (a t₀ T) ξ
  have hshift : Filter.Tendsto (fun t : ℝ => t - t₀) (nhds t₀) (nhds 0) := by
    simpa using ((continuous_sub_right t₀).continuousAt (x := t₀)).tendsto
  have hcomp := h0.comp hshift
  refine hcomp.congr fun t => ?_
  simp only [Function.comp_def]
  have heq : (t - t₀) + t₀ = t := sub_add_cancel t t₀
  rw [← ha_add (t - t₀) t₀ T, heq]

end OMA.P_mo_485683_R1_H2

theorem OMA.solution : OMA.R_mo_485683_R1.H2 := OMA.P_mo_485683_R1_H2.main_h2
