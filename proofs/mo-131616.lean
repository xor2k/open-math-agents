import OMAStatements.S_mo_131616
import Mathlib

namespace MO131616
open OMA.S_mo_131616

lemma stationary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (hsym : ∀ i j, A i j = A j i) (hmin : ∀ z, energy A b y ≤ energy A b z) (i : Fin n) :
    (∑ j, A i j * Real.exp (y i) * Real.exp (y j)) = b i := by
  let e : Fin n → ℝ := Pi.single i 1
  have hd : HasDerivAt (fun s : ℝ => energy A b (y + s • e))
      ((∑ k, ∑ l, A k l * ((e k + e l) * Real.exp (y k + y l))) / 2 - ∑ k, b k * e k) 0 := by
    unfold energy
    refine HasDerivAt.sub (HasDerivAt.div_const ?_ 2) ?_
    · refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
      have h1 : HasDerivAt (fun s : ℝ => y k + s * e k + (y l + s * e l)) (e k + e l) 0 := by
        have := ((hasDerivAt_id (0:ℝ)).mul_const (e k)).const_add (y k)
        have h2 := ((hasDerivAt_id (0:ℝ)).mul_const (e l)).const_add (y l)
        simpa using this.fun_add h2
      have := (h1.exp).const_mul (A k l)
      simpa [Pi.add_apply, add_assoc, mul_assoc, mul_comm, mul_left_comm] using this
    · refine HasDerivAt.fun_sum fun k _ => ?_
      have := ((hasDerivAt_id (0:ℝ)).mul_const (e k)).const_add (y k)
      have := this.const_mul (b k)
      simpa using this
  have hloc : IsLocalMin (fun s : ℝ => energy A b (y + s • e)) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    simpa using hmin (y + s • e)
  have h0 := hloc.hasDerivAt_eq_zero hd
  have hb : ∑ k, b k * e k = b i := by simp [e, Pi.single_apply]
  have hA : ∑ k, ∑ l, A k l * ((e k + e l) * Real.exp (y k + y l)) =
      (∑ l, A i l * Real.exp (y i + y l)) + ∑ k, A k i * Real.exp (y k + y i) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp [e, Pi.single_apply]
    · simp [e, Pi.single_apply]
  have hB : ∑ k, A k i * Real.exp (y k + y i) = ∑ l, A i l * Real.exp (y i + y l) :=
    Finset.sum_congr rfl fun k _ => by rw [hsym, add_comm]
  rw [hb, hA, hB] at h0
  have : (∑ j, A i j * Real.exp (y i) * Real.exp (y j)) = ∑ l, A i l * Real.exp (y i + y l) :=
    Finset.sum_congr rfl fun j _ => by rw [Real.exp_add, mul_assoc]
  rw [this]; linarith


noncomputable def gg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  A i i / 2 * Real.exp (2 * t) - b i * t

lemma lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ) (hA : ∀ i j, 0 < A i j) :
    ∑ i, gg A b i (y i) ≤ energy A b y := by
  unfold energy gg
  have h1 : ∑ i, A i i * Real.exp (y i + y i) ≤ ∑ i, ∑ j, A i j * Real.exp (y i + y j) :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => A i j * Real.exp (y i + y j))
        (fun j _ => mul_nonneg (hA i j).le (Real.exp_pos _).le) (Finset.mem_univ i)
  have h2 : ∑ i, (A i i / 2 * Real.exp (2 * y i) - b i * y i) =
      (∑ i, A i i * Real.exp (y i + y i)) / 2 - ∑ i, b i * y i := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← two_mul]; ring
  rw [h2]
  linarith

lemma gg_tendsto {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (hA : ∀ i j, 0 < A i j)
    (hb : ∀ i, 0 < b i) (i : Fin n) :
    Filter.Tendsto (gg A b i) (Filter.cocompact ℝ) Filter.atTop := by
  rw [cocompact_eq_atBot_atTop]
  have hα : 0 < A i i / 2 := by have := hA i i; positivity
  refine Filter.Tendsto.sup ?_ ?_
  · refine Filter.tendsto_atTop_mono (f := fun t => -(b i) * t) (fun t => ?_) ?_
    · unfold gg
      have := (Real.exp_pos (2 * t)).le
      nlinarith [mul_nonneg hα.le this]
    · exact Filter.Tendsto.const_mul_atBot_of_neg (by linarith [hb i]) Filter.tendsto_id
  · have hp : Filter.Tendsto (fun t : ℝ => t * (2 * (A i i / 2) * t - b i)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_id.atTop_mul_atTop₀ ?_
      refine Filter.tendsto_atTop_add_const_right _ _ ?_
      exact Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
    refine Filter.tendsto_atTop_mono' _ ?_ hp
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    unfold gg
    have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * t)
    nlinarith [mul_le_mul_of_nonneg_left this hα.le]

end MO131616

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hsym hb
  have hex : ∃ y : Fin n → ℝ, ∀ z, OMA.S_mo_131616.energy A b y ≤ OMA.S_mo_131616.energy A b z := by
    have hcont : Continuous (OMA.S_mo_131616.energy A b) := by
      unfold OMA.S_mo_131616.energy; fun_prop
    have hgc : ∀ i, Continuous (MO131616.gg A b i) := fun i => by unfold MO131616.gg; fun_prop
    have hmin : ∀ i, ∃ x, ∀ t, MO131616.gg A b i x ≤ MO131616.gg A b i t := fun i =>
      (hgc i).exists_forall_le (MO131616.gg_tendsto A b hA hb i)
    choose x hx using hmin
    set E := OMA.S_mo_131616.energy A b 0
    set C := ∑ j, MO131616.gg A b j (x j)
    have hev : ∀ i, ∃ S : Set ℝ, IsCompact S ∧ ∀ t ∉ S, E - C + MO131616.gg A b i (x i) ≤ MO131616.gg A b i t := by
      intro i
      have := (MO131616.gg_tendsto A b hA hb i).eventually (Filter.eventually_ge_atTop (E - C + MO131616.gg A b i (x i)))
      obtain ⟨S, hS, hsub⟩ := Filter.mem_cocompact.mp this
      exact ⟨S, hS, fun t ht => hsub ht⟩
    choose S hS hSo using hev
    have hK : IsCompact (Set.pi Set.univ S) := isCompact_univ_pi hS
    refine hcont.exists_forall_le' 0 ?_
    filter_upwards [hK.compl_mem_cocompact] with y hy
    have : ∃ i, y i ∉ S i := by
      by_contra hne
      push_neg at hne
      exact hy (fun i _ => hne i)
    obtain ⟨i, hi⟩ := this
    refine le_trans ?_ (MO131616.lower A b y hA)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 := hSo i _ hi
    have h2 : ∑ j ∈ Finset.univ.erase i, MO131616.gg A b j (x j) ≤
        ∑ j ∈ Finset.univ.erase i, MO131616.gg A b j (y j) :=
      Finset.sum_le_sum fun j _ => hx j _
    have h3 : C = MO131616.gg A b i (x i) + ∑ j ∈ Finset.univ.erase i, MO131616.gg A b j (x j) := by
      exact (Finset.add_sum_erase _ (fun j => MO131616.gg A b j (x j)) (Finset.mem_univ i)).symm
    linarith
  obtain ⟨y, hy⟩ := hex
  exact ⟨y, hy, fun i => MO131616.stationary A b y hsym hy i⟩
