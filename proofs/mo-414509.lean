import OMAStatements.S_mo_414509
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_414509 InnerProductSpace

noncomputable def G {n : ℕ} (p : SphereFrame n) : Fin (n + 1) → Amb n :=
  gramSchmidt ℝ (Fin.cons p.1.1 p.1.2 : Fin (n + 1) → Amb n)

noncomputable def q {n : ℕ} (p : SphereFrame n) (k : Fin (n + 1)) : Amb n :=
  ‖G p k‖⁻¹ • G p k

noncomputable def w {n : ℕ} (p : SphereFrame n) : Fin (n + 1) → Amb n :=
  Fin.cons p.1.1 p.1.2

lemma G_ne {n : ℕ} (p : SphereFrame n) (k) : G p k ≠ 0 :=
  gramSchmidt_ne_zero k p.2.2.2

lemma w_cont {n : ℕ} (k : Fin (n + 1)) : Continuous fun p : SphereFrame n => w p k := by
  refine Fin.cases ?_ (fun i => ?_) k
  · exact continuous_fst.comp continuous_subtype_val
  · exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)

lemma G_eq {n : ℕ} (p : SphereFrame n) (k) : G p k = w p k - ∑ i ∈ Finset.Iio k,
    (inner ℝ (G p i) (w p k) / ‖G p i‖ ^ 2) • G p i := by
  have h := gramSchmidt_def'' ℝ (w p) k
  exact eq_sub_of_add_eq h.symm

lemma G_cont {n : ℕ} (k : Fin (n + 1)) : Continuous fun p : SphereFrame n => G p k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    simp_rw [G_eq _ k]
    refine (w_cont k).sub (continuous_finset_sum _ fun i hi => ?_)
    have hi' := ih i (Finset.mem_Iio.mp hi)
    exact ((hi'.inner (w_cont k)).div (hi'.norm.pow 2)
      (fun p => pow_ne_zero _ (norm_ne_zero_iff.mpr (G_ne p i)))).smul hi'

lemma q_cont {n : ℕ} (k : Fin (n + 1)) : Continuous fun p : SphereFrame n => q p k :=
  ((G_cont k).norm.inv₀ (fun p => norm_ne_zero_iff.mpr (G_ne p k))).smul (G_cont k)

lemma q_inner {n : ℕ} (p : SphereFrame n) (a b) :
    inner ℝ (q p a) (q p b) = if a = b then (1 : ℝ) else 0 := by
  unfold q
  rw [real_inner_smul_left, real_inner_smul_right]
  split_ifs with h
  · subst h
    have := norm_ne_zero_iff.mpr (G_ne p a)
    rw [real_inner_self_eq_norm_sq]
    field_simp
  · have : inner ℝ (G p a) (G p b) = 0 := gramSchmidt_orthogonal ℝ _ h
    rw [this]; simp

lemma q_w_lt {n : ℕ} (p : SphereFrame n) {i j} (h : i < j) : inner ℝ (q p j) (w p i) = 0 := by
  unfold q
  have : inner ℝ (G p j) (w p i) = 0 := gramSchmidt_inv_triangular ℝ _ h
  rw [real_inner_smul_left, this, mul_zero]

lemma q_w_diag {n : ℕ} (p : SphereFrame n) (k) : 0 < inner ℝ (q p k) (w p k) := by
  have h : w p k = G p k + ∑ i ∈ Finset.Iio k,
    (inner ℝ (G p i) (w p k) / ‖G p i‖ ^ 2) • G p i := by
    rw [← sub_eq_iff_eq_add]; exact (G_eq p k).symm
  have h2 : inner ℝ (G p k) (w p k) = ‖G p k‖ ^ 2 := by
    rw [h, inner_add_right, inner_sum, real_inner_self_eq_norm_sq, Finset.sum_eq_zero, add_zero]
    intro i hi
    have : inner ℝ (G p k) (G p i) = 0 :=
      gramSchmidt_orthogonal ℝ _ (Finset.mem_Iio.mp hi).ne'
    rw [real_inner_smul_right, this, mul_zero]
  unfold q
  rw [real_inner_smul_left, h2]
  have := norm_pos_iff.mpr (G_ne p k)
  positivity

lemma q_zero {n : ℕ} (p : SphereFrame n) : q p 0 = p.1.1 := by
  have h : G p 0 = p.1.1 := by
    rw [G_eq]
    have : Finset.Iio (0 : Fin (n + 1)) = ∅ := by
      ext x; simp
    rw [this]; simp [w]
  unfold q
  rw [h, p.2.1]; simp

noncomputable def v {n : ℕ} (t : ℝ) (p : SphereFrame n) (k : Fin (n + 1)) : Amb n :=
  (1 - t) • w p k + t • q p k

lemma v_li {n : ℕ} (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (p : SphereFrame n) :
    LinearIndependent ℝ (v t p) := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun j k => inner ℝ (q p j) (v t p k)
  have hA : ∀ j k, A j k = (1 - t) * inner ℝ (q p j) (w p k) + t * (if j = k then 1 else 0) := by
    intro j k
    simp only [A, v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, q_inner]
  have hT : A.BlockTriangular id := by
    intro i j hij
    have hij' : j < i := hij
    rw [hA, q_w_lt p hij', if_neg hij'.ne']; simp
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular hT]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    rw [hA, if_pos rfl]
    have := q_w_diag p k
    rcases h1.lt_or_eq with h | h
    · have := mul_pos (sub_pos.mpr h) this
      linarith
    · subst h; simp
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have : A.mulVec c = 0 := by
    funext j
    have h := congrArg (fun x => inner ℝ (q p j) x) hc
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet this)

lemma v_zero {n : ℕ} (t : ℝ) (p : SphereFrame n) : v t p 0 = p.1.1 := by
  unfold v
  rw [q_zero]
  change (1 - t) • p.1.1 + t • p.1.1 = _
  rw [← add_smul]; simp

noncomputable def H {n : ℕ} (x : unitInterval × SphereFrame n) : SphereFrame n :=
  ⟨(v x.1 x.2 0, fun i => v x.1 x.2 i.succ), by
    refine ⟨?_, fun i => ?_, ?_⟩
    · rw [v_zero]; exact x.2.2.1
    · have h1 : inner ℝ x.2.1.1 (w x.2 i.succ) = 0 := x.2.2.2.1 i
      have h2 : inner ℝ x.2.1.1 (q x.2 i.succ) = 0 := by
        rw [← q_zero, q_inner, if_neg (Fin.succ_ne_zero i).symm]
      change inner ℝ (v x.1 x.2 0) (v x.1 x.2 i.succ) = 0
      rw [v_zero, v, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
      simp
    · have : (Fin.cons (v x.1 x.2 0) (fun i : Fin n => v x.1 x.2 i.succ) : Fin (n + 1) → Amb n)
          = v x.1 x.2 := by
        funext k; exact Fin.cases rfl (fun _ => rfl) k
      change LinearIndependent ℝ
        (Fin.cons (v x.1 x.2 0) (fun i : Fin n => v x.1 x.2 i.succ) : Fin (n + 1) → Amb n)
      rw [this]
      exact v_li _ x.1.2.1 x.1.2.2 _⟩

lemma H_cont {n : ℕ} : Continuous (H (n := n)) := by
  have hv : ∀ k, Continuous fun x : unitInterval × SphereFrame n => v x.1 x.2 k := by
    intro k
    have ht : Continuous fun x : unitInterval × SphereFrame n => (x.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul ((w_cont k).comp continuous_snd)).add
      (ht.smul ((q_cont k).comp continuous_snd))
  exact Continuous.subtype_mk ((hv 0).prodMk (continuous_pi fun i : Fin n => hv i.succ)) _

noncomputable def qm {n : ℕ} (p : SphereFrame n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j k => q p k j

lemma qm_mem {n : ℕ} (p : SphereFrame n) :
    qm p ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  ext a b
  have h := q_inner p a b
  rw [PiLp.inner_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm (q p a j) (q p b j)

noncomputable def r {n : ℕ} (p : SphereFrame n) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨qm p, qm_mem p⟩

lemma r_cont {n : ℕ} : Continuous (r (n := n)) := by
  refine Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun k => ?_) _
  exact (PiLp.continuous_apply 2 _ j).comp (q_cont k)

lemma incl_cont {n : ℕ} : Continuous (inclFrame n) := by
  have h : ∀ k, Continuous fun M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ => matCol M.1 k := by
    intro k
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact (continuous_apply k).comp ((continuous_apply j).comp continuous_subtype_val)
  exact Continuous.subtype_mk ((h 0).prodMk (continuous_pi fun i : Fin n => h i.succ)) _

lemma r_incl {n : ℕ} (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) : r (inclFrame n M) = M := by
  have hw : w (inclFrame n M) = matCol M.1 := by
    funext k; exact Fin.cases rfl (fun _ => rfl) k
  have hM : M.1.transpose * M.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp M.2
  have hinner : ∀ a b : Fin (n + 1), inner ℝ (matCol M.1 a) (matCol M.1 b) =
      if a = b then (1 : ℝ) else 0 := by
    intro a b
    have h := congrFun (congrFun hM a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    change ∑ j : Fin (n + 1), M.1 j b * M.1 j a = if a = b then 1 else 0
    simpa only [mul_comm] using h
  have hG : G (inclFrame n M) = matCol M.1 := by
    change gramSchmidt ℝ (w (inclFrame n M)) = _
    rw [hw]
    exact gramSchmidt_of_orthogonal ℝ fun a b hab => by
      simpa [hab] using hinner a b
  apply Subtype.ext
  ext j k
  change q (inclFrame n M) k j = M.1 j k
  have hn : ‖matCol M.1 k‖ = 1 := by
    have hk := hinner k k
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at hk
    nlinarith [norm_nonneg (matCol M.1 k)]
  rw [q, hG, hn, inv_one, one_smul]
  rfl

end OMA_Helpers

open OMA_Helpers OMA.S_mo_414509 in
theorem OMA.solution : type_of% @OMA.S_mo_414509.main := by
  intro n
  refine ⟨⟨⟨inclFrame n, incl_cont⟩, ⟨r, r_cont⟩, ?_, ?_⟩, fun M => rfl⟩
  · have : (ContinuousMap.mk r r_cont).comp ⟨inclFrame n, incl_cont⟩ = ContinuousMap.id _ := by
      ext1 M; exact r_incl M
    rw [this]
  · refine ContinuousMap.Homotopic.symm ⟨⟨⟨H, H_cont⟩, fun p => ?_, fun p => ?_⟩⟩
    · apply Subtype.ext
      refine Prod.ext ?_ (funext fun i => ?_)
      · exact v_zero _ p
      · change v ((0 : unitInterval) : ℝ) p i.succ = w p i.succ
        simp [v]
    · apply Subtype.ext
      have h : ∀ k, v ((1 : unitInterval) : ℝ) p k = q p k := fun k => by simp [v]
      exact Prod.ext (h 0) (funext fun i => h i.succ)
