import OMAStatements.S_mo_506951
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MobiusProof

open OMA.S_mo_506951

private lemma conj_mem {f : ℝ → ℂ} (hf : f ∈ laurentSubring) :
    star f ∈ laurentSubring := by
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | rfl | rfl
    · exact Subring.subset_closure (Or.inl ⟨star c, rfl⟩)
    · have h : star tFunc = tInvFunc := by
        funext θ
        apply Complex.ext <;> simp [tFunc, tInvFunc]
      rw [h]
      exact Subring.subset_closure (Or.inr (Or.inr rfl))
    · have h : star tInvFunc = tFunc := by
        funext θ
        apply Complex.ext <;> simp [tFunc, tInvFunc]
      rw [h]
      exact Subring.subset_closure (Or.inr (Or.inl rfl))
  | zero => rw [star_zero]; exact laurentSubring.zero_mem
  | one => rw [star_one]; exact laurentSubring.one_mem
  | add x y _ _ hx hy => rw [star_add]; exact laurentSubring.add_mem hx hy
  | neg x _ hx => rw [star_neg]; exact laurentSubring.neg_mem hx
  | mul x y _ _ hx hy => rw [star_mul]; exact laurentSubring.mul_mem hy hx

private noncomputable def realPart (b : LaurentC) : RealCircleRing :=
  ⟨⟨fun θ => ((b.val θ).re : ℂ), by
    have h : Function.const ℝ (1 / 2 : ℂ) * (b.val + star b.val) =
        fun θ => ((b.val θ).re : ℂ) := by
      funext θ
      apply Complex.ext <;> simp
      ring
    rw [← h]
    exact laurentSubring.mul_mem halfA.val.property
      (laurentSubring.add_mem b.property (conj_mem b.property))⟩, fun _ => rfl⟩

private lemma decomp (b : LaurentC) :
    ∃! p : RealCircleRing × RealCircleRing,
      b = (p.1 : LaurentC) + iConst * (p.2 : LaurentC) := by
  refine ⟨(realPart b, realPart (-iConst * b)), ?_, ?_⟩
  · apply Subtype.ext
    funext θ
    apply Complex.ext <;> simp [realPart, iConst]
  · rintro ⟨a, c⟩ h
    subst b
    have ha : ∀ θ, (a.val.val θ).im = 0 := a.property
    have hc : ∀ θ, (c.val.val θ).im = 0 := c.property
    apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext <;>
      funext θ <;> apply Complex.ext <;> simp [realPart, iConst, ha, hc]

private noncomputable def ev (θ : ℝ) : RealCircleRing →+* ℝ where
  toFun a := (a.val.val θ).re
  map_one' := rfl
  map_mul' a b := by
    change (a.val.val θ * b.val.val θ).re = _
    rw [Complex.mul_re, a.property θ, zero_mul, sub_zero]
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma ev_ext {a b : RealCircleRing} (h : ∀ θ, ev θ a = ev θ b) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  funext θ
  exact Complex.ext (h θ) ((a.property θ).trans (b.property θ).symm)

private lemma ev_x (θ : ℝ) : ev θ xGen = Real.cos θ := rfl
private lemma ev_y (θ : ℝ) : ev θ yGen = Real.sin θ := rfl
private lemma ev_half (θ : ℝ) : ev θ halfA = 1 / 2 := by
  change (1 / 2 : ℂ).re = _
  simp

private lemma idem : mobiusIdem * mobiusIdem = mobiusIdem := by
  apply Matrix.ext
  intro i j
  apply ev_ext
  intro θ
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mobiusIdem, ev_half, ev_x, ev_y] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma block_zero {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    blockDiagIdem A (1 : Matrix (Fin 0) (Fin 0) R) = A := by
  apply Matrix.ext
  intro i j
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  simp [blockDiagIdem, hi, hj]

private noncomputable def t : LaurentC :=
  ⟨tFunc, Subring.subset_closure (Or.inr (Or.inl rfl))⟩

private noncomputable def s : LaurentC :=
  ⟨tInvFunc, Subring.subset_closure (Or.inr (Or.inr rfl))⟩

private lemma split_complex :
    SameK0Class (mobiusIdem.map Subtype.val) (trivialRank1Idem.map Subtype.val) := by
  refine ⟨0, ?_⟩
  rw [block_zero, block_zero]
  let a := (halfA : LaurentC)
  let U : Matrix (Fin 2) (Fin 1) LaurentC := !![a * (1 + t); -iConst * a * (1 - t)]
  let W : Matrix (Fin 1) (Fin 2) LaurentC := !![a * (1 + s), iConst * a * (1 - s)]
  refine ⟨U, W, ?_, ?_⟩
  all_goals
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    funext θ
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, U, W, a, halfA, t, s, tFunc, tInvFunc,
        iConst, mobiusIdem, trivialRank1Idem, xGen, yGen, -Complex.ofReal_cos,
        -Complex.ofReal_sin] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma regular {f : ℝ → ℂ} (hf : f ∈ laurentSubring) :
    Continuous f ∧ f (2 * Real.pi) = f 0 := by
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | rfl | rfl
    · exact ⟨continuous_const, rfl⟩
    · have h : tFunc = fun θ => (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        funext θ
        apply Complex.ext <;> simp [tFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [h]
      exact ⟨(Complex.continuous_ofReal.comp Real.continuous_cos).sub
        ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const), by simp⟩
    · have h : tInvFunc = fun θ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        funext θ
        apply Complex.ext <;> simp [tInvFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [h]
      exact ⟨(Complex.continuous_ofReal.comp Real.continuous_cos).add
        ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const), by simp⟩
  | zero => exact ⟨continuous_const, rfl⟩
  | one => exact ⟨continuous_const, rfl⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, congrArg₂ (· + ·) hx.2 hy.2⟩
  | neg x _ hx => exact ⟨hx.1.neg, congrArg Neg.neg hx.2⟩
  | mul x y _ _ hx hy => exact ⟨hx.1.mul hy.1, congrArg₂ (· * ·) hx.2 hy.2⟩

private lemma ev_cont (a : RealCircleRing) : Continuous (fun x => ev (2 * x) a) :=
  (Complex.continuous_re.comp (regular a.val.property).1).comp (continuous_const.mul continuous_id)

private lemma ev_end (a : RealCircleRing) : ev (2 * Real.pi) a = ev 0 a :=
  congrArg Complex.re (regular a.val.property).2

private noncomputable def normal (x : ℝ) : Fin 2 → ℝ := ![-Real.sin x, Real.cos x]

private lemma complement (x : ℝ) (i j : Fin 2) :
    ev (2 * x) (mobiusIdem i j) + normal x i * normal x j =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [mobiusIdem, normal, ev_half, ev_x, ev_y, Real.cos_two_mul, Real.sin_two_mul] <;>
    nlinarith [Real.sin_sq_add_cos_sq x]

private noncomputable def v {k : ℕ} (x : ℝ) (i : Fin (2 + k)) : ℝ :=
  if hi : i.val < 2 then normal x ⟨i.val, hi⟩ else 0

private lemma v_cont {k : ℕ} (i : Fin (2 + k)) : Continuous (fun x => v x i) := by
  unfold v
  split_ifs with h
  · generalize (⟨i.val, h⟩ : Fin 2) = j
    fin_cases j
    · exact Real.continuous_sin.neg
    · exact Real.continuous_cos
  · exact continuous_const

private lemma v_end {k : ℕ} (i : Fin (2 + k)) : v Real.pi i = -v 0 i := by
  unfold v
  split_ifs with h
  · generalize (⟨i.val, h⟩ : Fin 2) = j
    fin_cases j <;> simp [normal]
  · exact (neg_zero).symm

private lemma stable_complement {k : ℕ} (x : ℝ) (i j : Fin (2 + k)) :
    ev (2 * x) (blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing) i j) +
      v x i * v x j = if i = j then 1 else 0 := by
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · simpa [blockDiagIdem, v, hi, hj, Fin.ext_iff] using
        complement x ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have h : i ≠ j := by omega
      simp [blockDiagIdem, v, hi, hj, h]
  · by_cases hj : j.val < 2
    · have h : i ≠ j := by omega
      simp [blockDiagIdem, v, hi, hj, h]
    · have h : i.val - 2 = j.val - 2 ↔ i.val = j.val := by omega
      simp [blockDiagIdem, v, hi, hj, Matrix.one_apply, Fin.ext_iff, h, apply_ite]

private lemma sign_change (f : ℝ → ℝ) (hc : Continuous f) (he : f Real.pi = -f 0) :
    ∃ x, f x = 0 := by
  rcases le_total (f 0) 0 with h | h
  · have hm : (0 : ℝ) ∈ Set.Icc (f 0) (f Real.pi) := ⟨h, by rw [he]; exact neg_nonneg.mpr h⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc Real.pi_pos.le hc.continuousOn hm
    exact ⟨x, hx⟩
  · have hm : (0 : ℝ) ∈ Set.Icc (f Real.pi) (f 0) := ⟨by rw [he]; exact neg_nonpos.mpr h, h⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn hm
    exact ⟨x, hx⟩

private abbrev Idx (k : ℕ) := Fin (1 + k) ⊕ Fin 1

private lemma obstruction : ¬ SameK0Class mobiusIdem trivialRank1Idem := by
  rintro ⟨k, U, W, hUW, _⟩
  let e : Idx k ≃ Fin (2 + k) := Fintype.equivOfCardEq (by simp [Idx]; omega)
  let M : ℝ → Matrix (Idx k) (Idx k) ℝ := fun x i =>
    Sum.elim (fun j => ev (2 * x) (U (e i) j)) (fun _ => v x (e i))
  let N : ℝ → Matrix (Idx k) (Idx k) ℝ := fun x i j =>
    Sum.elim (fun l => ev (2 * x) (W l (e j))) (fun _ => v x (e j)) i
  have inv (x : ℝ) : M x * N x = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have h := stable_complement x (e i) (e j)
    rw [← hUW, Matrix.mul_apply, map_sum] at h
    simpa [M, N, map_mul, e.injective.eq_iff] using h
  have hc : Continuous (fun x => (M x).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    cases j with
    | inl j => exact ev_cont (U (e i) j)
    | inr j => exact v_cont (e i)
  let d : Idx k → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have he : M Real.pi = M 0 * Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    cases j <;> simp [M, d, ev_end, v_end]
  have hs : (M Real.pi).det = -(M 0).det := by
    rw [he, Matrix.det_mul, Matrix.det_diagonal, Fintype.prod_sum_type]
    simp [d]
  obtain ⟨x, hx⟩ := sign_change (fun x => (M x).det) hc hs
  have h := congrArg Matrix.det (inv x)
  rw [Matrix.det_mul, hx, zero_mul, Matrix.det_one] at h
  exact zero_ne_one h

end MobiusProof

theorem OMA.solution : type_of% @OMA.S_mo_506951.main :=
  ⟨MobiusProof.decomp, MobiusProof.idem, MobiusProof.split_complex, MobiusProof.obstruction⟩
