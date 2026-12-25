import OMAStatements.S_mo_93888

namespace OMA.P_mo_93888

open OMA.S_mo_93888
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]

lemma pd_coord (k i : I) (x : I → ℝ) : pd k (fun z : I → ℝ => z i) x = if i = k then 1 else 0 := by
  unfold pd
  have : HasFDerivAt (fun z : I → ℝ => z i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt
  rw [this.fderiv]
  simp [Pi.single_apply]

lemma pd_lin (l : I) (a : I → ℝ) (x : I → ℝ) : pd l (fun z : I → ℝ => ∑ k, a k * z k) x = a l := by
  unfold pd
  have : HasFDerivAt (fun z : I → ℝ => ∑ k, a k * z k)
      (∑ k, a k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k) x :=
    HasFDerivAt.fun_sum fun k _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).hasFDerivAt.const_mul (a k)
  rw [this.fderiv]
  simp [Pi.single_apply]

lemma collapse (Q : I → I → ℝ) (i j : I) :
    ∑ k, ∑ l, (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) * Q k l = Q i j := by
  simp [ite_mul]

lemma pd_add_const (k i : I) (x y : I → ℝ) : pd k (fun z : I → ℝ => (z + y) i) x = if i = k then 1 else 0 := by
  rw [← pd_coord k i x]
  unfold pd
  simp only [Pi.add_apply]
  rw [fderiv_add_const]

lemma pd_const_add (k i : I) (x y : I → ℝ) : pd k (fun z : I → ℝ => (y + z) i) x = if i = k then 1 else 0 := by
  rw [← pd_coord k i x]
  unfold pd
  simp only [Pi.add_apply]
  rw [fderiv_const_add]

lemma mult_add_iff (P : (I → ℝ) → I → I → ℝ) :
    IsMultiplicative (fun x y => x + y) P ↔ ∀ x y i j, P (x + y) i j = P x i j + P y i j := by
  unfold IsMultiplicative
  simp only [pd_add_const, pd_const_add, collapse]

lemma jac_lin (c : I → I → I → ℝ) (x : I → ℝ) (i j k : I) :
    ∑ l, (linPoisson c x i l * pd l (fun y => linPoisson c y j k) x + linPoisson c x j l * pd l (fun y => linPoisson c y k i) x +
      linPoisson c x k l * pd l (fun y => linPoisson c y i j) x) =
    ∑ m, (∑ l, (c j k l * c i l m + c k i l * c j l m + c i j l * c k l m)) * x m := by
  simp only [linPoisson, pd_lin, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

lemma part1 (P : (I → ℝ) → I → I → ℝ) :
    (IsPoisson P ∧ IsMultiplicative (fun x y => x + y) P) ↔ ∃ c, IsLieConst c ∧ P = linPoisson c := by
  rw [mult_add_iff]
  constructor
  · rintro ⟨⟨hs, ha, hj⟩, hadd⟩
    let L : I → I → (I → ℝ) →L[ℝ] ℝ := fun i j =>
      (AddMonoidHom.mk' (fun x => P x i j) (fun x y => hadd x y i j)).toRealLinearMap (hs i j).continuous
    have hL : ∀ i j x, L i j x = P x i j := fun _ _ _ => rfl
    have hP : P = linPoisson (fun i j k => L i j (Pi.single k 1)) := by
      funext x i j
      have h1 := LinearMap.pi_apply_eq_sum_univ (L i j : (I → ℝ) →ₗ[ℝ] ℝ) x
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h1
      rw [← hL, h1, linPoisson]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm]
      congr 2
      ext l
      simp [Pi.single_apply, eq_comm]
    refine ⟨_, ⟨fun i j k => ?_, fun i j k m => ?_⟩, hP⟩
    · rw [hL, hL]; exact ha _ i j
    · have h1 := hj (Pi.single m 1) i j k
      rw [hP, jac_lin] at h1
      simpa [Pi.single_apply] using h1
  · rintro ⟨c, ⟨ha, hj⟩, rfl⟩
    refine ⟨⟨fun i j => ?_, fun x i j => ?_, fun x i j k => ?_⟩, fun x y i j => ?_⟩
    · unfold linPoisson; fun_prop
    · unfold linPoisson
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [ha i j k]; ring
    · rw [jac_lin]
      exact Finset.sum_eq_zero fun m _ => by rw [hj, zero_mul]
    · simp [linPoisson, mul_add, Finset.sum_add_distrib]

lemma part2 (P : (I → ℝ) → I → I → ℝ) (m : (I → ℝ) → (I → ℝ) → I → ℝ) (e : I → ℝ)
    (h1 : ∀ x, m e x = x) (h2 : ∀ x, m x e = x) (hm : IsMultiplicative m P) : P e = 0 := by
  funext i j
  have h := hm e e i j
  simp only [h1, h2, pd_coord, collapse] at h
  simpa using h

lemma part3 (w : I → I → ℝ) (hw : ∀ i j, w i j = - w j i) :
      ∃ c : Option I → Option I → Option I → ℝ, IsLieConst c ∧
        (∀ x i, linPoisson c x none i = 0) ∧
        ∀ x : Option I → ℝ, x none = 1 → ∀ i j, linPoisson c x (some i) (some j) = w i j := by
  let c : Option I → Option I → Option I → ℝ := fun
    | some i, some j, none => w i j
    | _, _, _ => 0
  have c1 : ∀ i j (k : I), c i j (some k) = 0 := by
    intro i j k; rcases i with _ | i <;> rcases j with _ | j <;> rfl
  have c2 : ∀ i k, c i none k = 0 := by
    intro i k; rcases i with _ | i <;> rcases k with _ | k <;> rfl
  refine ⟨c, ⟨fun i j k => ?_, fun i j k m => ?_⟩, fun x i => ?_, fun x hx i j => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;>
      first | exact hw _ _ | exact neg_zero.symm
  · rw [Fintype.sum_option]
    simp [c1, c2]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have : c none i k = 0 := by rcases i with _ | i <;> rcases k with _ | k <;> rfl
    rw [this, zero_mul]
  · rw [linPoisson, Fintype.sum_option]
    simp [c1, hx, c]

end OMA.P_mo_93888

open OMA.P_mo_93888

theorem OMA.solution : type_of% @OMA.S_mo_93888.main :=
  ⟨fun _ _ _ P => part1 P, fun _ _ _ P m e => part2 P m e, fun _ _ _ w => part3 w⟩
