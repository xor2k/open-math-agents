import OMAStatements.S_mo_71791
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic

open OMA.S_mo_71791 LaurentPolynomial
namespace Bundle
noncomputable section
variable {R : Type} [CommRing R]

lemma shift (x : LaurentPolynomial R) (i j : ℤ) :
    (T i * x).coeff j = x.coeff (j - i) := by
  unfold T
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (j - i) (by intros; omega), one_mul]

def g (p : R) : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial R) where
  val := !![1, C p * T 1; 0, T 2]
  inv := !![1, -(C p * T (-1)); 0, T (-2)]
  val_inv := by
    rw [Matrix.mul_fin_two]
    simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add,
      mul_assoc, ← T_add]
    norm_num
    exact Matrix.one_fin_two.symm
  inv_val := by
    rw [Matrix.mul_fin_two]
    simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_mul,
      mul_assoc, ← T_add]
    norm_num
    exact Matrix.one_fin_two.symm

lemma splitL (x : LaurentPolynomial R) :
    ∃ a : posSubmodule R, ∃ b : negSubmodule R, a.val - b.val = x := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by simp; abel⟩
  | C_mul_T n a =>
    rcases le_total 0 n with h|h
    · refine ⟨⟨C a * T n, ?_⟩, 0, by simp⟩
      intro i hi
      simp [← smul_eq_C_mul, show n ≠ i by omega]
    · refine ⟨0, ⟨-(C a * T n), ?_⟩, by simp⟩
      intro i hi
      simp [← smul_eq_C_mul, show n ≠ i by omega]

abbrev Source (R : Type) [CommRing R] :=
  (Fin 2 → posSubmodule R) × (Fin 2 → negSubmodule R)

lemma formula (p : R) (v : Source R) :
    cechMap R (g p) v = ![(v.1 0).val - ((v.2 0).val + C p * T 1 * (v.2 1).val),
      (v.1 1).val - T 2 * (v.2 1).val] := by
  funext i
  fin_cases i <;> simp [cechMap, g, dotProduct, Fin.sum_univ_two] <;> rfl

lemma dual (p : R) (v : Source R) :
    cechMap R (dualTransition (g p)) v = ![(v.1 0).val - (v.2 0).val,
      (v.1 1).val - (-(C p * T (-1)) * (v.2 0).val + T (-2) * (v.2 1).val)] := by
  funext i
  fin_cases i <;> simp [cechMap, dualTransition, g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma onto (p : R) : Function.Surjective (cechMap R (g p)) := by
  intro x
  obtain ⟨a,b,h⟩ := splitL (x 1)
  let d : negSubmodule R := ⟨T (-2) * b.val, by
    intro i hi
    rw [shift]
    exact b.property _ (by omega)⟩
  obtain ⟨u,v,e⟩ := splitL (x 0 + C p * T 1 * d.val)
  refine ⟨(![u,a], ![v,d]), ?_⟩
  rw [formula]
  funext i
  fin_cases i
  · change u.val - (v.val + C p * T 1 * d.val) = x 0
    rw [← sub_sub, e, add_sub_cancel_right]
  · change a.val - T 2 * (T (-2) * b.val) = x 1
    rw [← mul_assoc, ← T_add, show (2 : ℤ) + -2 = 0 by decide, T_zero, one_mul, h]

def recordNeg (p : R) : H0 R (g p) →ₗ[R] (Fin 2 → Fin 3 → R) where
  toFun x i j := (x.val.2 i).val.coeff (-(j.val : ℤ))
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

lemma inj (p : R) : Function.Injective (recordNeg p) := by
  suffices hz : ∀ x, recordNeg p x = 0 → x = 0 by
    intro x y he
    exact sub_eq_zero.mp (hz _ (by rw [map_sub, he, sub_self]))
  intro x hx
  have z (i : Fin 2) (j : Fin 3) :
      (x.val.2 i).val.coeff (-(j.val : ℤ)) = 0 :=
    congrFun (congrFun hx i) j
  have h := x.property
  rw [LinearMap.mem_ker, formula] at h
  have e1 : (x.val.1 1).val = T 2 * (x.val.2 1).val :=
    sub_eq_zero.mp (congrFun h 1)
  have b1 : (x.val.2 1).val = 0 := by
    ext n
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hn : 0 < n
    · exact (x.val.2 1).property n hn
    by_cases hl : n < -2
    · have he := (x.val.1 1).property (n + 2) (by omega)
      rw [e1, shift, add_sub_cancel_right] at he
      exact he
    interval_cases n
    · exact z 1 2
    · exact z 1 1
    · exact z 1 0
  have e0 : (x.val.1 0).val = (x.val.2 0).val + C p * T 1 * (x.val.2 1).val :=
    sub_eq_zero.mp (congrFun h 0)
  rw [b1, mul_zero, add_zero] at e0
  have b0 : (x.val.2 0).val = 0 := by
    ext n
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rcases lt_trichotomy n 0 with hn|rfl|hn
    · rw [← e0]
      exact (x.val.1 0).property n hn
    · exact z 0 0
    · exact (x.val.2 0).property n hn
  rw [b1, mul_zero] at e1
  rw [b0] at e0
  apply Subtype.ext
  apply Prod.ext
  · funext i
    apply Subtype.ext
    fin_cases i
    · exact e0
    · exact e1
  · funext i
    apply Subtype.ext
    fin_cases i
    · exact b0
    · exact b1

lemma freeKer [IsDomain R] [IsDiscreteValuationRing R] (p : R) :
    Module.Free R (H0 R (g p)) := by
  let e := LinearEquiv.ofInjective (recordNeg p) (inj p)
  exact Module.Free.of_equiv e.symm

lemma trivialH1 (p : R) : Module.Free R (H1 R (g p)) := by
  unfold H1
  rw [LinearMap.range_eq_top.mpr (onto p)]
  infer_instance

lemma obstruction [IsDomain R] (p : R) (hp : Prime p) :
    ¬ Module.Free R (H1 R (dualTransition (g p))) := by
  intro hf
  let N := LinearMap.range (cechMap R (dualTransition (g p)))
  let x : Fin 2 → LaurentPolynomial R := ![0, T (-1)]
  have kill : p • x ∈ N := by
    let a : posSubmodule R := ⟨T 0, by
      intro i hi
      rw [T_apply, if_neg (by omega)]⟩
    let b : negSubmodule R := ⟨T 0, by
      intro i hi
      rw [T_apply, if_neg (by omega)]⟩
    refine ⟨(![a,0], ![b,0]), ?_⟩
    rw [dual]
    funext i
    fin_cases i <;> simp [a,b,x,smul_eq_C_mul]
  have zero : p • N.mkQ x = 0 := by
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero N).mpr kill
  have hx : N.mkQ x = 0 := (smul_eq_zero.mp zero).resolve_left hp.ne_zero
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero N).mp hx
  rw [dual] at hv
  have he : (v.1 1).val - (-(C p * T (-1)) * (v.2 0).val + T (-2) * (v.2 1).val) =
      T (-1) := congrFun hv 1
  rw [neg_mul, mul_assoc, ← smul_eq_C_mul] at he
  have hc := congrArg (fun y : LaurentPolynomial R => y.coeff (-1)) he
  have ha := (v.1 1).property (-1) (by decide)
  have hb := (v.2 1).property 1 (by decide)
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply,
    Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, shift] at hc
  norm_num [ha, hb] at hc
  exact hp.not_isUnit (isUnit_of_dvd_one ⟨_, hc.symm⟩)

end
end Bundle

theorem OMA.solution : type_of% @OMA.S_mo_71791.main := by
  intro R _ _ h
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_prime R
  exact ⟨2, Bundle.g p, Bundle.freeKer p, Bundle.trivialH1 p, Bundle.obstruction p hp⟩
