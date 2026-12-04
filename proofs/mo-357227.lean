import OMAStatements.S_mo_357227
import Mathlib

open OMA.S_mo_357227

lemma OMA.dual_snd_mul {K : Type} [Field K] (a b : Dual K) :
    (a * b).snd = a.fst * b.snd + b.fst * a.snd := by
  simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
lemma OMA.dual_order_two {K : Type} [Field K] (D : Dual K →ₗ[K] Dual K) :
    Order 2 D := by
  let e : Dual K := TrivSqZeroExt.inr (1 : K)
  have decompose (y : Dual K) : y.fst • (1 : Dual K) + y.snd • e = y := by
    apply TrivSqZeroExt.ext <;> simp [e, smul_eq_mul]
  have map_coordinates (y : Dual K) : D y = y.fst • D 1 + y.snd • D e := by
    calc
      D y = D (y.fst • (1 : Dual K) + y.snd • e) :=
        congrArg (fun z : Dual K => D z) (decompose y).symm
      _ = _ := by simp only [map_add, map_smul]
  let fstOne := (D 1).fst
  let fstE := (D e).fst
  let sndOne := (D 1).snd
  let sndE := (D e).snd
  have fstD (y : Dual K) : (D y).fst = y.fst * fstOne + y.snd * fstE := by
    simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, smul_eq_mul]
      using congrArg (fun z : Dual K => z.fst) (map_coordinates y)
  have sndD (y : Dual K) : (D y).snd = y.fst * sndOne + y.snd * sndE := by
    simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, smul_eq_mul]
      using congrArg (fun z : Dual K => z.snd) (map_coordinates y)
  change ∀ a b c x : Dual K,
    OMA.S_mo_357227.comm (OMA.S_mo_357227.comm D a) b (c * x) =
      c * OMA.S_mo_357227.comm (OMA.S_mo_357227.comm D a) b x
  intro a b c x
  apply TrivSqZeroExt.ext
  · simp only [OMA.S_mo_357227.comm, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
      OMA.dual_snd_mul, fstD] <;> ring
  · simp only [OMA.S_mo_357227.comm, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.fst_mul, OMA.dual_snd_mul, fstD, sndD] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_357227.main := by
  intro K _ _
  let e : Dual K := TrivSqZeroExt.inr (1 : K)
  have he_ne : e ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : K) ≠ 0) (congrArg (fun z : Dual K => z.snd) h)
  have he_sq : e * e = 0 := by simp [e]
  refine ⟨⟨e, he_ne, he_sq⟩, OMA.dual_order_two, ?_⟩
  let D : Dual K →ₗ[K] Dual K :=
    { toFun := fun x => TrivSqZeroExt.inl x.snd
      map_add' x y := TrivSqZeroExt.inl_add K x.snd y.snd
      map_smul' r x := TrivSqZeroExt.inl_smul K r x.snd }
  refine ⟨D, OMA.dual_order_two D, ?_⟩
  intro h
  change ∀ a b x : Dual K,
    OMA.S_mo_357227.comm D a (b * x) = b * OMA.S_mo_357227.comm D a x at h
  have hDe : D e = 1 := rfl
  have hD1 : D 1 = 0 := rfl
  have hneg : -e = e := by
    simpa only [OMA.S_mo_357227.comm, mul_one, he_sq, map_zero, hDe, hD1,
      mul_zero, sub_zero, zero_sub] using h e e (1 : Dual K)
  have hfield : -(1 : K) = 1 :=
    congrArg (fun z : Dual K => z.snd) hneg
  have htwo : (1 : K) + 1 = 0 := by
    calc
      (1 : K) + 1 = 1 + -(1 : K) := congrArg (fun z : K => 1 + z) hfield.symm
      _ = 0 := add_neg_cancel 1
  exact (by norm_num : (1 : K) + 1 ≠ 0) htwo
