import OMAStatements.S_mo_237837

open scoped ENNReal

noncomputable section

namespace PuncturedShift

abbrev H := lp (fun _ : ℕ => ℂ) 2
abbrev X := {x : H // x ≠ 0}

lemma hp : 0 < (2 : ℝ≥0∞).toReal := by simp

def seq (x : H) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

def shift (x : H) : H := by
  refine ⟨seq x, memℓp_gen ?_⟩
  apply (summable_nat_add_iff 1).mp
  exact (lp.memℓp x).summable hp

lemma shift_zero (x : H) : shift x 0 = 0 := rfl
lemma shift_succ (x : H) (n : ℕ) : shift x (n+1) = x n := rfl

lemma shift_cont : Continuous shift := by
  suffices Isometry shift from this.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp,
    ((lp.memℓp (shift x - shift y)).summable hp).tsum_eq_zero_add]
  simp only [lp.coeFn_sub, Pi.sub_apply, shift_zero, shift_succ, sub_self, norm_zero,
    Real.zero_rpow hp.ne', zero_add]

lemma shift_ne (x : X) : shift x.val ≠ 0 := by
  intro h
  apply x.property
  apply lp.ext
  funext n
  exact congrArg (fun z : H => z (n+1)) h

lemma first_ne (x : X) (t : ℝ) :
    (1 - t) • x.val + t • shift x.val ≠ 0 := by
  by_cases ht : 1 - t = 0
  · rw [sub_eq_zero.mp ht |>.symm, sub_self, zero_smul, zero_add, one_smul]
    exact shift_ne x
  intro h
  have he (n : ℕ) := congrArg (fun z : H => z n) h
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    lp.coeFn_zero, Pi.zero_apply] at he
  apply x.property
  apply lp.ext
  funext n
  change x.val n = 0
  induction n with
  | zero =>
    have hz := he 0
    rw [shift_zero, smul_zero, add_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left ht
  | succ n ih =>
    have hz := he (n+1)
    rw [shift_succ, ih, smul_zero, add_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left ht

def e : H := lp.single 2 0 (1 : ℂ)

lemma e_zero : e 0 = 1 := lp.single_apply_self _ _ _

lemma second_ne (x : X) (t : ℝ) :
    (1 - t) • shift x.val + t • e ≠ 0 := by
  by_cases ht : t = 0
  · rw [ht, sub_zero, one_smul, zero_smul, add_zero]
    exact shift_ne x
  intro h
  have hz := congrArg (fun z : H => z 0) h
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    lp.coeFn_zero, Pi.zero_apply, shift_zero, smul_zero, zero_add, e_zero] at hz
  exact one_ne_zero ((smul_eq_zero.mp hz).resolve_left ht)

lemma segment (f g : ContinuousMap X X)
    (h : ∀ (x : X) (t : ℝ), (1 - t) • (f x).val + t • (g x).val ≠ 0) :
    f.Homotopic g := by
  refine ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2).val + (p.1 : ℝ) • (g p.2).val,
      h p.2 p.1⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    fun_prop
  · intro x
    apply Subtype.ext
    simp
  · intro x
    apply Subtype.ext
    simp

end PuncturedShift

open PuncturedShift

theorem OMA.solution : type_of% @OMA.S_mo_237837.main := by
  let s : ContinuousMap X X :=
    ⟨fun x => ⟨shift x.val, shift_ne x⟩,
      (shift_cont.comp continuous_subtype_val).subtype_mk shift_ne⟩
  let a : X := ⟨e, by
    intro h
    have hz := congrArg (fun z : H => z 0) h
    exact one_ne_zero (e_zero.symm.trans hz)⟩
  apply (contractible_iff_id_nullhomotopic X).mpr
  exact ⟨a, (segment (ContinuousMap.id X) s first_ne).trans
    (segment s (ContinuousMap.const X a) second_ne)⟩

end
