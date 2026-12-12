import OMAStatements.S_mo_263970
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_263970_Helper

open OMA.S_mo_263970

private def swapMat : Mat2 := (0, -1, 1, 0)
private def shearMat (k : Int) : Mat2 := (1, k, 0, 1)
private def reflectMat : Mat2 := (1, 0, 0, -1)

private lemma mul_assoc (A B C : Mat2) :
    mMul (mMul A B) C = mMul A (mMul B C) := by
  ext <;> simp [mMul] <;> ring

private lemma det_mul (A B : Mat2) :
    mDet (mMul A B) = mDet A * mDet B := by
  simp [mDet, mMul]
  ring

private lemma det_inv (U : Mat2) (hU : IsGL2 U) : mDet (mInv U) = mDet U := by
  calc
    mDet (mInv U) = mDet U * mDet U * mDet U := by
      simp only [mInv, mDet, Prod.fst, Prod.snd]
      ring
    _ = mDet U := by rcases hU with h | h <;> simp [h]

private lemma sl_mul {U V : Mat2} (hU : IsSL2 U) (hV : IsSL2 V) :
    IsSL2 (mMul U V) := by
  rw [IsSL2, det_mul, hU, hV]
  decide

private lemma inv_mul (U V : Mat2) :
    mInv (mMul U V) = mMul (mInv V) (mInv U) := by
  simp only [mInv, det_mul]
  ext <;> simp [mMul] <;> ring

private lemma inv_inv (U : Mat2) (hU : IsGL2 U) : mInv (mInv U) = U := by
  have hd := det_inv U hU
  simp only [mInv] at hd ⊢
  rw [hd]
  rcases hU with h | h <;> ext <;> simp [h]

private lemma conj_refl (A : Mat2) : GL2Conj A A := by
  refine ⟨(1, 0, 0, 1), Or.inl (by decide), ?_⟩
  ext <;> simp [mMul, mInv, mDet]

private lemma conj_trans {A B C : Mat2} (hAB : GL2Conj A B) (hBC : GL2Conj B C) :
    GL2Conj A C := by
  rcases hAB with ⟨U, hU, hA⟩
  rcases hBC with ⟨V, hV, hB⟩
  refine ⟨mMul V U, ?_, ?_⟩
  · rw [IsGL2, det_mul]
    rcases hU with hu | hu <;> rcases hV with hv | hv <;> simp [hu, hv]
  · rw [← hA] at hB
    simpa only [inv_mul, mul_assoc] using hB

private lemma trace_conj (U A : Mat2) (hU : IsGL2 U) :
    mTr (mMul (mMul U A) (mInv U)) = mTr A := by
  calc
    mTr (mMul (mMul U A) (mInv U)) = mDet U * mDet U * mTr A := by
      simp only [mTr, mMul, mInv, mDet]
      ring
    _ = mTr A := by rcases hU with h | h <;> simp [h]

private lemma disc_form (A : Mat2) :
    formDisc (matToForm A) = mTr A * mTr A - 4 * mDet A := by
  simp [formDisc, matToForm, mTr, mDet]
  ring

private lemma mat_of_form (A : Mat2) : formToMat (mTr A) (matToForm A) = A := by
  rcases A with ⟨p, q, r, s⟩
  ext <;> simp [formToMat, mTr, matToForm] <;> omega

private lemma form_of_mat (t d : Int) (Q : Form2) (h : formDisc Q = t * t - 4 * d) :
    mTr (formToMat t Q) = t ∧ mDet (formToMat t Q) = d ∧ matToForm (formToMat t Q) = Q := by
  rcases Q with ⟨a, b, c⟩
  change b * b - 4 * a * c = t * t - 4 * d at h
  set p : Int := (t - b) / 2
  have heven : (t - b) % 2 = 0 := by
    by_contra hn
    have ht : t = b + 2 * p + 1 := by omega
    rw [ht] at h
    have hp : 4 * (a * c + p * p + p * b + p - d) + 2 * b + 1 = 0 := by
      linear_combination -h
    omega
  have ht : t = 2 * p + b := by omega
  have hdiv : (t + b) / 2 = p + b := by omega
  have hmat : formToMat t (a, b, c) = (p, -c, a, p + b) := by
    change (p, -c, a, (t + b) / 2) = _
    rw [hdiv]
  rw [hmat]
  refine ⟨?_, ?_, ?_⟩
  · change p + (p + b) = t
    omega
  · change p * (p + b) - (-c) * a = d
    rw [ht] at h
    nlinarith only [h]
  · change (a, p + b - p, -(-c)) = (a, b, c)
    simp

private lemma equivariant (U A : Mat2) (hU : IsGL2 U) :
    let Q' := qAct (mInv U) (matToForm A)
    matToForm (mMul (mMul U A) (mInv U)) =
      (mDet U * Q'.1, mDet U * Q'.2.1, mDet U * Q'.2.2) := by
  dsimp only
  rcases hU with h | h <;>
    ext <;> simp [mInv, mMul, matToForm, qAct, h] <;> ring

private lemma disc_act (U : Mat2) (Q : Form2) :
    formDisc (qAct U Q) = mDet U * mDet U * formDisc Q := by
  simp [formDisc, qAct, mDet]
  ring

private lemma disc_act_sl {U : Mat2} (hU : IsSL2 U) (Q : Form2) :
    formDisc (qAct U Q) = formDisc Q := by
  have h : mDet U = 1 := hU
  simp [disc_act, h]

private lemma act_mul (U V : Mat2) (Q : Form2) :
    qAct V (qAct U Q) = qAct (mMul U V) Q := by
  ext <;> simp [qAct, mMul] <;> ring

private lemma swap_sl : IsSL2 swapMat := by simp [IsSL2, mDet, swapMat]
private lemma shear_sl (k : Int) : IsSL2 (shearMat k) := by simp [IsSL2, mDet, shearMat]

private lemma act_swap (a b c : Int) : qAct swapMat (a, b, c) = (c, -b, a) := by
  ext <;> simp [qAct, swapMat]

private lemma act_shear (k a b c : Int) :
    qAct (shearMat k) (a, b, c) = (a, 2 * a * k + b, a * k * k + b * k + c) := by
  ext <;> simp [qAct, shearMat]

private lemma reduce_aux (n : Nat) :
    ∀ Q : Form2, Q.1.toNat ≤ n → 0 < Q.1 → formDisc Q < 0 →
      ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U Q) := by
  induction n with
  | zero =>
    intro Q hn ha _
    omega
  | succ n ih =>
    rintro ⟨a, b, c⟩ hn ha hd
    change a.toNat ≤ n + 1 at hn
    change 0 < a at ha
    set k : Int := (a - b) / (2 * a)
    set b' : Int := 2 * a * k + b
    set c' : Int := a * k * k + b * k + c
    have he := Int.emod_add_mul_ediv (a - b) (2 * a)
    have hnon := Int.emod_nonneg (a - b) (by omega : 2 * a ≠ 0)
    have hlt := Int.emod_lt_of_pos (a - b) (by omega : 0 < 2 * a)
    have hb' : -a < b' ∧ b' ≤ a := by
      dsimp only [b', k]
      omega
    have hshear : qAct (shearMat k) (a, b, c) = (a, b', c') := act_shear k a b c
    have hd' : formDisc (a, b', c') < 0 := by
      rwa [← hshear, disc_act_sl (shear_sl k)]
    have hc' : 0 < c' := by
      change b' * b' - 4 * a * c' < 0 at hd'
      by_contra hc
      have hm := mul_nonpos_of_nonneg_of_nonpos ha.le (show c' ≤ 0 by omega)
      nlinarith only [hd', hm, mul_self_nonneg b']
    have hswap : qAct (mMul (shearMat k) swapMat) (a, b, c) = (c', -b', a) := by
      rw [← act_mul, hshear, act_swap]
    have hsl := sl_mul (shear_sl k) swap_sl
    by_cases hlt' : c' < a
    · have hsmall : c'.toNat ≤ n := by omega
      have hdisc : formDisc (c', -b', a) < 0 := by
        rwa [← hswap, disc_act_sl hsl]
      obtain ⟨V, hV, hred⟩ := ih (c', -b', a) hsmall hc' hdisc
      refine ⟨mMul (mMul (shearMat k) swapMat) V, sl_mul hsl hV, ?_⟩
      rwa [← act_mul, hswap]
    · by_cases htie : a = c' ∧ b' < 0
      · refine ⟨mMul (shearMat k) swapMat, hsl, ?_⟩
        rw [hswap]
        change 0 < c' ∧ c' ≤ a ∧ -c' < -b' ∧ -b' ≤ c' ∧ (c' = a → 0 ≤ -b')
        exact ⟨hc', by omega, by omega, by omega, fun _ => by omega⟩
      · refine ⟨shearMat k, shear_sl k, ?_⟩
        rw [hshear]
        change 0 < a ∧ a ≤ c' ∧ -a < b' ∧ b' ≤ a ∧ (a = c' → 0 ≤ b')
        exact ⟨ha, by omega, hb'.1, hb'.2, fun _ => by omega⟩

private lemma reduce (Q : Form2) (ha : 0 < Q.1) (hd : formDisc Q < 0) :
    ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q := by
  obtain ⟨U, hU, hr⟩ := reduce_aux Q.1.toNat Q le_rfl ha hd
  exact ⟨U, hU, hr, disc_act_sl hU Q⟩

private lemma reduced_bound (Q : Form2) (hr : IsReduced Q) :
    3 * Q.1 * Q.1 ≤ -formDisc Q := by
  rcases Q with ⟨a, b, c⟩
  change 0 < a ∧ a ≤ c ∧ -a < b ∧ b ≤ a ∧ (a = c → 0 ≤ b) at hr
  rcases hr with ⟨ha, hac, hl, hu, _⟩
  change 3 * a * a ≤ -(b * b - 4 * a * c)
  have hb := mul_nonneg (show 0 ≤ a - b by omega) (show 0 ≤ a + b by omega)
  have hc := mul_le_mul_of_nonneg_left hac ha.le
  nlinarith only [hb, hc]

private lemma reduced_conj (A : Mat2) (d : Int) (hd : 0 < d)
    (ht : mTr A = 0) (hdet : mDet A = d) :
    ∃ Q : Form2, IsReduced Q ∧ formDisc Q = -4 * d ∧ GL2Conj A (formToMat 0 Q) := by
  have hdisc : formDisc (matToForm A) = -4 * d := by rw [disc_form, ht, hdet]; ring
  have hdisc_neg : formDisc (matToForm A) < 0 := by omega
  have hne : (matToForm A).1 ≠ 0 := by
    intro hz
    rw [formDisc, hz, mul_zero, zero_mul, sub_zero] at hdisc_neg
    exact (not_lt_of_ge (mul_self_nonneg _)) hdisc_neg
  have hpos : ∃ B : Mat2, GL2Conj A B ∧ mTr B = 0 ∧
      0 < (matToForm B).1 ∧ formDisc (matToForm B) = -4 * d := by
    by_cases hp : 0 < (matToForm A).1
    · exact ⟨A, conj_refl A, ht, hp, hdisc⟩
    · have hj : mDet reflectMat = -1 := by decide
      have hjg : IsGL2 reflectMat := Or.inr hj
      let B := mMul (mMul reflectMat A) (mInv reflectMat)
      have hbt : mTr B = 0 := (trace_conj reflectMat A hjg).trans ht
      have hbd : mDet B = d := by
        change mDet (mMul (mMul reflectMat A) (mInv reflectMat)) = d
        rw [det_mul, det_mul, det_inv reflectMat hjg, hj, hdet]
        ring
      have hbf : (matToForm B).1 = -(matToForm A).1 := by
        simp [B, reflectMat, matToForm, mMul, mInv, mDet]
      refine ⟨B, ⟨reflectMat, hjg, rfl⟩, hbt, by omega, ?_⟩
      rw [disc_form, hbt, hbd]
      ring
  obtain ⟨B, hAB, hbt, hbp, hbd⟩ := hpos
  obtain ⟨V, hV, hr, hdiscV⟩ := reduce (matToForm B) hbp (by omega)
  have hVg : IsGL2 V := Or.inl hV
  let U := mInv V
  have hU : mDet U = 1 := (det_inv V hVg).trans hV
  have hUg : IsGL2 U := Or.inl hU
  let C := mMul (mMul U B) (mInv U)
  have hcf : matToForm C = qAct V (matToForm B) := by
    have he := equivariant U B hUg
    dsimp only at he
    have hi : mInv U = V := inv_inv V hVg
    change matToForm C = _
    simpa [C, hi, hU] using he
  have hct : mTr C = 0 := (trace_conj U B hUg).trans hbt
  have hc : formToMat 0 (qAct V (matToForm B)) = C := by
    rw [← hcf, ← hct, mat_of_form]
  refine ⟨_, hr, hdiscV.trans hbd, ?_⟩
  rw [hc]
  exact conj_trans hAB ⟨U, hUg, rfl⟩

private lemma class_one (A : Mat2) (ht : mTr A = 0) (hd : mDet A = 1) :
    GL2Conj A (0, -1, 1, 0) := by
  obtain ⟨⟨a, b, c⟩, hr, hdisc, hc⟩ := reduced_conj A 1 (by decide) ht hd
  have hb := reduced_bound (a, b, c) hr
  rw [hdisc] at hb
  change 3 * a * a ≤ 4 at hb
  change b * b - 4 * a * c = -4 at hdisc
  change 0 < a ∧ a ≤ c ∧ -a < b ∧ b ≤ a ∧ (a = c → 0 ≤ b) at hr
  obtain ⟨ha, _, hl, hu, _⟩ := hr
  have ha1 : a = 1 := by
    by_contra h
    have hsq := mul_self_le_mul_self (by decide : (0 : Int) ≤ 2) (show 2 ≤ a by omega)
    nlinarith only [hb, hsq]
  subst a
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have h : c = 1 := by omega
    subst c
    exact hc
  · omega

private lemma class_two (A : Mat2) (ht : mTr A = 0) (hd : mDet A = 5) :
    GL2Conj A (0, -5, 1, 0) ∨ GL2Conj A (-1, -3, 2, 1) := by
  obtain ⟨⟨a, b, c⟩, hr, hdisc, hc⟩ := reduced_conj A 5 (by decide) ht hd
  have hb := reduced_bound (a, b, c) hr
  rw [hdisc] at hb
  change 3 * a * a ≤ 20 at hb
  change b * b - 4 * a * c = -20 at hdisc
  change 0 < a ∧ a ≤ c ∧ -a < b ∧ b ≤ a ∧ (a = c → 0 ≤ b) at hr
  obtain ⟨ha, _, hl, hu, _⟩ := hr
  have ha12 : a = 1 ∨ a = 2 := by
    by_contra h
    have hsq := mul_self_le_mul_self (by decide : (0 : Int) ≤ 3) (show 3 ≤ a by omega)
    nlinarith only [hb, hsq]
  rcases ha12 with rfl | rfl
  · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · have h : c = 5 := by omega
      subst c
      exact Or.inl hc
    · omega
  · rcases (show b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have h : c = 3 := by omega
      subst c
      exact Or.inr hc

private lemma classes_distinct : ¬ GL2Conj (0, -5, 1, 0) (-1, -3, 2, 1) := by
  rintro ⟨U, hU, hconj⟩
  have he := equivariant U (0, -5, 1, 0) hU
  dsimp only at he
  rw [hconj] at he
  let x := (mInv U).1
  let z := (mInv U).2.2.1
  have h : (2 : Int) = mDet U * (x * x + 5 * z * z) := by
    simpa [matToForm, qAct, x, z] using congrArg Prod.fst he
  have hx := mul_self_nonneg x
  have hz := mul_self_nonneg z
  rcases hU with hu | hu
  · rw [hu, one_mul] at h
    have hz0 : z = 0 := by
      by_contra hn
      rcases (show z ≤ -1 ∨ 1 ≤ z by omega) with hl | hu
      · have hm := mul_nonneg (show 0 ≤ -z - 1 by omega) (show 0 ≤ -z + 1 by omega)
        nlinarith only [h, hx, hm]
      · have hm := mul_nonneg (show 0 ≤ z - 1 by omega) (show 0 ≤ z + 1 by omega)
        nlinarith only [h, hx, hm]
    have hxs : x * x = 2 := by rw [hz0] at h; simpa using h.symm
    rcases (show x ≤ -2 ∨ (x = -1 ∨ x = 0 ∨ x = 1) ∨ 2 ≤ x by omega) with hl | hm | hu
    · have hm := mul_nonneg (show 0 ≤ -x - 2 by omega) (show 0 ≤ -x + 2 by omega)
      nlinarith only [hxs, hm]
    · rcases hm with heq | heq | heq <;> rw [heq] at hxs <;> omega
    · have hm := mul_self_le_mul_self (by decide : (0 : Int) ≤ 2) hu
      nlinarith only [hxs, hm]
  · rw [hu] at h
    nlinarith only [h, hx, hz]

end OMA.S_mo_263970_Helper

open OMA.S_mo_263970_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_263970.main :=
  ⟨⟨disc_form, mat_of_form, form_of_mat, equivariant⟩, ⟨reduce, reduced_bound⟩,
    class_one, ⟨class_two, classes_distinct⟩⟩
