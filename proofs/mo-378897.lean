import OMAStatements.S_mo_378897
import Mathlib

open OMA.S_mo_378897
open scoped BigOperators
open Equiv Equiv.Perm

namespace OMA.MoHelper

private abbrev ag {A : Type} (g : AbGrp A) : AddCommGroup A :=
  letI : Zero A := ⟨g.zero⟩
  letI : Add A := ⟨g.add⟩
  letI : Neg A := ⟨g.neg⟩
  { AddGroup.ofLeftAxioms g.add_assoc g.zero_add
      (fun x => (g.add_comm _ _).trans (g.add_neg x)) with
    add_comm := g.add_comm }

private abbrev rg {A : Type} (R : RingData A) : Ring A :=
  letI : Zero A := ⟨R.zero⟩
  letI : One A := ⟨R.one⟩
  letI : Add A := ⟨R.add⟩
  letI : Neg A := ⟨R.neg⟩
  letI : Mul A := ⟨R.mul⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun x => (R.add_comm _ _).trans (R.add_neg x))
    R.mul_assoc R.one_mul R.mul_one R.left_distrib R.right_distrib

private class Data (A : Type) where
  ringData : RingData A

variable {A : Type} [d : Data A]
local instance : Ring A := rg d.ringData

private lemma finSum_eq {n : ℕ} (f : Fin n → A) :
    finSum d.ringData f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih => rw [Fin.sum_univ_succ]; exact congrArg (d.ringData.add (f 0)) (ih _)

private lemma negPow_eq (n : ℕ) (x : A) :
    negPow d.ringData n x = (-1 : ℤ)^n • x := by
  simp only [negPow]
  have h : (-1 : ℤ)^n = (-1)^ (n % 2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    norm_num
  rw [h]
  split <;> rename_i hh
  · rw [hh]; simp
  · have : n % 2 = 1 := by omega
    rw [this]; simp; rfl

private lemma removeAt_eq {n : ℕ} {W : Type} (i : Fin (n+1)) (v : Fin (n+1) → W) :
    removeAt i v = v ∘ i.succAbove := by
  funext j
  unfold removeAt Function.comp
  split <;> rename_i h
  · congr 1
    exact (Fin.succAbove_of_castSucc_lt i j h).symm
  · congr 1
    exact (Fin.succAbove_of_le_castSucc i j (Nat.le_of_not_lt h)).symm

private def liftP {n : ℕ} (p : Perm (Fin n)) : Perm (Fin (n+1)) :=
  (finSuccEquiv n).symm.permCongr p.optionCongr

private lemma lift_zero {n} (p : Perm (Fin n)) : liftP p 0 = 0 := by
  simp [liftP, Equiv.permCongr_apply, optionCongr_apply, finSuccEquiv]

private lemma lift_succ {n} (p : Perm (Fin n)) (i : Fin n) :
    liftP p i.succ = (p i).succ := by
  have hh (j : Fin n) : finSuccEquiv n j.succ = some j := by
    change finSuccEquiv' 0 j.succ = some j
    rw [← Fin.succAbove_zero, finSuccEquiv'_succAbove]
  apply (finSuccEquiv n).injective
  simp [liftP, Equiv.permCongr_apply, optionCongr_apply, hh]

private lemma sign_lift {n} (p : Perm (Fin n)) : sign (liftP p) = sign p := by
  rw [liftP, sign_permCongr, ← sign_permCongr (optionEquivSumPUnit.{0,0} (Fin n))]
  have hh : (optionEquivSumPUnit.{0,0} (Fin n)).permCongr p.optionCongr =
      p.sumCongr (1 : Perm PUnit.{1}) := by
    ext x
    cases x <;> rfl
  rw [hh, sign_sumCongr, map_one, mul_one]

private lemma cycle_succ {n} (i : Fin (n+1)) (j : Fin n) :
    i.cycleRange (i.succAbove j) = j.succ := by
  by_cases hj : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    apply Fin.ext
    rw [Fin.coe_cycleRange_of_le (Fin.le_of_lt hj), if_neg (ne_of_lt hj)]
    rfl
  · have hh : i ≤ j.castSucc := le_of_not_gt hj
    rw [Fin.succAbove_of_le_castSucc _ _ hh, Fin.cycleRange_of_gt]
    exact lt_of_le_of_lt hh (by exact Nat.lt_succ_self _)

private def pickP {n} (i : Fin (n+1)) (p : Perm (Fin n)) : Perm (Fin (n+1)) :=
  i.cycleRange.symm * liftP p

private lemma pick_apply_zero {n} (i : Fin (n+1)) (p : Perm (Fin n)) :
    pickP i p 0 = i := by
  simp [pickP, mul_apply, lift_zero]

private lemma pick_apply_succ {n} (i : Fin (n+1)) (p : Perm (Fin n)) (j : Fin n) :
    pickP i p j.succ = i.succAbove (p j) := by
  simp only [pickP, mul_apply, lift_succ]
  exact i.cycleRange.symm_apply_eq.mpr (cycle_succ i (p j)).symm

private lemma sign_pick {n} (i : Fin (n+1)) (p : Perm (Fin n)) :
    sign (pickP i p) = (-1)^i.val * sign p := by
  rw [pickP, Perm.sign_mul, sign_lift, sign_symm, Fin.sign_cycleRange]

private noncomputable def pickEquiv (n : ℕ) :
    (Fin (n+1) × Perm (Fin n)) ≃ Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun x => pickP x.1 x.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, Fintype.card_congr (Equiv.Perm.decomposeFin (n := n)).symm⟩
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have hij := congrArg (fun s : Perm (Fin (n+1)) => s 0) h
    simp only [pick_apply_zero] at hij
    subst j
    congr 1
    apply Equiv.ext
    intro x
    apply i.succAbove_right_injective
    have hh := congrArg (fun s : Perm (Fin (n+1)) => s x.succ) h
    simpa only [pick_apply_succ] using hh)

private lemma sum_pick {n} (f : Perm (Fin (n+1)) → A) :
    ∑ p, f p = ∑ i, ∑ q, f (pickP i q) := by
  rw [← (pickEquiv n).sum_comp f, Fintype.sum_prod_type]
  rfl

private lemma skip_val {n} (i : Fin (n+1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  split <;> rename_i h
  · rw [Fin.succAbove_of_castSucc_lt i j h]; rfl
  · rw [Fin.succAbove_of_le_castSucc i j (Nat.le_of_not_lt h)]; rfl

private lemma skip_skip {m} (a : Fin (m+2)) (b : Fin (m+1))
    (h : a.val ≤ b.val) (j : Fin m) :
    a.succAbove (b.succAbove j) =
      b.succ.succAbove ((⟨a.val, by have := b.isLt; omega⟩ : Fin (m+1)).succAbove j) := by
  apply Fin.ext
  simp only [skip_val, Fin.val_succ]
  split_ifs <;> omega

private def pairs {W : Type} (f : W → W → A) :
    (k : ℕ) → (Fin (2*k) → W) → A
  | 0, _ => 1
  | k+1, w => f (w 0) (w (Fin.succ 0)) * pairs f k (fun i => w i.succ.succ)

private def permPairs {W : Type} (f : W → W → A) (k : ℕ) (w : Fin (2*k) → W) : A :=
  ∑ p : Perm (Fin (2*k)), (↑(sign p) : ℤ) • pairs f k (w ∘ p)

private lemma permPairs_succ {W : Type} (f : W → W → A) (k : ℕ)
    (w : Fin (2*(k+1)) → W) :
    permPairs f (k+1) w =
      ∑ a : Fin (2*k+2), ∑ b : Fin (2*k+1),
        (-1 : ℤ)^(a.val+b.val) •
          (f (w a) (w (a.succAbove b)) * permPairs f k (w ∘ a.succAbove ∘ b.succAbove)) := by
  unfold permPairs
  calc
    _ = ∑ a : Fin (2*k+2), ∑ q, (↑(sign (pickP a q)) : ℤ) •
        pairs f (k+1) (w ∘ ⇑(pickP a q)) :=
      sum_pick (fun p : Perm (Fin (2*k+2)) => (↑(sign p) : ℤ) • pairs f (k+1) (w ∘ p))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      refine (sum_pick (fun q : Perm (Fin (2*k+1)) => (↑(sign (pickP a q)) : ℤ) •
        pairs f (k+1) (w ∘ ⇑(pickP a q)))).trans ?_
      apply Finset.sum_congr rfl
      intro b _
      simp only [Finset.smul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp only [pairs, Function.comp_apply, pick_apply_zero, pick_apply_succ,
        sign_pick, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        pow_add, mul_smul, ← mul_smul_comm]
      rfl

private lemma permPairs_perm {W : Type} (f : W → W → A) (k : ℕ)
    (w : Fin (2*k) → W) (p : Perm (Fin (2*k))) :
    permPairs f k (w ∘ p) = (↑(sign p) : ℤ) • permPairs f k w := by
  unfold permPairs
  rw [← Equiv.sum_comp (Equiv.mulLeft p) (fun q => (↑(sign q) : ℤ) • pairs f k (w ∘ q)),
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hu : sign p * sign p = 1 := by
    conv_lhs => congr; skip; rw [← sign_inv]
    rw [← Perm.sign_mul, inv_mul_cancel, map_one]
  have hs : (↑(sign p * sign p) : ℤ) = 1 := by rw [hu]; rfl
  change _ = (↑(sign p) : ℤ) • ((↑(sign (p*q)) : ℤ) • pairs f k (w ∘ ⇑(p*q)))
  rw [← mul_smul, Perm.sign_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul, hs, one_mul]
  rfl

private lemma pairSum {W : Type} (m : ℕ) (f : W → W → A)
    (η : (Fin m → W) → A) (w : Fin (m+2) → W) :
    wedge2 d.ringData (fun x y => f x y - f y x) η w =
      ∑ a : Fin (m+2), ∑ b : Fin (m+1),
        (-1 : ℤ)^(a.val+b.val) •
          (f (w a) (w (a.succAbove b)) * η (w ∘ a.succAbove ∘ b.succAbove)) := by
  let G (a b : Fin (m+2)) : A :=
    if h : a.val < b.val then
      (-1 : ℤ)^(a.val+b.val-1) • (f (w a) (w b) * η (remove2 a b h w))
    else 0
  let H (a b : Fin (m+2)) : A :=
    if h : a.val < b.val then
      (-1 : ℤ)^(a.val+b.val-1) • (f (w b) (w a) * η (remove2 a b h w))
    else 0
  have hc : wedge2 d.ringData (fun x y => f x y - f y x) η w =
      ∑ a : Fin (m+2), ∑ b : Fin (m+2), (G a b - H b a) := by
    unfold wedge2
    simp only [finSum_eq]
    trans (∑ a : Fin (m+2), ∑ b : Fin (m+2), G a b) -
        ∑ a : Fin (m+2), ∑ b : Fin (m+2), H a b
    · rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a.val < b.val
      · simp only [h, G, H, ↓reduceDIte, negPow_eq]
        change _ • ((f (w a) (w b) - f (w b) (w a)) * _) = _
        rw [sub_mul, smul_sub]
      · simp only [h, G, H, ↓reduceDIte, sub_self]
        rfl
    · simp_rw [Finset.sum_sub_distrib]
      exact congrArg (fun x : A => (∑ a, ∑ b, G a b) - x) Finset.sum_comm
  rw [hc]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_succAbove _ a]
  have haz : G a a - H a a = 0 := by simp [G, H]
  rw [haz, zero_add]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : b.val < a.val
  · have hb : a.succAbove b = b.castSucc := Fin.succAbove_of_castSucc_lt a b hab
    have hh : ¬ a.val < (a.succAbove b).val := by simpa [hb] using Nat.not_lt_of_ge hab.le
    have hh' : (a.succAbove b).val < a.val := by simpa [hb] using hab
    have hr : remove2 (a.succAbove b) a hh' w = w ∘ a.succAbove ∘ b.succAbove := by
      unfold remove2
      simp only [removeAt_eq]
      have he : (⟨(a.succAbove b).val, by omega⟩ : Fin (m+1)) = b :=
        Fin.ext (congrArg (fun x : Fin (m+2) => x.val) hb)
      rw [he]
      rfl
    simp only [G, H, hh, hh', ↓reduceDIte, zero_sub, hr]
    rw [hb]
    simp only [Fin.val_castSucc]
    have hn : a.val + b.val = (b.val + a.val - 1) + 1 := by omega
    rw [hn, pow_succ, mul_smul, neg_one_zsmul, smul_neg]
  · have hba : a.val ≤ b.val := Nat.le_of_not_lt hab
    have hb : a.succAbove b = b.succ := Fin.succAbove_of_le_castSucc a b hba
    have hh : a.val < (a.succAbove b).val := by rw [hb]; exact Nat.lt_succ_of_le hba
    have hr : remove2 a (a.succAbove b) hh w = w ∘ a.succAbove ∘ b.succAbove := by
      unfold remove2
      simp only [removeAt_eq]
      funext j
      simp only [Function.comp_apply]
      simp only [hb]
      exact (skip_skip a b hba j).symm ▸ rfl
    simp only [G, H, hh, Nat.not_lt_of_ge hh.le, ↓reduceDIte, sub_zero, hr]
    rw [hb]
    simp only [Fin.val_succ]
    rw [show a.val + (b.val + 1) - 1 = a.val + b.val by omega]

private lemma wedgePairs {W : Type} (f : W → W → A) (k : ℕ) (w : Fin (2*k) → W) :
    wedge2Pow d.ringData k (fun x y => f x y - f y x) w = permPairs f k w := by
  induction k with
  | zero => simp [wedge2Pow, permPairs, pairs]; rfl
  | succ k ih =>
    rw [wedge2Pow, show wedge2Pow d.ringData k (fun x y => f x y - f y x) =
      permPairs f k from funext ih, pairSum, permPairs_succ]

private lemma swapAdj_eq {n : ℕ} {W : Type} (i : Fin n) (w : Fin (n+1) → W) :
    swapAdj i w = w ∘ ⇑(swap i.castSucc i.succ) := by
  funext j
  simp only [swapAdj, Function.comp_apply, Equiv.swap_apply_def]
  have h₁ : (j = i.castSucc) = (j.val = i.val) := propext ⟨congrArg Fin.val, fun h => Fin.ext h⟩
  have h₂ : (j = i.succ) = (j.val = i.val+1) := propext ⟨congrArg Fin.val, fun h => Fin.ext h⟩
  simp only [h₁, h₂]
  split_ifs <;> rfl

private lemma altPairs {W : Type} (f : W → W → A) (k : ℕ) :
    IsAltForm d.ringData (wedge2Pow d.ringData k (fun x y => f x y - f y x)) := by
  cases k with
  | zero => trivial
  | succ k =>
    intro i w
    rw [wedgePairs, wedgePairs, swapAdj_eq, permPairs_perm f (k+1)]
    rw [sign_swap (show i.castSucc ≠ i.succ from fun h => by
      have hh := congrArg Fin.val h
      change i.val = i.val+1 at hh
      omega)]
    exact neg_one_zsmul _

private lemma antisym_step {V : Type} (k : ℕ) (B : Fin (k+1) → V → A) (v : Fin (k+1) → V) :
    antisymWedge d.ringData (k+1) B v =
      ∑ i : Fin (k+1), ∑ j : Fin (k+1), (-1 : ℤ)^(i.val+j.val) •
        (B i (v j) * antisymWedge d.ringData k (removeAt i B) (removeAt j v)) := by
  simp only [antisymWedge, wedge1, finSum_eq, negPow_eq, Finset.smul_sum, pow_add, mul_smul]
  rfl

private lemma tri_step (k : ℕ) :
    (k+1)*((k+1)-1)/2 = k*(k-1)/2+k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ (k+1)]
    omega

private lemma sum_split {a b N : ℕ} (h : N = a+b) (f : Fin N → A) :
    ∑ i, f i = (∑ i : Fin a, f ⟨i.val, by omega⟩) +
      (∑ j : Fin b, f ⟨a+j.val, by omega⟩) := by
  subst N
  exact Fin.sum_univ_add f

private def ev {V : Type} (x y : (V → A) × V) : A := x.1 y.2

private lemma groupedPairs {V : Type} (v0 : V) (k : ℕ) (B : Fin k → V → A) (v : Fin k → V)
    (hB : ∀ i, B i v0 = 0) :
    permPairs ev k (grouped d.ringData v0 B v) =
      (-1 : ℤ)^(k*(k-1)/2) • antisymWedge d.ringData k B v := by
  induction k with
  | zero => simp [permPairs, pairs, antisymWedge]; rfl
  | succ k ih =>
    rw [permPairs_succ, antisym_step, tri_step, Finset.smul_sum]
    rw [sum_split (a := k+1) (b := k+1) (by omega)]
    have hz : (∑ j : Fin (k+1), ∑ b : Fin (2*k+1), (-1 : ℤ)^((k+1+j.val)+b.val) •
        (ev (grouped d.ringData v0 B v ⟨k+1+j.val, by omega⟩)
          (grouped d.ringData v0 B v
            ((⟨k+1+j.val, by omega⟩ : Fin (2*k+2)).succAbove b)) *
          permPairs ev k (grouped d.ringData v0 B v ∘
            (⟨k+1+j.val, by omega⟩ : Fin (2*k+2)).succAbove ∘ b.succAbove))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro b _
      have h : ¬ k+1+j.val < k+1 := by omega
      simp only [ev, grouped, h, ↓reduceDIte]
      change _ • ((0 : A) * _) = _
      rw [zero_mul, smul_zero]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_split (a := k) (b := k+1) (by omega)]
    have hi : i.val < k+1 := i.isLt
    let a : Fin (2*k+2) := ⟨i.val, by omega⟩
    have hleft (l : Fin k) : (a.succAbove ⟨l.val, by omega⟩).val < k+1 := by
      simp only [skip_val, a]
      split_ifs <;> omega
    have hzr : (∑ l : Fin k, (-1 : ℤ)^(i.val+l.val) •
      (ev (grouped d.ringData v0 B v a)
        (grouped d.ringData v0 B v (a.succAbove ⟨l.val, by omega⟩)) *
        permPairs ev k (grouped d.ringData v0 B v ∘ a.succAbove ∘
          (⟨l.val, by omega⟩ : Fin (2*k+1)).succAbove))) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      have ha : a.val < k+1 := hi
      simp only [ev, grouped, ha, hleft, ↓reduceDIte, hB, zero_mul, smul_zero, a]
    rw [hzr, zero_add, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let b : Fin (2*k+1) := ⟨k+j.val, by omega⟩
    have hab : (a.succAbove b).val = (k+1)+j.val := by
      simp only [skip_val, a, b]
      rw [if_neg (by omega : ¬ k+j.val < i.val)]
      omega
    have hterm : ev (grouped d.ringData v0 B v a)
        (grouped d.ringData v0 B v (a.succAbove b)) = B i (v j) := by
      have ha : a.val < k+1 := hi
      simp only [ev, grouped, ha, hab, ↓reduceDIte]
      rw [dif_neg (show ¬ k+1+j.val < k+1 by omega)]
      apply congrArg (B i)
      apply congrArg v
      exact Fin.ext (by change k+1+j.val-(k+1) = j.val; omega)
    have hrest : grouped d.ringData v0 B v ∘ a.succAbove ∘ b.succAbove =
        grouped d.ringData v0 (removeAt i B) (removeAt j v) := by
      funext t
      simp only [Function.comp_apply, removeAt_eq, grouped]
      by_cases ht : t.val < k
      · have hb : (b.succAbove t).val = t.val := by
          simp [skip_val, b, show t.val < k+j.val by omega]
        have hr : (a.succAbove (b.succAbove t)).val =
            (i.succAbove ⟨t.val, ht⟩).val := by rw [skip_val, hb, skip_val]
        rw [dif_pos ht, dif_pos (show (a.succAbove (b.succAbove t)).val < k+1 from by
          rw [hr]; exact Fin.isLt _)]
        congr 2
        exact Fin.ext hr
      · have hr : (a.succAbove (b.succAbove t)).val =
            (k+1)+(j.succAbove ⟨t.val-k, by have := t.isLt; omega⟩).val := by
          simp only [skip_val, a, b]
          split_ifs <;> omega
        rw [dif_neg ht, dif_neg (show ¬ (a.succAbove (b.succAbove t)).val < k+1 by omega)]
        congr 2
        apply Fin.ext
        simp only [hr]
        omega
    change (-1 : ℤ)^(i.val+(k+j.val)) •
      (ev (grouped d.ringData v0 B v a) (grouped d.ringData v0 B v (a.succAbove b)) *
        permPairs ev k (grouped d.ringData v0 B v ∘ a.succAbove ∘ b.succAbove)) = _
    rw [hterm, hrest, ih _ _ (by intro l; rw [removeAt_eq]; exact hB _)]
    simp only [← mul_smul_comm, ← mul_smul, ← pow_add]
    rw [show i.val + (k+j.val) + k*(k-1)/2 =
      k*(k-1)/2 + k + (i.val+j.val) by omega]

private def weave : (k : ℕ) → Perm (Fin (2*k))
  | 0 => 1
  | k+1 => pickP 0 (pickP ⟨k, by change k < 2*k+1; omega⟩ (weave k))

private lemma weave_val (k : ℕ) (t : Fin (2*k)) :
    (weave k t).val = if t.val % 2 = 0 then t.val/2 else k+t.val/2 := by
  induction k with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun j => ?_) u) t
    · simp [weave, pick_apply_zero]
    · rw [weave, pick_apply_succ, pick_apply_zero, Fin.succAbove_zero]
      change k + 1 = (if (1 : ℕ) % 2 = 0 then 1 / 2 else k + 1 + 1 / 2)
      rw [if_neg (by decide : ¬ (1 : ℕ) % 2 = 0), show (1 : ℕ) / 2 = 0 by decide, Nat.add_zero]
    · simp only [weave, pick_apply_succ, Fin.succAbove_zero, Fin.val_succ, skip_val, ih]
      have hj : j.val < k+k := Nat.two_mul k ▸ j.isLt
      split_ifs <;> omega

private lemma sign_weave (k : ℕ) : sign (weave k) = (-1)^(k*(k-1)/2) := by
  induction k with
  | zero => simp [weave]
  | succ k ih =>
    rw [weave, sign_pick, sign_pick, ih, tri_step]
    change (-1 : ℤˣ)^0 * ((-1)^k * (-1)^(k*(k-1)/2)) = _
    rw [pow_zero, one_mul, pow_add, mul_comm]

private lemma grouped_weave {V : Type} (v0 : V) (k : ℕ)
    (B : Fin k → V → A) (v : Fin k → V) :
    grouped d.ringData v0 B v ∘ ⇑(weave k) = interleave d.ringData v0 B v := by
  funext t
  have ht := Nat.div_lt_of_lt_mul t.isLt
  simp only [Function.comp_apply, grouped, interleave, weave_val]
  split_ifs <;> first | rfl | omega | (congr 2; apply Fin.ext; simp)

private lemma geom {V : Type} (v0 : V) (k : ℕ) (B : Fin k → V → A) (v : Fin k → V)
    (hB : ∀ i, B i v0 = 0) :
    IsAltForm d.ringData (wedge2Pow d.ringData k (univF11 (V := V) d.ringData)) ∧
    wedge2Pow d.ringData k (univF11 d.ringData) (interleave d.ringData v0 B v) =
      antisymWedge d.ringData k B v ∧
    wedge2Pow d.ringData k (univF11 d.ringData) (grouped d.ringData v0 B v) =
      negPow d.ringData (k*(k-1)/2) (antisymWedge d.ringData k B v) := by
  have he : univF11 (V := V) d.ringData = fun x y => ev x y - ev y x := rfl
  refine ⟨he ▸ altPairs ev k, ?_, ?_⟩
  · rw [he, wedgePairs, ← grouped_weave, permPairs_perm, sign_weave,
      groupedPairs v0 k B v hB, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      ← mul_smul, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · rw [he, wedgePairs, groupedPairs v0 k B v hB, negPow_eq]

private def word : (n : ℕ) → (Fin n → A) → A
  | 0, _ => 1
  | n+1, f => f 0 * word n (fun i => f i.succ)

private lemma wedge_step {V : Type} (n : ℕ) (B : Fin (n+1) → V → A) (v : Fin (n+1) → V) :
    wedge1List d.ringData (n+1) B v = ∑ j : Fin (n+1), (-1 : ℤ)^j.val •
      (B 0 (v j) * wedge1List d.ringData n (fun i => B i.succ) (removeAt j v)) := by
  simp only [wedge1List, wedge1, finSum_eq, negPow_eq]
  rfl

private lemma wedgeWord {V : Type} (n : ℕ) (B : Fin n → V → A) (v : Fin n → V) :
    wedge1List d.ringData n B v =
      ∑ p : Perm (Fin n), (↑(sign p) : ℤ) • word n (fun i => B i (v (p i))) := by
  induction n with
  | zero => simp [wedge1List, word]; rfl
  | succ n ih =>
    rw [wedge_step]
    conv_rhs => rw [sum_pick (n := n)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp only [word, removeAt_eq, Function.comp_apply, pick_apply_zero, pick_apply_succ,
      sign_pick, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      mul_smul, ← mul_smul_comm]

private lemma antisymPerm {V : Type} (n : ℕ) (B : Fin n → V → A) (v : Fin n → V) :
    antisymWedge d.ringData n B v =
      ∑ p : Perm (Fin n), (↑(sign p) : ℤ) • wedge1List d.ringData n (B ∘ p) v := by
  induction n with
  | zero => simp [antisymWedge, wedge1List]
  | succ n ih =>
    rw [antisym_step]
    conv_rhs => rw [sum_pick (n := n)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sign_pick, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, mul_smul, ← Finset.smul_sum]
    simp only [pow_add, mul_smul, ← Finset.smul_sum]
    congr 1
    simp only [ih, wedge_step, Function.comp_apply, pick_apply_zero, pick_apply_succ,
      removeAt_eq, Finset.smul_sum, Finset.mul_sum, ← mul_smul_comm, ← mul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm ((-1 : ℤ)^p.val) (↑(sign j) : ℤ)]
    rfl

private lemma fact_eq (k : ℕ) : fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fact, Nat.factorial_succ, ih]

private lemma natMul_eq (n : ℕ) (x : A) : natMul d.ringData n x = n • x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natMul, succ_nsmul', ← ih]; rfl

private lemma collapse {V : Type} (hc : ∀ x y : A, x*y = y*x)
    (k : ℕ) (B : Fin k → V → A) (v : Fin k → V) :
    antisymWedge d.ringData k B v = natMul d.ringData (fact k) (wedge1List d.ringData k B v) := by
  let : CommRing A := { rg d.ringData with mul_comm := hc }
  have hw (n : ℕ) (f : Fin n → A) : word n f = ∏ i, f i := by
    induction n with
    | zero => simp [word]
    | succ n ih => rw [word, Fin.prod_univ_succ, ih]
  rw [antisymPerm, natMul_eq]
  have ht (p : Perm (Fin k)) :
      wedge1List d.ringData k (B ∘ p) v = (↑(sign p) : ℤ) • wedge1List d.ringData k B v := by
    simp only [wedgeWord, hw, Function.comp_apply, Finset.smul_sum]
    rw [← Equiv.sum_comp (Equiv.mulRight p)
      (fun q : Perm (Fin k) => (↑(sign q) : ℤ) • ∏ i, B (p i) (v (q i)))]
    apply Finset.sum_congr rfl
    intro q _
    have hp : (∏ i, B (p i) (v ((q*p) i))) = ∏ i, B i (v (q i)) :=
      Equiv.prod_comp p (fun i => B i (v (q i)))
    change (↑(sign (q*p)) : ℤ) • (∏ i, B (p i) (v ((q*p) i))) = _
    rw [hp, Perm.sign_mul, Units.val_mul, mul_comm, mul_smul]
  simp only [ht, ← mul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, fact_eq]

private lemma part1a (A U V : Type) (R : RingData A) (gU : AbGrp U) (gV : AbGrp V) :
    (∀ β : U → V → A, IsBiAdditive R gU gV β →
      IsPure11Form R gU gV (fromPairing R β) ∧
      (∀ a : U, ∀ v : V, fromPairing R β (a, gV.zero) (gU.zero, v) = β a v) ∧
      (∀ a : U, ∀ v : V, fromPairing R β (gU.zero, v) (a, gV.zero) = R.neg (β a v))) ∧
    (∀ ω : (U × V) → (U × V) → A, IsPure11Form R gU gV ω →
      IsBiAdditive R gU gV (fun a v => ω (a, gV.zero) (gU.zero, v)) ∧
      (∀ x y : U × V, ω x y = fromPairing R (fun a v => ω (a, gV.zero) (gU.zero, v)) x y)) := by
  letI : Ring A := rg R
  letI : AddCommGroup U := ag gU
  letI : AddCommGroup V := ag gV
  have hrSub (x y : A) : rSub R x y = x - y := rfl
  constructor
  · intro β hβ
    have h0L (v : V) : β gU.zero v = 0 := by
      have h : β gU.zero v + β gU.zero v = β gU.zero v := by
        change R.add (β gU.zero v) (β gU.zero v) = β gU.zero v
        rw [← hβ.1, gU.zero_add]
      simpa using congrArg (· - β gU.zero v) h
    have h0R (a : U) : β a gV.zero = 0 := by
      have h : β a gV.zero + β a gV.zero = β a gV.zero := by
        change R.add (β a gV.zero) (β a gV.zero) = β a gV.zero
        rw [← hβ.2, gV.zero_add]
      simpa using congrArg (· - β a gV.zero) h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x y
      change β x.1 y.2 - β y.1 x.2 = -(β y.1 x.2 - β x.1 y.2)
      abel
    · intro a1 a2 v1 v2 y
      simp only [fromPairing, hrSub]
      change β (gU.add a1 a2) y.2 - β y.1 (gV.add v1 v2) =
        (β a1 y.2 - β y.1 v1) + (β a2 y.2 - β y.1 v2)
      rw [hβ.1, hβ.2]; change (β a1 y.2 + β a2 y.2) - (β y.1 v1 + β y.1 v2) = _; abel
    · intro x a1 a2 v1 v2
      simp only [fromPairing, hrSub]
      change β x.1 (gV.add v1 v2) - β (gU.add a1 a2) x.2 =
        (β x.1 v1 - β a1 x.2) + (β x.1 v2 - β a2 x.2)
      rw [hβ.1, hβ.2]; change (β x.1 v1 + β x.1 v2) - (β a1 x.2 + β a2 x.2) = _; abel
    · intro a1 a2; simp only [fromPairing, hrSub, h0R, sub_self]; rfl
    · intro v1 v2; simp only [fromPairing, hrSub, h0L, sub_self]; rfl
    · intro a v; simp only [fromPairing, hrSub, h0L, sub_zero]
    · intro a v; simp only [fromPairing, hrSub, h0L, zero_sub]; rfl
  · intro ω ⟨halt, haddL, haddR, hpU, hpV⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a1 a2 v
      have hz : gV.add gV.zero gV.zero = gV.zero := gV.zero_add _
      simpa only [hz] using haddL a1 a2 gV.zero gV.zero (gU.zero, v)
    · intro a v1 v2
      have hz : gU.add gU.zero gU.zero = gU.zero := gU.zero_add _
      simpa only [hz] using haddR (a, gV.zero) gU.zero gU.zero v1 v2
    · intro x y
      have hx : x = (gU.add x.1 gU.zero, gV.add gV.zero x.2) := by
        ext <;> simp [show gU.add x.1 gU.zero = x.1 from add_zero x.1,
          show gV.add gV.zero x.2 = x.2 from gV.zero_add x.2]
      have hy : y = (gU.add y.1 gU.zero, gV.add gV.zero y.2) := by
        ext <;> simp [show gU.add y.1 gU.zero = y.1 from add_zero y.1,
          show gV.add gV.zero y.2 = y.2 from gV.zero_add y.2]
      conv_lhs => rw [hx, hy, haddL, haddR, haddR]
      rw [hpU x.1 y.1, hpV x.2 y.2, halt (gU.zero, x.2) (y.1, gV.zero)]
      simp only [fromPairing, hrSub]
      change (0 + ω (x.1, gV.zero) (gU.zero, y.2)) + (-ω (y.1, gV.zero) (gU.zero, x.2) + 0) =
        ω (x.1, gV.zero) (gU.zero, y.2) - ω (y.1, gV.zero) (gU.zero, x.2)
      abel

private lemma part1b (A V : Type) (R : RingData A) (v0 : V) (FA : V → V → A)
    (a1 a2 : V → A) (v1 v2 : V) (_ : a1 v0 = R.zero) (_ : a2 v0 = R.zero) :
    univCurv R FA (a1, v1) (a2, v2) = R.add (FA v1 v2) (rSub R (a1 v2) (a2 v1)) ∧
    univF11 R (a1, v0) (fun _ => R.zero, v2) = a1 v2 ∧
    univF11 R (fun _ => R.zero, v1) (a2, v0) = R.neg (a2 v1) := by
  letI : Ring A := rg R
  refine ⟨rfl, ?_, ?_⟩
  · change a1 v2 + -(0 : A) = a1 v2
    rw [neg_zero, add_zero]
  · change (0 : A) + -(a2 v1) = -(a2 v1)
    exact zero_add _

private lemma natMulG_eq {M : Type} (gM : AbGrp M) (n : ℕ) (x : M) :
    letI : AddCommGroup M := ag gM
    natMulG gM n x = n • x := by
  letI : AddCommGroup M := ag gM
  induction n with
  | zero => rfl
  | succ n ih => rw [natMulG, succ_nsmul', ← ih]; rfl

private def c3 : Perm (Fin 3) := swap 0 1 * swap 1 2
private def t3 : Perm (Fin 3) := swap 0 1

private lemma traceCycle {V M : Type} [AddCommGroup M]
    (T : A →+ M) (hT : ∀ x y, T (x * y) = T (y * x))
    (B : Fin 3 → V → A) (v : Fin 3 → V) :
    T (wedge1List d.ringData 3 (B ∘ c3) v) = T (wedge1List d.ringData 3 B v) := by
  rw [wedgeWord, wedgeWord, map_sum, map_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight (c3 * c3))
    (fun q : Perm (Fin 3) => T ((↑(sign q) : ℤ) • word 3 (fun i => B i (v (q i)))))]
  apply Finset.sum_congr rfl
  intro q _
  have hsign : sign (q * (c3 * c3)) = sign q := by
    have hc : sign c3 = 1 := by decide
    rw [Perm.sign_mul, Perm.sign_mul, hc, mul_one, mul_one]
  change _ = T ((↑(sign (q * (c3 * c3))) : ℤ) •
    word 3 (fun i => B i (v ((q * (c3 * c3)) i))))
  rw [hsign, map_zsmul, map_zsmul]
  congr 1
  change T (B 1 (v (q 0)) * (B 2 (v (q 1)) * (B 0 (v (q 2)) * 1))) =
    T (B 0 (v (q 2)) * (B 1 (v (q 0)) * (B 2 (v (q 1)) * 1)))
  simp only [mul_one]
  rw [← mul_assoc, hT (B 1 (v (q 0)) * B 2 (v (q 1)))]

private lemma antisymOne {V : Type} (B : Fin 1 → V → A) (v : Fin 1 → V) :
    antisymWedge d.ringData 1 B v = B 0 (v 0) := by
  rw [antisym_step, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, add_zero, pow_zero, one_zsmul, antisymWedge]
  exact mul_one (B 0 (v 0))

private lemma wedgeOne {V : Type} (B : Fin 1 → V → A) (v : Fin 1 → V) :
    wedge1List d.ringData 1 B v = B 0 (v 0) := by
  rw [wedge_step, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul, wedge1List]
  exact mul_one (B 0 (v 0))

private lemma wedgeTwo {V : Type} (B : Fin 2 → V → A) (v : Fin 2 → V) :
    wedge1List d.ringData 2 B v =
      B 0 (v 0) * B 1 (v 1) - B 0 (v 1) * B 1 (v 0) := by
  rw [wedge_step, Fin.sum_univ_two]
  simp only [wedgeOne, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
  change B 0 (v 0) * B 1 (v 1) + -(B 0 (v 1) * B 1 (v 0)) = _
  rw [sub_eq_add_neg]

private lemma part4 (V M : Type) (gM : AbGrp M) (T : CyclicTrace d.ringData gM) (v0 : V) :
    (∀ (B : Fin 1 → V → A) (v : Fin 1 → V), (∀ i, B i v0 = d.ringData.zero) →
      T.tr (wedge2Pow d.ringData 1 (univF11 d.ringData) (interleave d.ringData v0 B v)) =
        T.tr (wedge1List d.ringData 1 B v)) ∧
    (∀ (B : Fin 2 → V → A) (v : Fin 2 → V), (∀ i, B i v0 = d.ringData.zero) →
      T.tr (wedge2Pow d.ringData 2 (univF11 d.ringData) (interleave d.ringData v0 B v)) =
        natMulG gM 2 (T.tr (wedge1List d.ringData 2 B v))) ∧
    (∀ (B : Fin 3 → V → A) (v : Fin 3 → V), (∀ i, B i v0 = d.ringData.zero) →
      T.tr (wedge2Pow d.ringData 3 (univF11 d.ringData) (interleave d.ringData v0 B v)) =
        subG gM
          (natMulG gM 3 (T.tr (wedge1List d.ringData 3 B v)))
          (natMulG gM 3 (T.tr (wedge1List d.ringData 3 (swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B) v)))) := by
  letI : AddCommGroup M := ag gM
  let trHom : A →+ M := AddMonoidHom.mk' T.tr T.tr_add
  have hcyc (x y : A) : trHom (x * y) = trHom (y * x) := T.tr_mul_comm x y
  refine ⟨?_, ?_, ?_⟩
  · intro B v hB
    rw [(geom v0 1 B v hB).2.1, antisymOne, wedgeOne]
  · intro B v hB
    rw [(geom v0 2 B v hB).2.1, antisym_step, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, wedgeTwo, natMulG_eq]
    simp only [antisymOne, Fin.val_zero, Fin.val_one, add_zero, zero_add, pow_zero, pow_one,
      one_zsmul, neg_one_zsmul, show (-1 : ℤ) ^ ((1 : ℕ) + 1) = 1 by decide]
    change trHom
      ((B 0 (v 0) * B 1 (v 1) + -(B 0 (v 1) * B 1 (v 0))) +
      (-(B 1 (v 0) * B 0 (v 1)) + B 1 (v 1) * B 0 (v 0))) =
        2 • trHom (B 0 (v 0) * B 1 (v 1) - B 0 (v 1) * B 1 (v 0))
    simp only [map_add, map_neg, map_sub, two_nsmul]
    rw [hcyc (B 1 (v 0)) (B 0 (v 1)), hcyc (B 1 (v 1)) (B 0 (v 0))]
    abel
  · intro B v hB
    rw [(geom v0 3 B v hB).2.1, antisymPerm]
    change trHom (∑ p : Perm (Fin 3), (↑(sign p) : ℤ) •
      wedge1List d.ringData 3 (B ∘ p) v) = _
    rw [map_sum]
    have huniv : (Finset.univ : Finset (Perm (Fin 3))) =
        {1, c3, c3 * c3, t3, t3 * c3, t3 * (c3 * c3)} := by decide
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hs1 : sign (1 : Perm (Fin 3)) = 1 := by decide
    have hsc : sign c3 = 1 := by decide
    have hscc : sign (c3 * c3) = 1 := by decide
    have hst : sign t3 = -1 := by decide
    have hstc : sign (t3 * c3) = -1 := by decide
    have hstcc : sign (t3 * (c3 * c3)) = -1 := by decide
    simp only [hs1, hsc, hscc, hst, hstc, hstcc, Units.val_one, Units.val_neg,
      one_zsmul, neg_one_zsmul]
    have ht_eq : B ∘ ⇑t3 = swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B :=
      (swapAdj_eq ⟨0, Nat.zero_lt_succ 1⟩ B).symm
    have h1 : B ∘ ⇑(1 : Perm (Fin 3)) = B := rfl
    have h2 : B ∘ ⇑(c3 * c3) = (B ∘ c3) ∘ c3 := rfl
    have h3 : B ∘ ⇑(t3 * c3) = (B ∘ t3) ∘ c3 := rfl
    have h4 : B ∘ ⇑(t3 * (c3 * c3)) = ((B ∘ t3) ∘ c3) ∘ c3 := rfl
    simp only [h1, h2, h3, h4, map_neg, traceCycle trHom hcyc, ht_eq]
    unfold subG
    rw [natMulG_eq, natMulG_eq]
    change _ = (3 • trHom (wedge1List d.ringData 3 B v)) -
      (3 • trHom (wedge1List d.ringData 3 (swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B) v))
    simp only [show (3 : ℕ) = 1 + 1 + 1 by rfl, add_nsmul, one_nsmul]
    abel

end OMA.MoHelper

theorem OMA.solution : type_of% @OMA.S_mo_378897.main := by
  refine ⟨OMA.MoHelper.part1a, OMA.MoHelper.part1b, ?_, ?_, ?_, ?_⟩
  · intro A V R v0 k B v hB
    letI : OMA.MoHelper.Data A := ⟨R⟩
    exact OMA.MoHelper.geom v0 k B v hB
  · intro A V R v0 hc k B v hB
    letI : OMA.MoHelper.Data A := ⟨R⟩
    have hg := OMA.MoHelper.geom v0 k B v hB
    have hcol := OMA.MoHelper.collapse (V := V) hc k B v
    exact ⟨hcol, hg.2.1.trans hcol, hg.2.2.trans (congrArg (negPow R (k * (k - 1) / 2)) hcol)⟩
  · intro A V M R gM T v0
    letI : OMA.MoHelper.Data A := ⟨R⟩
    exact OMA.MoHelper.part4 V M gM T v0
  · refine ⟨rfl, rfl, by decide⟩
