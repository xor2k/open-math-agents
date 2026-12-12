import OMAStatements.S_mo_224548

namespace OMA.S_mo_224548_Proof

open OMA.S_mo_224548

private theorem sqrt_eq_of_bounds (s z : Nat) (h1 : s * s ≤ z) (h2 : z < (s + 1) * (s + 1)) :
    Nat.sqrt z = s := by
  have hs1 : Nat.sqrt z * Nat.sqrt z ≤ z := Nat.sqrt_le z
  have hs2 : z < (Nat.sqrt z + 1) * (Nat.sqrt z + 1) := Nat.lt_succ_sqrt z
  rcases Nat.lt_trichotomy (Nat.sqrt z) s with hlt | heq | hgt
  · have hle : Nat.sqrt z + 1 ≤ s := hlt
    have hmul : (Nat.sqrt z + 1) * (Nat.sqrt z + 1) ≤ s * s := Nat.mul_le_mul hle hle
    omega
  · exact heq
  · have hle : s + 1 ≤ Nat.sqrt z := hgt
    have hmul : (s + 1) * (s + 1) ≤ Nat.sqrt z * Nat.sqrt z := Nat.mul_le_mul hle hle
    omega

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold pair unpair
  split
  · rename_i hab
    have h1 : b * b ≤ b * b + a := Nat.le_add_right _ _
    have h2 : b * b + a < (b + 1) * (b + 1) := by
      have : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
        rw [Nat.succ_mul, Nat.mul_succ]; omega
      omega
    have hs : Nat.sqrt (b * b + a) = b := sqrt_eq_of_bounds b (b * b + a) h1 h2
    simp only [hs]
    have hr : b * b + a - b * b = a := Nat.add_sub_cancel_left _ _
    simp only [hr, hab, ↓reduceIte]
  · rename_i hab
    have hba : b ≤ a := Nat.le_of_not_lt hab
    have h1 : a * a ≤ a * a + a + b := by omega
    have h2 : a * a + a + b < (a + 1) * (a + 1) := by
      have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
        rw [Nat.succ_mul, Nat.mul_succ]; omega
      omega
    have hs : Nat.sqrt (a * a + a + b) = a := sqrt_eq_of_bounds a (a * a + a + b) h1 h2
    simp only [hs]
    have hr : a * a + a + b - a * a = a + b := by omega
    simp only [hr]
    have hnot : ¬ (a + b < a) := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : a + b - a = b := Nat.add_sub_cancel_left _ _
    rw [hsub]

private theorem le_pair_right (a b : Nat) : b ≤ pair a b := by
  unfold pair
  split
  · have hbb : b ≤ b * b := Nat.le_mul_self b
    omega
  · omega

private theorem runBase_step (base : Nat → Nat → Nat → Option Nat) (p x t v : Nat)
    (h : runBase base p x t = some v) : runBase base p x (t + 1) = some v := by
  simp [runBase, h]

private theorem evalM_step (base : Nat → Nat → Nat → Option Nat) :
    ∀ t p x v, evalM base p x t = some v → evalM base p x (t + 1) = some v := by
  intro t
  induction t with
  | zero =>
    intro p x v h
    simp [evalM] at h
  | succ k ih =>
    intro p x v h
    rw [evalM] at h ⊢
    dsimp only at h ⊢
    by_cases h0 : p % 4 = 0
    · rw [if_pos h0] at h ⊢
      exact runBase_step base (p / 4) x k v h
    rw [if_neg h0] at h ⊢
    by_cases h1 : p % 4 = 1
    · rw [if_pos h1] at h ⊢
      cases hbody : evalM base (p / 4) x k with
      | none => simp [hbody] at h
      | some B =>
        simp only [hbody] at h
        have hbody' : evalM base (p / 4) x (k + 1) = some B := ih (p / 4) x B hbody
        simp only [hbody']
        by_cases hB : B + 1 ≤ k
        · rw [dif_pos hB] at h
          rw [dif_pos (by omega)]
          exact h
        · rw [dif_neg hB] at h
          simp at h
    rw [if_neg h1] at h ⊢
    by_cases h2 : p % 4 = 2
    · rw [if_pos h2] at h ⊢
      split at h
      · rename_i hWV
        have hWV' : x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2 ≤ k + 1 ∧
            2 ^ (x ^ (unpair (unpair (p / 4)).2).1 + (unpair (unpair (p / 4)).2).1) *
              (x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2 + 1) ≤ k + 1 :=
          ⟨Nat.le_succ_of_le hWV.1, Nat.le_succ_of_le hWV.2⟩
        rw [dif_pos hWV']
        have hmin1 : Nat.min (x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2) k =
            x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2 :=
          Nat.min_eq_left hWV.1
        have hmin2 : Nat.min (x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2) (k + 1) =
            x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2 :=
          Nat.min_eq_left hWV'.1
        rw [hmin1] at h
        rw [hmin2]
        exact h
      · simp at h
    rw [if_neg h2] at h ⊢
    split at h
    · rename_i hw
      rw [if_pos hw]
      exact ih _ _ v h
    · rename_i hw
      rw [if_neg hw]
      exact h

private theorem evalM_mono (base : Nat → Nat → Nat → Option Nat) (p x t₁ t₂ v : Nat)
    (hle : t₁ ≤ t₂) (h : evalM base p x t₁ = some v) : evalM base p x t₂ = some v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact evalM_step base _ p x v ih

private def Ldiag (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat) (pT : Nat) : Nat → Prop :=
  fun x => evalM base (4 * pT + 1) x (T x + 2) = some 1

private theorem evalM_diag (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat) (pT : Nat)
    (hpT : ∀ x, evalM base pT x (T x) = some (T x)) (x : Nat) :
    evalM base (4 * pT + 1) x (T x + 2) =
      match evalM base (unpair x).1 x (T x) with
      | some v => some (if v % 2 = 1 then 0 else 1)
      | none => some 0 := by
  rw [show T x + 2 = (T x + 1) + 1 by omega]
  rw [evalM]
  have hmod : (4 * pT + 1) % 4 = 1 := by omega
  have hdiv : (4 * pT + 1) / 4 = pT := by omega
  have h10 : ((1 : Nat) = 0) = False := by simp
  simp only [hmod, hdiv, h10, ↓reduceIte]
  have hclock : evalM base pT x (T x + 1) = some (T x) :=
    evalM_mono base pT x (T x) (T x + 1) _ (Nat.le_succ _) (hpT x)
  rw [hclock]
  simp only [Nat.le_refl, ↓reduceDIte]
  try rfl

private theorem inDTIME_diag (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat) (pT : Nat)
    (hpT : ∀ x, evalM base pT x (T x) = some (T x)) :
    InDTIME base (fun n => T n + 2) (Ldiag base T pT) := by
  refine ⟨4 * pT + 1, fun x => ?_⟩
  have hd := evalM_diag base T pT hpT x
  cases hsim : evalM base (unpair x).1 x (T x) with
  | none =>
    simp only [hsim] at hd
    refine ⟨0, hd, ?_⟩
    simp [Ldiag, hd]
  | some v =>
    simp only [hsim] at hd
    refine ⟨if v % 2 = 1 then 0 else 1, hd, ?_⟩
    unfold Ldiag
    rw [hd]
    by_cases hv : v % 2 = 1 <;> simp [hv]

private theorem not_inDTIME_diag (base : Nat → Nat → Nat → Option Nat) (T f : Nat → Nat) (pT : Nat)
    (hpT : ∀ x, evalM base pT x (T x) = some (T x))
    (hdom : ∀ q : Nat, ∃ y : Nat, f (pair q y) ≤ T (pair q y)) :
    ¬ InDTIME base f (Ldiag base T pT) := by
  rintro ⟨q, hq⟩
  obtain ⟨y, hy⟩ := hdom q
  obtain ⟨v, hv_eval, hv_iff⟩ := hq (pair q y)
  have hv_T : evalM base q (pair q y) (T (pair q y)) = some v :=
    evalM_mono base q (pair q y) _ _ v hy hv_eval
  have hunp : (unpair (pair q y)).1 = q := by rw [unpair_pair]
  have hd := evalM_diag base T pT hpT (pair q y)
  rw [hunp, hv_T] at hd
  have hL : Ldiag base T pT (pair q y) ↔ (if v % 2 = 1 then 0 else 1) = 1 := by
    unfold Ldiag
    rw [hd]
    show (some (if v % 2 = 1 then 0 else 1) = some 1) ↔ _
    constructor
    · intro h; exact Option.some.inj h
    · intro h; rw [h]
  by_cases hv1 : v % 2 = 1
  · have hL1 : Ldiag base T pT (pair q y) := hv_iff.mpr hv1
    have hcontra := hL.mp hL1
    simp [hv1] at hcontra
  · have hL1 : Ldiag base T pT (pair q y) := hL.mpr (by simp [hv1])
    exact hv1 (hv_iff.mp hL1)

private theorem scanWitness_spec (chk : Nat → Option Nat) (W : Nat) :
    (scanWitness chk W = 0 ∨ scanWitness chk W = 1) ∧
    (scanWitness chk W = 1 ↔ ∃ w, w < W ∧ ∃ v, chk w = some v ∧ v % 2 = 1) := by
  induction W with
  | zero =>
    simp [scanWitness]
  | succ n ih =>
    unfold scanWitness
    cases hchk : chk n with
    | none =>
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      constructor
      · rintro ⟨w, hw, v, hv⟩
        exact ⟨w, Nat.lt_succ_of_lt hw, v, hv⟩
      · rintro ⟨w, hw, v, hv1, hv2⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | rfl
        · exact ⟨w, hlt, v, hv1, hv2⟩
        · rw [hchk] at hv1; contradiction
    | some v =>
      by_cases hv : v % 2 = 1
      · simp only [hv, ↓reduceIte]
        constructor
        · simp
        · constructor
          · intro _
            exact ⟨n, Nat.lt_succ_self n, v, hchk, hv⟩
          · intro _
            simp
      · simp only [hv, ↓reduceIte]
        refine ⟨ih.1, ?_⟩
        rw [ih.2]
        constructor
        · rintro ⟨w, hw, v', hv'⟩
          exact ⟨w, Nat.lt_succ_of_lt hw, v', hv'⟩
        · rintro ⟨w, hw, v', hv1, hv2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | rfl
          · exact ⟨w, hlt, v', hv1, hv2⟩
          · rw [hchk] at hv1
            injection hv1 with heq
            subst heq
            exact absurd hv2 hv

private theorem succ_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [Nat.pow_succ]
    omega

private theorem exp_time_bound (kw kt x : Nat) :
    2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) + 1 ≤ 2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) := by
  have h1 : x ^ kt + kt + 1 ≤ 2 ^ (x ^ kt + kt) := succ_le_two_pow _
  have h2 : 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) ≤ 2 ^ (x ^ kw + kw) * 2 ^ (x ^ kt + kt) :=
    Nat.mul_le_mul_left _ h1
  rw [← Nat.pow_add] at h2
  have h3 : 2 ^ (x ^ kw + kw + (x ^ kt + kt)) + 1 ≤ 2 ^ (x ^ kw + kw + (x ^ kt + kt) + 1) := by
    have hp : 1 ≤ 2 ^ (x ^ kw + kw + (x ^ kt + kt)) := Nat.one_le_pow _ 2 (by decide)
    rw [Nat.pow_succ]
    omega
  have hexp : x ^ kw + kw + (x ^ kt + kt) + 1 ≤ x ^ (kw + kt + 3) + (kw + kt + 3) := by
    rcases Nat.lt_trichotomy x 1 with hx0 | rfl | hx2
    · have : x = 0 := by omega
      subst this
      have ha : 0 ^ kw ≤ 1 := by cases kw <;> simp
      have hb : 0 ^ kt ≤ 1 := by cases kt <;> simp
      have hc : 0 ^ (kw + kt + 3) = 0 := by simp
      omega
    · simp only [Nat.one_pow]
      omega
    · have hx1 : 1 ≤ x := by omega
      have hpow1 : x ^ kw ≤ x ^ (kw + kt + 2) := Nat.pow_le_pow_right hx1 (by omega)
      have hpow2 : x ^ kt ≤ x ^ (kw + kt + 2) := Nat.pow_le_pow_right hx1 (by omega)
      have hmul : 2 * x ^ (kw + kt + 2) ≤ x * x ^ (kw + kt + 2) :=
        Nat.mul_le_mul_right _ hx2
      have h5 : x ^ (kw + kt + 3) = x * x ^ (kw + kt + 2) := by
        show x ^ ((kw + kt + 2) + 1) = _
        exact Nat.pow_succ'
      omega
  have h4 : 2 ^ (x ^ kw + kw + (x ^ kt + kt) + 1) ≤ 2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) :=
    Nat.pow_le_pow_right (by decide) hexp
  omega

private theorem inNP_imp_inEXP (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop)
    (hNP : InNP base L) : InEXP base L := by
  obtain ⟨pv, kw, kt, htot, hspec⟩ := hNP
  refine ⟨kw + kt + 3, 4 * pair pv (pair kw kt) + 2, fun x => ?_⟩
  show ∃ v, evalM base (4 * pair pv (pair kw kt) + 2) x (2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3))) = some v ∧ (L x ↔ v % 2 = 1)
  have hbound := exp_time_bound kw kt x
  have hW_pos : 1 ≤ 2 ^ (x ^ kw + kw) := Nat.one_le_pow _ 2 (by decide)
  have hV_le : x ^ kt + kt + 1 ≤ 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) :=
    Nat.le_mul_of_pos_left _ hW_pos
  obtain ⟨t, hT_eq⟩ : ∃ t, 2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) = t + 1 :=
    ⟨2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) - 1, by omega⟩
  have hV_t : x ^ kt + kt ≤ t := by omega
  have hWV_t : 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) ≤ t := by omega
  have heval : evalM base (4 * pair pv (pair kw kt) + 2) x (t + 1) =
      some (scanWitness (fun w => evalM base pv (pair x w) (x ^ kt + kt)) (2 ^ (x ^ kw + kw))) := by
    rw [evalM]
    have hmod : (4 * pair pv (pair kw kt) + 2) % 4 = 2 := by omega
    have hdiv : (4 * pair pv (pair kw kt) + 2) / 4 = pair pv (pair kw kt) := by omega
    have h20 : ((2 : Nat) = 0) = False := by simp
    have h21 : ((2 : Nat) = 1) = False := by simp
    simp only [hmod, hdiv, h20, h21, ↓reduceIte, unpair_pair]
    simp only [hV_t, hWV_t, and_self, ↓reduceDIte, Nat.min_eq_left hV_t]
  rw [hT_eq]
  have hscan := scanWitness_spec (fun w => evalM base pv (pair x w) (x ^ kt + kt)) (2 ^ (x ^ kw + kw))
  refine ⟨_, heval, ?_⟩
  rw [hspec x, ← hscan.2]
  rcases hscan.1 with h0 | h1
  · rw [h0]; try simp
  · rw [h1]; try simp

private theorem pair_self_sq_zero : pair 0 (0 * 0) = 0 := by decide
private theorem pair_self_sq_one : pair 1 (1 * 1) = 3 := by decide
private theorem pair_self_sq_le (a : Nat) (ha : 2 ≤ a) : pair a (a * a) ≤ a ^ 5 := by
  have hlt : a < a * a := by
    have : a * 1 < a * a := Nat.mul_lt_mul_of_pos_left ha (by omega)
    simpa using this
  unfold pair
  simp only [hlt, ↓reduceIte]
  have h4 : (a * a) * (a * a) = a ^ 4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have ha4 : a ≤ a ^ 4 := by
    have : a ^ 1 ≤ a ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    simpa using this
  have h2a4 : 2 * a ^ 4 ≤ a * a ^ 4 := Nat.mul_le_mul_right _ ha
  have h5 : a * a ^ 4 = a ^ 5 := by
    rw [← Nat.pow_succ']
  omega

private theorem pad_bound (a c K : Nat) (hK : 5 * c + 3 ^ c + 2 ≤ K) :
    pair a (a * a) ^ c + c + 1 ≤ a ^ K + K := by
  have h3c : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by decide)
  have hK' : 5 * c + 2 ≤ K := by
    generalize 3 ^ c = d at hK h3c
    omega
  rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha2
  · have : a = 0 := by omega
    subst this
    rw [pair_self_sq_zero]
    have h0c : 0 ^ c ≤ 1 := by cases c <;> simp
    generalize 0 ^ K = g
    generalize 0 ^ c = g' at h0c ⊢
    omega
  · rw [pair_self_sq_one]
    simp only [Nat.one_pow]
    generalize 3 ^ c = d at hK h3c ⊢
    omega
  · have ha1 : 1 ≤ a := by omega
    have hy : pair a (a * a) ≤ a ^ 5 := pair_self_sq_le a ha2
    have hpow1 : pair a (a * a) ^ c ≤ (a ^ 5) ^ c := Nat.pow_le_pow_left hy c
    rw [← Nat.pow_mul] at hpow1
    have hpow2 : a ^ (5 * c) ≤ a ^ K :=
      Nat.pow_le_pow_right ha1 (by omega)
    generalize pair a (a * a) ^ c = P at hpow1 ⊢
    generalize a ^ (5 * c) = Q at hpow1 hpow2
    generalize a ^ K = R at hpow2 ⊢
    omega

private theorem evalM_pad_unfold (base : Nat → Nat → Nat → Option Nat)
    (pv kw a w t : Nat) :
    evalM base (4 * pair pv kw + 3) (pair a w) (t + 1) =
      if w < 2 ^ (pair a (a * a) ^ kw + kw) then
        evalM base pv (pair (pair a (a * a)) w) t
      else some 0 := by
  rw [evalM]
  have hmod : (4 * pair pv kw + 3) % 4 = 3 := by omega
  have hdiv : (4 * pair pv kw + 3) / 4 = pair pv kw := by omega
  have hne0 : ((3 : Nat) = 0) = False := by simp
  have hne1 : ((3 : Nat) = 1) = False := by simp
  have hne2 : ((3 : Nat) = 2) = False := by simp
  simp only [hmod, hdiv, hne0, hne1, hne2, ↓reduceIte, unpair_pair]

private theorem inNP_pad (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop)
    (hNP : InNP base L) : InNP base (fun x => L (pair x (x * x))) := by
  obtain ⟨pv, kw, kt, htot, hspec⟩ := hNP
  refine ⟨4 * pair pv kw + 3, 5 * kw + 3 ^ kw + 2, 5 * kt + 3 ^ kt + 2, ?_, ?_⟩
  · intro a w _
    have hpad_t : pair a (a * a) ^ kt + kt + 1 ≤
        a ^ (5 * kt + 3 ^ kt + 2) + (5 * kt + 3 ^ kt + 2) :=
      pad_bound a kt _ (Nat.le_refl _)
    obtain ⟨t, hT_eq⟩ : ∃ t, a ^ (5 * kt + 3 ^ kt + 2) + (5 * kt + 3 ^ kt + 2) = t + 1 :=
      ⟨a ^ (5 * kt + 3 ^ kt + 2) + (5 * kt + 3 ^ kt + 2) - 1, by omega⟩
    have hle_t : pair a (a * a) ^ kt + kt ≤ t := by omega
    rw [hT_eq, evalM_pad_unfold]
    by_cases hw_inner : w < 2 ^ (pair a (a * a) ^ kw + kw)
    · simp only [hw_inner, ↓reduceIte]
      obtain ⟨v, hv⟩ := htot (pair a (a * a)) w hw_inner
      exact ⟨v, evalM_mono base pv (pair (pair a (a * a)) w) _ t v hle_t hv⟩
    · simp only [hw_inner, ↓reduceIte]
      exact ⟨0, rfl⟩
  · intro a
    have hpad_w : pair a (a * a) ^ kw + kw + 1 ≤
        a ^ (5 * kw + 3 ^ kw + 2) + (5 * kw + 3 ^ kw + 2) :=
      pad_bound a kw _ (Nat.le_refl _)
    have hpad_w' : pair a (a * a) ^ kw + kw ≤ a ^ (5 * kw + 3 ^ kw + 2) + (5 * kw + 3 ^ kw + 2) := by
      omega
    have hpad_t : pair a (a * a) ^ kt + kt + 1 ≤
        a ^ (5 * kt + 3 ^ kt + 2) + (5 * kt + 3 ^ kt + 2) :=
      pad_bound a kt _ (Nat.le_refl _)
    obtain ⟨t, hT_eq⟩ : ∃ t, a ^ (5 * kt + 3 ^ kt + 2) + (5 * kt + 3 ^ kt + 2) = t + 1 :=
      ⟨a ^ (5 * kt + 3 ^ kt + 2) + (5 * kt + 3 ^ kt + 2) - 1, by omega⟩
    have hle_t : pair a (a * a) ^ kt + kt ≤ t := by omega
    show L (pair a (a * a)) ↔ _
    rw [hspec (pair a (a * a))]
    constructor
    · rintro ⟨w, hw, v, hv, hv1⟩
      have hw' : w < 2 ^ (a ^ (5 * kw + 3 ^ kw + 2) + (5 * kw + 3 ^ kw + 2)) :=
        Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hpad_w')
      refine ⟨w, hw', v, ?_, hv1⟩
      rw [hT_eq, evalM_pad_unfold]
      simp only [hw, ↓reduceIte]
      exact evalM_mono base pv (pair (pair a (a * a)) w) _ t v hle_t hv
    · rintro ⟨w, _, v, hv, hv1⟩
      rw [hT_eq, evalM_pad_unfold] at hv
      by_cases hw_inner : w < 2 ^ (pair a (a * a) ^ kw + kw)
      · simp only [hw_inner, ↓reduceIte] at hv
        obtain ⟨v₀, hv₀⟩ := htot (pair a (a * a)) w hw_inner
        have hv₀_t : evalM base pv (pair (pair a (a * a)) w) t = some v₀ :=
          evalM_mono base pv (pair (pair a (a * a)) w) _ t v₀ hle_t hv₀
        rw [hv₀_t] at hv
        injection hv with heq
        subst heq
        exact ⟨w, hw_inner, v₀, hv₀, hv1⟩
      · simp only [hw_inner, ↓reduceIte] at hv
        injection hv with heq
        subst heq
        simp at hv1

end OMA.S_mo_224548_Proof

theorem OMA.solution : type_of% @OMA.S_mo_224548.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact OMA.S_mo_224548_Proof.unpair_pair
  · exact OMA.S_mo_224548_Proof.evalM_mono
  · intro base T f ⟨pT, hpT⟩ hdom
    exact ⟨OMA.S_mo_224548_Proof.Ldiag base T pT,
      OMA.S_mo_224548_Proof.inDTIME_diag base T pT hpT,
      OMA.S_mo_224548_Proof.not_inDTIME_diag base T f pT hpT hdom⟩
  · intro base T ⟨pT, hpT⟩ hsuper
    refine ⟨OMA.S_mo_224548_Proof.Ldiag base T pT,
      OMA.S_mo_224548_Proof.inDTIME_diag base T pT hpT, ?_⟩
    rintro ⟨k, c, hP⟩
    obtain ⟨N, hN⟩ := hsuper k c
    refine OMA.S_mo_224548_Proof.not_inDTIME_diag base T (fun n => n ^ k + c) pT hpT ?_ hP
    intro q
    exact ⟨N, hN (OMA.S_mo_224548.pair q N) (OMA.S_mo_224548_Proof.le_pair_right q N)⟩
  · intro base T ⟨pT, hpT⟩ hsuper hsub
    refine ⟨OMA.S_mo_224548_Proof.Ldiag base T pT,
      hsub _ (OMA.S_mo_224548_Proof.inDTIME_diag base T pT hpT), ?_⟩
    rintro ⟨k, c, hP⟩
    obtain ⟨N, hN⟩ := hsuper k c
    refine OMA.S_mo_224548_Proof.not_inDTIME_diag base T (fun n => n ^ k + c) pT hpT ?_ hP
    intro q
    exact ⟨N, hN (OMA.S_mo_224548.pair q N) (OMA.S_mo_224548_Proof.le_pair_right q N)⟩
  · intro base hPeqNP T ⟨pT, hpT⟩ hsuper hsub
    have hsep := OMA.S_mo_224548_Proof.inDTIME_diag base T pT hpT
    have hNP : OMA.S_mo_224548.InNP base (OMA.S_mo_224548_Proof.Ldiag base T pT) := hsub _ hsep
    obtain ⟨k, c, hP⟩ := hPeqNP _ hNP
    obtain ⟨N, hN⟩ := hsuper k c
    refine OMA.S_mo_224548_Proof.not_inDTIME_diag base T (fun n => n ^ k + c) pT hpT ?_ hP
    intro q
    exact ⟨N, hN (OMA.S_mo_224548.pair q N) (OMA.S_mo_224548_Proof.le_pair_right q N)⟩
  · exact OMA.S_mo_224548_Proof.inNP_imp_inEXP
  · intro base T ⟨pT, hpT⟩ hsuperExp hsub
    have hNP : OMA.S_mo_224548.InNP base (OMA.S_mo_224548_Proof.Ldiag base T pT) :=
      hsub _ (OMA.S_mo_224548_Proof.inDTIME_diag base T pT hpT)
    obtain ⟨k, hEXP⟩ := OMA.S_mo_224548_Proof.inNP_imp_inEXP base _ hNP
    obtain ⟨N, hN⟩ := hsuperExp k
    refine OMA.S_mo_224548_Proof.not_inDTIME_diag base T (fun n => 2 ^ (n ^ k + k)) pT hpT ?_ hEXP
    intro q
    exact ⟨N, hN (OMA.S_mo_224548.pair q N) (OMA.S_mo_224548_Proof.le_pair_right q N)⟩
  · intro base T₀ T hNPsub ⟨pT, hpT⟩ hdom hsub
    have hNP : OMA.S_mo_224548.InNP base (OMA.S_mo_224548_Proof.Ldiag base T pT) :=
      hsub _ (OMA.S_mo_224548_Proof.inDTIME_diag base T pT hpT)
    exact OMA.S_mo_224548_Proof.not_inDTIME_diag base T T₀ pT hpT hdom (hNPsub _ hNP)
  · exact OMA.S_mo_224548_Proof.inNP_pad
