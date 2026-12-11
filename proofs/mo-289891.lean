import OMAStatements.S_mo_289891
import Mathlib.Data.Fin.Basic

namespace OMA.S_mo_289891_aux

open OMA.S_mo_289891

private lemma bump_comm {n : ℕ} (i j : Fin n) (e : Fin n → ℕ) :
    bumpIdx i (bumpIdx j e) = bumpIdx j (bumpIdx i e) := by
  by_cases hij : i = j
  · subst j
    rfl
  · funext k
    by_cases hki : k = i
    · subst k
      simp [bumpIdx, hij]
    · by_cases hkj : k = j
      · subst k
        simp [bumpIdx, hki]
      · simp [bumpIdx, hki, hkj]

private lemma mixed_comm {n : ℕ} (i j : Fin n) (H : FPS n) :
    dQ i (dP j H) = dP j (dQ i H) := by
  funext eq ep
  dsimp [dQ, dP]
  ring

private lemma q_comm {n : ℕ} (i j : Fin n) (H : FPS n) :
    dQ i (dQ j H) = dQ j (dQ i H) := by
  by_cases hij : i = j
  · subst j
    rfl
  · funext eq ep
    dsimp [dQ]
    rw [bump_comm j i eq]
    have hi : bumpIdx j eq i = eq i := by simp [bumpIdx, hij]
    have hj : bumpIdx i eq j = eq j := by simp [bumpIdx, Ne.symm hij]
    rw [hi, hj]
    ring

private lemma p_comm {n : ℕ} (i j : Fin n) (H : FPS n) :
    dP i (dP j H) = dP j (dP i H) := by
  by_cases hij : i = j
  · subst j
    rfl
  · funext eq ep
    dsimp [dP]
    rw [bump_comm j i ep]
    have hi : bumpIdx j ep i = ep i := by simp [bumpIdx, hij]
    have hj : bumpIdx i ep j = ep j := by simp [bumpIdx, Ne.symm hij]
    rw [hi, hj]
    ring

private lemma sum_zero {n : ℕ} (f : Fin n → ℚ) (hf : ∀ i, f i = 0) :
    finSumQ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f 0 + finSumQ n (fun i => f i.succ) = 0
    rw [hf 0, zero_add]
    exact ih (fun i => f i.succ) (fun i => hf i.succ)

private lemma ham_closed {n : ℕ} (H : FPS n) :
    isSymplecticClosed (hamVF H).1 (hamVF H).2 := by
  refine ⟨?_, fun i j => p_comm j i H, ?_⟩
  · intro i j
    funext eq ep
    have h := congrFun (congrFun (q_comm j i H) eq) ep
    dsimp [hamVF, dQ] at h ⊢
    rw [mul_neg, mul_neg, h]
  · intro i j eq ep
    have h := congrFun (congrFun (mixed_comm j i H) eq) ep
    dsimp [hamVF, dQ, dP] at h ⊢
    rw [mul_neg, ← h, add_neg_cancel]

private lemma closed_div {n : ℕ} (A B : Fin n → FPS n)
    (h : isSymplecticClosed A B) (eq ep : Fin n → ℕ) : divVF A B eq ep = 0 :=
  sum_zero _ (fun i => h.2.2 i i eq ep)

private lemma one_idx (e : Fin 1 → ℕ) : (fun _ : Fin 1 => e 0) = e := by
  funext i
  rw [Fin.eq_zero i]

private lemma rat_succ_ne (k : ℕ) : ((k + 1 : ℕ) : ℚ) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero k

private lemma one_ham (A B : Fin 1 → FPS 1)
    (h : ∀ eq ep, dQ 0 (A 0) eq ep + dP 0 (B 0) eq ep = 0) :
    ∃ H : FPS 1, hamVF H = (A, B) := by
  let H : FPS 1 := fun eq ep =>
    match ep 0 with
    | k + 1 => A 0 eq (fun _ => k) / ((k + 1 : ℕ) : ℚ)
    | 0 =>
      match eq 0 with
      | m + 1 => -(B 0 (fun _ => m) ep) / ((m + 1 : ℕ) : ℚ)
      | 0 => 0
  have hb (e : Fin 1 → ℕ) : bumpIdx 0 e 0 = e 0 + 1 := by simp [bumpIdx]
  refine ⟨H, Prod.ext ?_ ?_⟩
  · funext i eq ep
    rw [Fin.eq_zero i]
    dsimp only [hamVF, dP, H]
    rw [hb]
    change ((ep 0 + 1 : ℕ) : ℚ) *
      (A 0 eq (fun _ => ep 0) / ((ep 0 + 1 : ℕ) : ℚ)) = A 0 eq ep
    rw [one_idx ep, mul_div_cancel₀ _ (rat_succ_ne _)]
  · funext i eq ep
    rw [Fin.eq_zero i]
    dsimp only [hamVF, dQ, H]
    cases hp : ep 0 with
    | zero =>
      rw [hb]
      change -(((eq 0 + 1 : ℕ) : ℚ) *
        (-(B 0 (fun _ => eq 0) ep) / ((eq 0 + 1 : ℕ) : ℚ))) = B 0 eq ep
      rw [one_idx eq, neg_div, mul_neg, mul_div_cancel₀ _ (rat_succ_ne _), neg_neg]
    | succ k =>
      change -(((eq 0 + 1 : ℕ) : ℚ) *
        (A 0 (bumpIdx 0 eq) (fun _ => k) / ((k + 1 : ℕ) : ℚ))) = B 0 eq ep
      have he : bumpIdx (0 : Fin 1) (fun _ => k) = ep := by
        funext j
        rw [Fin.eq_zero j]
        simpa [bumpIdx] using hp.symm
      have hz := h eq (fun _ => k)
      dsimp only [dQ, dP] at hz
      rw [he] at hz
      have ha : ((eq 0 + 1 : ℕ) : ℚ) * A 0 (bumpIdx 0 eq) (fun _ => k) =
          -(((k + 1 : ℕ) : ℚ) * B 0 eq ep) := by
        calc
          _ = (((eq 0 + 1 : ℕ) : ℚ) * A 0 (bumpIdx 0 eq) (fun _ => k) +
              ((k + 1 : ℕ) : ℚ) * B 0 eq ep) - ((k + 1 : ℕ) : ℚ) * B 0 eq ep := by ring
          _ = _ := by rw [hz, zero_sub]
      rw [← mul_div_assoc, ha, neg_div, mul_div_cancel_left₀ _ (rat_succ_ne _), neg_neg]

private lemma bump_zero_iff {n : ℕ} (i : Fin n) (e : Fin n → ℕ) :
    bumpIdx i e = bumpIdx i (fun _ => 0) ↔ e = (fun _ => 0) := by
  constructor
  · intro h
    funext j
    by_cases hj : j = i
    · subst j
      simpa [bumpIdx] using congrFun h i
    · simpa [bumpIdx, hj] using congrFun h j
  · intro h
    rw [h]

private noncomputable def constantCoeff {n : ℕ} (eq ep : Fin n → ℕ) : ℚ :=
  letI := Classical.decEq (Fin n → ℕ)
  if eq = (fun _ => 0) ∧ ep = (fun _ => 0) then 1 else 0

private lemma q_var {n : ℕ} (i : Fin n) (eq ep : Fin n → ℕ) :
    dQ i (varQ i) eq ep = constantCoeff eq ep := by
  classical
  by_cases h : eq = (fun _ => 0) ∧ ep = (fun _ => 0)
  · have hb : bumpIdx i eq = bumpIdx i (fun _ => 0) ∧ ep = (fun _ => 0) :=
      ⟨(bump_zero_iff i eq).2 h.1, h.2⟩
    simp [dQ, varQ, constantCoeff, if_pos hb, if_pos h, congrFun h.1 i]
  · have hb : ¬ (bumpIdx i eq = bumpIdx i (fun _ => 0) ∧ ep = (fun _ => 0)) :=
      fun hh => h ⟨(bump_zero_iff i eq).1 hh.1, hh.2⟩
    simp [dQ, varQ, constantCoeff, if_neg hb, if_neg h]

private lemma sum_two {m : ℕ} (f : Fin (m + 2) → ℚ)
    (hf : ∀ i : Fin (m + 2), 2 ≤ i.val → f i = 0) :
    finSumQ (m + 2) f = f 0 + f 1 := by
  dsimp [finSumQ]
  have hz : finSumQ m (fun i => f i.succ.succ) = 0 := by
    apply sum_zero
    intro i
    apply hf
    simp only [Fin.val_succ]
    omega
  rw [hz, add_zero]

private lemma counter_properties (m : ℕ) (hn : 2 ≤ m + 2) :
    (∀ eq ep, divVF (counterVF (m + 2) hn).1 (counterVF (m + 2) hn).2 eq ep = 0) ∧
    ¬ isSymplecticClosed (counterVF (m + 2) hn).1 (counterVF (m + 2) hn).2 := by
  let A := (counterVF (m + 2) hn).1
  have h0 : A 0 = varQ 0 := by
    simp [A, counterVF]
  have h1 : A 1 = (fun eq ep => -(varQ 1 eq ep)) := by
    have hn10 : (1 : Fin (m + 2)) ≠ 0 := by
      intro he
      have hv := congrArg Fin.val he
      change 1 = 0 at hv
      omega
    simp [A, counterVF, hn10]
  have hrest (i : Fin (m + 2)) (hi : 2 ≤ i.val) : A i = (fun _ _ => 0) := by
    have hi0 : i ≠ (0 : Fin (m + 2)) := by
      intro he
      have hv := congrArg Fin.val he
      change i.val = 0 at hv
      omega
    have hi1 : i ≠ (1 : Fin (m + 2)) := by
      intro he
      have hv := congrArg Fin.val he
      change i.val = 1 at hv
      omega
    simp [A, counterVF, hi0, hi1]
  constructor
  · intro eq ep
    change finSumQ (m + 2) (fun i => dQ i (A i) eq ep + dP i (fun _ _ => 0) eq ep) = 0
    rw [sum_two]
    · simp only [h0, h1, dP, mul_zero, add_zero]
      have hneg : dQ (1 : Fin (m + 2)) (fun eq ep => -(varQ 1 eq ep)) eq ep =
          -(dQ 1 (varQ 1) eq ep) := by simp only [dQ, mul_neg]
      rw [hneg, q_var, q_var, add_neg_cancel]
    · intro i hi
      simp [hrest i hi, dQ, dP]
  · intro h
    have hz := h.2.2 0 0 (fun _ => 0) (fun _ => 0)
    change dQ 0 (A 0) (fun _ => 0) (fun _ => 0) +
      dP 0 (fun _ _ => 0) (fun _ => 0) (fun _ => 0) = 0 at hz
    rw [h0, q_var] at hz
    simp [constantCoeff, dP] at hz

end OMA.S_mo_289891_aux

open OMA.S_mo_289891 OMA.S_mo_289891_aux in
theorem OMA.solution : type_of% @OMA.S_mo_289891.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n H
    exact ⟨fun i j => mixed_comm i j H, fun i j => q_comm i j H,
      fun i j => p_comm i j H, ham_closed H, closed_div _ _ (ham_closed H)⟩
  · exact fun _ => closed_div
  · intro A B
    have hdiag (h : ∀ eq ep, divVF A B eq ep = 0) (eq ep : Fin 1 → ℕ) :
        dQ 0 (A 0) eq ep + dP 0 (B 0) eq ep = 0 := by
      simpa [divVF, finSumQ] using h eq ep
    constructor
    · refine ⟨?_, closed_div A B⟩
      intro h
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
      · intro i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
      · intro i j eq ep
        rw [Fin.eq_zero i, Fin.eq_zero j]
        exact hdiag h eq ep
    · refine ⟨fun h => one_ham A B (hdiag h), ?_⟩
      rintro ⟨H, hH⟩
      have hc := ham_closed H
      rw [hH] at hc
      exact closed_div A B hc
  · intro n hn
    rcases n with _ | _ | m
    · omega
    · omega
    · obtain ⟨hd, hc⟩ := counter_properties m hn
      refine ⟨hd, hc, ?_⟩
      intro H hH
      have hh := ham_closed H
      rw [hH] at hh
      exact hc hh
  · intro L H hL hper hdiff
    have h := hdiff 0 L 0
    rw [hper 0 0, sub_self] at h
    exact hL (neg_eq_zero.mp h.symm)
