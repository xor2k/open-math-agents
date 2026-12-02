import OMAStatements.S_mo_441780

namespace OMA
open S_mo_441780

/- The parallel firing counts attain each entry of the bounded table. -/
private def fire (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, 0 => k + fire k r 1
  | r+1, j+1 => (fire k r j + fire k r (j+2)) / 2

private theorem cap_zero {k j : ℕ} (h : k ≤ j) : cap k j = 0 := by
  simp [cap, Nat.sub_eq_zero_of_le h, tri]

private theorem cap_drop (k j : ℕ) : cap k j = cap k (j+1) + (k-j) := by
  by_cases h : k ≤ j
  · rw [cap_zero h, cap_zero (by omega : k ≤ j+1), Nat.sub_eq_zero_of_le h]
  · have e : k-j = (k-(j+1))+1 := by omega
    unfold cap
    rw [e, tri]

private theorem cap_center (k : ℕ) : k + cap k 1 = cap k 0 := by
  simpa [Nat.add_comm] using (cap_drop k 0).symm

private theorem cap_second {k j : ℕ} (h : j < k) :
    cap k j + cap k (j+2) = 2 * cap k (j+1) + 1 := by
  have h₁ := cap_drop k j
  have h₂ := cap_drop k (j+1)
  change cap k (j+1) = cap k (j+2) + (k-(j+1)) at h₂
  omega

private theorem cap_average (k j : ℕ) :
    (cap k j + cap k (j+2))/2 = cap k (j+1) := by
  by_cases h : j < k
  · rw [cap_second h]
    omega
  · rw [cap_zero (by omega : k ≤ j), cap_zero (by omega : k ≤ j+1),
      cap_zero (by omega : k ≤ j+2)]

private theorem fire_bound (k r j : ℕ) : fire k r j ≤ cap k j := by
  induction r generalizing j with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    cases j with
    | zero =>
      rw [fire, ← cap_center k]
      exact Nat.add_le_add_left (ih 1) k
    | succ j =>
      rw [fire, ← cap_average k j]
      exact Nat.div_le_div_right (Nat.add_le_add (ih j) (ih (j+2)))

private theorem fire_increase (k r j : ℕ) : fire k r j ≤ fire k (r+1) j := by
  induction r generalizing j with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    cases j with
    | zero =>
      simp only [fire]
      exact Nat.add_le_add_left (ih 1) k
    | succ j =>
      simp only [fire]
      exact Nat.div_le_div_right (Nat.add_le_add (ih j) (ih (j+2)))

private theorem fire_valid (k T : ℕ) : valid k T (fire k) := by
  refine ⟨fun _ => rfl, fun r j _ => fire_bound k r j, fun _ _ => le_rfl, ?_⟩
  intro r _ j _
  rw [fire]
  omega

private theorem valid_le_fire {k T : ℕ} {F : ℕ → ℕ → ℕ}
    (h : valid k T F) (r : ℕ) (hr : r ≤ T) (j : ℕ) : F r j ≤ fire k r j := by
  induction r generalizing j with
  | zero => rw [h.1, fire]
  | succ r ih =>
    have hstep : r < T := by omega
    have ih' := ih (by omega : r ≤ T)
    cases j with
    | zero =>
      rw [fire]
      exact (h.2.2.1 r hstep).trans (Nat.add_le_add_left (ih' 1) k)
    | succ j =>
      by_cases hj : j < k
      · have h₁ := h.2.2.2 r hstep j hj
        have h₂ := ih' j
        have h₃ := ih' (j+2)
        rw [fire]
        omega
      · have hb := h.2.1 (r+1) (j+1) hr
        rw [cap_zero (by omega : k ≤ j+1)] at hb
        omega

private theorem cell_eq_min (k r j : ℕ) : cell k r j = fire k (min r (cutoff k)) j := by
  unfold cell
  let T := min r (cutoff k)
  change sSup {a : ℕ | ∃ F, valid k T F ∧ a = F T j} = fire k T j
  have hm : fire k T j ∈ {a : ℕ | ∃ F, valid k T F ∧ a = F T j} :=
    ⟨fire k, fire_valid k T, rfl⟩
  have hb : ∀ a ∈ {a : ℕ | ∃ F, valid k T F ∧ a = F T j}, a ≤ fire k T j := by
    rintro a ⟨F, h, rfl⟩
    exact valid_le_fire h T le_rfl j
  exact le_antisymm (csSup_le ⟨_, hm⟩ hb) (le_csSup ⟨_, hb⟩ hm)

/- At a fixed point the deficit from the cap is convex and has zero central slope. -/
private theorem fire_fixed_eq_cap {k r : ℕ} (h : fire k (r+1) = fire k r) :
    fire k r = cap k := by
  let d := fun j => cap k j - fire k r j
  have hd (j : ℕ) : d j + fire k r j = cap k j := Nat.sub_add_cancel (fire_bound k r j)
  have h0 := congrFun h 0
  rw [fire] at h0
  have hd0 : d 0 ≤ d 1 := by
    have h₀ := hd 0
    have h₁ := hd 1
    have hc := cap_center k
    omega
  have hdstep : ∀ j, d j ≤ d (j+1) := by
    intro j
    induction j with
    | zero => exact hd0
    | succ j ih =>
      change d (j+1) ≤ d (j+2)
      by_cases hj : j < k
      · have h₁ := congrFun h (j+1)
        rw [fire] at h₁
        have h₂ := cap_second hj
        have h₃ := hd j
        have h₄ := hd (j+1)
        have h₅ := hd (j+2)
        omega
      · have hc := cap_zero (by omega : k ≤ j+1)
        have hh := hd (j+1)
        omega
  have hdk : d k = 0 := by
    have hh := hd k
    rw [cap_zero le_rfl] at hh
    omega
  funext j
  by_cases hj : j ≤ k
  · have hh := monotone_nat_of_le_succ hdstep hj
    have h₁ := hd j
    omega
  · have hh := fire_bound k r j
    rw [cap_zero (by omega : k ≤ j)] at hh ⊢
    omega

private def volume (k r : ℕ) := ∑ j ∈ Finset.range (k+1), fire k r j

private theorem volume_bound (k r : ℕ) : volume k r ≤ cutoff k :=
  Finset.sum_le_sum fun j _ => fire_bound k r j

private theorem volume_strict {k r : ℕ} (h : fire k (r+1) ≠ fire k r) :
    volume k r < volume k (r+1) := by
  obtain ⟨j, hj⟩ : ∃ j, fire k (r+1) j ≠ fire k r j := Function.ne_iff.mp h
  have hjk : j < k+1 := by
    by_contra! hge
    have ha := fire_bound k r j
    have hb := fire_bound k (r+1) j
    rw [cap_zero (by omega : k ≤ j)] at ha hb
    omega
  apply Finset.sum_lt_sum (fun i _ => fire_increase k r i)
  exact ⟨j, Finset.mem_range.mpr hjk, lt_of_le_of_ne (fire_increase k r j) (Ne.symm hj)⟩

private theorem fire_persist {k r : ℕ} (h : fire k r = cap k) (s : ℕ) (hs : r ≤ s) :
    fire k s = cap k := by
  have hm (j : ℕ) := monotone_nat_of_le_succ (fun t => fire_increase k t j) hs
  funext j
  apply le_antisymm (fire_bound k s j)
  simpa only [h] using hm j

private theorem volume_min (k r : ℕ) :
    r ≤ volume k r ∨ fire k r = cap k := by
  induction r with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ r ih =>
    rcases ih with h | h
    · by_cases he : fire k (r+1) = fire k r
      · exact Or.inr (he.trans (fire_fixed_eq_cap he))
      · have hg := volume_strict he
        exact Or.inl (by omega)
    · exact Or.inr (fire_persist h _ (by omega))

private theorem fire_at_cutoff {k r : ℕ} (h : cutoff k ≤ r) : fire k r = cap k := by
  rcases volume_min k r with hv | he
  · by_cases he : fire k (r+1) = fire k r
    · exact fire_fixed_eq_cap he
    · have hh := volume_strict he
      have hb := volume_bound k (r+1)
      omega
  · exact he

private theorem cell_eq_fire (k r j : ℕ) : cell k r j = fire k r j := by
  rw [cell_eq_min]
  by_cases h : r ≤ cutoff k
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), fire_at_cutoff (k := k) (r := cutoff k) le_rfl,
      fire_at_cutoff (k := k) (r := r) (by omega)]

private def liftFire (M r : ℕ) (x : ℤ) : ℤ :=
  fire (M/2) r x.natAbs

private def amount (M r : ℕ) (x : ℤ) : ℤ :=
  (if x = 0 then (M : ℤ) else 0) +
    (liftFire M r (x-1) + liftFire M r (x+1)) - 2 * liftFire M r x

private theorem liftFire_average (M r : ℕ) (x : ℤ) :
    liftFire M (r+1) x =
      ((if x = 0 then (M : ℤ) else 0) + liftFire M r (x-1) + liftFire M r (x+1))/2 := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · have h₀ : x ≠ 0 := by omega
    have h₁ := Int.natAbs_of_nonneg (show 0 ≤ -x by omega)
    have h₂ := Int.natAbs_of_nonneg (show 0 ≤ -(x+1) by omega)
    have h₃ := Int.natAbs_of_nonneg (show 0 ≤ -(x-1) by omega)
    simp only [Int.natAbs_neg] at h₁ h₂ h₃
    have e₁ : x.natAbs = (x+1).natAbs + 1 := by omega
    have e₂ : (x-1).natAbs = (x+1).natAbs + 2 := by omega
    simp only [if_neg h₀, zero_add, liftFire]
    rw [e₁, e₂, fire, Int.natCast_ediv, Nat.cast_add, Nat.cast_ofNat, add_comm]
  · simp only [liftFire]
    change (fire (M/2) (r+1) 0 : ℤ) =
      ((M : ℤ) + fire (M/2) r 1 + fire (M/2) r 1)/2
    rw [fire, Nat.cast_add, Int.natCast_ediv, Nat.cast_ofNat]
    omega
  · have h₀ : x ≠ 0 := by omega
    have h₁ := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
    have h₂ := Int.natAbs_of_nonneg (show 0 ≤ x-1 by omega)
    have h₃ := Int.natAbs_of_nonneg (show 0 ≤ x+1 by omega)
    have e₁ : x.natAbs = (x-1).natAbs + 1 := by omega
    have e₂ : (x+1).natAbs = (x-1).natAbs + 2 := by omega
    simp only [if_neg h₀, zero_add, liftFire]
    rw [e₁, e₂, fire, Int.natCast_ediv, Nat.cast_add, Nat.cast_ofNat]

private theorem liftFire_step (M r : ℕ) (x : ℤ) :
    liftFire M (r+1) x = liftFire M r x + amount M r x / 2 := by
  have h := liftFire_average M r x
  unfold amount
  omega

private theorem amount_nonneg (M r : ℕ) (x : ℤ) : 0 ≤ amount M r x := by
  have h := liftFire_step M r x
  have hi : liftFire M r x ≤ liftFire M (r+1) x := by
    unfold liftFire
    exact_mod_cast fire_increase (M/2) r x.natAbs
  omega

private theorem cast_chips (M r : ℕ) (x : ℤ) : (chips M r x : ℤ) = amount M r x := by
  have h := amount_nonneg M r x
  simp only [chips, cell_eq_fire, amount, liftFire] at h ⊢
  split_ifs at h ⊢ <;> omega

/- The change in cumulative chip mass is the difference of the firing counts across an edge. -/
private def leftMass (M r : ℕ) (x : ℤ) : ℤ :=
  (if 0 ≤ x then (M : ℤ) else 0) + liftFire M r (x+1) - liftFire M r x

private theorem leftMass_diff (M r : ℕ) (x : ℤ) :
    leftMass M r x - leftMass M r (x-1) = amount M r x := by
  unfold leftMass amount
  rw [show x-1+1 = x by omega]
  split_ifs <;> omega

private theorem leftMass_step (M r : ℕ) (x : ℤ) :
    leftMass M (r+1) x = leftMass M r x + amount M r (x+1)/2 - amount M r x/2 := by
  unfold leftMass
  rw [liftFire_step M r (x+1), liftFire_step M r x]
  omega

private theorem leftMass_average (M r : ℕ) (x : ℤ) :
    leftMass M (r+1) x =
      (leftMass M r x + leftMass M r (x+1))/2 +
      (leftMass M r (x-1) + leftMass M r x + 1)/2 - leftMass M r x := by
  have hx := leftMass_diff M r x
  have hy := leftMass_diff M r (x+1)
  rw [show x+1-1 = x by omega] at hy
  have hs := leftMass_step M r x
  omega

private theorem leftMass_pair (M r : ℕ) (x : ℤ) :
    leftMass M (r+1) x + leftMass M (r+1) (x+1) =
      (leftMass M r (x+1) + leftMass M r (x+2))/2 +
      (leftMass M r (x-1) + leftMass M r x + 1)/2 := by
  have hx := leftMass_average M r x
  have hy := leftMass_average M r (x+1)
  rw [show x+1-1 = x by omega, show x+1+1 = x+2 by omega] at hy
  omega

private theorem under_prefix (M r : ℕ) (w : ℤ) :
    (under M r w : ℤ) =
      leftMass M r (2*w-r) + leftMass M r (2*w-r+1) := by
  induction r generalizing w with
  | zero =>
    simp only [under, Nat.cast_zero, sub_zero, leftMass, liftFire, fire, add_zero]
    split_ifs <;> omega
  | succ r ih =>
    let x : ℤ := 2*w-((r+1 : ℕ) : ℤ)
    change (under M (r+1) w : ℤ) = leftMass M (r+1) x + leftMass M (r+1) (x+1)
    simp only [under, Nat.cast_add, Int.natCast_ediv, Nat.cast_ofNat, Nat.cast_one]
    rw [ih, ih, leftMass_pair,
      show 2*w-(r : ℤ) = x+1 by dsimp [x]; omega,
      show x+1+1 = x+2 by omega,
      show 2*(w-1)-(r : ℤ) = x-1 by dsimp [x]; omega,
      show x-1+1 = x by omega]

private theorem under_row (M r : ℕ) (w : ℤ) :
    teams (under M r) w = row (chips M r) r w := by
  let x : ℤ := 2*w-r
  have h₁ := under_prefix M r w
  change (under M r w : ℤ) = leftMass M r x + leftMass M r (x+1) at h₁
  have h₂ := under_prefix M r (w-1)
  rw [show 2*(w-1)-(r : ℤ) = x-2 by dsimp [x]; omega,
    show x-2+1 = x-1 by omega] at h₂
  have h₃ := leftMass_diff M r (x-1)
  have h₄ := leftMass_diff M r x
  have h₅ := leftMass_diff M r (x+1)
  rw [show x-1-1 = x-2 by omega] at h₃
  rw [show x+1-1 = x by omega] at h₅
  have hr : (row (chips M r) r w : ℤ) =
      amount M r (x-1) + 2*amount M r x + amount M r (x+1) := by
    simp only [row, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_chips, x]
  unfold teams
  omega

private theorem under_below (M r : ℕ) (w : ℤ) (hw : w < 0) : under M r w = 0 := by
  induction r generalizing w with
  | zero => simp [under, show ¬0 ≤ w by omega]
  | succ r ih => rw [under, ih w hw, ih (w-1) (by omega)]

private theorem under_above (M r : ℕ) (w : ℤ) (hw : (r : ℤ) ≤ w) :
    under M r w = 2*M := by
  induction r generalizing w with
  | zero => simp [under, show 0 ≤ w by omega]
  | succ r ih =>
    rw [under, ih w (by omega), ih (w-1) (by omega)]
    omega

/- The overdog prefix acquires one extra team at each extreme score. -/
private theorem overdog_prefix (M r : ℕ) (w : ℤ) :
    overdog (M+1) r w = under M r w + (if 0 ≤ w then 1 else 0) +
      (if (r : ℤ) ≤ w then 1 else 0) := by
  induction r generalizing w with
  | zero =>
    simp only [overdog, under, Nat.cast_zero]
    split_ifs <;> omega
  | succ r ih =>
    simp only [overdog, under, ih, Nat.cast_succ]
    split_ifs
    all_goals
      try have hb₁ := under_below M r w (by omega)
      try have hb₂ := under_below M r (w-1) (by omega)
      try have ha₁ := under_above M r w (by omega)
      try have ha₂ := under_above M r (w-1) (by omega)
      omega

private theorem under_monotone (M r : ℕ) : Monotone (under M r) := by
  induction r with
  | zero =>
    intro a b hab
    simp only [under]
    split_ifs <;> omega
  | succ r ih =>
    intro a b hab
    have h₁ := ih hab
    have h₂ := ih (show a-1 ≤ b-1 by omega)
    simp only [under]
    omega

private theorem overdog_row (M r : ℕ) (w : ℤ) :
    teams (overdog (M+1) r) w =
      teams (under M r) w + (if w=0 then 1 else 0) + (if w=(r:ℤ) then 1 else 0) := by
  unfold teams
  rw [overdog_prefix, overdog_prefix]
  have h := under_monotone M r (show w-1 ≤ w by omega)
  split_ifs <;> omega

private theorem liftFire_stable (M r : ℕ) (h : cutoff (M/2) ≤ r) (x : ℤ) :
    liftFire M r x = cap (M/2) x.natAbs := by
  unfold liftFire
  rw [fire_at_cutoff h]

private theorem amount_neg (M r : ℕ) (x : ℤ) : amount M r (-x) = amount M r x := by
  simp only [amount, neg_eq_zero, show -x-1 = -(x+1) by omega,
    show -x+1 = -(x-1) by omega, liftFire, Int.natAbs_neg]
  ring

private theorem cap_diff (k j : ℕ) :
    (cap k j : ℤ) + cap k (j+2) - 2 * cap k (j+1) =
      if j+1 ≤ k then 1 else 0 := by
  split_ifs with h
  · have he := cap_second (by omega : j < k)
    omega
  · rw [cap_zero (by omega : k ≤ j), cap_zero (by omega : k ≤ j+1),
      cap_zero (by omega : k ≤ j+2)]
    norm_num

private theorem amount_profile_nonneg (M r : ℕ) (h : cutoff (M/2) ≤ r)
    (x : ℤ) (hx : 0 ≤ x) : amount M r x = profile M x := by
  simp only [amount, liftFire_stable M r h, profile]
  by_cases hz : x = 0
  · subst x
    change (M : ℤ) + (cap (M/2) 1 + cap (M/2) 1) - 2 * cap (M/2) 0 = ↑(M%2)
    have hc := cap_center (M/2)
    omega
  · have h₁ := Int.natAbs_of_nonneg hx
    have h₂ := Int.natAbs_of_nonneg (show 0 ≤ x-1 by omega)
    have h₃ := Int.natAbs_of_nonneg (show 0 ≤ x+1 by omega)
    have e₁ : x.natAbs = (x-1).natAbs + 1 := by omega
    have e₂ : (x+1).natAbs = (x-1).natAbs + 2 := by omega
    simp only [if_neg hz, zero_add, e₁, e₂]
    rw [cap_diff]
    split_ifs <;> rfl

private theorem chips_profile (M r : ℕ) (h : cutoff (M/2) ≤ r) :
    chips M r = profile M := by
  funext x
  apply Int.natCast_inj.mp
  rw [cast_chips]
  by_cases hx : 0 ≤ x
  · exact amount_profile_nonneg M r h x hx
  · have hp := amount_profile_nonneg M r h (-x) (by omega)
    simpa only [amount_neg, profile, neg_eq_zero, Int.natAbs_neg] using hp

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_441780.main := by
  intro M r w
  refine ⟨under_row M r w, ?_, ?_⟩
  · rw [overdog_row, under_row]
  · intro h
    rw [under_row, chips_profile M r h]
