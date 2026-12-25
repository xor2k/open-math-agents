import OMAStatements.S_mo_391208

open OMA.S_mo_391208

private theorem exactAge (n r : ℕ) (a : Fin n → ℕ) (h : isSL r a) (k : ℕ) :
    r ∣ weightSum r a k ∧ r * age r a k = weightSum r a k := by
  have hs : weightSum r a k + r * ∑ i : Fin n, (k * a i) / r =
      k * ∑ i : Fin n, a i := by
    unfold weightSum nWeight
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.mod_add_div (k * a i) r)
  have hd : r ∣ weightSum r a k := by
    have ht : r ∣ k * ∑ i : Fin n, a i := dvd_mul_of_dvd_right h k
    rw [← hs] at ht
    exact (Nat.dvd_add_iff_left (dvd_mul_right r _)).mpr ht
  exact ⟨hd, Nat.mul_div_cancel' hd⟩

private theorem residuePair {r x y : ℕ} (hr : 0 < r) (h : r ∣ x + y) :
    x % r + y % r = if x % r = 0 then 0 else r := by
  have hx := Nat.mod_lt x hr
  have hy := Nat.mod_lt y hr
  have hm : (x % r + y % r) % r = 0 := by
    rw [← Nat.add_mod, Nat.mod_eq_zero_of_dvd h]
  have he : x % r + y % r = 0 ∨ x % r + y % r = r := by
    by_cases hl : x % r + y % r < r
    · left
      rwa [Nat.mod_eq_of_lt hl] at hm
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      omega
  split <;> omega

private theorem agePair (n r : ℕ) (a : Fin n → ℕ) (hr : 0 < r) (ha : isSL r a)
    (k : ℕ) (_ : 0 < k) (hk : k < r) :
    age r a k + age r a (r - k) =
      (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0).card := by
  have hs : weightSum r a k + weightSum r a (r - k) =
      r * (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0).card := by
    unfold weightSum
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i : Fin n, if nWeight r a k i ≠ 0 then r else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hd : r ∣ k * a i + (r - k) * a i := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hk.le]
          exact dvd_mul_right r _
        unfold nWeight
        rw [residuePair hr hd]
        split <;> simp_all
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [Nat.mul_comm]
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [Nat.mul_add, (exactAge n r a ha k).2, (exactAge n r a ha (r-k)).2, hs]

private theorem signAge (n : ℕ) : age 2 (fun _ : Fin n => 1) 1 = n / 2 := by
  simp [age, weightSum, nWeight]

private theorem signTerminal (n : ℕ) :
    isTerminal 2 (fun _ : Fin n => 1) ↔ 4 ≤ n := by
  unfold isTerminal
  constructor
  · intro h
    have hh := h (1 : Fin 2) (by decide)
    change 2 ≤ age 2 (fun _ : Fin n => 1) 1 at hh
    rw [signAge] at hh
    omega
  · intro hn k hk
    have hv : k.val = 1 := by have := k.isLt; omega
    rw [hv, signAge]
    omega

private theorem surfaceAge {r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (hlt : k < r) :
    age r ![1, r - 1] k = 1 := by
  have hd : r ∣ k + k * (r - 1) := by
    suffices k + k * (r - 1) = k * r by rw [this]; exact dvd_mul_left r k
    calc
      k + k * (r - 1) = k * (1 + (r - 1)) := by rw [Nat.mul_add, Nat.mul_one]
      _ = k * r := by congr 1; omega
  have hp := residuePair (by omega : 0 < r) hd
  rw [Nat.mod_eq_of_lt hlt, if_neg (by omega)] at hp
  simp [age, weightSum, nWeight, Fin.sum_univ_succ, Nat.mod_eq_of_lt hlt, hp,
    Nat.div_self (by omega : 0 < r)]

private theorem threeAge {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hlt : k < r) :
    age r ![1, 1, r - 2] k = 1 ↔ k ≤ r / 2 := by
  have hd : r ∣ (k + k) + k * (r - 2) := by
    suffices (k + k) + k * (r - 2) = k * r by rw [this]; exact dvd_mul_left r k
    calc
      (k + k) + k * (r - 2) = k * (2 + (r - 2)) := by rw [Nat.mul_add]; omega
      _ = k * r := by congr 1; omega
  have hp := residuePair (by omega : 0 < r) hd
  have hs : age r ![1, 1, r - 2] k = ((k + k) + k * (r - 2) % r) / r := by
    simp [age, weightSum, nWeight, Fin.sum_univ_succ, Nat.mod_eq_of_lt hlt, Nat.add_assoc]
  rw [hs]
  by_cases hsmall : k + k < r
  · rw [Nat.mod_eq_of_lt hsmall, if_neg (by omega)] at hp
    rw [hp, Nat.div_self (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hp
    by_cases he : k + k = r
    · rw [if_pos (by omega)] at hp
      have hz : k * (r - 2) % r = 0 := by omega
      rw [hz, Nat.add_zero, he, Nat.div_self (by omega)]
      omega
    · rw [if_neg (by omega)] at hp
      have ht : k + k + k * (r - 2) % r = 2 * r := by omega
      rw [ht, Nat.mul_div_cancel _ (by omega)]
      omega

private theorem countRange {r m : ℕ} (hm : m < r) :
    (Finset.univ.filter fun k : Fin r => k.val ≠ 0 ∧ k.val ≤ m).card = m := by
  calc
    _ = (Finset.univ : Finset (Fin m)).card := ?_
    _ = m := by simp
  symm
  apply Finset.card_bij (fun (j : Fin m) _ => (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin r))
  · intro j _
    have := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i _ j _ h
    have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp at hv; omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

theorem OMA.solution : type_of% @OMA.S_mo_391208.main := by
  refine ⟨exactAge, agePair, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, fun _ => signAge n, fun _ _ => signTerminal n,
      (signTerminal 4).2 (by decide), signAge 4, fun h => ?_⟩
    · simp [isSL]
    · have := (signTerminal 2).1 h
      omega
  · intro r hr
    have ha (k : Fin r) (hk : k.val ≠ 0) :
        age r ![1, r - 1] k.val = 1 := surfaceAge hr (by omega) k.isLt
    refine ⟨?_, ha, ?_⟩
    · have he : 1 + (r - 1) = r := by omega
      simp [isSL, Fin.sum_univ_succ, he]
    · unfold numJunior
      convert countRange (r := r) (m := r - 1) (by omega) using 2
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := k.isLt
      exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, ha k h.1⟩⟩
  · intro r hr
    refine ⟨?_, ?_, ?_⟩
    · have he : 1 + (1 + (r - 2)) = r := by omega
      simp [isSL, Fin.sum_univ_succ, he]
    · unfold numJunior
      convert countRange (r := r) (m := r / 2) (by omega) using 2
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right (fun hk => threeAge hr (by omega) k.isLt)
    · rintro rfl
      refine ⟨rfl, rfl, rfl, fun h => ?_⟩
      have hh : 2 ≤ 1 := h (1 : Fin 3) (by decide)
      omega
  · intro n r a hr ha hc k hk hlt
    rw [agePair n r a hr ha k hk hlt]
    have hn (i : Fin n) : nWeight r a k i ≠ 0 := by
      intro hz
      have hd : r ∣ k * a i := Nat.dvd_of_mod_eq_zero hz
      have hd' : r ∣ k := (hc i).symm.dvd_of_dvd_mul_right hd
      exact (Nat.not_dvd_of_pos_of_lt hk hlt) hd'
    simp [hn]
