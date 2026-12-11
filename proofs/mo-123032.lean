import OMAStatements.S_mo_123032
import Mathlib.Tactic

namespace OMA.S_mo_123032.Helper

private lemma two_mul_particleEnergySum (k : Nat) :
    2 * (particleEnergySum k : Int) = (k : Int) * ((k : Int) - 1) := by
  induction k with
  | zero => simp [particleEnergySum]
  | succ k ih =>
    simp only [particleEnergySum, Nat.cast_add, Nat.cast_succ]
    linarith

private lemma two_mul_holeEnergySum (k : Nat) :
    2 * (holeEnergySum k : Int) = (k : Int) * ((k : Int) + 1) := by
  induction k with
  | zero => simp [holeEnergySum]
  | succ k ih =>
    simp only [holeEnergySum, Nat.cast_add, Nat.cast_succ]
    linarith

private lemma two_mul_diracVacuumEnergy (m : Int) :
    2 * (diracVacuumEnergy m : Int) = m * (m - 1) := by
  unfold diracVacuumEnergy
  split_ifs with h
  · rw [two_mul_particleEnergySum, Int.toNat_of_nonneg h]
  · rw [two_mul_holeEnergySum]
    have hm : ((-m).toNat : Int) = -m := Int.toNat_of_nonneg (by omega)
    rw [hm]
    ring

private lemma diracVacuumEnergy_eq_triEnergy (m : Int) :
    diracVacuumEnergy m = triEnergy m := by
  have h := two_mul_diracVacuumEnergy m
  unfold triEnergy
  omega

private lemma two_mul_triEnergy (m : Int) :
    2 * (triEnergy m : Int) = m * (m - 1) := by
  rw [← diracVacuumEnergy_eq_triEnergy, two_mul_diracVacuumEnergy]

private lemma triEnergy_add_one (m : Int) :
    (triEnergy (m + 1) : Int) = (triEnergy m : Int) + m := by
  have h1 := two_mul_triEnergy (m + 1)
  have h2 := two_mul_triEnergy m
  linarith

private lemma triEnergy_sub_one (m : Int) :
    (triEnergy m : Int) = (triEnergy (m - 1) : Int) + (m - 1) := by
  have h1 := triEnergy_add_one (m - 1)
  rw [sub_add_cancel] at h1
  exact h1

private lemma paritySign_add_one (m : Int) :
    paritySign (m + 1) = - paritySign m := by
  unfold paritySign
  split_ifs <;> omega

private lemma paritySign_sub_one (m : Int) :
    paritySign (m - 1) = - paritySign m := by
  unfold paritySign
  split_ifs <;> omega

private lemma paritySign_neg_one_sub (m : Int) :
    paritySign (-1 - m) = - paritySign m := by
  unfold paritySign
  split_ifs <;> omega

private lemma paritySign_one_sub (m : Int) :
    paritySign (1 - m) = - paritySign m := by
  unfold paritySign
  split_ifs <;> omega

private lemma qBinom_eq_zero_of_lt {n k d : Nat} (h : n < k) :
    qBinom n k d = 0 := by
  induction n generalizing k d with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qBinom]
      rw [ih (by omega), ih (by omega)]
      simp

private lemma qBinom_one (n d : Nat) :
    qBinom n 1 d = if d < n then 1 else 0 := by
  induction n generalizing d with
  | zero => simp [qBinom]
  | succ n ih =>
    simp only [qBinom, Nat.sub_zero, ih]
    split_ifs <;> simp <;> omega

private lemma qBinom_pascal_alt (n k d : Nat) :
    qBinom (n + 1) (k + 1) d =
      qBinom n k d + (if k + 1 ≤ d then qBinom n (k + 1) (d - (k + 1)) else 0) := by
  induction n generalizing k d with
  | zero =>
    simp only [qBinom, Nat.zero_sub, Nat.zero_le, if_true, zero_add]
    cases k <;> simp [qBinom]
  | succ n ih =>
    cases k with
    | zero =>
      rw [qBinom_one, qBinom_one]
      simp only [qBinom]
      split_ifs <;> omega
    | succ k =>
      by_cases hk : n < k
      · have h1 : n + 2 < k + 2 := by omega
        have h2 : n + 1 < k + 1 := by omega
        have h3 : n + 1 < k + 2 := by omega
        rw [qBinom_eq_zero_of_lt h1, qBinom_eq_zero_of_lt h2, qBinom_eq_zero_of_lt h3]
        simp
      · change qBinom (n + 1 + 1) (k + 1 + 1) d =
          qBinom (n + 1) (k + 1) d +
            (if k + 2 ≤ d then qBinom (n + 1) (k + 2) (d - (k + 2)) else 0)
        rw [qBinom]
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, ih (k + 1) d]
        have hfirst : qBinom (n + 1) (k + 1) d =
            qBinom n (k + 1) d + (if n - k ≤ d then qBinom n k (d - (n - k)) else 0) :=
          qBinom.eq_3 d n k
        rw [hfirst]
        have hsecond : (if n - k ≤ d then qBinom (n + 1) (k + 1) (d - (n - k)) else 0) =
            (if n - k ≤ d then qBinom n k (d - (n - k)) else 0) +
            (if n - k ≤ d ∧ k + 1 ≤ d - (n - k) then
              qBinom n (k + 1) (d - (n - k) - (k + 1)) else 0) := by
          by_cases h : n - k ≤ d
          · simp only [h, if_true, true_and]
            rw [ih k (d - (n - k))]
          · simp [h]
        have hthird : (if k + 2 ≤ d then qBinom (n + 1) (k + 2) (d - (k + 2)) else 0) =
            (if k + 2 ≤ d then qBinom n (k + 2) (d - (k + 2)) else 0) +
            (if k + 2 ≤ d ∧ n - (k + 1) ≤ d - (k + 2) then
              qBinom n (k + 1) (d - (k + 2) - (n - (k + 1))) else 0) := by
          by_cases h : k + 2 ≤ d
          · simp only [h, if_true, true_and]
            rw [qBinom]
          · simp [h]
        rw [hsecond, hthird]
        simp only [Nat.add_assoc, show (1 : Nat) + 1 = 2 from rfl]
        by_cases heq : k = n
        · subst n
          have hz : ∀ x, qBinom k (k + 1) x = 0 :=
            fun x => qBinom_eq_zero_of_lt (by omega)
          simp [hz] <;> omega
        · have hcond : (n - k ≤ d ∧ k + 1 ≤ d - (n - k)) =
              (k + 2 ≤ d ∧ n - (k + 1) ≤ d - (k + 2)) :=
            propext (by omega)
          have hidx : d - (n - k) - (k + 1) = d - (k + 2) - (n - (k + 1)) := by
            omega
          simp only [hidx, hcond]
          omega

private def coeff (n : Nat) (k e : Int) : Int :=
  if 0 ≤ k ∧ 0 ≤ e then qBinom n k.toNat e.toNat else 0

private lemma coeff_neg_index (n : Nat) (k e : Int) (h : k < 0) :
    coeff n k e = 0 := by
  simp [coeff, not_le.mpr h]

private lemma coeff_neg_degree (n : Nat) (k e : Int) (h : e < 0) :
    coeff n k e = 0 := by
  simp [coeff, not_le.mpr h]

private lemma coeff_large_index (n : Nat) (k e : Int) (h : (n : Int) < k) :
    coeff n k e = 0 := by
  have hk : n < k.toNat := by omega
  simp [coeff, qBinom_eq_zero_of_lt hk]

private lemma coeff_zero_index (n : Nat) (e : Int) :
    coeff n 0 e = if e = 0 then 1 else 0 := by
  by_cases h : 0 ≤ e
  · have he : e.toNat = 0 ↔ e = 0 := by omega
    simp [coeff, h, qBinom, he]
  · have he : e ≠ 0 := by omega
    simp [coeff, h, he]

private lemma coeff_pascal (n : Nat) (k e : Int) :
    coeff (n + 1) k e =
      coeff n k e + coeff n (k - 1) (e - ((n : Int) + 1 - k)) := by
  by_cases hk : k ≤ 0
  · rw [coeff_neg_index n (k - 1) _ (by omega), add_zero]
    rcases lt_or_eq_of_le hk with h | rfl
    · rw [coeff_neg_index (n + 1) _ _ h, coeff_neg_index n _ _ h]
    · simp [coeff_zero_index]
  by_cases hn : k ≤ (n : Int) + 1
  swap
  · rw [coeff_large_index (n + 1) _ _ (by omega),
      coeff_large_index n k e (by omega), coeff_large_index n (k - 1) _ (by omega)]
    simp
  by_cases he : 0 ≤ e
  swap
  · rw [coeff_neg_degree (n + 1) _ _ (by omega),
      coeff_neg_degree n _ _ (by omega), coeff_neg_degree n (k - 1) _ (by omega)]
    simp
  let j := (k - 1).toNat
  have hj : k.toNat = j + 1 := by omega
  have hk' : 0 ≤ k := by omega
  have hprev : 0 ≤ k - 1 := by omega
  have hshift : (0 ≤ e - ((n : Int) + 1 - k)) ↔ n - j ≤ e.toNat := by omega
  have hdeg : (e - ((n : Int) + 1 - k)).toNat = e.toNat - (n - j) := by omega
  simp only [coeff, hk', hprev, he, true_and, if_true, hj, hshift, hdeg, j]
  exact qBinom.eq_3 e.toNat n (k - 1).toNat

private lemma coeff_pascal_alt (n : Nat) (k e : Int) :
    coeff (n + 1) k e = coeff n (k - 1) e + coeff n k (e - k) := by
  by_cases hk : k ≤ 0
  · rw [coeff_neg_index n (k - 1) e (by omega), zero_add]
    rcases lt_or_eq_of_le hk with h | rfl
    · rw [coeff_neg_index (n + 1) _ _ h, coeff_neg_index n _ _ h]
    · simp [coeff_zero_index]
  by_cases he : 0 ≤ e
  swap
  · rw [coeff_neg_degree (n + 1) _ _ (by omega),
      coeff_neg_degree n _ _ (by omega), coeff_neg_degree n k _ (by omega)]
    simp
  let j := (k - 1).toNat
  have hj : k.toNat = j + 1 := by omega
  have hk' : 0 ≤ k := by omega
  have hprev : 0 ≤ k - 1 := by omega
  have hshift : (0 ≤ e - k) ↔ j + 1 ≤ e.toNat := by omega
  have hdeg : (e - k).toNat = e.toNat - (j + 1) := by omega
  simp only [coeff, hk', hprev, he, true_and, if_true, hj, hshift, hdeg, j]
  exact qBinom_pascal_alt n (k - 1).toNat e.toNat

private def expected (L R : Nat) (m e : Int) : Int :=
  paritySign m * coeff (L + R) (L + m) (e - triEnergy m)

private lemma expected_neg_degree (L R : Nat) (m e : Int) (h : e < 0) :
    expected L R m e = 0 := by
  unfold expected
  rw [coeff_neg_degree _ _ _ (by omega), mul_zero]

private lemma expected_add_pos (L R : Nat) (m e : Int) :
    expected L (R + 1) m e =
      expected L R m e - expected L R (m - 1) (e - R) := by
  have hk : (L : Int) + m - 1 = (L : Int) + (m - 1) := by omega
  have he : e - (triEnergy m : Int) - (((L + R : Nat) : Int) + 1 - (L + m)) =
      e - R - (triEnergy (m - 1) : Int) := by
    have := triEnergy_sub_one m
    omega
  simp only [expected, ← Nat.add_assoc]
  rw [coeff_pascal, hk, he, paritySign_sub_one]
  ring

private lemma expected_add_neg (L R : Nat) (m e : Int) :
    expected (L + 1) R m e =
      expected L R m e - expected L R (m + 1) (e - (L + 1)) := by
  have hn : L + 1 + R = L + R + 1 := by omega
  have hk : (L : Int) + 1 + m - 1 = (L : Int) + m := by omega
  have hk' : (L : Int) + 1 + m = (L : Int) + (m + 1) := by omega
  have he : e - (triEnergy m : Int) - ((L : Int) + (m + 1)) =
      e - (L + 1) - (triEnergy (m + 1) : Int) := by
    have := triEnergy_add_one m
    omega
  simp only [expected, hn, Nat.cast_add, Nat.cast_one]
  rw [coeff_pascal_alt, hk, hk', he, paritySign_add_one]
  ring

private lemma mul_pos_expected (L R : Nat) (m : Int) (d : Nat) :
    mulOneMinusUQ R (fun j t => expected L R j t) m d = expected L (R + 1) m d := by
  rw [mulOneMinusUQ, expected_add_pos]
  by_cases h : R ≤ d
  · rw [if_pos h, Nat.cast_sub h]
  · rw [if_neg h, expected_neg_degree L R (m - 1) ((d : Int) - R) (by omega)]

private lemma mul_neg_expected (L R : Nat) (m : Int) (d : Nat) :
    mulOneMinusUInvQ (L + 1) (fun j t => expected L R j t) m d =
      expected (L + 1) R m d := by
  rw [mulOneMinusUInvQ, expected_add_neg]
  by_cases h : L + 1 ≤ d
  · rw [if_pos h, Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
  · rw [if_neg h, expected_neg_degree L R (m + 1) ((d : Int) - (L + 1)) (by omega)]

private lemma fermionProd_eq (N : Nat) (m : Int) (d : Nat) :
    fermionProd N m d = expected N N m d := by
  induction N generalizing m d with
  | zero =>
    rw [fermionProd]
    simp only [expected, Nat.cast_zero, zero_add]
    rcases lt_trichotomy m 0 with h | rfl | h
    · rw [coeff_neg_index _ _ _ h, mul_zero, if_neg (by omega)]
    · simp [coeff_zero_index, triEnergy, paritySign]
    · rw [coeff_large_index _ _ _ (by simpa using h), mul_zero, if_neg (by omega)]
  | succ N ih =>
    have hf : fermionProd N = fun j (t : Nat) => expected N N j t := funext fun j => funext (ih j)
    rw [fermionProd, hf]
    have hmid :
        mulOneMinusUQ N (fun j t => expected N N j t) =
          fun j (t : Nat) => expected N (N + 1) j t :=
      funext fun j => funext fun t => mul_pos_expected N N j t
    rw [hmid, mul_neg_expected]

private lemma fermion_formula (N : Nat) (m : Int) (d : Nat) :
    fermionProd N m d =
      if -(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d then
        paritySign m * qBinom (2 * N) (N + m).toNat (d - triEnergy m)
      else 0 := by
  rw [fermionProd_eq, expected]
  have hn : N + N = 2 * N := by omega
  by_cases hlo : -(N : Int) ≤ m
  swap
  · rw [coeff_neg_index _ _ _ (by omega), mul_zero]
    simp [hlo]
  by_cases hhi : m ≤ (N : Int)
  swap
  · rw [coeff_large_index _ _ _ (by omega), mul_zero]
    simp [hhi]
  by_cases hd : triEnergy m ≤ d
  swap
  · rw [coeff_neg_degree _ _ _ (by omega), mul_zero]
    simp [hd]
  have hk : 0 ≤ (N : Int) + m := by omega
  have he' : ((d : Int) - (triEnergy m : Int)).toNat = d - triEnergy m := by omega
  simp [coeff, hlo, hhi, hd, hk, he', hn]

private lemma applyGen_involutive (g : AffineGen) (p : Int × Int) :
    applyGen g (applyGen g p) = p := by
  cases g <;> rcases p with ⟨m, e⟩ <;> simp [applyGen, Prod.mk.injEq]; omega

private lemma applyWord_invariant (w : List AffineGen) :
    (applyWord w (0, 0)).2 = (diracVacuumEnergy (applyWord w (0, 0)).1 : Int) ∧
      coxeterSign w = paritySign (applyWord w (0, 0)).1 := by
  suffices h : 2 * (applyWord w (0, 0)).2 =
      (applyWord w (0, 0)).1 * ((applyWord w (0, 0)).1 - 1) ∧
      coxeterSign w = paritySign (applyWord w (0, 0)).1 by
    refine ⟨?_, h.2⟩
    have hvac := two_mul_diracVacuumEnergy (applyWord w (0, 0)).1
    omega
  induction w with
  | nil => simp [applyWord, coxeterSign, paritySign]
  | cons g gs ih =>
    have hlen : coxeterSign (g :: gs) = - coxeterSign gs := by
      unfold coxeterSign
      simp only [List.length_cons]
      split_ifs <;> omega
    simp only [applyWord, hlen]
    generalize applyWord gs (0, 0) = p at ih ⊢
    obtain ⟨m, e⟩ := p
    rcases ih with ⟨he, hs⟩
    cases g
    · simp [applyGen, paritySign_neg_one_sub, hs]
      linarith
    · simp [applyGen, paritySign_one_sub, hs]
      linarith

private lemma signed_words (k : Nat) :
    (∃ w : List AffineGen, w.length = k ∧ (applyWord w (0, 0)).1 = (k : Int)) ∧
    (∃ w : List AffineGen, w.length = k ∧ (applyWord w (0, 0)).1 = -(k : Int)) := by
  induction k with
  | zero =>
    exact ⟨⟨[], rfl, rfl⟩, ⟨[], rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨⟨p, hp, hp'⟩, ⟨n, hn, hn'⟩⟩ := ih
    refine ⟨⟨.s1 :: n, by simp [hn], ?_⟩, ⟨.s0 :: p, by simp [hp], ?_⟩⟩
    · simp only [applyWord, applyGen, hn', Nat.cast_succ]
      omega
    · simp only [applyWord, applyGen, hp', Nat.cast_succ]
      omega

private lemma exists_word_of_int (m : Int) :
    ∃ (w : List AffineGen),
      w.length = m.natAbs ∧
      applyWord w (0, 0) = (m, (diracVacuumEnergy m : Int)) ∧
      coxeterSign w = paritySign m := by
  have hex : ∃ w : List AffineGen, w.length = m.natAbs ∧
      (applyWord w (0, 0)).1 = m := by
    obtain ⟨hp, hn⟩ := signed_words m.natAbs
    by_cases h : 0 ≤ m
    · obtain ⟨w, hw, hm⟩ := hp
      exact ⟨w, hw, by omega⟩
    · obtain ⟨w, hw, hm⟩ := hn
      exact ⟨w, hw, by omega⟩
  obtain ⟨w, hw, hm⟩ := hex
  obtain ⟨he, hs⟩ := applyWord_invariant w
  rw [hm] at he hs
  exact ⟨w, hw, Prod.ext hm he, hs⟩

private lemma qBinom_stabilize (N : Nat) (m : Int) (d : Nat)
    (hlo : -(N : Int) ≤ m) (hhi : m ≤ (N : Int))
    (hd : d + m.natAbs ≤ N) :
    qBinom (2 * (N + 1)) (N + 1 + m).toNat d =
      qBinom (2 * N) (N + m).toNat d := by
  let k := ((N : Int) + m).toNat
  have hk : ((N : Int) + 1 + m).toNat = k + 1 := by omega
  have hn : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
  have hfirst : ¬ k + 1 ≤ d := by omega
  rw [hk, hn, qBinom_pascal_alt, if_neg hfirst, add_zero]
  show qBinom (2 * N + 1) k d = qBinom (2 * N) k d
  have hbound : d ≤ 2 * N - k := by omega
  clear_value k
  cases k with
  | zero => simp [qBinom]
  | succ k =>
    rw [qBinom]
    have hsecond : ¬ 2 * N - k ≤ d := by omega
    rw [if_neg hsecond, add_zero]

private lemma fermionProd_stabilize (N : Nat) (m : Int) (d : Nat)
    (hlo : -(N : Int) ≤ m) (hhi : m ≤ (N : Int))
    (htri : triEnergy m ≤ d) (hd : (d - triEnergy m) + m.natAbs ≤ N) :
    fermionProd (N + 1) m d = fermionProd N m d := by
  have hlo' : -((N + 1 : Nat) : Int) ≤ m := by omega
  have hhi' : m ≤ ((N + 1 : Nat) : Int) := by omega
  rw [fermion_formula, fermion_formula, if_pos ⟨hlo', hhi', htri⟩, if_pos ⟨hlo, hhi, htri⟩]
  exact congrArg (paritySign m * ·) (qBinom_stabilize N m _ hlo hhi hd)

end OMA.S_mo_123032.Helper

open OMA.S_mo_123032.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_123032.main := by
  exact ⟨fermion_formula,
    fun m => ⟨diracVacuumEnergy_eq_triEnergy m, two_mul_diracVacuumEnergy m⟩,
    ⟨applyGen_involutive, applyWord_invariant, exists_word_of_int⟩,
    fun N m d hlo hhi =>
      ⟨qBinom_stabilize N m d hlo hhi, fermionProd_stabilize N m d hlo hhi⟩⟩
