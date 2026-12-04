import OMAStatements.S_oeis_a329455
open OMA.S_oeis_a329455

namespace OMA.A329455

private lemma prime_factor_two (m : ℕ) (hm : m % 3 = 2) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases h : p % 3 = 2
    · exact ⟨p, hp, hd, h⟩
    obtain ⟨q, hq⟩ := hd
    have hm' := Nat.mul_mod p q 3
    rw [← hq, hm] at hm'
    have hqmod : q % 3 = 2 := by
      have hpmod : p % 3 < 3 := Nat.mod_lt _ (by decide)
      have hcases : p % 3 = 0 ∨ p % 3 = 1 := by omega
      rcases hcases with hzero | hone
      · simp [hzero] at hm'
      · simpa [hone] using hm'.symm
    have hqpos : 0 < q := by omega
    have hplt := hp.two_le
    have hqlt : q < m := by nlinarith
    obtain ⟨r, hr, hrd, hrmod⟩ := ih q hqlt hqmod
    exact ⟨r, hr, hq ▸ dvd_mul_of_dvd_right hrd p, hrmod⟩

private lemma prime_large_two (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ p % 3 = 2 := by
  let x := 3 * N.factorial
  have hxpos : 0 < x := Nat.mul_pos (by decide) (Nat.factorial_pos N)
  have hxmod : x % 3 = 0 := by simp [x]
  obtain ⟨p, hp, hd, hpmod⟩ := prime_factor_two (x - 1) (by omega)
  refine ⟨p, ?_, hp, hpmod⟩
  by_contra! hle
  have hx : p ∣ x := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) 3
  have hx' : (x - 1) + 1 = x := by omega
  have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hd).mpr (hx' ▸ hx)
  exact hp.ne_one (Nat.dvd_one.mp h1)

private lemma prime_large_one (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ p % 3 = 1 := by
  let x := 3 * N.factorial
  let y := x ^ 2 + x + 1
  have hxpos : 0 < x := Nat.mul_pos (by decide) (Nat.factorial_pos N)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by dsimp [y]; omega)
  have hpoly (d : ℕ) (h : d ∣ x) : d ∣ x ^ 2 + x :=
    dvd_add (by simpa [pow_two] using dvd_mul_of_dvd_left h x) h
  have hnx : ¬ p ∣ x := by
    intro h
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (hpoly p h)).mpr hd))
  have hp3 : p ≠ 3 := by
    intro h
    apply hnx
    rw [h]
    exact dvd_mul_right 3 N.factorial
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := x
  have hz : z ^ 2 + z + 1 = 0 := by
    have hcast := (ZMod.natCast_eq_zero_iff y p).mpr hd
    simpa [y, z, Nat.cast_add, Nat.cast_pow] using hcast
  have hz0 : z ≠ 0 := fun h => hnx ((ZMod.natCast_eq_zero_iff x p).mp h)
  have hz1 : z ≠ 1 := by
    intro h
    have hcast : ((3 : ℕ) : ZMod p) = 0 := by
      rw [h] at hz
      convert hz using 1
      ring
    have hdiv := (ZMod.natCast_eq_zero_iff 3 p).mp hcast
    exact hp3 (((Nat.dvd_prime Nat.prime_three).mp hdiv).resolve_left hp.ne_one)
  have hc : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have ho : orderOf z = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hc)).resolve_left
      (fun h => hz1 (orderOf_eq_one_iff.mp h))
  have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz0)
  rw [ho] at hdiv
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  refine ⟨p, ?_, hp, ?_⟩
  · exact lt_of_not_ge (fun h => hnx (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) 3))
  · have := hp.pos
    omega

private lemma step_exists (x b : ℕ) :
    ∃ y : ℕ, b + 3 < y ∧ Nat.Prime (x + y) ∧
      (x % 3 = 1 → y % 3 = 1) ∧ (x % 3 = 2 → y % 3 = 2) := by
  by_cases hx : x % 3 = 1
  · obtain ⟨p, hp, hprime, hmod⟩ := prime_large_two (x + b + 3)
    have hxy : x + (p - x) = p := by omega
    refine ⟨p - x, by omega, by rwa [hxy], ?_, ?_⟩
    · intro _
      have h := Nat.add_mod x (p - x) 3
      rw [hxy, hmod, hx] at h
      omega
    · omega
  · obtain ⟨p, hp, hprime, hmod⟩ := prime_large_one (x + b + 3)
    have hxy : x + (p - x) = p := by omega
    refine ⟨p - x, by omega, by rwa [hxy], ?_, ?_⟩
    · omega
    · intro hx'
      have h := Nat.add_mod x (p - x) 3
      rw [hxy, hmod, hx'] at h
      omega

private def step (x b : ℕ) : ℕ := Nat.find (step_exists x b)

private lemma step_spec (x b : ℕ) :
    b + 3 < step x b ∧ Nat.Prime (x + step x b) ∧
      (x % 3 = 1 → step x b % 3 = 1) ∧ (x % 3 = 2 → step x b % 3 = 2) :=
  Nat.find_spec (step_exists x b)

private def seq : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | n + 2 => step (seq n) (seq (n + 1))

private lemma seq_mono : StrictMono seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    change 4 < 5
    decide
  | succ n =>
    change seq (n + 1) < step (seq n) (seq (n + 1))
    have h := (step_spec (seq n) (seq (n + 1))).1
    omega

private lemma seq_lower (n : ℕ) : 4 ≤ seq n :=
  seq_mono.monotone (Nat.zero_le n)

private lemma seq_mod (n : ℕ) :
    seq n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rfl
    · rfl
    · have h := ih n (by omega)
      have hd : (n + 2) % 2 = n % 2 := by omega
      rw [hd]
      change step (seq n) (seq (n + 1)) % 3 = _
      split_ifs at h ⊢
      · exact (step_spec (seq n) (seq (n + 1))).2.2.1 h
      · exact (step_spec (seq n) (seq (n + 1))).2.2.2 h

private lemma seq_prime (n : ℕ) : Nat.Prime (seq n + seq (n + 2)) :=
  (step_spec (seq n) (seq (n + 1))).2.1

private lemma seq_not_prime_odd (m n : ℕ) (h : m % 2 ≠ n % 2) :
    ¬ Nat.Prime (seq m + seq n) := by
  intro hp
  have hm := seq_mod m
  have hn := seq_mod n
  have hadd := Nat.add_mod (seq m) (seq n) 3
  have hd : 3 ∣ seq m + seq n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [hadd, hm, hn]
    split_ifs <;> omega
  have hl := seq_lower m
  exact (by decide : (3 : ℕ) ≠ 1) ((Nat.prime_def_lt.mp hp).2 3 (by omega) hd)

private lemma seq_not_prime_four (n : ℕ) : ¬ Nat.Prime (seq n + seq (n + 4)) := by
  intro hp
  have hl := seq_lower n
  have hl' := seq_lower (n + 2)
  obtain ⟨k, hk⟩ := (seq_prime n).odd_of_ne_two (by omega)
  obtain ⟨l, hl''⟩ := (seq_prime (n + 2)).odd_of_ne_two (by omega)
  rw [show n + 2 + 2 = n + 4 by omega] at hl''
  have hd : 2 ∣ seq n + seq (n + 4) := by omega
  exact (by decide : (2 : ℕ) ≠ 1) ((Nat.prime_def_lt.mp hp).2 2 (by omega) hd)

private lemma seq_pair (n i j : ℕ) (hij : i < j) (hj : j < 5) :
    Nat.Prime (seq (n + i) + seq (n + j)) ↔ j = i + 2 := by
  constructor
  · intro hp
    by_contra h
    obtain hodd | hfour : (n + i) % 2 ≠ (n + j) % 2 ∨ j = i + 4 := by omega
    · exact seq_not_prime_odd _ _ hodd hp
    · have heq : n + j = n + i + 4 := by omega
      rw [heq] at hp
      exact seq_not_prime_four _ hp
  · intro h
    have heq : n + j = n + i + 2 := by omega
    rw [heq]
    exact seq_prime _

private lemma seq_admissible : IsAdmissible seq := by
  refine ⟨seq_mono.injective, ?_⟩
  intro n
  unfold primePairCount
  have hfilter :
      ((Finset.range 5 ×ˢ Finset.range 5).filter
        (fun p => p.1 < p.2 ∧ Nat.Prime (seq (n + p.1) + seq (n + p.2)))) =
        ({(0, 2), (1, 3), (2, 4)} : Finset (ℕ × ℕ)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    by_cases h : i < j ∧ j < 5
    · rw [seq_pair n i j h.1 h.2]
      omega
    · omega
  rw [hfilter]
  decide

private lemma count_congr (a b : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < 5, a (n + i) = b (n + i)) :
    primePairCount a n = primePairCount b n := by
  unfold primePairCount
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  by_cases hi : i < 5
  · by_cases hj : j < 5
    · simp [hi, hj, h i hi, h j hj]
    · simp [hj]
  · simp [hi]

private lemma earliest (a : ℕ → ℕ) (ha : IsAdmissible a) :
    ∃ f : ℕ → ℕ, IsAdmissible f ∧
      ∀ b : ℕ → ℕ, IsAdmissible b → b ≠ f →
        ∃ k : ℕ, (∀ i < k, f i = b i) ∧ f k < b k := by
  classical
  let S := {u : ℕ → ℕ // IsAdmissible u}
  let P (u : S) (n m : ℕ) : Prop :=
    ∃ v : S, (∀ i < n, u.val i = v.val i) ∧ v.val n = m
  have hex (u : S) (n : ℕ) : ∃ m, P u n m :=
    ⟨u.val n, u, fun _ _ => rfl, rfl⟩
  let next (u : S) (n : ℕ) : S := Classical.choose (Nat.find_spec (hex u n))
  have hnext (u : S) (n : ℕ) :
      (∀ i < n, u.val i = (next u n).val i) ∧
        (next u n).val n = Nat.find (hex u n) :=
    Classical.choose_spec (Nat.find_spec (hex u n))
  let w : ℕ → S := Nat.rec ⟨a, ha⟩ (fun n u => next u n)
  have hpref (m n i : ℕ) (hn : n ≤ m) (hi : i < n) :
      (w n).val i = (w m).val i := by
    induction m with
    | zero =>
      have : n = 0 := by omega
      subst n
      rfl
    | succ m ih =>
      by_cases h : n ≤ m
      · exact (ih h).trans ((hnext (w m) m).1 i (by omega))
      · have : n = m + 1 := by omega
        subst n
        rfl
  let f (i : ℕ) := (w (i + 1)).val i
  have hknown (n i : ℕ) (hi : i < n) : f i = (w n).val i :=
    hpref n (i + 1) i (by omega) (by omega)
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    let n := max i j + 1
    have hi : i < n := Nat.lt_succ_of_le (le_max_left i j)
    have hj : j < n := Nat.lt_succ_of_le (le_max_right i j)
    exact (w n).property.1 ((hknown n i hi).symm.trans (hij.trans (hknown n j hj)))
  · intro n
    rw [count_congr f (w (n + 5)).val n
      (fun i hi => hknown (n + 5) (n + i) (by omega))]
    exact (w (n + 5)).property.2 n
  · intro b hb hne
    have hdiff : ∃ k, f k ≠ b k := by
      by_contra! h
      exact hne (funext fun i => (h i).symm)
    let k := Nat.find hdiff
    have hk : f k ≠ b k := Nat.find_spec hdiff
    have hearlier (i : ℕ) (hi : i < k) : f i = b i := by
      by_contra h
      have := Nat.find_min' hdiff h
      omega
    refine ⟨k, hearlier, lt_of_le_of_ne ?_ hk⟩
    have hcandidate : P (w k) k (b k) :=
      ⟨⟨b, hb⟩, fun i hi => (hknown k i hi).symm.trans (hearlier i hi), rfl⟩
    change (next (w k) k).val k ≤ b k
    rw [(hnext (w k) k).2]
    exact Nat.find_min' (hex (w k) k) hcandidate

end OMA.A329455

theorem OMA.solution : type_of% @OMA.S_oeis_a329455.main := by
  exact OMA.A329455.earliest _ OMA.A329455.seq_admissible
