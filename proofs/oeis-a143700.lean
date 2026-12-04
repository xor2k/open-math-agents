import OMAStatements.S_oeis_a143700
open OMA.S_oeis_a143700

namespace A143700

def smallPrimes : Nat := 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma smallPrimes_eq :
    smallPrimes = ((Finset.range 363).filter Nat.Prime).prod id := by
  decide +kernel

lemma prod_primes_factorization (s : Finset Nat) (hs : ∀ p ∈ s, Nat.Prime p) (p : Nat) :
    (s.prod id).factorization p = if p ∈ s then 1 else 0 := by
  change (∏ x ∈ s, x).factorization p = _
  rw [Nat.factorization_prod_apply (fun x hx => (hs x hx).ne_zero)]
  calc
    (∑ x ∈ s, (id x).factorization p) = ∑ x ∈ s, if x = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [id, (hs x hx).factorization, Finsupp.single_apply]
    _ = _ := by simp

lemma rad_fact (m p : Nat) :
    (rad m).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
  rw [rad, Nat.support_factorization, prod_primes_factorization]
  exact fun q hq => (Nat.mem_primeFactors.mp hq).1

lemma smallPrimes_fact (p : Nat) :
    smallPrimes.factorization p = if p < 363 ∧ p.Prime then 1 else 0 := by
  rw [smallPrimes_eq, prod_primes_factorization]
  · simp [and_comm]
  · exact fun q hq => (Finset.mem_filter.mp hq).2

def fastRad (m : Nat) : Nat :=
  m / (m / m.gcd smallPrimes).gcd (m.gcd smallPrimes ^ 17)

lemma fastRad_eq (m : Nat) (hm : 0 < m) (hmmax : m ≤ 131072) : fastRad m = rad m := by
  have hk : smallPrimes ≠ 0 := by decide +kernel
  have hg := Nat.gcd_dvd_left m smallPrimes
  have hgn : m.gcd smallPrimes ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hm)
  have hdiv : 0 < m / m.gcd smallPrimes := Nat.div_pos
    (Nat.le_of_dvd hm hg) (Nat.gcd_pos_of_pos_left _ hm)
  have hd := (Nat.gcd_dvd_left (m / m.gcd smallPrimes) (m.gcd smallPrimes ^ 17)).trans
    (Nat.div_dvd_of_dvd hg)
  have hpos : fastRad m ≠ 0 := by
    unfold fastRad
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.gcd_pos_of_pos_left _ hdiv))
  have hr : rad m ≠ 0 := by
    rw [rad, Nat.support_factorization]
    apply Finset.prod_ne_zero_iff.mpr
    exact fun p hp => (Nat.mem_primeFactors.mp hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hpos hr
  intro p
  have hformula := Nat.ordProj_dvd m p
  rw [fastRad, Nat.factorization_div hd,
    Nat.factorization_gcd (Nat.ne_of_gt hdiv) (pow_ne_zero _ hgn),
    Nat.factorization_div hg, Nat.factorization_gcd (Nat.ne_of_gt hm) hk,
    Nat.factorization_pow, Nat.factorization_gcd (Nat.ne_of_gt hm) hk, rad_fact]
  simp only [Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.smul_apply, nsmul_eq_mul,
    smallPrimes_fact, Nat.mem_primeFactors]
  by_cases hp : p.Prime
  · have hpow : p ^ m.factorization p ≤ m := Nat.le_of_dvd hm hformula
    have hexp : m.factorization p ≤ 17 := by
      by_contra hn
      have hh : 2 ^ 18 ≤ p ^ m.factorization p := calc
        2 ^ 18 ≤ p ^ 18 := Nat.pow_le_pow_left hp.two_le _
        _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    by_cases hsmall : p < 363
    · simp only [hp, hsmall, true_and, and_self, if_true]
      by_cases hdp : p ∣ m
      · have hh := Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hm) hdp
        simp [hdp, Nat.ne_of_gt hm]
        omega
      · simp [hdp, Nat.factorization_eq_zero_of_not_dvd hdp]
    · have hle : m.factorization p ≤ 1 := by
        by_contra hn
        have hh : 363 ^ 2 ≤ p ^ m.factorization p := calc
          363 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) _
          _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      simp only [hp, hsmall, and_true, if_false, true_and]
      by_cases hdp : p ∣ m
      · have hh := Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hm) hdp
        simp [hdp, Nat.ne_of_gt hm]
        omega
      · simp [hdp, Nat.factorization_eq_zero_of_not_dvd hdp]
  · have hh : m.factorization p = 0 := (Nat.factorization_eq_zero_iff m p).mpr (Or.inl hp)
    simp [hp, hh]

def good (bound winner score i : Nat) : Bool :=
  let m := 2 * i + 1
  let v := fastRad m * fastRad (bound - m)
  decide (score < v ∨ (score = v ∧ winner ≤ m))

def checks (bound winner score start : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => good bound winner score start && checks bound winner score (start + 1) k

lemma rad_mul_of_coprime {x y : Nat} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : Nat.Coprime x y) : rad (x * y) = rad x * rad y := by
  simp only [rad, Nat.support_factorization, Nat.primeFactors_mul hx hy]
  apply Finset.prod_union
  refine Finset.disjoint_left.mpr ?_
  intro p hpx hpy
  obtain ⟨hp, hdx, _⟩ := Nat.mem_primeFactors.mp hpx
  obtain ⟨_, hdy, _⟩ := Nat.mem_primeFactors.mp hpy
  have hd := Nat.dvd_gcd hdx hdy
  rw [hc.gcd_eq_one] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

lemma val_eq (n m : Nat) (hm : m < 2 ^ n) (ho : m % 2 = 1)
    (hmax : 2 ^ n ≤ 131072) :
    val n m = fastRad m * fastRad (2 ^ n - m) := by
  rw [fastRad_eq m (by omega) (by omega), fastRad_eq (2 ^ n - m) (by omega) (by omega), val]
  apply rad_mul_of_coprime (by omega) (by omega)
  apply (Nat.coprime_sub_self_right (Nat.le_of_lt hm)).2
  apply Nat.Coprime.pow_right
  exact Nat.coprime_two_right.mpr ⟨m / 2, by omega⟩

lemma scan_correct (n : Nat) (a : Nat) (t : List Nat)
    (hp : ∀ x ∈ a :: t, 0 < x)
    (hs : (a :: t).Pairwise (· ≤ ·)) :
    (scan n (a :: t)).1 ∈ a :: t ∧
    (scan n (a :: t)).2 = val n (scan n (a :: t)).1 ∧
    ∀ x ∈ a :: t, (scan n (a :: t)).2 < val n x ∨
      (scan n (a :: t)).2 = val n x ∧ (scan n (a :: t)).1 ≤ x := by
  induction t generalizing a with
  | nil => simp [scan]
  | cons b t ih =>
    obtain ⟨hle, hsorted⟩ := List.pairwise_cons.mp hs
    obtain ⟨hmem, hval, hopt⟩ := ih b (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hsorted
    have hnz : (scan n (b :: t)).1 ≠ 0 :=
      Nat.ne_of_gt (hp _ (List.mem_cons_of_mem _ hmem))
    have step : scan n (a :: b :: t) =
        if val n a ≤ (scan n (b :: t)).2 then (a, val n a) else scan n (b :: t) := by
      conv_lhs => rw [scan, if_neg hnz]
    rw [step]
    split
    · rename_i h
      refine ⟨List.mem_cons_self, rfl, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨rfl, le_rfl⟩
      · have hv := hopt x hx
        have hax := hle x hx
        dsimp only
        omega
    · rename_i h
      refine ⟨List.mem_cons_of_mem _ hmem, hval, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (Nat.lt_of_not_ge h)
      · exact hopt x hx

lemma mem_cands (n m : Nat) : m ∈ cands n ↔ m < 2 ^ n ∧ m % 2 = 1 ∧ 0 < m := by
  simp [cands]

lemma sorted_cands (n : Nat) : (cands n).Pairwise (· ≤ ·) := by
  unfold cands
  apply List.Pairwise.filter
  exact List.pairwise_le_range

lemma winner_eq {n w : Nat} (hw : w ∈ cands n)
    (hopt : ∀ x ∈ cands n, val n w < val n x ∨ val n w = val n x ∧ w ≤ x) :
    a n = w := by
  have hp : ∀ x ∈ cands n, 0 < x := fun x hx => ((mem_cands n x).mp hx).2.2
  have hs := sorted_cands n
  unfold a
  cases h : cands n with
  | nil => simp [h] at hw
  | cons b t =>
    rw [h] at hp hs hw
    obtain ⟨hm, hv, ho⟩ := scan_correct n b t hp hs
    have hw' := ho w hw
    rw [hv] at hw'
    have hmm : (scan n (b :: t)).1 ∈ cands n := by
      rw [h]
      exact hm
    have hm' := hopt _ hmm
    omega

lemma checks_get (bound winner score start len i : Nat)
    (h : checks bound winner score start len = true)
    (hlo : start ≤ i) (hhi : i < start + len) :
    good bound winner score i = true := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    rw [checks, Bool.and_eq_true] at h
    by_cases he : i = start
    · simpa [he] using h.1
    · exact ih (start + 1) h.2 (by omega) (by omega)

lemma checks_append (bound winner score start len₁ len₂ : Nat) :
    checks bound winner score start (len₁ + len₂) =
      (checks bound winner score start len₁ &&
        checks bound winner score (start + len₁) len₂) := by
  induction len₁ generalizing start with
  | zero => simp [checks]
  | succ len ih =>
    rw [show Nat.succ len + len₂ = Nat.succ (len + len₂) by omega]
    simp only [checks, ih, Bool.and_assoc]
    rw [show start + 1 + len = start + Nat.succ len by omega]

lemma checks_split {bound winner score start len : Nat}
    (h₁ : checks bound winner score start (len / 2) = true)
    (h₂ : checks bound winner score (start + len / 2) (len - len / 2) = true) :
    checks bound winner score start len = true := by
  have he : len / 2 + (len - len / 2) = len := by omega
  conv_lhs => rw [← he, checks_append, h₁, h₂]
  rfl

lemma result_of_checks (n winner score bound : Nat)
    (hb : 2 ^ n = bound) (hbound : bound % 4 = 0)
    (hmax : bound ≤ 131072) (hw : winner ∈ cands n)
    (hscore : fastRad winner * fastRad (bound - winner) = score)
    (hcheck : checks bound winner score 0 (bound / 4) = true) :
    a n = winner := by
  have ⟨hwlt, hwodd, _⟩ := (mem_cands n winner).mp hw
  have hvw := val_eq n winner hwlt hwodd (by omega)
  rw [hb, hscore] at hvw
  apply winner_eq hw
  intro m hm
  obtain ⟨hmlt, hmodd, _⟩ := (mem_cands n m).mp hm
  have hvm := val_eq n m hmlt hmodd (by omega)
  rw [hb] at hvm hmlt
  rw [hvw, hvm]
  have hgood (x : Nat) (hx : x < bound / 2) (hodd : x % 2 = 1) :
      score < fastRad x * fastRad (bound - x) ∨
        score = fastRad x * fastRad (bound - x) ∧ winner ≤ x := by
    have h := checks_get bound winner score 0 (bound / 4) (x / 2) hcheck (by omega) (by omega)
    simp only [good, decide_eq_true_eq] at h
    simpa only [show 2 * (x / 2) + 1 = x by omega] using h
  by_cases hmhalf : m < bound / 2
  · exact hgood m hmhalf hmodd
  · have hh := hgood (bound - m) (by omega) (by omega)
    rw [show bound - (bound - m) = m by omega, Nat.mul_comm] at hh
    rcases hh with hh | ⟨hh, hw'⟩
    · exact Or.inl hh
    · exact Or.inr ⟨hh, by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result2 : a 2 = 1 := by
  refine result_of_checks 2 1 3 4
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result3 : a 3 = 1 := by
  refine result_of_checks 3 1 7 8
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result4 : a 4 = 1 := by
  refine result_of_checks 4 1 15 16
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result5 : a 5 = 5 := by
  refine result_of_checks 5 5 15 32
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result6 : a 6 = 1 := by
  refine result_of_checks 6 1 21 64
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result7 : a 7 = 3 := by
  refine result_of_checks 7 3 15 128
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result8 : a 8 = 13 := by
  refine result_of_checks 8 13 39 256
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result9 : a 9 = 169 := by
  refine result_of_checks 9 169 91 512
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result10 : a 10 = 25 := by
  refine result_of_checks 10 25 555 1024
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result11 : a 11 = 243 := by
  refine result_of_checks 11 243 285 2048
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result12 : a 12 = 375 := by
  refine result_of_checks 12 375 915 4096
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  iterate 1 (all_goals apply checks_split)
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result13 : a 13 = 11 := by
  refine result_of_checks 13 11 3333 8192
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  iterate 2 (all_goals apply checks_split)
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result14 : a 14 = 49 := by
  refine result_of_checks 14 49 1155 16384
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  iterate 3 (all_goals apply checks_split)
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result15 : a 15 = 7 := by
  refine result_of_checks 15 7 1267 32768
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  iterate 4 (all_goals apply checks_split)
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result16 : a 16 = 3 := by
  refine result_of_checks 16 3 2769 65536
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  iterate 5 (all_goals apply checks_split)
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma result17 : a 17 = 18225 := by
  refine result_of_checks 17 18225 4935 131072
    (by decide) (by decide) (by decide) (by rw [mem_cands]; decide) (by decide +kernel) ?_
  iterate 6 (all_goals apply checks_split)
  all_goals decide +kernel

end A143700

theorem OMA.solution : type_of% @OMA.S_oeis_a143700.main := by
  exact ⟨by decide +kernel, A143700.result2,
    A143700.result3,
    A143700.result4,
    A143700.result5,
    A143700.result6,
    A143700.result7,
    A143700.result8,
    A143700.result9,
    A143700.result10,
    A143700.result11,
    A143700.result12,
    A143700.result13,
    A143700.result14,
    A143700.result15,
    A143700.result16,
    A143700.result17⟩
