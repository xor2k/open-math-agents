import OMAStatements.S_mo_232399

open Finset OMA.S_mo_232399

private def smallPrimes (y : ℕ) : Finset ℕ :=
  (range (y + 1)).filter Nat.Prime

private lemma mem_smallPrimes {p y : ℕ} : p ∈ smallPrimes y ↔ p.Prime ∧ p ≤ y := by
  simp [smallPrimes, and_comm]

private lemma coprime_primeProduct {y n : ℕ} :
    n.Coprime (primeProduct y) ↔ ∀ p ∈ smallPrimes y, ¬ p ∣ n := by
  change n.Coprime (∏ p ∈ smallPrimes y, p) ↔ _
  rw [Nat.coprime_prod_right_iff]
  exact forall_congr' fun p => forall_congr' fun hp =>
    Nat.coprime_comm.trans (mem_smallPrimes.mp hp).1.coprime_iff_not_dvd

private lemma characterSum_add (y x L : ℕ) :
    characterSum y (x + L) - characterSum y x = ∑ i ∈ Icc 1 L, chi y (x + i) := by
  have hs : Icc 1 x ⊆ Icc 1 (x + L) := by
    intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  have hd : Icc 1 (x + L) \ Icc 1 x = Icc (x + 1) (x + L) := by
    ext i
    simp only [mem_sdiff, mem_Icc]
    omega
  have h := Finset.sum_sdiff (f := chi y) hs
  rw [hd] at h
  simp only [characterSum]
  change _ = ∑ i ∈ Icc 1 L, chi y (addLeftEmbedding x i)
  rw [← Finset.sum_map (Icc 1 L) (addLeftEmbedding x) (chi y),
    Finset.map_add_left_Icc]
  omega

/-- Sifting by all sufficiently small primes can leave a prescribed progression of
positive terms in an interval, with every other term removed by its own prime. -/
private lemma large_interval_sum {k : ℕ} (hk : 3 ≤ k) :
    ∃ B, ∀ y ≥ B, ∃ x L, x + L ≤ 3 * primeProduct y ∧
      characterSum y (x + L) - characterSum y x = (k : ℤ) := by
  classical
  let d := k.factorial
  let L := d * k
  have hd : 0 < d := Nat.factorial_pos k
  have hkL : k ≤ L := by
    simpa [L] using Nat.mul_le_mul_right k (show 1 ≤ d from hd)
  let e : ℕ ↪ ℕ := ⟨fun j => d * j, fun _ _ h => Nat.mul_left_cancel hd h⟩
  let kept := (Icc 1 k).map e
  let erased := Icc 1 L \ kept
  have hkept : kept ⊆ Icc 1 L := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨hi₁, hik⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr
      ⟨Nat.mul_pos hd hi₁, Nat.mul_le_mul_left d hik⟩
  let q (i : ℕ) := Nat.nth Nat.Prime (L + 1 + i)
  have hmono : StrictMono q := fun _ _ hij =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left hij _)
  have hqprime (i : ℕ) : Nat.Prime (q i) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hqbig (i : ℕ) : L < q i := by
    have h : L + 1 + i ≤ q i :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (L + 1 + i)
    omega
  let r := Function.invFun q
  have hr (i : ℕ) : r (q i) = i := Function.leftInverse_invFun hmono.injective i
  let assigned (p : ℕ) := r p ∈ erased ∧ q (r p) = p
  let a (p : ℕ) := if assigned p then p - r p else if p ≤ k then 1 else 0
  refine ⟨q L, fun y hy => ?_⟩
  have hyL : L ≤ y := (hqbig L).le.trans hy
  have hne (p : ℕ) (hp : p ∈ smallPrimes y) : p ≠ 0 :=
    (mem_smallPrimes.mp hp).1.ne_zero
  have hpair : Set.Pairwise (smallPrimes y : Set ℕ) (fun p t => p.Coprime t) := by
    intro p hp t ht hpt
    exact (Nat.coprime_primes (mem_smallPrimes.mp hp).1 (mem_smallPrimes.mp ht).1).2 hpt
  let crt := Nat.chineseRemainderOfFinset a id (smallPrimes y) hne hpair
  let x : ℕ := crt
  have hx : x < primeProduct y :=
    Nat.chineseRemainderOfFinset_lt_prod a id hne hpair
  have hxmod (p : ℕ) (hp : p ∈ smallPrimes y) : x ≡ a p [MOD p] := crt.2 p hp
  have hassigned (p : ℕ) (hp : p ∈ smallPrimes y) (ha : assigned p) :
      x + r p ≡ 0 [MOD p] := by
    have hi : r p ≤ L := (mem_Icc.mp (mem_sdiff.mp ha.1).1).2
    have hlt : L < p := ha.2 ▸ hqbig (r p)
    have h := (hxmod p hp).add_right (r p)
    simp only [a, if_pos ha, Nat.sub_add_cancel (hi.trans hlt.le)] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
  have hsmall (p : ℕ) (hp : p ∈ smallPrimes y) (hpk : p ≤ k) :
      x ≡ 1 [MOD p] := by
    have hn : ¬ assigned p := fun ha => by
      have hlt : L < p := ha.2 ▸ hqbig (r p)
      omega
    simpa only [a, if_neg hn, if_pos hpk] using hxmod p hp
  have hzero (i : ℕ) (hi : i ∈ erased) : chi y (x + i) = 0 := by
    have hiL : i ≤ L := (mem_Icc.mp (mem_sdiff.mp hi).1).2
    have hq : q i ∈ smallPrimes y :=
      mem_smallPrimes.mpr ⟨hqprime i, (hmono.monotone hiL).trans hy⟩
    have ha : assigned (q i) := by simp [assigned, hr, hi]
    have hdiv : q i ∣ x + i := by
      simpa only [hr, Nat.modEq_zero_iff_dvd] using hassigned (q i) hq ha
    have hnc : ¬ (x + i).Coprime (primeProduct y) :=
      fun h => coprime_primeProduct.mp h (q i) hq hdiv
    exact if_neg hnc
  have hone (i : ℕ) (hi : i ∈ kept) : chi y (x + i) = 1 := by
    obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hi
    have hj₁ : 1 ≤ j := (mem_Icc.mp hj).1
    have hjk : j ≤ k := (mem_Icc.mp hj).2
    have hij : d * j = i := hj'
    have hcop : (x + i).Coprime (primeProduct y) := coprime_primeProduct.mpr <| by
      intro p hp hdiv
      have hpprime := (mem_smallPrimes.mp hp).1
      by_cases ha : assigned p
      · have hlt : L < p := ha.2 ▸ hqbig (r p)
        have hmod := (Nat.modEq_zero_iff_dvd.mpr hdiv).trans (hassigned p hp ha).symm
        have hieq := (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) hmod).eq_of_lt_of_lt
          ((mem_Icc.mp (hkept hi)).2.trans_lt hlt)
          ((mem_Icc.mp (mem_sdiff.mp ha.1).1).2.trans_lt hlt)
        exact (mem_sdiff.mp ha.1).2 (hieq ▸ hi)
      · by_cases hpk : p ≤ k
        · have hidiv : p ∣ i := hij ▸ (dvd_mul_of_dvd_left (hpprime.dvd_factorial.mpr hpk) j)
          have hmod := (hsmall p hp hpk).add (Nat.modEq_zero_iff_dvd.mpr hidiv)
          exact hpprime.not_dvd_one
            (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
        · have hm : x ≡ 0 [MOD p] := by
            simpa only [a, if_neg ha, if_neg hpk] using hxmod p hp
          have hidiv := (Nat.dvd_add_iff_right (Nat.modEq_zero_iff_dvd.mp hm)).mpr hdiv
          rcases hpprime.dvd_mul.mp (hij.symm ▸ hidiv) with hdvd | hdvd
          · exact hpk (hpprime.dvd_factorial.mp hdvd)
          · exact hpk ((Nat.le_of_dvd hj₁ hdvd).trans hjk)
    have h3 : 3 ∈ smallPrimes y := mem_smallPrimes.mpr
      ⟨Nat.prime_three, hk.trans (hkL.trans hyL)⟩
    have h3i : 3 ∣ i := hij ▸ (dvd_mul_of_dvd_left (Nat.prime_three.dvd_factorial.mpr hk) j)
    have hmod : x + i ≡ 1 [MOD 3] :=
      (hsmall 3 h3 hk).add (Nat.modEq_zero_iff_dvd.mpr h3i)
    have hrem : (x + i) % 3 = 1 := hmod
    simp [chi, hcop.gcd_eq_one, hrem]
  refine ⟨x, L, ?_, ?_⟩
  · have hqdiv : q L ∣ primeProduct y :=
      Finset.dvd_prod_of_mem id (mem_smallPrimes.mpr ⟨hqprime L, hy⟩)
    have hqP : q L ≤ primeProduct y := Nat.le_of_dvd (by omega) hqdiv
    have hL := hqbig L
    omega
  · rw [characterSum_add, ← Finset.sum_subset hkept (fun i hi hn => hzero i (mem_sdiff.mpr ⟨hi, hn⟩))]
    rw [Finset.sum_congr rfl (fun i hi => hone i hi)]
    simp [kept, Nat.card_Icc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232399.main) := by
  rintro ⟨M, hM⟩
  obtain ⟨B, hB⟩ := large_interval_sum (k := 2 * M + 3) (by omega)
  obtain ⟨y, _, hyB, hyM⟩ := hM B
  obtain ⟨x, L, hbound, hsum⟩ := hB y hyB
  have hsup (z : ℕ) (hz : z ≤ 3 * primeProduct y) :
      (characterSum y z).natAbs < M :=
    (Finset.le_sup (f := fun z => (characterSum y z).natAbs)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hz))).trans_lt hyM
  have h₁ := hsup x (by omega)
  have h₂ := hsup (x + L) hbound
  have h := Int.natAbs_sub_le (characterSum y (x + L)) (characterSum y x)
  rw [hsum] at h
  simp at h
  omega
