import OMAStatements.S_mo_238078
import Mathlib

open OMA.S_mo_238078

lemma mo238078_residue_order (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] {x : K}
    (hx : IsAlgebraic (ZMod p) x) (hx0 : x ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ x ^ n = 1 := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let L := IntermediateField.adjoin (ZMod p) ({x} : Set K)
  letI : FiniteDimensional (ZMod p) L :=
    IntermediateField.adjoin.finiteDimensional hx.isIntegral
  letI : Finite L := Module.finite_of_finite (ZMod p)
  letI : Fintype L := Fintype.ofFinite L
  letI : CharP L p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have hxL : x ∈ L :=
    IntermediateField.subset_adjoin (ZMod p) ({x} : Set K) (Set.mem_singleton x)
  let y : L := ⟨x, hxL⟩
  have hy : y ≠ 0 := by
    intro h
    have he : L.val y = L.val 0 := congrArg (fun z : L => L.val z) h
    exact hx0 (by simpa only [y, IntermediateField.val_mk, map_zero] using he)
  have hcard : 1 < Fintype.card L :=
    Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial L)
  have hle : 1 ≤ Fintype.card L := le_of_lt hcard
  refine ⟨Fintype.card L - 1, by omega, ?_, ?_⟩
  · intro hd
    have hz : ((Fintype.card L - 1 : ℕ) : L) = 0 :=
      (CharP.cast_eq_zero_iff L p _).2 hd
    exact (one_ne_zero : (1 : L) ≠ 0) (by
      simpa only [Nat.cast_sub hle, Nat.cast_one, FiniteField.cast_card_eq_zero L,
        zero_sub, neg_eq_zero] using hz)
  · have he : L.val (y ^ (Fintype.card L - 1)) = L.val 1 :=
      congrArg (fun z : L => L.val z) (FiniteField.pow_card_sub_one_eq_one y hy)
    simpa only [map_pow, map_one, y, IntermediateField.val_mk] using he

lemma mo238078_common_exponent (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] {a b : R}
    (ha : ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ a ^ n = 1)
    (hb : ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ b ^ n = 1) :
    ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ a ^ n = 1 ∧ b ^ n = 1 := by
  obtain ⟨m, hm, hpm, ham⟩ := ha
  obtain ⟨n, hn, hpn, hbn⟩ := hb
  refine ⟨m * n, mul_ne_zero hm hn, ?_, ?_, ?_⟩
  · intro hd
    exact ((Fact.out : p.Prime).dvd_or_dvd hd).elim hpm hpn
  · rw [pow_mul, ham, one_pow]
  · rw [Nat.mul_comm m n, pow_mul, hbn, one_pow]

lemma mo238078_teichmuller_inj (p : ℕ) [Fact p.Prime]
    {R K : Type*} [CommRing R] [IsDomain R] [Field K] [CharP K p]
    (f : R →+* K) {a b : R}
    (ha : a ∈ teichmullerSet p R) (hb : b ∈ teichmullerSet p R)
    (hab : f a = f b) : a = b := by
  have hroot (z : R) (n : ℕ) (hn : n ≠ 0) (hz : z ^ n = 1) : f z ≠ 0 := by
    intro hf
    have he : f (z ^ n) = f 1 := congrArg (fun t : R => f t) hz
    rw [map_pow, hf, zero_pow hn, map_one] at he
    exact zero_ne_one he
  change a = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ a ^ n = 1 at ha
  change b = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ b ^ n = 1 at hb
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact ha.trans hb.symm
    · obtain ⟨n, hn, _, hbn⟩ := hb
      exact (hroot b n hn hbn (by simpa only [ha, map_zero] using hab.symm)).elim
  · rcases hb with hb | hb
    · obtain ⟨n, hn, _, han⟩ := ha
      exact (hroot a n hn han (by simpa only [hb, map_zero] using hab)).elim
    · obtain ⟨n, hn, hpn, han, hbn⟩ := mo238078_common_exponent p ha hb
      have hnK : (n : K) ≠ 0 := fun h => hpn ((CharP.cast_eq_zero_iff K p n).1 h)
      let c : R := Finset.sum (Finset.range n) (fun i => a ^ i * b ^ (n - 1 - i))
      have hc : f c = (n : K) * (f b) ^ (n - 1) := by
        dsimp only [c]
        rw [RingHom.map_geom_sum₂, hab, geom_sum₂_self]
      have hc0 : c ≠ 0 := by
        intro hz
        apply mul_ne_zero hnK (pow_ne_zero (n - 1) (hroot b n hn hbn))
        rw [← hc, hz, map_zero]
      have hmul : c * (a - b) = 0 := by
        dsimp only [c]
        rw [geom_sum₂_mul, han, hbn, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0)

theorem OMA.solution : type_of% @OMA.S_mo_238078.main := by
  intro p hprime R _ _ _ _ _ _ _ halg hp S hS
  classical
  let ρ := IsLocalRing.residue R
  letI : CharP (IsLocalRing.ResidueField R) p :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod p) (IsLocalRing.ResidueField R)).injective p
  unfold IsDigitSet at hS
  obtain ⟨hzero, hrep⟩ := hS
  have hcongr (x y : R) : x - y ∈ Ideal.span {(p : R)} ↔ ρ x = ρ y := by
    rw [hp, ← IsLocalRing.residue_eq_zero_iff (x - y), map_sub, sub_eq_zero]
  have huniq (x y : R) (hx : x ∈ S) (hy : y ∈ S) (he : ρ x = ρ y) : x = y := by
    obtain ⟨s, _, hs⟩ := hrep x
    exact (hs x ⟨hx, (hcongr x x).2 rfl⟩).trans
      (hs y ⟨hy, (hcongr x y).2 he⟩).symm
  obtain ⟨u, ⟨hu, h1u⟩, _⟩ := hrep 1
  have huρ : ρ u = 1 := by
    simpa only [map_one] using ((hcongr 1 u).1 h1u).symm
  have hu0 : u ≠ 0 := by
    intro he
    exact zero_ne_one (by simpa only [he, map_zero] using huρ :
      (0 : IsLocalRing.ResidueField R) = 1)
  constructor
  · constructor
    · intro hmul
      have huu : u * u = u :=
        huniq _ _ (hmul u hu u hu) hu (by simp only [map_mul, huρ, one_mul])
      have hu1 : u = 1 := by
        have hz : u * (u - 1) = 0 := by rw [mul_sub, mul_one, huu, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu0)
      have hone : (1 : R) ∈ S := by simpa only [hu1] using hu
      have hpower (x : R) (hx : x ∈ S) (n : ℕ) : x ^ n ∈ S := by
        induction n with
        | zero => simpa only [pow_zero] using hone
        | succ n ih =>
          rw [pow_succ]
          exact hmul _ ih _ hx
      have hsub : S ⊆ teichmullerSet p R := by
        intro x hx
        change x = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ x ^ n = 1
        by_cases hz : ρ x = 0
        · exact Or.inl (huniq x 0 hx hzero (by simpa only [map_zero] using hz))
        · obtain ⟨n, hn, hpn, hpow⟩ := mo238078_residue_order p (halg (ρ x)) hz
          have he : ρ (x ^ n) = ρ 1 := by simpa only [map_pow, map_one] using hpow
          exact Or.inr ⟨n, hn, hpn, huniq _ _ (hpower x hx n) hone he⟩
      refine Set.Subset.antisymm hsub ?_
      intro x hx
      obtain ⟨y, ⟨hy, hxy⟩, _⟩ := hrep x
      have he : x = y :=
        mo238078_teichmuller_inj p ρ hx (hsub hy) ((hcongr x y).1 hxy)
      rw [he]
      exact hy
    · intro he
      rw [he]
      intro a ha b hb
      change a = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ a ^ n = 1 at ha
      change b = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ b ^ n = 1 at hb
      change a * b = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ (¬ p ∣ n) ∧ (a * b) ^ n = 1
      rcases ha with ha | ha
      · exact Or.inl (by rw [ha, zero_mul])
      · rcases hb with hb | hb
        · exact Or.inl (by rw [hb, mul_zero])
        · obtain ⟨n, hn, hpn, han, hbn⟩ := mo238078_common_exponent p ha hb
          exact Or.inr ⟨n, hn, hpn, by rw [mul_pow, han, hbn, mul_one]⟩
  · intro hadd
    have hsum (n : ℕ) : (n : R) * u ∈ S := by
      induction n with
      | zero => simpa only [Nat.cast_zero, zero_mul] using hzero
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        exact hadd _ ih _ hu
    have hρ : ρ ((p : R) * u) = ρ 0 := by
      rw [map_mul, map_natCast, CharP.cast_eq_zero (IsLocalRing.ResidueField R) p,
        zero_mul, map_zero]
    have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hprime.out.ne_zero
    exact (mul_ne_zero hp0 hu0) (huniq _ _ (hsum p) hzero hρ)
