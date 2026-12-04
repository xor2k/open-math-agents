import OMAStatements.S_mo_285750
open OMA.S_mo_285750
open Finset

lemma mulLeft_pow_mo285750 {G : Type} [Group G] (g : G) (n : ℕ) :
    Equiv.mulLeft (g ^ n) = Equiv.mulLeft g ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero]
      ext x
      change 1 * x = (1 : Equiv.Perm G) x
      rw [one_mul, Equiv.Perm.one_apply]
  | succ n ih =>
      rw [pow_succ, Equiv.mulLeft_mul, ih, pow_succ]

theorem OMA.solution : type_of% @OMA.S_mo_285750.main := by
  classical
  intro p hp hp2 a ha
  refine ⟨ZMod.gauss_lemma hp2 ha, ?_⟩
  have hpodd : Odd p := hp.out.odd_of_ne_two hp2
  have hpgt : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have heven : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hpodd
    exact ⟨k, by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hgen : ∀ u : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = u :=
    fun u => (Submonoid.mem_powers_iff u g).mp (hg u)
  have horder : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro u
    obtain ⟨n, hn⟩ := hgen u
    exact ⟨(n : ℤ), by simpa using hn⟩
  have hg1 : g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at horder
    omega
  have hmove (u : (ZMod p)ˣ) : Equiv.mulLeft g u ≠ u := by
    intro h
    change g * u = u at h
    apply hg1
    apply mul_right_cancel (b := u)
    simpa only [one_mul] using h
  have hcycle : (Equiv.mulLeft g).IsCycle := by
    refine ⟨1, hmove 1, ?_⟩
    intro u _
    obtain ⟨n, hn⟩ := hgen u
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← mulLeft_pow_mo285750, hn]
    change u * 1 = u
    exact mul_one u
  have hsupp : (Equiv.mulLeft g).support = univ := by
    ext u
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact hmove u
  have hsign : Equiv.Perm.sign (Equiv.mulLeft g) = -1 := by
    rw [hcycle.sign, hsupp, card_univ, hcard, heven.neg_one_pow]
  let b : ℤ := (g : ZMod p).val
  have hb : (b : ZMod p) = (g : ZMod p) := by
    simp [b]
  have hleg : legendreSym p b = -1 := by
    apply (legendreSym.eq_neg_one_iff p).mpr
    rw [hb, ZMod.euler_criterion p g.ne_zero]
    intro h
    have hu : g ^ (p / 2) = 1 := by
      apply Units.ext
      simpa using h
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [horder] at hd
    have hle := Nat.le_of_dvd (show 0 < p / 2 by omega) hd
    omega
  have hlegpow (n : ℕ) : legendreSym p (b ^ n) = (-1) ^ n := by
    induction n with
    | zero => simp [legendreSym]
    | succ n ih => rw [pow_succ, legendreSym.mul, ih, hleg, pow_succ]
  obtain ⟨n, hn⟩ := hgen (Units.mk0 (a : ZMod p) ha)
  have hab : (a : ZMod p) = ((b ^ n : ℤ) : ZMod p) := by
    rw [Int.cast_pow, hb]
    simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hn.symm
  have haleg : legendreSym p a = legendreSym p (b ^ n) := by
    unfold legendreSym
    rw [hab]
  rw [haleg, hlegpow, ← hn, mulLeft_pow_mo285750, map_pow, hsign]
  simp
