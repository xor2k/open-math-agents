import OMAStatements.S_mo_481130

namespace OMA.Proof_mo_481130

theorem prime_max {A : Type} [CommRing A] (hA : ∀ a : A, a * a = a) (p : Ideal A) (hp : p.IsPrime) :
    p.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  intro J x hpJ hx hxJ
  have h0 : x * (1 - x) ∈ p := by
    have : x * (1 - x) = 0 := by rw [mul_sub, mul_one, hA, sub_self]
    rw [this]; exact p.zero_mem
  rcases hp.mem_or_mem h0 with h | h
  · exact absurd h hx
  · have := J.add_mem hxJ (hpJ h)
    rwa [add_sub_cancel] at this

theorem pow_idem {A : Type} [CommRing A] (hA : ∀ a : A, a * a = a) (x : A) :
    ∀ n : ℕ, x ^ (n + 1) = x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, hA]

theorem rad {A : Type} [CommRing A] (hA : ∀ a : A, a * a = a) (I : Ideal A) : I.radical = I := by
  refine le_antisymm ?_ Ideal.le_radical
  intro x hx
  obtain ⟨n, hn⟩ := hx
  cases n with
  | zero =>
    rw [pow_zero] at hn
    have := I.mul_mem_left x hn
    rwa [mul_one] at this
  | succ n => rwa [pow_idem hA x n] at hn

theorem absorb {A C : Type} [CommRing A] [CommRing C] (hA : ∀ a : A, a * a = a) (φ : A →+* C)
    (p : Ideal A) (j : C) (hj : j ∈ Ideal.map φ p) : ∃ a ∈ p, j * φ a = j := by
  unfold Ideal.map at hj
  induction hj using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨b, hb, by rw [← map_mul, hA]⟩
  | zero => exact ⟨0, p.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a1, ha1, e1⟩ := hx
    obtain ⟨a2, ha2, e2⟩ := hy
    refine ⟨a1 + a2 - a1 * a2, p.sub_mem (p.add_mem ha1 ha2) (p.mul_mem_right _ ha1), ?_⟩
    rw [map_sub, map_add, map_mul]
    linear_combination (1 - φ a2) * e1 + (1 - φ a1) * e2
  | smul c x _ hx =>
    obtain ⟨a, ha, e⟩ := hx
    exact ⟨a, ha, by rw [smul_eq_mul, mul_assoc, e]⟩

theorem elim {A C : Type} [CommRing A] [CommRing C] (hA : ∀ a : A, a * a = a)
    (φ : A →+* C) (I : Ideal C) :
    PrimeSpectrum.comap φ '' PrimeSpectrum.zeroLocus (I : Set C) =
      PrimeSpectrum.zeroLocus ((I.comap φ : Ideal A) : Set A) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [PrimeSpectrum.mem_zeroLocus] at hq ⊢
    rw [PrimeSpectrum.comap_asIdeal]
    exact Ideal.comap_mono hq
  · intro hp
    rw [PrimeSpectrum.mem_zeroLocus] at hp
    have hJ : I ⊔ Ideal.map φ p.asIdeal ≠ ⊤ := by
      intro htop
      have h1 : (1 : C) ∈ I ⊔ Ideal.map φ p.asIdeal := by rw [htop]; exact Submodule.mem_top
      obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 h1
      obtain ⟨a, ha, e⟩ := absorb hA φ p.asIdeal j hj
      have hmem : φ (1 - a) ∈ I := by
        have : φ (1 - a) = i * (1 - φ a) := by
          rw [map_sub, map_one]
          linear_combination (-(1 - φ a)) * hij - e
        rw [this]; exact I.mul_mem_right _ hi
      have h1a : (1 - a) ∈ p.asIdeal := hp hmem
      have := p.asIdeal.add_mem h1a ha
      rw [sub_add_cancel] at this
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hJ
    refine ⟨⟨m, hm.isPrime⟩, ?_, ?_⟩
    · rw [PrimeSpectrum.mem_zeroLocus]
      exact fun x hx => hJm (Ideal.mem_sup_left hx)
    · ext x
      rw [PrimeSpectrum.comap_asIdeal]
      show x ∈ Ideal.comap φ m ↔ x ∈ p.asIdeal
      have hle : p.asIdeal ≤ Ideal.comap φ m := Ideal.map_le_iff_le_comap.1 (le_sup_right.trans hJm)
      refine ⟨fun hx => ?_, fun hx => hle hx⟩
      by_contra hxp
      have h0 : x * (1 - x) ∈ p.asIdeal := by
        have : x * (1 - x) = 0 := by rw [mul_sub, mul_one, hA, sub_self]
        rw [this]; exact p.asIdeal.zero_mem
      rcases p.isPrime.mem_or_mem h0 with h | h
      · exact hxp h
      · have h2 := (Ideal.comap φ m).add_mem hx (hle h)
        rw [add_sub_cancel] at h2
        exact (hm.isPrime.comap φ).ne_top ((Ideal.eq_top_iff_one _).2 h2)

end OMA.Proof_mo_481130

open OMA.Proof_mo_481130 in
theorem OMA.solution : type_of% @OMA.S_mo_481130.main := by
  intro A _ hA
  refine ⟨prime_max hA, ?_, fun C _ _ φ I => elim hA φ I⟩
  intro I J h
  rw [← rad hA I, ← rad hA J, ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
    ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, h]
