import OMAStatements.S_mo_406568

/-!
# K_0 of a Serre subcategory of finite-length objects and a non-Hodge-Tate character

Source: https://mathoverflow.net/questions/406568
Credit: @Kay0k1

Answer mechanism: no, the two Grothendieck groups differ. Finite-dimensional p-adic
representations have finite length, so by Jordan-Hoelder K_0(Rep) is free abelian on the set
S of irreducibles; the admissible representations form a full subcategory closed under
subquotients, so K_0(Rep^tau) is free on the subset T of admissible irreducibles and maps
onto the subgroup spanned by T. Hence equality holds iff every irreducible is admissible.
This fails: a character chi^s (s a p-adic integer power of the cyclotomic character, or of
its pro-p part) has Sen weight s and is Hodge-Tate only if s is an ordinary integer.
Proved: (1) for any set S and subset T, the classes of T span the free abelian group on S if
and only if T = S; (2) for every prime p there is a unit s of Z_p (namely 1/(1+p)) that is
not equal to any ordinary integer.
Scope and caveat (partial fit): the identification of K_0 with the free group on
irreducibles (Jordan-Hoelder), Sen theory, and the fact that the Sen weight of chi^s is s
are standard inputs that are not formalized; only the two formal steps above are proved.
-/

open OMA.S_mo_406568

theorem OMA.solution : type_of% @OMA.S_mo_406568.main := by
  constructor
  · intro S T
    classical
    rw [← Finsupp.supported_eq_span_single]
    constructor
    · intro h
      ext s
      simp only [Set.mem_univ, iff_true]
      have hs : Finsupp.single s (1 : ℤ) ∈ Finsupp.supported ℤ ℤ T := by
        rw [h]; trivial
      rw [Finsupp.mem_supported] at hs
      apply hs
      simp
    · rintro rfl
      exact Finsupp.supported_univ
  · intro p _
    have hp := (Fact.out : p.Prime)
    have hnd : ¬ ((p : ℤ) ∣ (1 + p : ℤ)) := by
      intro h
      have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_refl _)).mp h
      have h2 := Int.le_of_dvd one_pos h1
      have h3 := hp.two_le
      omega
    have hu : IsUnit (((1 + p : ℤ)) : PadicInt p) := by
      rw [PadicInt.isUnit_iff]
      have h1 := PadicInt.norm_le_one ((1 + p : ℤ) : PadicInt p)
      have h2 := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (1 + p : ℤ)).not.mpr hnd
      exact le_antisymm h1 (not_lt.mp h2)
    obtain ⟨u, hu⟩ := hu
    refine ⟨↑u⁻¹, (u⁻¹).isUnit, ?_⟩
    intro n hn
    have h : ((n * (1 + p) : ℤ) : PadicInt p) = ((1 : ℤ) : PadicInt p) := by
      rw [Int.cast_mul, ← hn, ← hu, Int.cast_one]
      exact u.inv_mul
    have h' : n * (1 + p) = 1 := by exact_mod_cast h
    have hd : (1 + (p : ℤ)) ∣ 1 := ⟨n, by linarith⟩
    have h2 := Int.le_of_dvd one_pos hd
    have h3 := hp.two_le
    omega
