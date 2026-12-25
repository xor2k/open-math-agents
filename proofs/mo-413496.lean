import OMAStatements.S_mo_413496

/-!
# Semistable locus of the GIT presentation of the Hirzebruch surface F_1 on the open chamber

Source: https://mathoverflow.net/questions/413496
Credit: @Kay0k1

Worked instance of the general answer (the nef cone of X//G is the closure of the GIT chamber
of the linearisation, when the quotient is a Mori dream space): the torus (C^*)^2 acts on C^4
with weights (1,0), (1,0), (0,1), (1,1), and a character (a, b) is used as linearisation.
A point is semistable iff some monomial x1^m1 x2^m2 x3^m3 x4^m4 of weight k (a, b), k > 0,
does not vanish at it. Proved: for every integral character with a > b > 0 the semistable
points are exactly those with (x1 != 0 or x2 != 0) and (x3 != 0 or x4 != 0); the propositions
p1..p4 record which coordinates are nonzero. So the semistable locus, hence the quotient
(the Hirzebruch surface F_1), is constant on the open chamber a > b > 0, every such character
descends to an ample class, and the nef cone is the closed chamber a >= b >= 0 spanned by the
fibre class (1,0) and the class (1,1).
Scope and caveat (partial fit): one toric example, with the combinatorial description of
semistability by semi-invariant monomials taken as the definition; the general theory
(variation of GIT, descent of line bundles, nefness on the quotient) is not formalized.
-/

open OMA.S_mo_413496

theorem OMA.solution : type_of% @OMA.S_mo_413496.main := by
  intro a b hb hab p1 p2 p3 p4
  constructor
  · rintro ⟨k, m1, m2, m3, m4, hk, h1, h2, i1, i2, i3, i4⟩
    have hlt : k * b < k * a := by nlinarith
    have hpos : 0 < k * b := Nat.mul_pos hk hb
    constructor
    · by_contra hcon
      push_neg at hcon
      have e1 : m1 = 0 := by
        by_contra h
        exact hcon.1 (i1 h)
      have e2 : m2 = 0 := by
        by_contra h
        exact hcon.2 (i2 h)
      have := Nat.zero_le m3
      subst e1 e2
      linarith
    · by_contra hcon
      push_neg at hcon
      have e3 : m3 = 0 := by
        by_contra h
        exact hcon.1 (i3 h)
      have e4 : m4 = 0 := by
        by_contra h
        exact hcon.2 (i4 h)
      subst e3 e4
      linarith
  · rintro ⟨h12, h34⟩
    rcases h12 with h | h <;> rcases h34 with h' | h'
    · exact ⟨1, a, 0, b, 0, by norm_num, by ring, by ring, fun _ => h, by simp,
        fun _ => h', by simp⟩
    · exact ⟨1, a - b, 0, 0, b, by norm_num, by omega, by ring, fun _ => h, by simp,
        by simp, fun _ => h'⟩
    · exact ⟨1, 0, a, b, 0, by norm_num, by ring, by ring, by simp, fun _ => h,
        fun _ => h', by simp⟩
    · exact ⟨1, 0, a - b, 0, b, by norm_num, by omega, by ring, by simp, fun _ => h,
        by simp, fun _ => h'⟩
