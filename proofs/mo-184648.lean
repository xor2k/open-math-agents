import OMAStatements.S_mo_184648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184648.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d
    constructor
    · rintro ⟨i, j, k, l, h1, h2, h3, h4⟩
      refine ⟨a % 5, a / 5, b / 5, c / 5, d / 5, ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      rintro r' i' j' k' l' ⟨hr, ha, hb, hc, hd⟩
      omega
    · rintro ⟨r, i, j, k, l, ⟨hr, ha, hb, hc, hd⟩, -⟩
      refine ⟨2*i+j+k+l+r, i+2*j+k+l+r, i+j+2*k+l+r, i+j+k+2*l+r, ?_⟩
      simp only
      omega
  · intro K _ hz hc
    have p5 : ∀ x : K, x * (x * (x * (x * x))) = x ^ 5 := by intro x; grind
    have m3 : ∀ x y z : K, x * (y * z) = x * y * z := by intros; grind
    have m4a : ∀ x y z u : K, x * y * z * u = x * (y * z * u) := by intros; grind
    have m4b : ∀ x y z u : K, x * y * z * u = y * (x * z * u) := by intros; grind
    have m4c : ∀ x y z u : K, x * y * z * u = z * (x * y * u) := by intros; grind
    have m4d : ∀ x y z u : K, x * y * z * u = u * (x * y * z) := by intros; grind
    have one4 : (1 : K) * 1 * 1 * 1 = 1 := by grind
    have fin : ∀ φ t : K, t ^ 5 = 1 → -(5 * t ^ 4) = φ * 1 → φ ^ 5 = (-5) ^ 5 := by
      intro φ t h1 h2
      have hφ' : φ = -(5 * t ^ 4) := by rw [h2]; grind
      have : (-(5 * t ^ 4)) ^ 5 = (-5) ^ 5 * (t ^ 5) ^ 4 := by grind
      rw [hφ', this, h1]; grind
    have zz : ∀ φ x y z u : K, 0 * 0 * 0 * 0 = (0:K) ∧ x * 0 * z = (0:K) ∧ True := by
      intros; exact ⟨by grind, by grind, trivial⟩
    intro φ a b c d t hφ h1 h5
    constructor
    · rintro ⟨w, hw, h1', h2', h3', h4', hw5⟩
      by_cases hw0 : w = 0
      · subst hw0
        have ht : t = 0 := by
          have e0 : t ^ 5 = 0 := by rw [h5, hw]
          have e : t * (t * (t * (t * t))) = 0 := by rw [p5]; exact e0
          rcases (hz _ _).1 e with h | e
          · exact h
          rcases (hz _ _).1 e with h | e
          · exact h
          rcases (hz _ _).1 e with h | e
          · exact h
          rcases (hz _ _).1 e with h | h <;> exact h
        refine ⟨ht, ?_⟩
        unfold OMA.S_mo_184648.twoZero
        have ea : a * (b * c) = 0 := by rw [m3]; exact h4'
        have eb : a * (b * d) = 0 := by rw [m3]; exact h3'
        have ec : a * (c * d) = 0 := by rw [m3]; exact h2'
        have ed : b * (c * d) = 0 := by rw [m3]; exact h1'
        rcases (hz _ _).1 ea with ha | ea
        · rcases (hz _ _).1 ed with hb | ed
          · tauto
          rcases (hz _ _).1 ed with hc' | hd
          · tauto
          · tauto
        · rcases (hz _ _).1 ea with hb | hc'
          · rcases (hz _ _).1 ec with ha | ec
            · tauto
            rcases (hz _ _).1 ec with hc' | hd
            · tauto
            · tauto
          · rcases (hz _ _).1 eb with ha | eb
            · tauto
            rcases (hz _ _).1 eb with hb | hd
            · tauto
            · tauto
      · exfalso
        have hbcd : b * c * d ≠ 0 := by rw [h1']; exact hw0
        have hacd : a * c * d ≠ 0 := by rw [h2']; exact hw0
        have habd : a * b * d ≠ 0 := by rw [h3']; exact hw0
        have habc : a * b * c ≠ 0 := by rw [h4']; exact hw0
        have o1 : ∀ x : K, 1 * x = x := by intro x; grind
        have ha : a = 1 := hc a 1 (b*c*d) hbcd (by rw [o1, ← m4a, hw, h1'])
        have hb : b = 1 := hc b 1 (a*c*d) hacd (by rw [o1, ← m4b, hw, h2'])
        have hc2 : c = 1 := hc c 1 (a*b*d) habd (by rw [o1, ← m4c, hw, h3'])
        have hd : d = 1 := hc d 1 (a*b*c) habc (by rw [o1, ← m4d, hw, h4'])
        subst ha hb hc2 hd
        rw [one4] at hw h5
        subst hw
        exact hφ (fin φ t h5 hw5)
    · rintro ⟨ht, h2⟩
      subst ht
      unfold OMA.S_mo_184648.twoZero at h2
      refine ⟨0, ?_⟩
      have z0 : ∀ x y z : K, x * y * z = 0 → x * y * z * (0:K) = 0 := by intros; grind
      have p0 : -(5 * (0:K) ^ 4) = φ * 0 := by grind
      rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        subst h h' <;> clear hz hc p5 m3 m4a m4b m4c m4d fin zz h1 h5 <;>
        refine ⟨by grind, by grind, by grind, by grind, by grind, p0⟩
