import OMAStatements.S_mo_29425

/-!
# The integral weight filtration is not strictly compatible with proper pull-back

Let E = C / (Z + Z tau), let L be a line bundle of order two on E, let Y be L minus its zero
section, and let E2 = C / (2 Z + Z tau) be the curve v^2 = 1 inside Y.  Here Y is the quotient of
C x C by the group of triples (a, b, t) of integers with a = t mod 2.

Source: https://mathoverflow.net/questions/29425
Credit: @Kay0k1
-/

theorem OMA.solution : type_of% @OMA.S_mo_29425.main := by
  intro tau htau G hG act
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have lattice : ∀ a b c : ℤ, (a : ℂ) + b * tau = c → b = 0 ∧ a = c := by
    intro a b c h
    have him := congrArg Complex.im h
    simp [Complex.add_im, Complex.mul_im] at him
    have hb : b = 0 := by
      rcases him with h | h
      · exact h
      · exact absurd h htau
    subst hb
    simp at h
    exact ⟨rfl, by exact_mod_cast h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, t⟩ _ ⟨z, u⟩ h
    simp only [act, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : (a : ℂ) + b * tau = ((0 : ℤ) : ℂ) := by push_cast; linear_combination h1
    obtain ⟨hb, ha⟩ := lattice a b 0 h1'
    have h2' : (Real.pi : ℂ) * Complex.I * t = 0 := by linear_combination h2
    have ht : t = 0 := by
      have := (mul_eq_zero.mp h2').resolve_left hpi
      exact_mod_cast this
    subst ha hb ht
    rfl
  · rintro ⟨a, b, t⟩ hg z u
    have hd := (hG _).mp hg
    simp only [act] at hd ⊢
    rw [Complex.exp_add, mul_comm]
    congr 1
    have e1 : Complex.exp (Real.pi * Complex.I * t) = (-1) ^ t := by
      rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [e1]
    obtain ⟨k, hk⟩ := hd
    have : a = t + 2 * k := by omega
    rw [this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
    norm_num
  · intro z z'
    constructor
    · rintro ⟨⟨a, b, t⟩, hg, h⟩
      simp only [act, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have h2' : (Real.pi : ℂ) * Complex.I * t = 0 := by linear_combination h2
      have ht : t = 0 := by
        have := (mul_eq_zero.mp h2').resolve_left hpi
        exact_mod_cast this
      have hd := (hG _).mp hg
      simp only [ht, sub_zero] at hd
      obtain ⟨k, hk⟩ := hd
      refine ⟨k, b, ?_⟩
      rw [← h1, hk]
      push_cast
      ring
    · rintro ⟨c, d, h⟩
      refine ⟨(2 * c, d, 0), (hG _).mpr ⟨c, by simp⟩, ?_⟩
      simp only [act, Prod.mk.injEq]
      refine ⟨?_, by simp⟩
      rw [h]
      push_cast
      ring
  · have hmem : ∀ g : G, (2 : ℤ) ∣ (g : ℤ × ℤ × ℤ).1 - (g : ℤ × ℤ × ℤ).2.2 :=
      fun g => (hG _).mp g.2
    let pr : G →+ ℤ × ℤ := AddMonoidHom.mk'
      (fun g => ((g : ℤ × ℤ × ℤ).1, (g : ℤ × ℤ × ℤ).2.1)) (fun g g' => by simp)
    let incl : ℤ × ℤ →+ G := AddMonoidHom.mk'
      (fun m => ⟨(2 * m.1, m.2, 0), (hG _).mpr ⟨m.1, by simp⟩⟩)
      (fun m m' => by
        apply Subtype.ext
        simp [mul_add])
    let y : G →+ ℤ := AddMonoidHom.mk'
      (fun g => ((g : ℤ × ℤ × ℤ).1 + (g : ℤ × ℤ × ℤ).2.2) / 2)
      (fun g g' => by
        have h := hmem g
        have h' := hmem g'
        simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add]
        omega)
    have hyi : ∀ m : ℤ × ℤ, (y.comp incl) m = m.1 := by
      intro m
      change (2 * m.1 + 0) / 2 = m.1
      omega
    have nope : ¬ ∃ w : ℤ × ℤ →+ ℤ, (w.comp pr).comp incl = y.comp incl := by
      rintro ⟨w, hw⟩
      have h := DFunLike.congr_fun hw (1, 0)
      rw [hyi] at h
      change w (2 * 1, 0) = 1 at h
      have e : ((2 * 1, 0) : ℤ × ℤ) = (1, 0) + (1, 0) := by simp
      rw [e, map_add] at h
      omega
    refine ⟨pr, incl, fun g => rfl, fun m => rfl, ?_, ?_, y, hyi, nope, ?_, ?_⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨(a, b, a), (hG _).mpr (by simp)⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' := congrArg Subtype.val h
      change (2 * a, b, (0 : ℤ)) = (2 * a', b', 0) at h'
      simp only [Prod.mk.injEq] at h' ⊢
      omega
    · rintro ⟨w, hw⟩
      exact nope ⟨w, by rw [hw]⟩
    · refine ⟨AddMonoidHom.fst ℤ ℤ, ?_⟩
      refine AddMonoidHom.ext fun m => ?_
      change 2 * m.1 = 2 • ((y.comp incl) m)
      rw [hyi]
      simp
