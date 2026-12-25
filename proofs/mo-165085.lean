import OMAStatements.S_mo_165085

/-!
# Inverse limits computing Cech homology of circle-like continua

Source: https://mathoverflow.net/questions/165085
Credit: @Kay0k1

The Warsaw circle is an inverse limit of circles with bonding maps of degree one, and Cech
homology is continuous, so its first Cech homology is the inverse limit of the tower of
first homology groups of the circles. Main computes the relevant towers: (1) for real
coefficients, a tower R <- R <- ... whose bonding maps are multiplication by nonzero
numbers d n has inverse limit mapped bijectively onto the first term, so the limit is R;
(2) the integral tower with identity bonding maps has limit Z; (3) in contrast the integral
tower with all bonding maps multiplication by 2, which computes the dyadic solenoid, has
zero limit. Scope and caveat: only the algebraic inverse limit computation is formalized;
the Warsaw circle itself, its presentation as an inverse limit of circles and the
continuity of Cech homology are not, and no literature reference is supplied.
-/

open OMA.S_mo_165085

theorem OMA.solution : type_of% @OMA.S_mo_165085.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      have h0 : x 0 = y 0 := h
      have key : ∀ n, x n = y n := by
        intro n
        induction n with
        | zero => exact h0
        | succ n ih =>
          have e : d n * x (n + 1) = d n * y (n + 1) := by rw [hx n, hy n, ih]
          exact mul_left_cancel₀ (hd n) e
      exact Subtype.ext (funext key)
    · intro c
      refine ⟨⟨fun n => Nat.rec c (fun m y => y / d m) n, ?_⟩, rfl⟩
      intro n
      show d n * ((Nat.rec c (fun m y => y / d m) n : ℝ) / d n)
        = (Nat.rec c (fun m y => y / d m) n : ℝ)
      have := hd n
      field_simp
  · constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      have h0 : x 0 = y 0 := h
      have key : ∀ n, x n = y n := by
        intro n
        induction n with
        | zero => exact h0
        | succ n ih => rw [hx n, hy n, ih]
      exact Subtype.ext (funext key)
    · intro c
      exact ⟨⟨fun _ => c, fun _ => rfl⟩, rfl⟩
  · intro x hx
    have h : ∀ k n : ℕ, x n = 2 ^ k * x (n + k) := by
      intro k
      induction k with
      | zero => intro n; simp
      | succ k ih =>
        intro n
        rw [ih n, ← hx (n + k)]
        ring_nf
    funext n
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (x n).natAbs := ⟨_, rfl⟩
    have hkn := h k n
    have h2 : (x (n + k)).natAbs ≠ 0 := by
      intro h0
      rw [Int.natAbs_eq_zero] at h0
      rw [h0, mul_zero] at hkn
      exact hne hkn
    have h1 := congrArg Int.natAbs hkn
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1
    have h22 : Int.natAbs 2 = 2 := rfl
    rw [h22, ← hk] at h1
    have h3 : 2 ^ k ≤ 2 ^ k * (x (n + k)).natAbs :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
    have h4 : k < 2 ^ k := Nat.lt_two_pow_self
    omega
