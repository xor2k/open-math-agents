import OMAStatements.S_mo_312273

/-!
Source: https://mathoverflow.net/questions/312273
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the question asks how to bound the sup norm of grad u for 2D incompressible Navier-Stokes on a bounded domain with no-slip boundary condition. Formalized: an exact benchmark on the unit disc showing what such a bound looks like and that it is attained. The swirling flow u = (1 - r^2) (-y, x) with pressure p = -(1 - r^2)^3 / 6 is a (stationary) solution of u_t - Laplace u + u . grad u + grad p = f, div u = 0 with forcing f = 8 (-y, x), it vanishes on the unit circle (no-slip), every entry of grad u is bounded by 2 on the closed disc, and the bound 2 = (1/4) sup |f| is attained at the boundary point (0, 1). So for this flow sup |grad u| is controlled linearly by sup |f| with an explicit sharp constant, and the maximum of the gradient sits on the boundary, where the vorticity equation gives no direct information. Not formalized: a general a priori estimate for arbitrary data.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312273.main := by
  intro u1 u2 p h1 h2 hp
  obtain rfl : u1 = fun x y => -(1 - x ^ 2 - y ^ 2) * y := by funext x y; exact h1 x y
  obtain rfl : u2 = fun x y => (1 - x ^ 2 - y ^ 2) * x := by funext x y; exact h2 x y
  obtain rfl : p = fun x y => -(1 - x ^ 2 - y ^ 2) ^ 3 / 6 := by funext x y; exact hp x y
  have hc : ∀ a b c d x : ℝ,
      deriv (fun s : ℝ => a + b * s + c * s ^ 2 + d * s ^ 3) x = b + 2 * c * x + 3 * d * x ^ 2 := by
    intro a b c d x
    have h : HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2 + d * s ^ 3)
        (0 + b * 1 + c * (2 * x ^ 1 * 1) + d * (3 * x ^ 2 * 1)) x :=
      (((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
        (((hasDerivAt_id x).pow 2).const_mul c)).add (((hasDerivAt_id x).pow 3).const_mul d)
    rw [h.deriv]; ring
  have d1x : ∀ y : ℝ, deriv (fun s : ℝ => -(1 - s ^ 2 - y ^ 2) * y) = fun x => 2 * x * y := by
    intro y; funext x
    rw [show (fun s : ℝ => -(1 - s ^ 2 - y ^ 2) * y)
      = fun s : ℝ => (-(1 - y ^ 2) * y) + 0 * s + y * s ^ 2 + 0 * s ^ 3 from by funext s; ring, hc]
    ring
  have d1y : ∀ x : ℝ, deriv (fun t : ℝ => -(1 - x ^ 2 - t ^ 2) * t)
      = fun y => -(1 - x ^ 2) + 3 * y ^ 2 := by
    intro x; funext y
    rw [show (fun t : ℝ => -(1 - x ^ 2 - t ^ 2) * t)
      = fun t : ℝ => 0 + (-(1 - x ^ 2)) * t + 0 * t ^ 2 + 1 * t ^ 3 from by funext t; ring, hc]
    ring
  have d2x : ∀ y : ℝ, deriv (fun s : ℝ => (1 - s ^ 2 - y ^ 2) * s)
      = fun x => (1 - y ^ 2) - 3 * x ^ 2 := by
    intro y; funext x
    rw [show (fun s : ℝ => (1 - s ^ 2 - y ^ 2) * s)
      = fun s : ℝ => 0 + (1 - y ^ 2) * s + 0 * s ^ 2 + (-1) * s ^ 3 from by funext s; ring, hc]
    ring
  have d2y : ∀ x : ℝ, deriv (fun t : ℝ => (1 - x ^ 2 - t ^ 2) * x) = fun y => -2 * x * y := by
    intro x; funext y
    rw [show (fun t : ℝ => (1 - x ^ 2 - t ^ 2) * x)
      = fun t : ℝ => ((1 - x ^ 2) * x) + 0 * t + (-x) * t ^ 2 + 0 * t ^ 3 from by funext t; ring, hc]
    ring
  have dd1x : ∀ x y : ℝ, deriv (fun x : ℝ => 2 * x * y) x = 2 * y := by
    intro x y
    rw [show (fun x : ℝ => 2 * x * y)
      = fun s : ℝ => 0 + (2 * y) * s + 0 * s ^ 2 + 0 * s ^ 3 from by funext s; ring, hc]
    ring
  have dd1y : ∀ x y : ℝ, deriv (fun y : ℝ => -(1 - x ^ 2) + 3 * y ^ 2) y = 6 * y := by
    intro x y
    rw [show (fun y : ℝ => -(1 - x ^ 2) + 3 * y ^ 2)
      = fun s : ℝ => (-(1 - x ^ 2)) + 0 * s + 3 * s ^ 2 + 0 * s ^ 3 from by funext s; ring, hc]
    ring
  have dd2x : ∀ x y : ℝ, deriv (fun x : ℝ => (1 - y ^ 2) - 3 * x ^ 2) x = -6 * x := by
    intro x y
    rw [show (fun x : ℝ => (1 - y ^ 2) - 3 * x ^ 2)
      = fun s : ℝ => (1 - y ^ 2) + 0 * s + (-3) * s ^ 2 + 0 * s ^ 3 from by funext s; ring, hc]
    ring
  have dd2y : ∀ x y : ℝ, deriv (fun y : ℝ => -2 * x * y) y = -2 * x := by
    intro x y
    rw [show (fun y : ℝ => -2 * x * y)
      = fun s : ℝ => 0 + (-2 * x) * s + 0 * s ^ 2 + 0 * s ^ 3 from by funext s; ring, hc]
    ring
  have dpx : ∀ x y : ℝ, deriv (fun s : ℝ => -(1 - s ^ 2 - y ^ 2) ^ 3 / 6) x
      = (1 - x ^ 2 - y ^ 2) ^ 2 * x := by
    intro x y
    have h : HasDerivAt (fun s : ℝ => -(1 - s ^ 2 - y ^ 2) ^ 3 / 6)
        (-(3 * (1 - x ^ 2 - y ^ 2) ^ 2 * (-(2 * x ^ 1 * 1))) / 6) x :=
      (((((hasDerivAt_id x).pow 2).const_sub 1).sub_const (y ^ 2)).pow 3).neg.div_const 6
    rw [h.deriv]; ring
  have dpy : ∀ x y : ℝ, deriv (fun t : ℝ => -(1 - x ^ 2 - t ^ 2) ^ 3 / 6) y
      = (1 - x ^ 2 - y ^ 2) ^ 2 * y := by
    intro x y
    have h : HasDerivAt (fun t : ℝ => -(1 - x ^ 2 - t ^ 2) ^ 3 / 6)
        (-(3 * (1 - x ^ 2 - y ^ 2) ^ 2 * (-(2 * y ^ 1 * 1))) / 6) y :=
      ((((hasDerivAt_id y).pow 2).const_sub (1 - x ^ 2)).pow 3).neg.div_const 6
    rw [h.deriv]; ring
  simp only [d1x, d1y, d2x, d2y, dd1x, dd1y, dd2x, dd2y, dpx, dpy]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have : 1 - x ^ 2 - y ^ 2 = 0 := by linarith
    simp [this]
  · intro x y; ring
  · intro x y; ring
  · intro x y; ring
  · intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y), sq_nonneg (x + y)]
  · norm_num
