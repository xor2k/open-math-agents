import OMAStatements.S_mo_91906

namespace OMA.P91906

open OMA.S_mo_91906

/-! ### Linear algebra -/

lemma reeb_unique {V : Type} [AddCommGroup V] [Module ℝ V] {α : V →ₗ[ℝ] ℝ}
    {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (h : IsPair α ω) {R R' : V} (h1 : IsReeb α ω R) (h2 : IsReeb α ω R') :
    R' = R := by
  have : R' - R = 0 := h.2.2 _ (by rw [map_sub, h1.1, h2.1, sub_self])
    (fun w _ => by rw [map_sub, LinearMap.sub_apply, h1.2, h2.2, sub_self])
  exact sub_eq_zero.1 this

lemma reeb_exists {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {α : V →ₗ[ℝ] ℝ} {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (h : IsPair α ω) : ∃ R, IsReeb α ω R := by
  obtain ⟨alt, h0, nd⟩ := h
  have anti : ∀ u w, ω u w = -ω w u := by
    intro u w
    have := alt (u + w)
    simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at this
    linarith
  obtain ⟨v, hv⟩ : ∃ v, α v = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, α x ≠ 0 := by
      by_contra hc; push_neg at hc; exact h0 (LinearMap.ext hc)
    exact ⟨(α x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩
  let N := LinearMap.ker α
  let B : N →ₗ[ℝ] Module.Dual ℝ N := (N.subtype.dualMap ∘ₗ ω) ∘ₗ N.subtype
  have hB : ∀ u w : N, B u w = ω u w := fun _ _ => rfl
  have inj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    refine nd u.1 u.2 fun w hw => ?_
    have := LinearMap.congr_fun hu ⟨w, hw⟩
    exact this
  have sur : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 inj
  obtain ⟨w, hw⟩ := sur ((ω v).comp N.subtype)
  have hw' : ∀ u, α u = 0 → ω w u = ω v u := fun u hu => LinearMap.congr_fun hw ⟨u, hu⟩
  have hαw : α w = 0 := w.2
  have h1 : ∀ u, α u = 0 → ω (v - w) u = 0 := fun u hu => by
    rw [map_sub, LinearMap.sub_apply, hw' u hu, sub_self]
  have h2 : α (v - w) = 1 := by rw [map_sub, hv, hαw, sub_zero]
  refine ⟨v - w, h2, fun u => ?_⟩
  have h3 : α (u - α u • (v - w)) = 0 := by
    rw [map_sub, map_smul, h2, smul_eq_mul, mul_one, sub_self]
  have h4 := h1 _ h3
  rwa [map_sub, map_smul, alt, smul_zero, sub_zero] at h4

/-! ### Forms in dimension three -/

/-- The triple product. -/
def det3 (r u w : E) : ℝ :=
  r 0 * (u 1 * w 2 - u 2 * w 1) + r 1 * (u 2 * w 0 - u 0 * w 2) + r 2 * (u 0 * w 1 - u 1 * w 0)

def det3L (r : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (det3 r) (by intros; simp [det3]; ring) (by intros; simp [det3]; ring)
    (by intros; simp [det3]; ring) (by intros; simp [det3]; ring)

def dot (r u : E) : ℝ := r 0 * u 0 + r 1 * u 1 + r 2 * u 2

def dotL (r : E) : E →ₗ[ℝ] ℝ where
  toFun := dot r
  map_add' := by intros; simp [dot]; ring
  map_smul' := by intros; simp [dot]; ring

lemma dot_pos {r : E} (h : r ≠ 0) : 0 < dot r r := by
  have h1 : 0 ≤ dot r r := by
    unfold dot
    nlinarith [mul_self_nonneg (r 0), mul_self_nonneg (r 1), mul_self_nonneg (r 2)]
  refine lt_of_le_of_ne h1 fun h2 => h ?_
  unfold dot at h2
  funext i
  fin_cases i
  · show r 0 = 0; nlinarith [mul_self_nonneg (r 0), mul_self_nonneg (r 1), mul_self_nonneg (r 2)]
  · show r 1 = 0; nlinarith [mul_self_nonneg (r 0), mul_self_nonneg (r 1), mul_self_nonneg (r 2)]
  · show r 2 = 0; nlinarith [mul_self_nonneg (r 0), mul_self_nonneg (r 1), mul_self_nonneg (r 2)]

/-- A pair built from a vector. -/
lemma pair_of {α : E →ₗ[ℝ] ℝ} {R : E} (hR : α R = 1) {g : ℝ} (hg : g ≠ 0) :
    IsPair α (g • det3L R) ∧ IsReeb α (g • det3L R) R := by
  have ev : ∀ u w, (g • det3L R) u w = g * det3 R u w := fun _ _ => rfl
  have hR0 : R ≠ 0 := fun h => by rw [h, map_zero] at hR; exact zero_ne_one hR
  refine ⟨⟨fun v => ?_, fun h => ?_, fun u hu h => ?_⟩, hR, fun w => ?_⟩
  · rw [ev]; simp [det3]; right; ring
  · rw [h] at hR; exact zero_ne_one hR
  · have h1 : ∀ w, det3 R u w = 0 := by
      intro w
      have h2 : α (w - α w • R) = 0 := by
        rw [map_sub, map_smul, hR, smul_eq_mul, mul_one, sub_self]
      have h3 := h _ h2
      rw [ev] at h3
      have h4 := (mul_eq_zero.1 h3).resolve_left hg
      have h5 : det3 R u (w - α w • R) = det3 R u w := by simp [det3]; ring
      rw [← h5]; exact h4
    have c0 := h1 ![1, 0, 0]
    have c1 := h1 ![0, 1, 0]
    have c2 := h1 ![0, 0, 1]
    simp [det3] at c0 c1 c2
    have hp := dot_pos hR0
    have key : dot R R • u = dot R u • R := by
      funext i
      fin_cases i
      · show dot R R * u 0 = dot R u * R 0
        unfold dot; linear_combination -R 1 * c2 + R 2 * c1
      · show dot R R * u 1 = dot R u * R 1
        unfold dot; linear_combination R 0 * c2 - R 2 * c0
      · show dot R R * u 2 = dot R u * R 2
        unfold dot; linear_combination -R 0 * c1 + R 1 * c0
    have h6 := congrArg α key
    rw [map_smul, map_smul, hu, hR, smul_zero, smul_eq_mul, mul_one] at h6
    rw [← h6, zero_smul] at key
    exact (smul_eq_zero.1 key).resolve_left hp.ne'
  · rw [ev]; simp [det3]; right; ring

/-- The vector of a bilinear form. -/
def vec (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E :=
  ![ω ![0, 1, 0] ![0, 0, 1], ω ![0, 0, 1] ![1, 0, 0], ω ![1, 0, 0] ![0, 1, 0]]

lemma e_decomp (u : E) : u = u 0 • ![1, 0, 0] + u 1 • ![0, 1, 0] + u 2 • ![0, 0, 1] := by
  funext i; fin_cases i <;> simp

lemma vec_spec {ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (alt : ∀ v, ω v v = 0) (u w : E) :
    ω u w = det3 (vec ω) u w := by
  have anti : ∀ u w, ω u w = -ω w u := by
    intro u w
    have := alt (u + w)
    simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at this
    linarith
  conv_lhs => rw [e_decomp u, e_decomp w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, alt]
  rw [anti ![0, 1, 0] ![1, 0, 0], anti ![0, 0, 1] ![0, 1, 0], anti ![1, 0, 0] ![0, 0, 1]]
  simp [det3, vec]; ring

/-- The factor of a form with respect to a vector in its kernel. -/
noncomputable def fac (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : E) : ℝ := dot (vec ω) R / dot R R

lemma fac_spec {α : E →ₗ[ℝ] ℝ} {ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {R : E} (h : IsPair α ω)
    (hR : IsReeb α ω R) : fac ω R ≠ 0 ∧ ω = fac ω R • det3L R := by
  have hR0 : R ≠ 0 := fun h => by have := hR.1; rw [h, map_zero] at this; exact zero_ne_one this
  have hp := dot_pos hR0
  have h1 : ∀ w, det3 (vec ω) R w = 0 := fun w => by rw [← vec_spec h.1]; exact hR.2 w
  have c0 := h1 ![1, 0, 0]
  have c1 := h1 ![0, 1, 0]
  have c2 := h1 ![0, 0, 1]
  simp only [det3] at c0 c1 c2
  set b := vec ω with hb
  simp at c0 c1 c2
  have key : ∀ i, b i = fac ω R * R i := by
    intro i
    unfold fac
    rw [← hb, div_mul_eq_mul_div, eq_div_iff hp.ne']
    fin_cases i
    · show b 0 * dot R R = dot b R * R 0
      unfold dot; linear_combination R 1 * c2 - R 2 * c1
    · show b 1 * dot R R = dot b R * R 1
      unfold dot; linear_combination -R 0 * c2 + R 2 * c0
    · show b 2 * dot R R = dot b R * R 2
      unfold dot; linear_combination R 0 * c1 - R 1 * c0
  have e : ω = fac ω R • det3L R := by
    refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
    rw [vec_spec h.1]
    show det3 b u w = fac ω R * det3 R u w
    simp only [det3, key]; ring
  refine ⟨fun h0 => hR0 ?_, e⟩
  rw [h0, zero_smul] at e
  have k0 : ∀ u, α u = 0 → u = 0 := fun u hu => h.2.2 u hu (fun w _ => by rw [e]; rfl)
  have a1 := k0 (α ![0, 1, 0] • ![1, 0, 0] - α ![1, 0, 0] • ![0, 1, 0])
    (by rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
  have a2 := k0 (α ![0, 0, 1] • ![1, 0, 0] - α ![1, 0, 0] • ![0, 0, 1])
    (by rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
  have b1 := congrFun a1 0
  have b2 := congrFun a1 1
  have b3 := congrFun a2 0
  simp at b1 b2 b3
  exfalso
  apply h.2.1
  refine LinearMap.ext fun u => ?_
  conv_lhs => rw [e_decomp u]
  simp only [map_add, map_smul, b1, b2, b3, smul_zero, add_zero, LinearMap.zero_apply]

lemma pi_smooth {F : ℝ × E → E} (h : ContDiff ℝ (⊤ : ℕ∞) F) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => F x i := (contDiff_pi.1 h) i

lemma flexible (α₀ : E → E →ₗ[ℝ] ℝ) (ω₀ : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : ℝ → E → E)
      (h : IsDeformation (fun _ => α₀) (fun _ => ω₀) (fun _ => R 0)) (hF : IsField R)
      (hne : ∀ t p, R t p ≠ 0) :
      ∃ α ω, IsDeformation α ω R ∧ α 0 = α₀ ∧ ω 0 = ω₀ := by
  obtain ⟨⟨s1, p1⟩, ⟨s2, p2⟩, hP⟩ := h
  have R1 := fun i => pi_smooth hF.1 i
  have R0 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => R 0 x.2 i := fun i =>
    (R1 i).comp (contDiff_const.prodMk contDiff_snd : ContDiff ℝ (⊤ : ℕ∞)
      fun x : ℝ × E => ((0 : ℝ), x.2))
  have sα : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => α₀ x.2 (R x.1 x.2) := by
    have e : (fun x : ℝ × E => α₀ x.2 (R x.1 x.2)) = fun x =>
        R x.1 x.2 0 * α₀ x.2 ![1, 0, 0] + R x.1 x.2 1 * α₀ x.2 ![0, 1, 0] +
          R x.1 x.2 2 * α₀ x.2 ![0, 0, 1] := by
      funext x
      conv_lhs => rw [e_decomp (R x.1 x.2)]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [e]
    exact (((R1 0).mul (s1 _)).add ((R1 1).mul (s1 _))).add ((R1 2).mul (s1 _))
  have sdd : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => dot (R x.1 x.2) (R x.1 x.2) :=
    (((R1 0).mul (R1 0)).add ((R1 1).mul (R1 1))).add ((R1 2).mul (R1 2))
  have sdd0 : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => dot (R 0 x.2) (R 0 x.2) :=
    (((R0 0).mul (R0 0)).add ((R0 1).mul (R0 1))).add ((R0 2).mul (R0 2))
  have sg : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => fac (ω₀ x.2) (R 0 x.2) := by
    refine ContDiff.div ?_ sdd0 fun x => (dot_pos (hne 0 x.2)).ne'
    exact (((s2 _ _).mul (R0 0)).add ((s2 _ _).mul (R0 1))).add ((s2 _ _).mul (R0 2))
  refine ⟨fun t p => α₀ p + ((1 - α₀ p (R t p)) / dot (R t p) (R t p)) • dotL (R t p),
    fun t p => fac (ω₀ p) (R 0 p) • det3L (R t p), ⟨⟨fun u => ?_, fun t n p => ?_⟩,
      ⟨fun u w => ?_, fun t n p => ?_⟩, fun t p => ?_⟩, ?_, ?_⟩
  · show ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => α₀ x.2 u +
      ((1 - α₀ x.2 (R x.1 x.2)) / dot (R x.1 x.2) (R x.1 x.2)) * dot (R x.1 x.2) u
    refine (s1 u).add (((contDiff_const.sub sα).div sdd fun x => (dot_pos (hne _ _)).ne').mul ?_)
    exact (((R1 0).mul contDiff_const).add ((R1 1).mul contDiff_const)).add
      ((R1 2).mul contDiff_const)
  · have := p1 0 n p
    simp only at this ⊢
    rw [this, hF.2]
  · show ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => fac (ω₀ x.2) (R 0 x.2) * det3 (R x.1 x.2) u w
    refine sg.mul ?_
    exact (((R1 0).mul contDiff_const).add ((R1 1).mul contDiff_const)).add
      ((R1 2).mul contDiff_const)
  · have := p2 0 n p
    simp only at this ⊢
    rw [this, hF.2, hF.2]
  · refine pair_of ?_ (fac_spec (hP 0 p).1 (hP 0 p).2).1
    show α₀ p (R t p) + ((1 - α₀ p (R t p)) / dot (R t p) (R t p)) * dot (R t p) (R t p) = 1
    rw [div_mul_cancel₀ _ (dot_pos (hne t p)).ne']; ring
  · funext p
    have := (hP 0 p).2.1
    simp only at this ⊢
    rw [this, sub_self, zero_div, zero_smul, add_zero]
  · funext p
    exact (fac_spec (hP 0 p).1 (hP 0 p).2).2.symm

/-! ### The example on the torus -/

noncomputable def RR (t : ℝ) (p : E) : E :=
  ![t * Real.sin (2 * Real.pi * p 0), t * Real.sin (2 * Real.pi * p 1), 1]

lemma sin_per (x : ℝ) (n : ℤ) : Real.sin (2 * Real.pi * (x + n)) = Real.sin (2 * Real.pi * x) := by
  rw [show 2 * Real.pi * (x + n) = 2 * Real.pi * x + n * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]

lemma cos_per (x : ℝ) (n : ℤ) : Real.cos (2 * Real.pi * (x + n)) = Real.cos (2 * Real.pi * x) := by
  rw [show 2 * Real.pi * (x + n) = 2 * Real.pi * x + n * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

lemma RR_field : IsField RR := by
  constructor
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · show ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => x.1 * Real.sin (2 * Real.pi * x.2 0)
      fun_prop
    · show ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => x.1 * Real.sin (2 * Real.pi * x.2 1)
      fun_prop
    · exact contDiff_const
  · intro t n p
    simp only [RR, shift, sin_per]

lemma RR_ne (t p) : RR t p ≠ 0 := fun h => by
  have := congrFun h 2
  simp [RR] at this

/-- `dz`. -/
def dz : E →ₗ[ℝ] ℝ := LinearMap.proj 2
/-- `dx dy`. -/
def dxy : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := det3L ![0, 0, 1]

lemma start : IsDeformation (fun _ _ => dz) (fun _ _ => dxy) (fun _ => RR 0) := by
  refine ⟨⟨fun u => contDiff_const, fun _ _ _ => rfl⟩, ⟨fun u w => contDiff_const,
    fun _ _ _ => rfl⟩, fun t p => ?_⟩
  have h : RR 0 p = ![0, 0, 1] := by simp [RR]
  have := pair_of (α := dz) (R := ![0, 0, 1]) (by simp [dz]) (one_ne_zero)
  rw [one_smul] at this
  show IsPair dz dxy ∧ IsReeb dz dxy (RR 0 p)
  rw [h]; exact this

/-- Uniqueness at the zeros of the sine. -/
lemma const_of {x : ℝ → ℝ} (h : ∀ t, HasDerivAt x (Real.sin (2 * Real.pi * x t)) t)
    (h0 : Real.sin (2 * Real.pi * x 0) = 0) (t : ℝ) : x t = x 0 := by
  have L : LipschitzWith (2 * Real.pi).toNNReal fun y : ℝ => Real.sin (2 * Real.pi * y) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ Real.two_pi_pos.le, Real.dist_eq, Real.dist_eq]
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  have := ODE_solution_unique_univ (v := fun _ y => Real.sin (2 * Real.pi * y)) (s := fun _ => Set.univ)
    (f := x) (g := fun _ => x 0) (t₀ := 0) (K := (2 * Real.pi).toNNReal)
    (fun _ => L.lipschitzOnWith) (fun t => ⟨h t, Set.mem_univ _⟩)
    (fun t => ⟨by rw [h0]; exact hasDerivAt_const _ _, Set.mem_univ _⟩) rfl
  exact congrFun this t

lemma sin_zero_iff (x : ℝ) : Real.sin (2 * Real.pi * x) = 0 ↔
    ∃ (a : Fin 2) (m : ℤ), x = m + (a : ℕ) / 2 := by
  have hpi := Real.pi_pos
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hx : x = n / 2 := by
      have : Real.pi * (n - 2 * x) = 0 := by linear_combination hn
      have := (mul_eq_zero.1 this).resolve_left hpi.ne'
      linarith
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨0, m, by rw [hx]; push_cast; simp⟩
    · exact ⟨1, m, by rw [hx]; push_cast; simp; ring⟩
  · rintro ⟨a, m, rfl⟩
    exact ⟨2 * m + (a : ℕ), by push_cast; ring⟩

lemma circle_iff (p : E) : (∃ a b, p ∈ circle a b) ↔
    Real.sin (2 * Real.pi * p 0) = 0 ∧ Real.sin (2 * Real.pi * p 1) = 0 := by
  rw [sin_zero_iff, sin_zero_iff]
  constructor
  · rintro ⟨a, b, m, n, h1, h2⟩; exact ⟨⟨a, m, h1⟩, ⟨b, n, h2⟩⟩
  · rintro ⟨⟨a, m, h1⟩, ⟨b, n, h2⟩⟩; exact ⟨a, b, m, n, h1, h2⟩

lemma orbit_comp {γ : ℝ → E} (h : IsOrbit X γ) (t : ℝ) :
    HasDerivAt (fun s => γ s 0) (Real.sin (2 * Real.pi * γ t 0)) t ∧
    HasDerivAt (fun s => γ s 1) (Real.sin (2 * Real.pi * γ t 1)) t ∧
    HasDerivAt (fun s => γ s 2) 1 t := by
  have := hasDerivAt_pi.1 (h t)
  exact ⟨this 0, this 1, this 2⟩

lemma line_orbit {p : E} (h0 : Real.sin (2 * Real.pi * p 0) = 0)
    (h1 : Real.sin (2 * Real.pi * p 1) = 0) : IsOrbit X (line p) := by
  intro t
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun _ => p 0) (Real.sin (2 * Real.pi * p 0)) t
    rw [h0]; exact hasDerivAt_const _ _
  · show HasDerivAt (fun _ => p 1) (Real.sin (2 * Real.pi * p 1)) t
    rw [h1]; exact hasDerivAt_const _ _
  · show HasDerivAt (fun s => p 2 + s) 1 t
    exact (hasDerivAt_id t).const_add _

lemma orbit_line {γ : ℝ → E} (h : IsOrbit X γ) (h0 : Real.sin (2 * Real.pi * γ 0 0) = 0)
    (h1 : Real.sin (2 * Real.pi * γ 0 1) = 0) (t : ℝ) : γ t = line (γ 0) t := by
  funext i
  fin_cases i
  · exact const_of (x := fun s => γ s 0) (fun t => (orbit_comp h t).1) h0 t
  · exact const_of (x := fun s => γ s 1) (fun t => (orbit_comp h t).2.1) h1 t
  · show γ t 2 = γ 0 2 + t
    have hd : ∀ s, HasDerivAt (fun s => γ s 2 - s) 0 s := fun s =>
      ((orbit_comp h s).2.2.sub (hasDerivAt_id s)).congr_deriv (sub_self 1)
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simp only [sub_zero] at this
    linarith

lemma circle_sub {S : Set E} (hS : IsInvariant X S) {a b : Fin 2} {p : E} (hp : p ∈ S)
    (hc : p ∈ circle a b) : circle a b ⊆ S := by
  obtain ⟨-, -, per, ex, inv⟩ := hS
  obtain ⟨h0, h1⟩ := (circle_iff p).1 ⟨a, b, hc⟩
  obtain ⟨m, n, e0, e1⟩ := hc
  rintro q ⟨m', n', f0, f1⟩
  have hl := inv (line p) (line_orbit h0 h1) (by
    have : line p 0 = p := by funext i; fin_cases i <;> simp [line]
    rw [this]; exact hp) (q 2 - p 2)
  have := per ![m' - m, n' - n, 0] _ hl
  convert this using 1
  funext i
  fin_cases i
  · simp [shift, line, f0, e0]; ring
  · simp [shift, line, f1, e1]; ring
  · simp [shift, line]

lemma circle_closed (a b) : IsClosed (circle a b) := by
  have h : ∀ (c : Fin 2) (i : Fin 3), IsClosed {p : E | ∃ m : ℤ, p i = m + ((c : ℕ) : ℝ) / 2} := by
    intro c i
    have h1 : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    have h2 : Continuous fun p : E => p i - ((c : ℕ) : ℝ) / 2 := by fun_prop
    convert h1.preimage h2 using 1
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_range]
    exact exists_congr fun m => ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  have e : circle a b = {p : E | ∃ m : ℤ, p 0 = m + ((a : ℕ) : ℝ) / 2} ∩
      {p : E | ∃ m : ℤ, p 1 = m + ((b : ℕ) : ℝ) / 2} := by
    ext p
    constructor
    · rintro ⟨m, n, h1, h2⟩; exact ⟨⟨m, h1⟩, ⟨n, h2⟩⟩
    · rintro ⟨⟨m, h1⟩, ⟨n, h2⟩⟩; exact ⟨m, n, h1, h2⟩
  rw [e]
  exact (h a 0).inter (h b 1)

lemma circle_inv (a b) : IsInvariant X (circle a b) := by
  refine ⟨⟨![(a : ℕ) / 2, (b : ℕ) / 2, 0], 0, 0, by simp, by simp⟩, circle_closed a b, ?_, ?_, ?_⟩
  · rintro n p ⟨m, k, h1, h2⟩
    refine ⟨m + n 0, k + n 1, ?_, ?_⟩
    · simp only [shift, h1]; push_cast; ring
    · simp only [shift, h2]; push_cast; ring
  · intro p hp
    obtain ⟨h0, h1⟩ := (circle_iff p).1 ⟨a, b, hp⟩
    exact ⟨line p, line_orbit h0 h1, by funext i; fin_cases i <;> simp [line]⟩
  · intro γ hγ hp t
    obtain ⟨h0, h1⟩ := (circle_iff _).1 ⟨a, b, hp⟩
    rw [orbit_line hγ h0 h1]
    exact hp

/-- The Lyapunov function. -/
noncomputable def lyap (p : E) : ℝ := -Real.cos (2 * Real.pi * p 0) - Real.cos (2 * Real.pi * p 1)

lemma meets {S : Set E} (hS : IsInvariant X S) : ∃ a b, ∃ p ∈ S, p ∈ circle a b := by
  obtain ⟨⟨p0, hp0⟩, cl, per, ex, inv⟩ := hS
  have hK : IsCompact (S ∩ Set.Icc 0 1) := isCompact_Icc.inter_left cl
  have red : ∀ p ∈ S, ∃ q ∈ S ∩ Set.Icc 0 1, lyap q = lyap p := by
    intro p hp
    refine ⟨shift (fun i => -⌊p i⌋) p, ⟨per _ _ hp, ?_, ?_⟩, ?_⟩
    · intro i
      show (0 : ℝ) ≤ p i + ((-⌊p i⌋ : ℤ) : ℝ)
      push_cast; linarith [Int.floor_le (p i)]
    · intro i
      show p i + ((-⌊p i⌋ : ℤ) : ℝ) ≤ 1
      push_cast; linarith [Int.lt_floor_add_one (p i)]
    · simp only [lyap, shift, cos_per]
  obtain ⟨q0, hq0, -⟩ := red p0 hp0
  have hc : Continuous lyap := by unfold lyap; fun_prop
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨q0, hq0⟩ hc.continuousOn
  have hm : ∀ p ∈ S, lyap p ≤ lyap q := by
    intro p hp
    obtain ⟨p', hp', e⟩ := red p hp
    rw [← e]; exact hmax hp'
  obtain ⟨γ, hγ, h0⟩ := ex q hq.1
  have hin := inv γ hγ (by rw [h0]; exact hq.1)
  have hd : HasDerivAt (fun t => lyap (γ t))
      (2 * Real.pi * (Real.sin (2 * Real.pi * γ 0 0) ^ 2 + Real.sin (2 * Real.pi * γ 0 1) ^ 2))
      0 := by
    obtain ⟨d0, d1, -⟩ := orbit_comp hγ 0
    have a0 := ((d0.const_mul (2 * Real.pi)).cos).neg
    have a1 := (d1.const_mul (2 * Real.pi)).cos
    exact (a0.sub a1).congr_deriv (by ring)
  have hz := IsLocalMax.hasDerivAt_eq_zero (f := fun t => lyap (γ t)) (a := 0)
    (Filter.Eventually.of_forall fun t => by
      show lyap (γ t) ≤ lyap (γ 0)
      rw [h0]; exact hm _ (hin t)) hd
  have hs := (mul_eq_zero.1 hz).resolve_left Real.two_pi_pos.ne'
  rw [h0] at hs
  have s0 : Real.sin (2 * Real.pi * q 0) = 0 := by
    nlinarith [sq_nonneg (Real.sin (2 * Real.pi * q 0)), sq_nonneg (Real.sin (2 * Real.pi * q 1))]
  have s1 : Real.sin (2 * Real.pi * q 1) = 0 := by
    nlinarith [sq_nonneg (Real.sin (2 * Real.pi * q 0)), sq_nonneg (Real.sin (2 * Real.pi * q 1))]
  obtain ⟨a, b, h⟩ := (circle_iff q).2 ⟨s0, s1⟩
  exact ⟨a, b, q, hq.1, h⟩

lemma minimal_iff (S) : IsMinimalSet X S ↔ ∃ a b, S = circle a b := by
  constructor
  · rintro ⟨hS, hm⟩
    obtain ⟨a, b, p, hp, hc⟩ := meets hS
    exact ⟨a, b, (hm _ (circle_inv a b) (circle_sub hS hp hc)).symm⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨circle_inv a b, fun S' hS' hsub => ?_⟩
    obtain ⟨p, hp⟩ := hS'.1
    exact Set.Subset.antisymm hsub (circle_sub hS' hp (hsub hp))

lemma lin_X (q v : E) : lineDeriv ℝ X q v =
    ![2 * Real.pi * Real.cos (2 * Real.pi * q 0) * v 0,
      2 * Real.pi * Real.cos (2 * Real.pi * q 1) * v 1, 0] := by
  apply HasLineDerivAt.lineDeriv
  show HasDerivAt (fun t : ℝ => X (q + t • v)) _ 0
  rw [hasDerivAt_pi]
  have h : ∀ i, HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (q i + t * v i)))
      (2 * Real.pi * Real.cos (2 * Real.pi * q i) * v i) 0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (q i + t * v i)) (2 * Real.pi * v i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (q i)).const_mul (2 * Real.pi)
    refine h1.sin.congr_deriv ?_
    simp only [zero_mul, add_zero]; ring
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact hasDerivAt_const _ _

lemma exp_zero {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (h : ∀ t, HasDerivAt f (c * f t) t)
    (h1 : f 1 = f 0) (t : ℝ) : f t = 0 := by
  have hd : ∀ s, HasDerivAt (fun s => f s * Real.exp (-c * s)) 0 s := by
    intro s
    have h2 : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * s) * (-c)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-c)).exp
    exact ((h s).mul h2).congr_deriv (by ring)
  have hk := fun s => is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) s 0
  have k1 := hk 1
  simp only [mul_one, mul_zero, Real.exp_zero, h1] at k1
  have h0 : f 0 = 0 := by
    have : f 0 * (Real.exp (-c) - 1) = 0 := by linear_combination k1
    refine (mul_eq_zero.1 this).resolve_right fun h3 => hc ?_
    have h4 : Real.exp (-c) = 1 := by linarith
    have := Real.exp_eq_one_iff (-c) |>.1 h4
    linarith
  have k2 := hk t
  simp only [mul_zero, Real.exp_zero, mul_one, h0] at k2
  exact (mul_eq_zero.1 k2).resolve_right (Real.exp_pos _).ne'

lemma cos_ne {x : ℝ} (h : Real.sin x = 0) : 2 * Real.pi * Real.cos x ≠ 0 := by
  refine mul_ne_zero Real.two_pi_pos.ne' fun h1 => ?_
  have := Real.sin_sq_add_cos_sq x
  rw [h, h1] at this; norm_num at this

lemma nondeg {p : E} (h0 : Real.sin (2 * Real.pi * p 0) = 0)
    (h1 : Real.sin (2 * Real.pi * p 1) = 0) (W : ℝ → E)
    (hW : ∀ t, HasDerivAt W (lineDeriv ℝ X (line p t) (W t)) t) (h : W 1 = W 0) :
    ∃ c : ℝ, ∀ t, W t = c • X (line p t) := by
  have d := fun t => hasDerivAt_pi.1 (hW t)
  simp only [lin_X] at d
  have z0 := exp_zero (f := fun t => W t 0) (cos_ne h0) (fun t => d t 0) (congrFun h 0)
  have z1 := exp_zero (f := fun t => W t 1) (cos_ne h1) (fun t => d t 1) (congrFun h 1)
  have z2 := fun t => is_const_of_deriv_eq_zero (f := fun t => W t 2)
    (fun t => (d t 2).differentiableAt) (fun t => (d t 2).deriv) t 0
  refine ⟨W 0 2, fun t => ?_⟩
  funext i
  fin_cases i
  · show W t 0 = W 0 2 * Real.sin (2 * Real.pi * p 0)
    rw [h0, mul_zero]; exact z0 t
  · show W t 1 = W 0 2 * Real.sin (2 * Real.pi * p 1)
    rw [h1, mul_zero]; exact z1 t
  · show W t 2 = W 0 2 * 1
    rw [mul_one]; exact z2 t

end OMA.P91906

open OMA.P91906 OMA.S_mo_91906 in
theorem OMA.solution : type_of% @OMA.S_mo_91906.main := by
  refine ⟨?_, flexible, ?_⟩
  · intro V _ _ _ α ω h
    obtain ⟨R, hR⟩ := reeb_exists h
    exact ⟨R, hR, fun R' h' => reeb_unique h hR h'⟩
  · obtain ⟨α, ω, hd, h1, h2⟩ := flexible (fun _ => dz) (fun _ => dxy) RR start RR_field RR_ne
    refine ⟨α, ω, RR, hd, ?_, ?_, minimal_iff, ?_⟩
    · intro p u w
      rw [h1, h2]
      refine ⟨rfl, ?_⟩
      show det3 ![0, 0, 1] u w = _
      simp [det3]
    · funext p; simp [RR, X]
    · intro a b p hp
      obtain ⟨h0, h1⟩ := (circle_iff p).1 ⟨a, b, hp⟩
      refine ⟨line_orbit h0 h1, ?_, nondeg h0 h1⟩
      funext i; fin_cases i <;> simp [line, shift]
