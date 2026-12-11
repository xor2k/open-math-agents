import OMAStatements.S_mo_292826

namespace OMA.Mo292826Example

open OMA.S_mo_292826
open Filter
open scoped Topology

noncomputable def f (p : P) : V :=
  ![Real.exp p.1 * p.2 - Real.exp (-p.1) * (p.2 ^ 2 * (1 / 2)),
    p.1 * (Real.exp p.1 * p.2 - Real.exp (-p.1) * (p.2 ^ 2 * (1 / 2))) -
      (Real.exp p.1 * p.2 + Real.exp (-p.1) * (p.2 ^ 2 * (1 / 2))),
    p.1 ^ 2 * (1 / 2), -p.1]

noncomputable def s (p : P) : ℝ :=
  Real.exp p.1 * p.2 + Real.exp (-p.1) * (p.2 ^ 2 * (1 / 2))

noncomputable def g (p : P) : ℝ := Real.exp p.1 + Real.exp (-p.1) * p.2

noncomputable def b (p : P) : ℝ := Real.exp p.1 - Real.exp (-p.1) * p.2

@[local simp] private theorem exp_neg_deriv (x : ℝ) :
    deriv (fun t : ℝ => Real.exp (-t)) x = -Real.exp (-x) := by
  convert ((hasDerivAt_id x).neg.exp).deriv using 1 <;> simp

@[local simp] private theorem dAdd {a b : ℝ → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    deriv (fun t => a t + b t) x = deriv a x + deriv b x :=
  deriv_add ha hb

@[local simp] private theorem dSub {a b : ℝ → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    deriv (fun t => a t - b t) x = deriv a x - deriv b x :=
  deriv_sub ha hb

@[local simp] private theorem dMul {a b : ℝ → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    deriv (fun t => a t * b t) x = deriv a x * b x + a x * deriv b x :=
  deriv_mul ha hb

@[local simp] private theorem dPow {a : ℝ → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (n : ℕ) :
    deriv (fun t => a t ^ n) x = (n : ℝ) * a x ^ (n - 1) * deriv a x :=
  deriv_pow ha n

@[local simp] private theorem dExp (x : ℝ) :
    deriv Real.exp x = Real.exp x := congrFun Real.deriv_exp x

@[local simp] private theorem dNeg (x : ℝ) :
    deriv (fun t : ℝ => -t) x = -1 := deriv_neg'' x

@[local simp] private theorem dId (x : ℝ) :
    deriv (fun t : ℝ => t) x = 1 := deriv_id x

theorem f_smooth : ContDiff ℝ ⊤ f := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [f] <;> fun_prop

theorem fx_eq (p : P) : fx f p = ![s p, p.1 * s p, p.1, -1] := by
  ext i
  fin_cases i <;> simp [fx, X, f, s] <;> (try simp (disch := fun_prop); try ring_nf)
  field_simp

theorem fy_eq (p : P) : fy f p = ![b p, p.1 * b p - g p, 0, 0] := by
  ext i
  fin_cases i <;> simp [fy, Y, f, b, g] <;> (try simp (disch := fun_prop); try ring_nf)

theorem m_eq : m f = g := by
  funext p
  simp [m, fx_eq, fy_eq, pair]

theorem X_fy (p : P) (i : Fin 4) :
    X (fun q => fy f q i) p = (![g p, p.1 * g p, 0, 0] : V) i := by
  fin_cases i <;> simp [fy_eq, X, b, g] <;> (try simp (disch := fun_prop); try ring_nf)

def u : Set P := {p | 0 < p.2}

theorem g_pos {p : P} (hp : p ∈ u) : 0 < g p := by
  change 0 < p.2 at hp
  exact add_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hp)

theorem H_eq {p : P} (hp : p ∈ u) : H f p = ![1, p.1, 0, 0] := by
  have hn := (g_pos hp).ne'
  ext i
  change X (fun q => fy f q i) p / m f p = _
  rw [X_fy, m_eq]
  fin_cases i <;> simp [hn]

theorem H_y {p : P} (hp : p ∈ u) (i : Fin 4) :
    Y (fun q => H f q i) p = 0 := by
  unfold Y
  have he : (fun y : ℝ => H f (p.1, y) i) =ᶠ[nhds p.2]
      (fun _ : ℝ => (![1, p.1, 0, 0] : V) i) := by
    filter_upwards [Ioi_mem_nhds (show 0 < p.2 from hp)] with y hy
    rw [H_eq (show (p.1, y) ∈ u from hy)]
  rw [he.deriv_eq]
  simp

theorem biharmonic (p : P) (hp : p ∈ u) (i : Fin 4) :
    X (Y (fun q => H f q i)) p = 0 := by
  unfold X
  have he : (fun x : ℝ => Y (fun q => H f q i) (x, p.2)) = (fun _ : ℝ => 0) :=
    funext fun x => H_y (show (x, p.2) ∈ u from hp) i
  rw [he]
  simp

theorem Y_g : Y g = fun p => Real.exp (-p.1) := by
  funext p
  unfold Y g
  (try simp (disch := fun_prop); try ring_nf)

theorem X_g_one : X g (0, 1) = 0 := by
  unfold X g
  (try simp (disch := fun_prop); try ring_nf)

theorem XY_g_one : X (Y g) (0, 1) = -1 := by
  rw [Y_g]
  unfold X
  (try simp (disch := fun_prop); try ring_nf)

end OMA.Mo292826Example

open OMA.S_mo_292826 OMA.Mo292826Example in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292826.main) := by
  intro h
  have hu : IsOpen u := isOpen_lt continuous_const continuous_snd
  have hn : ∀ p ∈ u,
      pair (fx f p) (fx f p) = 0 ∧ pair (fy f p) (fy f p) = 0 ∧ m f p ≠ 0 := by
    intro p hp
    refine ⟨?_, ?_, ?_⟩
    · simp [fx_eq, pair]
      ring
    · simp [fy_eq, pair]
    · rw [m_eq]
      exact (g_pos hp).ne'
  have hh : ∀ p ∈ u, H f p ≠ 0 ∧ pair (H f p) (H f p) = 0 := by
    intro p hp
    rw [H_eq hp]
    refine ⟨?_, by simp [pair]⟩
    intro he
    have hz := congrFun he 0
    simp at hz
  have hc := h u f hu f_smooth.contDiffOn hn hh biharmonic (0, 1)
    (by change (0 : ℝ) < 1; norm_num)
  rw [m_eq, X_g_one, XY_g_one, Y_g] at hc
  norm_num [g] at hc
