import OMAStatements.S_mo_392511

open OMA.S_mo_392511

noncomputable def shear392511 (t : ℂ) : Frame where
  toFun x := (x.1 + x.2.re • t, x.2)
  invFun x := (x.1 - x.2.re • t, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    ext <;> simp [add_smul] <;> ring
  map_smul' c x := by
    simp [smul_add, mul_assoc]

def area392511 (x y : V) : ℝ :=
  x.1.re * y.1.im - x.1.im * y.1.re +
  (x.2.re * y.2.im - x.2.im * y.2.re)

def form392511 : Form where
  toFun x :=
    { toFun := area392511 x
      map_add' y z := by simp [area392511] <;> ring
      map_smul' c y := by simp [area392511] <;> ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change area392511 (x + y) z = area392511 x z + area392511 y z
    simp [area392511] <;> ring
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change area392511 (c • x) z = c * area392511 x z
    simp [area392511] <;> ring

lemma eval392511 (x y : V) : form392511 x y = area392511 x y := rfl

lemma inv392511 (t : ℂ) (x : V) :
    (shear392511 t).symm x = (x.1 - x.2.re • t, x.2) := rfl

lemma hol392511 (x : V) :
    DifferentiableOn ℂ (fun t => shear392511 t x) (Metric.ball 0 1) := by
  change DifferentiableOn ℂ (fun t : ℂ => (x.1 + x.2.re • t, x.2)) _
  simp only [Complex.real_smul]
  apply Differentiable.differentiableOn
  fun_prop

lemma central392511 : KahlerAt (shear392511 0) form392511 := by
  constructor
  · intro x y
    simp [inv392511, eval392511, area392511, Complex.mul_re, Complex.mul_im] <;> ring
  · intro x hx
    simp [inv392511, eval392511, area392511, Complex.mul_re, Complex.mul_im]
    by_contra! h
    have h1 : x.1.re = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re, sq_nonneg x.2.im]
    have h2 : x.1.im = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re, sq_nonneg x.2.im]
    have h3 : x.2.re = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re, sq_nonneg x.2.im]
    have h4 : x.2.im = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re, sq_nonneg x.2.im]
    exact hx (Prod.ext (Complex.ext h1 h2) (Complex.ext h3 h4))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392511.main) := by
  intro h
  obtain ⟨r, hr, hball⟩ := h shear392511 hol392511 form392511
    (by intro x; simp [eval392511, area392511] <;> ring) central392511
  let a : ℝ := min r 1 / 2
  have hm : 0 < min r (1 : ℝ) := lt_min hr zero_lt_one
  have ha : 0 < a := by dsimp [a]; linarith
  have har : a < r := by
    dsimp [a]
    linarith [min_le_left r (1 : ℝ)]
  have ha1 : a < 1 := by
    dsimp [a]
    linarith [min_le_right r (1 : ℝ)]
  have hn : ‖(a : ℂ)‖ = a := by simp [abs_of_pos ha]
  have hk := hball (a : ℂ) (by rwa [hn]) (by rwa [hn]) (by rwa [hn])
  have he := hk.1 (0, 1) (Complex.I, 0)
  simp [inv392511, eval392511, area392511] at he
  linarith
