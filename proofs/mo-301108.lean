import OMAStatements.S_mo_301108

open Finset hiding expect
open scoped BigOperators

namespace OMA.Mo301108Proof

open S_mo_301108

private theorem expect_add {ι : Type} [Fintype ι] (w X Y : ι → ℝ) :
    expect w (fun x => X x + Y x) = expect w X + expect w Y := by
  simp only [expect, mul_add, sum_add_distrib]

private theorem expect_sub {ι : Type} [Fintype ι] (w X Y : ι → ℝ) :
    expect w (fun x => X x - Y x) = expect w X - expect w Y := by
  simp only [expect, mul_sub, sum_sub_distrib]

private theorem expect_scale {ι : Type} [Fintype ι] (w X : ι → ℝ) (c : ℝ) :
    expect w (fun x => c * X x) = c * expect w X := by
  simp only [expect, mul_sum]
  exact sum_congr rfl fun x _ => by ring

private theorem expect_sum {ι : Type} [Fintype ι] {κ : Type*}
    (w : ι → ℝ) (s : Finset κ) (X : κ → ι → ℝ) :
    expect w (fun x => ∑ j ∈ s, X j x) = ∑ j ∈ s, expect w (X j) := by
  simp only [expect, mul_sum]
  exact sum_comm

private theorem expect_const {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) (c : ℝ) : expect w (fun _ => c) = c := by
  rw [expect, ← sum_mul, hw.2, one_mul]

private theorem expect_mono {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) {X Y : ι → ℝ} (h : ∀ x, X x ≤ Y x) :
    expect w X ≤ expect w Y :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.1 x)

private theorem expect_nonneg {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) {X : ι → ℝ} (h : ∀ x, 0 ≤ X x) :
    0 ≤ expect w X :=
  sum_nonneg fun x _ => mul_nonneg (hw.1 x) (h x)

private theorem var_square {ι : Type} [Fintype ι] (w X : ι → ℝ) :
    var w X = expect w (fun x => (X x - expect w X) ^ 2) := by
  simp only [var, cov, pow_two]

private theorem cov_raw {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) (X Y : ι → ℝ) :
    cov w X Y = expect w (fun x => X x * Y x) - expect w X * expect w Y := by
  rw [cov]
  have h : (fun x => (X x - expect w X) * (Y x - expect w Y)) =
      (fun x => X x * Y x - (expect w Y * X x + expect w X * Y x) +
        expect w X * expect w Y) := by
    funext x
    ring
  rw [h, expect_add, expect_sub, expect_add, expect_const hw, expect_scale, expect_scale]
  ring

private theorem var_raw {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) (X : ι → ℝ) :
    var w X = expect w (fun x => X x ^ 2) - (expect w X) ^ 2 := by
  simpa only [var, pow_two] using cov_raw hw X X

private theorem var_nonneg {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) (X : ι → ℝ) : 0 ≤ var w X := by
  rw [var_square]
  exact expect_nonneg hw fun x => sq_nonneg _

private theorem denominator_pos {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    0 < ∑ j, Real.exp (z j) :=
  Finset.sum_pos' (fun j _ => (Real.exp_pos (z j)).le) ⟨i, mem_univ _, Real.exp_pos _⟩

private theorem softmax_pos {m : ℕ} (z : Fin m → ℝ) (i : Fin m) : 0 < softmax z i :=
  div_pos (Real.exp_pos _) (denominator_pos z i)

private theorem softmax_le_one {m : ℕ} (z : Fin m → ℝ) (i : Fin m) : softmax z i ≤ 1 := by
  apply (div_le_one (denominator_pos z i)).2
  exact single_le_sum (fun j _ => (Real.exp_pos (z j)).le) (mem_univ i)

private theorem softmax_sum {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    ∑ j, softmax z j = 1 := by
  simp only [softmax, ← sum_div, div_self (denominator_pos z i).ne']

private theorem softmax_lt_one {m : ℕ} (z : Fin m → ℝ) (i : Fin m) (hm : 2 ≤ m) :
    softmax z i < 1 := by
  classical
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨j, hji⟩ := exists_ne i
  apply (div_lt_one (denominator_pos z i)).2
  rw [← sum_erase_add _ _ (mem_univ i)]
  have hj : j ∈ (univ : Finset (Fin m)).erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
  have h := single_le_sum (fun k _ => (Real.exp_pos (z k)).le) hj
  linarith [Real.exp_pos (z j)]

private def line {m : ℕ} (z v : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  fun j => z j + t * v j

private theorem denominator_deriv {m : ℕ} (z v : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ j, Real.exp (line z v s j))
      (∑ j, Real.exp (line z v t j) * v j) t := by
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.exp
  simpa [line] using ((hasDerivAt_id t).mul_const (v j)).const_add (z j)

private theorem weighted_softmax_eq {m : ℕ} (z v : Fin m → ℝ) :
    ∑ j, softmax z j * v j =
      (∑ j, Real.exp (z j) * v j) / ∑ j, Real.exp (z j) := by
  simp only [softmax, div_mul_eq_mul_div, sum_div]

private theorem lse_deriv_line {m : ℕ} (z v : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s => lse (line z v s))
      (∑ j, softmax (line z v t) j * v j) t := by
  rw [weighted_softmax_eq]
  exact (denominator_deriv z v t).log (denominator_pos (line z v t) i).ne'

private theorem softmax_deriv_line {m : ℕ} (z v : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s => softmax (line z v s) i)
      (softmax (line z v t) i * (v i - ∑ j, softmax (line z v t) j * v j)) t := by
  have hn : HasDerivAt (fun s => Real.exp (line z v s i))
      (Real.exp (line z v t i) * v i) t := by
    apply HasDerivAt.exp
    simpa [line] using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
  have hpos := (denominator_pos (line z v t) i).ne'
  have h := hn.div (denominator_deriv z v t) hpos
  have heq : softmax (line z v t) i * (v i - ∑ j, softmax (line z v t) j * v j) =
      (Real.exp (line z v t i) * v i * (∑ j, Real.exp (line z v t j)) -
        Real.exp (line z v t i) * (∑ j, Real.exp (line z v t j) * v j)) /
          (∑ j, Real.exp (line z v t j)) ^ 2 := by
    rw [weighted_softmax_eq, softmax]
    field_simp
  rw [heq]
  exact h

private def coordinate {m : ℕ} (j : Fin m) (i : Fin m) : ℝ :=
  if i = j then 1 else 0

private theorem line_coordinate {m : ℕ} (z : Fin m → ℝ) (j : Fin m) (t : ℝ) :
    line z (coordinate j) t = Function.update z j (z j + t) := by
  funext k
  by_cases h : k = j
  · subst k
    simp [line, coordinate]
  · simp [line, coordinate, h]

private theorem sum_coordinate {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    ∑ k, x k * coordinate j k = x j := by
  classical
  simp [coordinate, mul_ite]

private theorem line_zero {m : ℕ} (z v : Fin m → ℝ) : line z v 0 = z := by
  funext j
  simp [line]

private theorem freeEnergy_deriv {ι : Type} [Fintype ι] {m : ℕ}
    (w : ι → ℝ) (a : ι → Fin m → ℝ) (b : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s => freeEnergy w a (Function.update b i (b i + s)))
      (expect w (fun ω => softmax (line (fun k => a ω k + b k) (coordinate i) t) i)) t := by
  simp only [freeEnergy, expect, ← line_coordinate]
  have hline (ω : ι) (s : ℝ) :
      (fun k => a ω k + line b (coordinate i) s k) =
        line (fun k => a ω k + b k) (coordinate i) s := by
    funext k
    simp only [line, add_assoc]
  simp_rw [hline]
  apply HasDerivAt.fun_sum
  intro ω _
  simpa only [sum_coordinate] using
    (lse_deriv_line (fun k => a ω k + b k) (coordinate i) i t).const_mul (w ω)

private theorem freeEnergy_deriv_second {ι : Type} [Fintype ι] {m : ℕ}
    (w : ι → ℝ) (a : ι → Fin m → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t => deriv (fun s => freeEnergy w a (Function.update b i (b i + s))) t)
      (expect w (fun ω => softmax (fun k => a ω k + b k) i *
        (1 - softmax (fun k => a ω k + b k) i))) 0 := by
  simp_rw [(freeEnergy_deriv w a b i _).deriv]
  unfold expect
  apply HasDerivAt.fun_sum
  intro ω _
  have h := (softmax_deriv_line (fun k => a ω k + b k) (coordinate i) i 0).const_mul (w ω)
  rw [line_zero, sum_coordinate] at h
  simpa only [coordinate, if_true] using h

private theorem free_energy_variance : FreeEnergyVarianceIdentity := by
  refine ⟨fun m z i => ⟨softmax_pos z i, softmax_le_one z i, softmax_lt_one z i⟩,
    ?_, ?_, ?_, ?_⟩
  · intro m hm z
    exact softmax_sum z ⟨0, hm⟩
  · intro m z i
    simpa only [line_zero, sum_coordinate, line_coordinate] using
      lse_deriv_line z (coordinate i) i 0
  · intro m z i j
    have h := softmax_deriv_line z (coordinate j) i 0
    simp only [line_zero, sum_coordinate, line_coordinate] at h
    exact h
  · intro ι _ w hw m hm a b
    dsimp only
    let p (i : Fin m) (ω : ι) := softmax (fun k => a ω k + b k) i
    let μ (i : Fin m) := expect w (p i)
    let H (i : Fin m) := deriv (deriv (fun s =>
      freeEnergy w a (Function.update b i (b i + s)))) 0
    have hH (i) : H i = expect w (fun ω => p i ω * (1 - p i ω)) :=
      (freeEnergy_deriv_second w a b i).deriv
    have hvar (i) : var w (p i) = μ i * (1 - μ i) - H i := by
      have h : (fun ω => p i ω * (1 - p i ω)) = fun ω => p i ω - p i ω ^ 2 := by
        funext ω
        ring
      rw [var_raw hw, hH, h, expect_sub]
      dsimp only [μ]
      ring
    refine ⟨?_, freeEnergy_deriv_second w a b, hvar, ?_, ?_⟩
    · intro i
      simpa only [line_zero] using freeEnergy_deriv w a b i 0
    · intro i
      change var w (p i) ≤ μ i * (1 - μ i) ∧ μ i * (1 - μ i) ≤ 1 / 4
      have hnonneg : 0 ≤ H i := by
        rw [hH]
        exact expect_nonneg hw fun ω =>
          mul_nonneg (softmax_pos _ _).le (sub_nonneg.mpr (softmax_le_one _ _))
      refine ⟨?_, ?_⟩
      · linarith [hvar i]
      · nlinarith [sq_nonneg (μ i - 1 / 2)]
    · change ∑ i, var w (p i) = 1 - ∑ i, μ i ^ 2 - ∑ i, H i
      have hμ : ∑ i, μ i = 1 := by
        simp only [μ, ← expect_sum]
        rw [show (fun ω => ∑ i, p i ω) = (fun _ => 1) from
          funext fun ω => softmax_sum _ ⟨0, hm⟩, expect_const hw]
      simp_rw [hvar, mul_sub, mul_one, ← pow_two]
      rw [sum_sub_distrib, sum_sub_distrib, hμ]

private theorem fiberWeight_pos {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {w : ι → ℝ} (hw : IsProbWeight w) (T : ι → κ) {x : ι} (hx : 0 < w x) :
    0 < fiberWeight w T (T x) :=
  sum_pos' (fun y _ => hw.1 y) ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩, hx⟩

private theorem cond_residual_orthogonal {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {w : ι → ℝ} (hw : IsProbWeight w) (T : ι → κ) (X : ι → ℝ) (F : κ → ℝ) :
    expect w (fun x => (X x - condExpect w T X x) * F (T x)) = 0 := by
  unfold expect
  rw [← sum_fiberwise_of_maps_to (t := univ.image T) (g := T)
    (fun x hx => mem_image_of_mem T hx)]
  apply sum_eq_zero
  intro y _
  let mass := fiberWeight w T y
  let total := ∑ x with T x = y, w x * X x
  have h : (∑ x with T x = y, w x * ((X x - condExpect w T X x) * F (T x))) =
      (total - mass * (total / mass)) * F y := by
    simp only [total, mass, fiberWeight, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    rw [condExpect, (mem_filter.mp hx).2, fiberWeight]
    ring
  rw [h]
  by_cases hm : mass = 0
  · have hwzero := (sum_eq_zero_iff_of_nonneg
      (s := univ.filter (fun x => T x = y)) (f := w) (fun x _ => hw.1 x)).mp hm
    have ht : total = 0 := sum_eq_zero fun x hx => by rw [hwzero x hx, zero_mul]
    simp [hm, ht]
  · field_simp
    ring

private theorem rao_blackwell : RaoBlackwellBoltzmann := by
  intro ι κ _ _ w hw T m f i
  dsimp only
  let X := boltzmannProb f i
  let H := condExpect w T X
  let R := expect w (fun x => (X x - H x) ^ 2)
  have he : expect w H = expect w X := by
    have h := cond_residual_orthogonal hw T X (fun _ => 1)
    simp only [mul_one, expect_sub] at h
    exact (sub_eq_zero.mp h).symm
  have hV : var w X = var w H + R := by
    have ho := cond_residual_orthogonal hw T X
      (fun y => (∑ x with T x = y, w x * X x) / fiberWeight w T y - expect w H)
    change expect w (fun x => (X x - H x) * (H x - expect w H)) = 0 at ho
    have h : (fun x => (X x - expect w X) ^ 2) = fun x =>
        (H x - expect w H) ^ 2 + (X x - H x) ^ 2 +
          2 * ((X x - H x) * (H x - expect w H)) := by
      rw [← he]
      funext x
      ring
    rw [var_square, var_square, h, expect_add, expect_add, expect_scale, ho]
    ring
  have hR : 0 ≤ R := expect_nonneg hw fun x => sq_nonneg _
  change expect w H = expect w X ∧ var w X = var w H + R ∧ var w H ≤ var w X ∧ _
  refine ⟨he, hV, by linarith, ?_⟩
  rw [hV, lt_add_iff_pos_right]
  constructor
  · intro hpos
    obtain ⟨x, _, hx⟩ := (sum_pos_iff_of_nonneg
      (fun y _ => mul_nonneg (hw.1 y) (sq_nonneg (X y - H y)))).mp hpos
    have hwx : 0 < w x := lt_of_le_of_ne (hw.1 x) (by
      intro h
      rw [← h, zero_mul] at hx
      exact lt_irrefl 0 hx)
    have hne : X x ≠ H x := by
      intro h
      rw [h, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hx
      exact (lt_irrefl 0 hx)
    by_contra! h
    have hnum : (∑ y with T y = T x, w y * X y) = fiberWeight w T (T x) * X x := by
      rw [fiberWeight, sum_mul]
      apply sum_congr rfl
      intro y hy
      by_cases hw' : 0 < w y
      · exact congrArg (w y * ·) (h y x hw' hwx (mem_filter.mp hy).2)
      · simp [le_antisymm (le_of_not_gt hw') (hw.1 y)]
    apply hne
    change X x = (∑ y with T y = T x, w y * X y) / fiberWeight w T (T x)
    rw [hnum, mul_comm, mul_div_cancel_right₀ _ (fiberWeight_pos hw T hwx).ne']
  · rintro ⟨x, y, hx, hy, hT, hne⟩
    by_contra! hp
    have hz : R = 0 := le_antisymm hp hR
    have h := (sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (hw.1 z) (sq_nonneg (X z - H z)))).mp hz
    have heq (z : ι) (hwz : 0 < w z) : X z = H z := by
      have hh := (mul_eq_zero.mp (h z (mem_univ _))).resolve_left hwz.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    have hH : H x = H y := by simp only [H, condExpect, hT]
    exact hne ((heq x hx).trans (hH.trans (heq y hy).symm))

private theorem expect_weighted_sum {ι : Type} [Fintype ι] {k : ℕ}
    (w X : ι → ℝ) (g : ι → Fin k → ℝ) (β : Fin k → ℝ) :
    expect w (fun x => X x * ∑ r, β r * g x r) =
      ∑ r, β r * expect w (fun x => X x * g x r) := by
  simp_rw [mul_sum]
  rw [expect_sum]
  apply sum_congr rfl
  intro r _
  rw [← expect_scale]
  congr 1
  funext x
  ring

private theorem var_sub_zero_mean {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) (X Q : ι → ℝ) (hq : expect w Q = 0) :
    var w (fun x => X x - Q x) =
      var w X - 2 * expect w (fun x => X x * Q x) + expect w (fun x => Q x * Q x) := by
  have he : expect w (fun x => X x - Q x) = expect w X := by
    rw [expect_sub, hq, sub_zero]
  have h : (fun x => (X x - Q x) ^ 2) =
      fun x => X x ^ 2 - 2 * (X x * Q x) + Q x * Q x := by
    funext x
    ring
  rw [var_raw hw, var_raw hw, he, h, expect_add, expect_sub, expect_scale]
  ring

private theorem control_quadratic {ι : Type} [Fintype ι] {k : ℕ} {w : ι → ℝ}
    (hw : IsProbWeight w) (X : ι → ℝ) (g : ι → Fin k → ℝ)
    (hg : ∀ r, expect w (fun x => g x r) = 0) (β : Fin k → ℝ) :
    expect w (controlVariate X g β) = expect w X ∧
    var w (controlVariate X g β) =
      var w X - 2 * dotProduct β (covVec w X g) + dotProduct β ((covMatrix w g).mulVec β) := by
  let Q (x : ι) := ∑ r, β r * g x r
  have hQ : expect w Q = 0 := by
    simp [Q, expect_sum, expect_scale, hg]
  have hc : expect w (fun x => X x * Q x) = dotProduct β (covVec w X g) := by
    simp [Q, expect_weighted_sum, dotProduct, covVec, cov_raw hw, hg]
  have hS (r s : Fin k) : covMatrix w g r s = expect w (fun x => g x r * g x s) := by
    simp [covMatrix, cov_raw hw, hg]
  have hq : expect w (fun x => Q x * Q x) = dotProduct β ((covMatrix w g).mulVec β) := by
    change expect w (fun x => Q x * ∑ r, β r * g x r) = _
    rw [expect_weighted_sum]
    simp only [dotProduct, Matrix.mulVec]
    apply sum_congr rfl
    intro r _
    congr 1
    rw [show (fun x => Q x * g x r) = (fun x => g x r * ∑ s, β s * g x s) from
      funext fun x => mul_comm _ _, expect_weighted_sum]
    exact sum_congr rfl fun s _ => by rw [hS, mul_comm]
  change expect w (fun x => X x - Q x) = expect w X ∧ _
  refine ⟨by rw [expect_sub, hQ, sub_zero], ?_⟩
  change var w (fun x => X x - Q x) = _
  rw [var_sub_zero_mean hw X Q hQ, hc, hq]

private theorem optimal_control_variates : OptimalControlVariates := by
  constructor
  · intro ι _ w hw m k f i g hg
    dsimp only
    let X := boltzmannProb f i
    let c := covVec w X g
    let S := covMatrix w g
    let V := fun β => var w (controlVariate X g β)
    have hV (β) : V β = var w X - 2 * dotProduct β c + dotProduct β (S.mulVec β) :=
      (control_quadratic hw X g hg β).2
    refine ⟨fun β => (control_quadratic hw X g hg β).1, hV, ?_⟩
    intro hS
    change S.PosDef at hS
    let b := S⁻¹.mulVec c
    have hb : S.mulVec b = c := by
      change S.mulVec (S⁻¹.mulVec c) = c
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp
        hS.isUnit), Matrix.one_mulVec]
    have hsym : S.transpose = S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1.eq
    have hcross (β) : dotProduct b (S.mulVec β) = dotProduct β c := by
      rw [Matrix.dotProduct_mulVec, ← hsym, Matrix.vecMul_transpose, hb, dotProduct_comm]
    have hbase : V b = var w X - dotProduct c b := by
      rw [hV, hb, dotProduct_comm c b]
      ring
    have hcomplete (β) : V β = V b + dotProduct (β - b) (S.mulVec (β - b)) := by
      rw [hbase, hV, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hcross, hb, dotProduct_comm c b]
      ring
    have hpos {d : Fin k → ℝ} (hd : d ≠ 0) : 0 < dotProduct d (S.mulVec d) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_pos hd
    have hmin (β) : V b ≤ V β := by
      by_cases he : β = b
      · rw [he]
      · rw [hcomplete β]
        exact le_add_of_nonneg_right (hpos (sub_ne_zero.mpr he)).le
    have heq (β) : V β = V b ↔ β = b := by
      constructor
      · intro hv
        by_contra hn
        rw [hcomplete] at hv
        linarith [hpos (sub_ne_zero.mpr hn)]
      · rintro rfl
        rfl
    have hzero : V 0 = var w X := by simp [hV, dotProduct]
    change V b = var w X - dotProduct c b ∧ V b ≤ var w X ∧
      (∀ β, V b ≤ V β) ∧ (∀ β, V β = V b ↔ β = b) ∧ _
    refine ⟨hbase, hzero ▸ hmin 0, hmin, heq, ?_⟩
    intro hn
    change c ≠ 0 at hn
    rw [← hzero]
    apply lt_of_le_of_ne (hmin 0)
    intro he
    have hb0 := (heq 0).mp he.symm
    exact hn (by rw [← hb, ← hb0, Matrix.mulVec_zero])
  · intro ι _ w hw m f i g hg hgpos
    dsimp only
    let X := boltzmannProb f i
    let c := cov w X g
    let σ := var w g
    have hc : expect w (fun x => X x * g x) = c := by
      simp [c, cov_raw hw, hg]
    have hσ : expect w (fun x => g x * g x) = σ := by
      simp [σ, var, cov_raw hw, hg]
    have he (β : ℝ) : expect w (fun x => X x - β * g x) = expect w X := by
      rw [expect_sub, expect_scale, hg, mul_zero, sub_zero]
    have hv (β : ℝ) : var w (fun x => X x - β * g x) =
        var w X - c ^ 2 / σ + σ * (β - c / σ) ^ 2 := by
      rw [var_sub_zero_mean hw X (fun x => β * g x) (by rw [expect_scale, hg, mul_zero])]
      rw [show (fun x => X x * (β * g x)) = (fun x => β * (X x * g x)) by
        funext x; ring, show (fun x => β * g x * (β * g x)) =
          (fun x => β ^ 2 * (g x * g x)) by funext x; ring]
      rw [expect_scale, expect_scale, hc, hσ]
      have hσne : σ ≠ 0 := hgpos.ne'
      field_simp
      ring
    refine ⟨he, hv, ?_⟩
    intro hx
    change var w (fun x => X x - (c / σ) * g x) =
      (1 - c ^ 2 / (var w X * σ)) * var w X
    rw [hv, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    have hσne : σ ≠ 0 := hgpos.ne'
    have hxne : var w X ≠ 0 := hx.ne'
    field_simp

private theorem expect_involutive {ι : Type} [Fintype ι] (w : ι → ℝ)
    (τ : ι → ι) (hτ : Function.Involutive τ) (hwτ : ∀ x, w (τ x) = w x) (X : ι → ℝ) :
    expect w (X ∘ τ) = expect w X := by
  unfold expect
  have h := Equiv.sum_comp (hτ.toPerm τ) (fun x => w x * X x)
  change ∑ x, w (τ x) * X (τ x) = _ at h
  simpa only [hwτ, Function.comp_apply] using h

private theorem cov_pairwise {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) (X Y : ι → ℝ) :
    expect w (fun x => expect w (fun y => (X x - X y) * (Y x - Y y))) = 2 * cov w X Y := by
  have h (x : ι) : expect w (fun y => (X x - X y) * (Y x - Y y)) =
      X x * Y x - (expect w Y * X x + expect w X * Y x) + expect w (fun y => X y * Y y) := by
    have e : (fun y => (X x - X y) * (Y x - Y y)) = fun y =>
        X x * Y x - (X x * Y y + Y x * X y) + X y * Y y := by
      funext y
      ring
    rw [e, expect_add, expect_sub, expect_const hw, expect_add, expect_scale, expect_scale]
    ring
  simp_rw [h]
  rw [expect_add, expect_sub, expect_add, expect_scale, expect_scale, expect_const hw, cov_raw hw]
  ring

private theorem antithetic_variance {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) (τ : ι → ι) (hτ : Function.Involutive τ)
    (hwτ : ∀ x, w (τ x) = w x) (X : ι → ℝ) :
    expect w (antithetic X τ) = expect w X ∧
    var w (antithetic X τ) = (var w X + cov w X (X ∘ τ)) / 2 ∧
    var w (antithetic X τ) ≤ var w X := by
  let Y := X ∘ τ
  let A := antithetic X τ
  have hY : expect w Y = expect w X := expect_involutive w τ hτ hwτ X
  have hY2 : expect w (fun x => Y x ^ 2) = expect w (fun x => X x ^ 2) :=
    expect_involutive w τ hτ hwτ (fun x => X x ^ 2)
  have he : expect w A = expect w X := by
    have h : A = fun x => (1 / 2) * (X x + Y x) := by
      funext x
      change (X x + Y x) / 2 = _
      ring
    rw [h, expect_scale, expect_add, hY]
    ring
  have hv : var w A = (var w X + cov w X Y) / 2 := by
    have h : (fun x => A x ^ 2) = fun x =>
        (1 / 4) * (X x ^ 2 + Y x ^ 2 + 2 * (X x * Y x)) := by
      funext x
      change ((X x + Y x) / 2) ^ 2 = _
      ring
    rw [var_raw hw A, var_raw hw X, cov_raw hw, he, h, expect_scale, expect_add, expect_add,
      expect_scale, hY, hY2]
    ring
  have hcov : cov w X Y ≤ var w X := by
    have h := expect_nonneg hw (X := fun x => (X x - Y x) ^ 2) fun x => sq_nonneg _
    have hexp : (fun x => (X x - Y x) ^ 2) = fun x =>
        X x ^ 2 + Y x ^ 2 - 2 * (X x * Y x) := by
      funext x
      ring
    rw [hexp, expect_sub, expect_add, hY2, expect_scale] at h
    rw [cov_raw hw, var_raw hw, hY]
    nlinarith
  exact ⟨he, hv, by rw [hv]; linarith⟩

private theorem softmax_two (z : Fin 2 → ℝ) : softmax z 0 = sigmoid (z 0 - z 1) := by
  have hpos : 0 < Real.exp (z 0) + Real.exp (z 1) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [softmax, Fin.sum_univ_two, sigmoid, neg_sub, Real.exp_sub]
  field_simp

private theorem antithetic_boltzmann : AntitheticBoltzmann := by
  constructor
  · intro ι _ w hw τ hτ hwτ m f i
    exact antithetic_variance hw τ hτ hwτ (boltzmannProb f i)
  · intro ι _ w hw τ hτ hwτ f u c hf hu
    dsimp only
    let X := boltzmannProb f 0
    let Y := X ∘ τ
    let A := antithetic X τ
    have hX (x : ι) : X x = sigmoid (u x + c) := by
      change softmax (f x) 0 = _
      rw [softmax_two, hf]
    have hY (x : ι) : Y x = sigmoid (-u x + c) := by
      change X (τ x) = _
      rw [hX, hu]
    have hcov : cov w X Y ≤ 0 := by
      have hp (x y : ι) : (X x - X y) * (Y x - Y y) ≤ 0 := by
        have hmono : Monotone sigmoid := Real.sigmoid_monotone
        rcases le_total (u x) (u y) with h | h
        · apply mul_nonpos_of_nonpos_of_nonneg
          · rw [hX, hX, sub_nonpos]
            exact hmono (by linarith)
          · rw [hY, hY, sub_nonneg]
            exact hmono (by linarith)
        · apply mul_nonpos_of_nonneg_of_nonpos
          · rw [hX, hX, sub_nonneg]
            exact hmono (by linarith)
          · rw [hY, hY, sub_nonpos]
            exact hmono (by linarith)
      have h := expect_mono hw
        (X := fun x => expect w (fun y => (X x - X y) * (Y x - Y y))) (Y := fun _ => 0)
        (fun x => (expect_mono hw (Y := fun _ => 0) (hp x)).trans_eq (expect_const hw 0))
      rw [cov_pairwise hw, expect_const hw] at h
      linarith
    obtain ⟨he, hv, _⟩ := antithetic_variance hw τ hτ hwτ X
    change (∀ x, X x = _) ∧ cov w X Y ≤ 0 ∧ var w A ≤ var w X / 2 ∧
      (c = 0 → expect w X = 1 / 2 ∧ var w A = 0)
    refine ⟨hX, hcov, by linarith, ?_⟩
    intro hc
    have hA : A = fun _ => 1 / 2 := by
      funext x
      change (X x + Y x) / 2 = _
      rw [hX, hY, hc, add_zero, add_zero, show sigmoid (-u x) = 1 - sigmoid (u x) from
        Real.sigmoid_neg (u x)]
      ring
    change expect w A = expect w X at he
    rw [hA, expect_const hw] at he
    rw [hA, var_raw hw, expect_const hw, expect_const hw, sub_self]
    exact ⟨he.symm, rfl⟩

private noncomputable def jacobian {m : ℕ} (z : Fin m → ℝ) (i j : Fin m) : ℝ :=
  softmax z i * ((if i = j then 1 else 0) - softmax z j)

private theorem prob_curvature_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ p * (1 - p) ∧ p * (1 - p) ≤ 1 / 4 :=
  ⟨mul_nonneg hp (sub_nonneg.mpr hp'), by nlinarith [sq_nonneg (p - 1 / 2)]⟩

private theorem gradient_bounds {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    (∑ j, |jacobian z i j| = 2 * softmax z i * (1 - softmax z i) ∧
      ∑ j, |jacobian z i j| ≤ 1 / 2) ∧
    (∑ j, jacobian z i j ^ 2 ≤ 2 * (softmax z i) ^ 2 * (1 - softmax z i) ^ 2 ∧
      ∑ j, jacobian z i j ^ 2 ≤ 1 / 8) := by
  classical
  let p := softmax z
  let s := (univ : Finset (Fin m)).erase i
  have hp (j) : 0 ≤ p j := (softmax_pos z j).le
  obtain ⟨hc₀, hc₁⟩ := prob_curvature_bounds (hp i) (softmax_le_one z i)
  have hoff : ∑ j ∈ s, p j = 1 - p i := by
    have h := sum_erase_add (univ : Finset (Fin m)) p (mem_univ i)
    change (∑ j ∈ s, p j) + p i = ∑ j, p j at h
    rw [softmax_sum z i] at h
    linarith
  have hdiag : jacobian z i i = p i * (1 - p i) := by simp [jacobian, p]
  have hnon (j) (hj : j ∈ s) : jacobian z i j = -(p i * p j) := by
    simp [jacobian, p, Ne.symm (mem_erase.mp hj).1]
  have habs : ∑ j, |jacobian z i j| = 2 * p i * (1 - p i) := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    change (∑ j ∈ s, |jacobian z i j|) + |jacobian z i i| = _
    have hs : ∑ j ∈ s, |jacobian z i j| = p i * ∑ j ∈ s, p j := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by
        rw [hnon j hj, abs_neg, abs_of_nonneg (mul_nonneg (hp i) (hp j))]
    rw [hs, hoff, hdiag, abs_of_nonneg hc₀]
    ring
  have hsq : ∑ j, jacobian z i j ^ 2 ≤ 2 * (p i) ^ 2 * (1 - p i) ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    change (∑ j ∈ s, jacobian z i j ^ 2) + jacobian z i i ^ 2 ≤ _
    have hs : ∑ j ∈ s, jacobian z i j ^ 2 = p i ^ 2 * ∑ j ∈ s, p j ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by rw [hnon j hj, neg_sq, mul_pow]
    have hle := sum_sq_le_sq_sum_of_nonneg (s := s) (fun j _ => hp j)
    rw [hoff] at hle
    rw [hs, hdiag, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg (p i))]
  have hc₂ := pow_le_pow_left₀ hc₀ hc₁ 2
  exact ⟨⟨habs, by rw [habs]; linarith⟩, hsq, hsq.trans (by
    rw [mul_pow] at hc₂
    linarith)⟩

private theorem line_jacobian_deriv {m : ℕ} (z v : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s => softmax (line z v s) i)
      (∑ j, jacobian (line z v t) i j * v j) t := by
  classical
  have h : ∑ j, (if i = j then (1 : ℝ) else 0) * v j = v i := by
    simp [ite_mul]
  simp only [jacobian, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, h]
  exact softmax_deriv_line z v i t

private theorem softmax_lipschitz {m : ℕ} (z z' : Fin m → ℝ) (i : Fin m) :
    (∀ M : ℝ, (∀ j, |z j - z' j| ≤ M) → |softmax z i - softmax z' i| ≤ M / 2) ∧
    (softmax z i - softmax z' i) ^ 2 ≤ (1 / 8) * ∑ j, (z j - z' j) ^ 2 := by
  let v (j : Fin m) := z j - z' j
  let F (t : ℝ) := softmax (line z' v t) i
  let F' (t : ℝ) := ∑ j, jacobian (line z' v t) i j * v j
  have hdiff (t) : HasDerivAt F (F' t) t := line_jacobian_deriv z' v i t
  have h0 : F 0 = softmax z' i := by simp [F, line_zero]
  have h1 : F 1 = softmax z i := by
    have h : line z' v 1 = z := by
      funext j
      dsimp [line, v]
      ring
    simp [F, h]
  have hmean (C : ℝ) (hC : ∀ t, |F' t| ≤ C) : |softmax z i - softmax z' i| ≤ C := by
    simpa only [Real.norm_eq_abs, h1, h0] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hdiff t).hasDerivWithinAt) (fun t _ => by simpa [Real.norm_eq_abs] using hC t)
  constructor
  · intro M hM
    apply hmean
    intro t
    let J := jacobian (line z' v t) i
    calc
      |F' t| ≤ ∑ j, |J j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |J j| * M := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
      _ ≤ M / 2 := by
        rw [← sum_mul]
        have h := (gradient_bounds (line z' v t) i).1.2
        have hM₀ := (abs_nonneg _).trans (hM i)
        linarith [mul_le_mul_of_nonneg_right h hM₀]
  · let D := (1 / 8 : ℝ) * ∑ j, (v j) ^ 2
    have hD : 0 ≤ D := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
    have habs : |softmax z i - softmax z' i| ≤ Real.sqrt D := by
      apply hmean
      intro t
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      calc
        F' t ^ 2 ≤ (∑ j, jacobian (line z' v t) i j ^ 2) * ∑ j, (v j) ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ D := mul_le_mul_of_nonneg_right (gradient_bounds (line z' v t) i).2.2
          (sum_nonneg fun _ _ => sq_nonneg _)
    change (softmax z i - softmax z' i) ^ 2 ≤ D
    rw [← Real.sq_sqrt hD]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg D)])

private theorem sigmoid_lipschitz (x y : ℝ) :
    (sigmoid x - sigmoid y) ^ 2 ≤ (1 / 16) * (x - y) ^ 2 := by
  have hd (t : ℝ) : HasDerivAt sigmoid (sigmoid t * (1 - sigmoid t)) t :=
    Real.hasDerivAt_sigmoid t
  have hb (t : ℝ) : ‖deriv sigmoid t‖ ≤ 1 / 4 := by
    rw [(hd t).deriv, Real.norm_eq_abs]
    obtain ⟨h₀, h₁⟩ := prob_curvature_bounds (Real.sigmoid_nonneg t) (Real.sigmoid_le_one t)
    change |Real.sigmoid t * (1 - Real.sigmoid t)| ≤ 1 / 4
    rwa [abs_of_nonneg h₀]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ : t ∈ Set.univ) => (hd t).differentiableAt) (fun t _ => hb t)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ y) (Set.mem_univ x)
  simp only [Real.norm_eq_abs] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  linarith

private theorem variance_le_center {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) (X : ι → ℝ) (c : ℝ) :
    var w X ≤ expect w (fun x => (X x - c) ^ 2) := by
  have h : (fun x => (X x - c) ^ 2) = fun x => X x ^ 2 - (2 * c) * X x + c ^ 2 := by
    funext x
    ring
  rw [var_raw hw, h, expect_add, expect_sub, expect_scale, expect_const hw]
  nlinarith [sq_nonneg (expect w X - c)]

private theorem softmax_sigmoid_variance {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) {m : ℕ} (f : ι → Fin m → ℝ) (i : Fin m) (Y : ι → ℝ) :
    var w (boltzmannProb f i) ≤ (1 / 8) * ∑ j, var w (fun x => f x j) ∧
    var w (fun x => sigmoid (Y x)) ≤ (1 / 16) * var w Y := by
  let z (j : Fin m) := expect w (fun x => f x j)
  constructor
  · refine (variance_le_center hw _ (softmax z i)).trans ?_
    have h := expect_mono hw (fun x => (softmax_lipschitz (f x) z i).2)
    change expect w (fun x => (boltzmannProb f i x - softmax z i) ^ 2) ≤ _ at h
    rw [expect_scale, expect_sum] at h
    simpa only [var_square, z] using h
  · refine (variance_le_center hw _ (sigmoid (expect w Y))).trans ?_
    have h := expect_mono hw (fun x => sigmoid_lipschitz (Y x) (expect w Y))
    rwa [expect_scale, ← var_square] at h

open MeasureTheory

private theorem pdf_eq_exp :
    stdGaussPdf = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
  funext x
  unfold stdGaussPdf
  congr 2
  ring

private theorem pdf_integrable : Integrable stdGaussPdf := by
  rw [pdf_eq_exp]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

private theorem x_pdf_integrable : Integrable (fun x => x * stdGaussPdf x) := by
  rw [pdf_eq_exp]
  simpa only [← mul_assoc, mul_comm _ (Real.sqrt (2 * Real.pi))⁻¹] using
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹

private theorem pdf_deriv (x : ℝ) : HasDerivAt stdGaussPdf (-x * stdGaussPdf x) x := by
  rw [pdf_eq_exp]
  have harg : HasDerivAt (fun y : ℝ => -(1 / 2) * y ^ 2) (-x) x := by
    have h := ((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) : ℝ)
    convert! h using 1
    simp [id]
  have h := harg.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert! h using 1
  ring

private theorem pdf_integral : (∫ x : ℝ, stdGaussPdf x) = 1 := by
  simpa [stdGaussPdf, ProbabilityTheory.gaussianPDFReal] using
    (ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) one_ne_zero)

private theorem gaussian_stein (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hgb : ∃ C : ℝ, ∀ x, |g x| ≤ C) (hg'b : ∃ D : ℝ, ∀ x, |g' x| ≤ D) :
    (∫ x : ℝ, x * stdGaussPdf x * g x) = ∫ x : ℝ, stdGaussPdf x * g' x := by
  obtain ⟨C, hC⟩ := hgb
  obtain ⟨D, hD⟩ := hg'b
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hI : Integrable (fun x => stdGaussPdf x * g x) :=
    pdf_integrable.mul_bdd hgc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hL : Integrable (fun x => x * stdGaussPdf x * g x) :=
    x_pdf_integrable.mul_bdd hgc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hR : Integrable (fun x => stdGaussPdf x * g' x) :=
    pdf_integrable.mul_bdd hg'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hD x)
  have hder (x : ℝ) : HasDerivAt (fun y => stdGaussPdf y * g y)
      (stdGaussPdf x * g' x - x * stdGaussPdf x * g x) x := by
    convert! (pdf_deriv x).mul (hg x) using 1
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hder (hR.sub hL) hI
  rw [integral_sub hR hL] at h
  exact (sub_eq_zero.mp h).symm

private theorem logistic_stein (a b : ℝ) :
    (∫ x : ℝ, x * stdGaussPdf x * sigmoid (a * x + b)) =
      a * ∫ x : ℝ, stdGaussPdf x * (sigmoid (a * x + b) * (1 - sigmoid (a * x + b))) := by
  let g (x : ℝ) := sigmoid (a * x + b)
  let g' (x : ℝ) := a * (g x * (1 - g x))
  have hg (x) : HasDerivAt g (g' x) x := by
    have h := (Real.hasDerivAt_sigmoid (a * x + b)).comp x
      (((hasDerivAt_id x).const_mul a).add_const b)
    simpa only [g, g', sigmoid, Real.sigmoid_def, Function.comp_def, id_eq, mul_one, one_mul, mul_comm a] using h
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hg'c : Continuous g' := continuous_const.mul (hgc.mul (continuous_const.sub hgc))
  have hgb : ∃ C : ℝ, ∀ x, |g x| ≤ C := ⟨1, fun x => by
    change |Real.sigmoid (a * x + b)| ≤ 1
    rw [abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact Real.sigmoid_le_one _⟩
  have hg'b : ∃ D : ℝ, ∀ x, |g' x| ≤ D := ⟨|a| * (1 / 4), fun x => by
    obtain ⟨h₀, h₁⟩ := prob_curvature_bounds
      (Real.sigmoid_nonneg (a * x + b)) (Real.sigmoid_le_one (a * x + b))
    change |a * (Real.sigmoid (a * x + b) * (1 - Real.sigmoid (a * x + b)))| ≤ _
    rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)⟩
  have h := gaussian_stein g g' hg hg'c hgb hg'b
  change (∫ x : ℝ, x * stdGaussPdf x * g x) =
    a * ∫ x : ℝ, stdGaussPdf x * (g x * (1 - g x))
  rw [h, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only [g']; ring)

private theorem softmax_lipschitz_and_stein : SoftmaxLipschitzAndGaussianStein := by
  refine ⟨?_, ?_, pdf_integral, gaussian_stein, logistic_stein⟩
  · intro m z z' i
    exact ⟨(gradient_bounds z i).1, (gradient_bounds z i).2, softmax_lipschitz z z' i⟩
  · intro ι _ w hw m f i Y
    exact softmax_sigmoid_variance hw f i Y

end OMA.Mo301108Proof

theorem OMA.solution : type_of% @OMA.S_mo_301108.main :=
  ⟨Mo301108Proof.free_energy_variance, Mo301108Proof.rao_blackwell,
    Mo301108Proof.optimal_control_variates, Mo301108Proof.antithetic_boltzmann,
    Mo301108Proof.softmax_lipschitz_and_stein⟩
