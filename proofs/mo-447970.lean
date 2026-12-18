import OMAStatements.S_mo_447970

open Real Set OMA.S_mo_447970

namespace OMA_Helpers

open intervalIntegral

noncomputable def w (c t : ℝ) := √(c - t ^ 2)
noncomputable def A (c y z : ℝ) := 2 * ∫ t in y..z, w c t

lemma wc (c : ℝ) : Continuous (w c) := by unfold w; fun_prop

lemma addA (c x y z : ℝ) : A c x y + A c y z = A c x z := by
  unfold A
  rw [← mul_add, integral_add_adjacent_intervals ((wc c).intervalIntegrable _ _)
    ((wc c).intervalIntegrable _ _)]

lemma total {R : ℝ} (h : 0 < R) : A (R^2) 0 R = R^2 * (π / 2) := by
  have he : (∫ x in (0 : ℝ)..R, w (R^2) x) = ∫ x in -R..0, w (R^2) x := by
    simpa [w] using (integral_comp_neg (a := 0) (b := R) (w (R^2)))
  have ht := integral_add_adjacent_intervals ((wc (R^2)).intervalIntegrable (-R) 0)
    ((wc (R^2)).intervalIntegrable 0 R) (μ := MeasureTheory.volume)
  rw [← he, ← two_mul] at ht
  unfold A
  rw [ht]
  have hw : (fun t => w (R^2) (R * t)) = fun t => R * √(1 - t^2) := by
    funext t
    unfold w
    rw [show R^2 - (R*t)^2 = R^2 * (1-t^2) by ring, sqrt_mul (sq_nonneg _),
      sqrt_sq h.le]
  have e := smul_integral_comp_mul_left (a := -1) (b := 1) (w (R^2)) R
  rw [hw, integral_const_mul, integral_sqrt_one_sub_sq, smul_eq_mul] at e
  simp only [mul_neg, mul_one] at e
  rw [← e]
  ring

lemma anti {c x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : w c y ≤ w c x :=
  sqrt_le_sqrt (by nlinarith)

lemma bounds {c y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) :
    2 * (z-y) * w c z ≤ A c y z ∧ A c y z ≤ 2 * (z-y) * w c y := by
  have hi := (wc c).intervalIntegrable y z (μ := MeasureTheory.volume)
  have l := integral_mono_on h (intervalIntegrable_const (c := w c z)) hi
    (fun t ht => anti (hy.trans ht.1) ht.2)
  have u := integral_mono_on h hi (intervalIntegrable_const (c := w c y))
    (fun t ht => anti hy ht.1)
  rw [integral_const, smul_eq_mul] at l u
  unfold A
  constructor <;> linarith

def roots (c y : ℝ) := {x : ℝ | 0 < x ∧ 2*x*(w c x - y) = 1}

lemma geom {c a y b : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (e : a^2+y^2=c)
    (hb : b ∈ roots c y) : y < w c b ∧ b^2 + w c b ^ 2 = c ∧ b < a := by
  obtain ⟨hb, h⟩ := hb
  have hz : y < w c b := by
    by_contra! hh
    nlinarith
  have hp : 0 < c-b^2 := Real.sqrt_pos.mp (hy.trans_lt hz)
  have he : b^2 + w c b ^ 2 = c := by unfold w; rw [sq_sqrt hp.le]; ring
  exact ⟨hz, he, by nlinarith⟩

lemma best {c a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (e : a^2+y^2=c)
    (h : (roots c y).Nonempty) : IsGreatest (roots c y) (sSup (roots c y)) := by
  have cl : IsClosed (roots c y) := by
    have eq : roots c y = Ici 0 ∩ {x : ℝ | 2*x*(w c x - y) = 1} := by
      ext x
      change (0 < x ∧ 2*x*(w c x-y) = 1) ↔ (0 ≤ x ∧ 2*x*(w c x-y) = 1)
      exact ⟨fun h => ⟨h.1.le, h.2⟩, fun ⟨hx,hx'⟩ => ⟨hx.lt_of_ne (by
        rintro rfl; norm_num at hx'), hx'⟩⟩
    rw [eq]
    exact isClosed_Ici.inter (isClosed_eq (by unfold w; fun_prop) continuous_const)
  have bd : BddAbove (roots c y) := ⟨a, fun _ hx => (geom ha hy e hx).2.2.le⟩
  exact ⟨cl.csSup_mem h bd, fun _ hx => le_csSup bd hx⟩

lemma trial {c a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (e : a^2+y^2=c)
    (fail : ∀ b ∈ roots c y, b < a/2) : a*(w c (a/2)-y) < 1 := by
  by_contra! h
  have hw : w c a = y := by unfold w; rw [show c-a^2=y^2 by linarith, sqrt_sq hy]
  have h1 : (1:ℝ) ∈ Icc (2*a*(w c a-y)) (2*(a/2)*(w c (a/2)-y)) :=
    ⟨by rw [hw]; simp, by linarith⟩
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' (show a/2 ≤ a by linarith)
    (f := fun t => 2*t*(w c t-y)) (by unfold w; fun_prop) h1
  exact (fail b ⟨by linarith [hb.1], hb'⟩).not_ge hb.1

lemma mid {c a y b z : ℝ} (e : a^2+y^2=c) (f : b^2+z^2=c) :
    (a+b)/2 ≤ w c ((y+z)/2) := by
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a-b), sq_nonneg (y-z)])

lemma ratio {c a y b : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (e : a^2+y^2=c)
    (h : IsGreatest (roots c y) b) : a ≤ 4*b := by
  by_contra! hh
  obtain ⟨hz,he,_⟩ := geom ha hy e h.1
  have ht := trial ha hy e (fun x hx => by linarith [h.2 hx])
  have hb := h.1.1
  have hm := (mid (show y^2+a^2=c by linarith) (show w c b ^ 2 + b^2=c by linarith)).trans
    (anti (by positivity) (show a/2 ≤ (a+b)/2 by linarith))
  nlinarith [h.1.2, mul_pos (sub_pos.mpr hh) (sub_pos.mpr hz)]

lemma step {c a y b z : ℝ} (hb : 0 < b) (hy : 0 ≤ y) (hz : y < z)
    (e : a^2+y^2=c) (f : b^2+z^2=c) (hab : b ≤ a) (hr : a ≤ 4*b)
    (unit : 2*b*(z-y)=1) :
    log a - log b ≤ 4*(A c y z-1) ∧ A c y z-1 ≤ 4*(log a-log b) := by
  have ha := hb.trans_le hab
  have wy : w c y = a := by unfold w; rw [show c-y^2=a^2 by linarith, sqrt_sq ha.le]
  have wz : w c z = b := by unfold w; rw [show c-z^2=b^2 by linarith, sqrt_sq hb.le]
  have l := (bounds (c := c) hy (show y ≤ (y+z)/2 by linarith)).1
  have r := (bounds (c := c) (show 0 ≤ (y+z)/2 by linarith)
    (show (y+z)/2 ≤ z by linarith)).1
  rw [wz] at r
  have u := (bounds (c := c) hy hz.le).2
  rw [wy] at u
  have ll := log_le_sub_one_of_pos (div_pos ha hb)
  have lu := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne'] at ll
  rw [log_div hb.ne' ha.ne'] at lu
  have id : a/b = 2*a*(z-y) := (div_eq_iff hb.ne').mpr (by
    linear_combination -a * unit)
  rw [id] at ll
  constructor
  · linarith [addA c y ((y+z)/2) z, mul_le_mul_of_nonneg_left (mid e f) (sub_nonneg.mpr hz.le)]
  · have cmp : 2*a*(z-y)-1 ≤ 4*(1-b/a) := by
      rw [← id]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hab)]
    linarith

def good (c : ℝ) := {k : ℕ | ∀ j < k, (roots c (w c (xs c j))).Nonempty}

lemma run {R : ℝ} (hR : 1 ≤ R) {k : ℕ} (hk : k ∈ good (R^2)) :
    let a := xs (R^2) k
    let y := w (R^2) a
    0 < a ∧ a^2+y^2=R^2 ∧ 1 ≤ 2*a*R ∧
    log R-log a ≤ 4*(A (R^2) 0 y-k) ∧ A (R^2) 0 y-k ≤ 4*(log R-log a) := by
  induction k with
  | zero =>
    have hp : 0 < R := by linarith
    simp [xs, sqrt_sq hp.le, w, A]
    constructor <;> nlinarith
  | succ k ih =>
    let c := R^2
    let a := xs c k
    let y := w c a
    let b := xs c (k+1)
    let z := w c b
    obtain ⟨ha,e,_,hl,hu⟩ := ih (fun j hj => hk j (by omega))
    have hy : 0 ≤ y := sqrt_nonneg _
    have hm : IsGreatest (roots c y) b := by
      unfold b
      rw [xs]
      exact best ha hy e (hk k (by omega))
    obtain ⟨hz,f,hab⟩ := geom ha hy e hm.1
    have hb := hm.1.1
    have hzr : z ≤ R := by change b^2 + z^2 = R^2 at f; nlinarith
    have unit : 2*b*(z-y)=1 := hm.1.2
    obtain ⟨l,u⟩ := step hb hy hz e f hab.le (ratio ha hy e hm) unit
    refine ⟨hb,f,?_,?_,?_⟩
    · nlinarith [mul_nonneg hb.le hy]
    · rw [Nat.cast_succ]; linarith [addA c 0 y z]
    · rw [Nat.cast_succ]; linarith [addA c 0 y z]

lemma rest {R a y : ℝ} (hR : 1 ≤ R) (ha : 0 < a) (hy : 0 ≤ y)
    (e : a^2+y^2=R^2) : 0 ≤ A (R^2) y R ∧ A (R^2) y R ≤ 2*(R-y)*a := by
  obtain ⟨hl,hu⟩ := bounds (c := R^2) hy (show y ≤ R by nlinarith)
  rw [show w (R^2) y = a by unfold w; rw [show R^2-y^2=a^2 by linarith, sqrt_sq ha.le]] at hu
  simpa [w] using And.intro hl hu

lemma stop {R : ℝ} (hR : 1 ≤ R) :
    packed (R^2) ∈ good (R^2) ∧
    ∀ x ∈ roots (R^2) (w (R^2) (xs (R^2) (packed (R^2)))),
      x < xs (R^2) (packed (R^2))/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (A (R^2) 0 R)
  have bd : BddAbove (good (R^2)) := by
    refine ⟨m, fun k hk => ?_⟩
    obtain ⟨ha,e,_,hl,_⟩ := run hR hk
    have hy : 0 ≤ w (R^2) (xs (R^2) k) := sqrt_nonneg _
    have hl' := log_le_log ha (show xs (R^2) k ≤ R by nlinarith)
    have hkm : (k : ℝ) ≤ m := by
      linarith [(rest hR ha hy e).1, addA (R^2) 0 (w (R^2) (xs (R^2) k)) R]
    exact_mod_cast hkm
  let k := packed (R^2)
  have hk : k ∈ good (R^2) := Nat.sSup_mem ⟨0,fun j hj => by omega⟩ bd
  refine ⟨hk,fun x hx => ?_⟩
  have hn : k+1 ∈ good (R^2) := by
    intro j hj
    by_cases h : j = k
    · subst j; exact ⟨x,hx⟩
    · exact hk j (by omega)
  exact False.elim ((Nat.not_succ_le_self k) (le_csSup bd hn))

lemma cap {R a y : ℝ} (hR : 1 ≤ R) (ha : 0 < a) (hy : 0 ≤ y)
    (e : a^2+y^2=R^2) (fail : ∀ b ∈ roots (R^2) y, b < a/2) :
    A (R^2) y R ≤ 4 ∧ a^3 ≤ 4*R := by
  have ht := trial ha hy e fail
  have hm := mid (show y^2+a^2=R^2 by linarith) (show R^2+(0:ℝ)^2=R^2 by ring)
  rw [add_zero] at hm
  have hs : a*(R-y) ≤ 2 := by nlinarith
  refine ⟨by linarith [(rest hR ha hy e).2], ?_⟩
  have h : a^3 = a*(R-y)*(R+y) := by linear_combination a * e
  have hr : y ≤ R := by nlinarith
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ R+y by linarith)]

lemma logs {n R a : ℝ} (hn : 10 ≤ log n) (hp : 0 < n) (hR : 1 ≤ R)
    (lo : R^2 ≤ n) (hi : n ≤ 2*R^2) (ha : 0 < a) (l : 1 ≤ 2*a*R)
    (u : a^3 ≤ 4*R) :
    log n ≤ 6*(log R-log a) ∧ log R-log a ≤ 2*log n := by
  have hr : 0 < R := by linarith
  have h1 := log_le_log hp hi
  have h2 := log_le_log (by positivity) lo
  have h3 := log_le_log (by positivity) u
  have h4 := log_le_log one_pos l
  rw [log_mul (by norm_num) (by positivity), log_pow] at h1
  rw [log_pow] at h2
  rw [log_pow, log_mul (by norm_num) hr.ne'] at h3
  rw [log_one, log_mul (by positivity) hr.ne', log_mul (by norm_num) ha.ne'] at h4
  have t := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have f := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  norm_num at h1 h2 h3
  constructor <;> linarith

lemma finish {n R : ℝ} (hn : 10 ≤ log n) (hp : 0 < n) (hR : 1 ≤ R)
    (lo : R^2 ≤ n) (hi : n ≤ 2*R^2) (area : R^2 * (π/2) = n) :
    1/24 * log n ≤ n - packed (R^2) ∧ n - packed (R^2) ≤ 9 * log n := by
  obtain ⟨hk,fail⟩ := stop hR
  obtain ⟨ha,e,hb,hl,hu⟩ := run hR hk
  have hy : 0 ≤ w (R^2) (xs (R^2) (packed (R^2))) := sqrt_nonneg _
  obtain ⟨hc,hs⟩ := cap hR ha hy e fail
  obtain ⟨l,u⟩ := logs hn hp hR lo hi ha hb hs
  have h := addA (R^2) 0 (w (R^2) (xs (R^2) (packed (R^2)))) R
  rw [total (by linarith), area] at h
  have h0 := (rest hR ha hy e).1
  constructor <;> linarith

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_447970.main := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp 10)
  refine ⟨1/24,9,by norm_num,by norm_num,N,fun n hn => ?_⟩
  have h : exp 10 ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hn)
  have hp := (exp_pos 10).trans_le h
  have hlog := (le_log_iff_exp_le hp).mpr h
  let R := √(2*n/π)
  have hr : R^2 = 2*n/π := sq_sqrt (by positivity)
  have he : R^2*(π/2) = n := by rw [hr]; field_simp
  have lo : R^2 ≤ (n:ℝ) := by nlinarith [pi_gt_three, sq_nonneg R]
  have hi : (n:ℝ) ≤ 2*R^2 := by nlinarith [pi_lt_four, sq_nonneg R]
  have hR : 1 ≤ R := by
    have hr0 : 0 ≤ R := sqrt_nonneg _
    nlinarith [add_one_le_exp (10:ℝ)]
  rw [← hr]
  exact finish hlog hp hR lo hi he
