import OMAStatements.S_mo_389326
import Mathlib

open OMA.S_mo_389326

abbrev Plane := WithLp 2 (ℝ × ℝ)

def point (x y : ℝ) : Plane := WithLp.toLp 2 (x,y)

def px (p : Plane) : ℝ := p.ofLp.1
def py (p : Plane) : ℝ := p.ofLp.2

@[simp] lemma px_point (x y : ℝ) : px (point x y) = x := rfl
@[simp] lemma py_point (x y : ℝ) : py (point x y) = y := rfl

lemma point_eta (p : Plane) : point (px p) (py p) = p := by
  cases p
  rfl

lemma plane_sq (x y : Plane) :
    dist x y ^ 2 = (px x - px y)^2 + (py x - py y)^2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
  change inner ℝ (x - y) (x - y) = _
  have : inner ℝ (x - y) (x - y) =
      inner ℝ (px x - px y) (px x - px y) +
      inner ℝ (py x - py y) (py x - py y) := by rfl
  rw [this]
  simp

def mix (t : ℝ) (x y : Plane) : Plane :=
  point ((1-t)*px x+t*px y) ((1-t)*py x+t*py y)

lemma mix_dist (s t : ℝ) (x y : Plane) :
    dist (mix s x y) (mix t x y) = |s-t| * dist x y := by
  have E : dist (mix s x y) (mix t x y)^2 = (|s-t| * dist x y)^2 := by
    rw [mul_pow, sq_abs, plane_sq x y, plane_sq]
    simp [mix]
    ring
  have h₁ := dist_nonneg (x := mix s x y) (y := mix t x y)
  have h₂ : 0 ≤ |s-t| * dist x y := by positivity
  nlinarith

lemma mix_sq (t : ℝ) (x y z : Plane) :
    dist z (mix t x y)^2 =
      (1-t)*dist z x^2+t*dist z y^2-t*(1-t)*dist x y^2 := by
  simp only [plane_sq, mix, px_point, py_point]
  ring

@[simp] lemma mix_zero (x y : Plane) : mix 0 x y = x := by
  simpa [mix] using point_eta x

@[simp] lemma mix_one (x y : Plane) : mix 1 x y = y := by
  simpa [mix] using point_eta y

lemma plane_cat (U : Set Plane)
    (hU : ∀ (t : unitInterval) (x y : U), mix t x y ∈ U) : CATZero U := by
  constructor
  · intro x y
    let g : unitInterval → U := fun t => ⟨mix t x y, hU t x y⟩
    refine ⟨g, ?_, ?_, ?_⟩
    · apply Subtype.ext
      exact mix_zero x y
    · apply Subtype.ext
      exact mix_one x y
    · intro s t
      change dist (mix s x y) (mix t x y) =
        |(s : ℝ) - t| * dist (mix 0 x y) (mix 1 x y)
      simpa only [mix_zero, mix_one] using mix_dist s t x y
  · intro g hg z t
    have H₀ : dist ((g t : U) : Plane) (g 0 : Plane) = (t : ℝ)*dist (g 0 : Plane) (g 1 : Plane) := by
      change dist (g t) (g 0) = (t : ℝ) * dist (g 0) (g 1)
      simpa [abs_of_nonneg t.property.1] using hg t 0
    have H₁ : dist ((g t : U) : Plane) (g 1 : Plane) = (1-(t : ℝ))*dist (g 0 : Plane) (g 1 : Plane) := by
      change dist (g t) (g 1) = (1-(t : ℝ)) * dist (g 0) (g 1)
      simpa [abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub] using hg t 1
    have H := mix_sq (t : ℝ) (g 0 : Plane) (g 1 : Plane) (g t : Plane)
    rw [H₀, H₁] at H
    have E : dist (g t : Plane) (mix t (g 0) (g 1)) = 0 := by
      have hh : dist (g t : Plane) (mix t (g 0) (g 1)) ^ 2 = 0 := by
        rw [H]
        ring
      nlinarith
    change dist (z : Plane) (g t : Plane)^2 ≤
      (1-(t : ℝ))*dist (z : Plane) (g 0 : Plane)^2+
      (t : ℝ)*dist (z : Plane) (g 1 : Plane)^2-
      (t : ℝ)*(1-(t : ℝ))*dist (g 0 : Plane) (g 1 : Plane)^2
    rw [dist_eq_zero.mp E]
    exact (mix_sq t (g 0 : Plane) (g 1 : Plane) z).le

lemma sqrt_mix (t x y : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1-t)*Real.sqrt x+t*Real.sqrt y ≤ Real.sqrt ((1-t)*x+t*y) := by
  have h₀ : 0 ≤ 1-t := by linarith
  have h₁ : 0 ≤ (1-t)*x+t*y := by positivity
  have h₂ : 0 ≤ (1-t)*Real.sqrt x+t*Real.sqrt y := by positivity
  have hs := Real.sq_sqrt h₁
  have E : (1-t)*x+t*y - ((1-t)*Real.sqrt x+t*Real.sqrt y)^2 =
      t*(1-t)*(Real.sqrt x-Real.sqrt y)^2 := by
    calc
      _ = (1-t)*(Real.sqrt x)^2+t*(Real.sqrt y)^2 -
          ((1-t)*Real.sqrt x+t*Real.sqrt y)^2 := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
      _ = _ := by ring
  have H : 0 ≤ t*(1-t)*(Real.sqrt x-Real.sqrt y)^2 := by positivity
  nlinarith [Real.sqrt_nonneg ((1-t)*x+t*y)]

def region (c : ℝ) : Set Plane :=
  {p | 0 ≤ px p ∧ (c-1)*Real.sqrt (px p) ≤ py p ∧ py p ≤ (c+1)*Real.sqrt (px p)}

lemma region_mix (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (t : unitInterval) (x y : region c) : mix t x y ∈ region c := by
  have hx := x.property
  have hy := y.property
  change 0 ≤ px x ∧ _ ∧ _ at hx
  change 0 ≤ px y ∧ _ ∧ _ at hy
  obtain ⟨hx, hx₁, hx₂⟩ := hx
  obtain ⟨hy, hy₁, hy₂⟩ := hy
  have ht : 0 ≤ (t : ℝ) := t.property.1
  have ht' : 0 ≤ 1-(t : ℝ) := by linarith [t.property.2]
  have H := sqrt_mix t (px x) (px y) ht t.property.2 hx hy
  simp only [region, Set.mem_ofPred_eq, mix, px_point, py_point]
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ ≤ (c-1)*((1-(t : ℝ))*Real.sqrt (px x)+(t : ℝ)*Real.sqrt (px y)) :=
        mul_le_mul_of_nonpos_left H (by linarith)
      _ = (1-(t : ℝ))*((c-1)*Real.sqrt (px x))+(t : ℝ)*((c-1)*Real.sqrt (px y)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx₁ ht') (mul_le_mul_of_nonneg_left hy₁ ht)
  · calc
      _ ≤ (1-(t : ℝ))*((c+1)*Real.sqrt (px x))+(t : ℝ)*((c+1)*Real.sqrt (px y)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx₂ ht') (mul_le_mul_of_nonneg_left hy₂ ht)
      _ = (c+1)*((1-(t : ℝ))*Real.sqrt (px x)+(t : ℝ)*Real.sqrt (px y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (by linarith)

noncomputable def shift (c : ℝ) (p : Plane) : Plane :=
  point (px p) (py p+c*Real.sqrt (px p))

@[simp] lemma shift_x (c : ℝ) (p : Plane) : px (shift c p) = px p := rfl
@[simp] lemma shift_y (c : ℝ) (p : Plane) : py (shift c p) = py p+c*Real.sqrt (px p) := rfl

lemma shift_mem (c d : ℝ) {p : Plane} (hp : p ∈ region d) :
    shift c p ∈ region (d+c) := by
  obtain ⟨h₀,h₁,h₂⟩ := hp
  change _ ∧ _ ∧ _ at *
  simp only [shift_x, shift_y]
  exact ⟨h₀, by linarith, by linarith⟩

lemma shift_shift (c d : ℝ) (p : Plane) : shift c (shift d p) = shift (d+c) p := by
  unfold shift
  simp only [px_point, py_point]
  congr 1
  ring

lemma shift_zero (p : Plane) : shift 0 p = p := by
  simpa [shift] using point_eta p

lemma shift_cont (c : ℝ) : Continuous (shift c) := by
  unfold shift point px py
  fun_prop

noncomputable def shiftHomeo (c : ℝ) : region 0 ≃ₜ region c where
  toFun p := ⟨shift c p, by simpa only [zero_add] using shift_mem c 0 p.property⟩
  invFun p := ⟨shift (-c) p, by simpa only [add_neg_cancel] using shift_mem (-c) c p.property⟩
  left_inv p := Subtype.ext (by
    change shift (-c) (shift c p) = (p : Plane)
    rw [shift_shift, add_neg_cancel, shift_zero])
  right_inv p := Subtype.ext (by
    change shift c (shift (-c) p) = (p : Plane)
    rw [shift_shift, neg_add_cancel, shift_zero])
  continuous_toFun := ((shift_cont c).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((shift_cont (-c)).comp continuous_subtype_val).subtype_mk _

lemma coord_bounds (p q : Plane) :
    |px p-px q| ≤ dist p q ∧ |py p-py q| ≤ dist p q := by
  have H := plane_sq p q
  have hn := dist_nonneg (x := p) (y := q)
  constructor
  · have E := sq_abs (px p-px q)
    nlinarith [abs_nonneg (px p-px q), sq_nonneg (py p-py q)]
  · have E := sq_abs (py p-py q)
    nlinarith [abs_nonneg (py p-py q), sq_nonneg (px p-px q)]

lemma shift_dist (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (p q : region 0) :
    |dist (shiftHomeo c p) (shiftHomeo c q) - dist p q| ≤ 3*c := by
  change |dist (shift c p) (shift c q) - dist (p : Plane) (q : Plane)| ≤ 3*c
  obtain ⟨hp,hp₁,hp₂⟩ := p.property
  obtain ⟨hq,hq₁,hq₂⟩ := q.property
  let S := Real.sqrt (px p) + Real.sqrt (px q)
  let D := Real.sqrt (px p) - Real.sqrt (px q)
  let V := py p - py q
  let A := dist (shift c p) (shift c q)
  let B := dist (p : Plane) (q : Plane)
  change |A-B| ≤ 3*c
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hD : |D| ≤ S := by
    dsimp [D,S]
    apply abs_le.mpr
    constructor <;> linarith [Real.sqrt_nonneg (px p), Real.sqrt_nonneg (px q)]
  have hV : |V| ≤ S := by
    dsimp [V,S]
    apply abs_le.mpr
    constructor <;> linarith
  have hd : |D| *S = |px p-px q| := by
    rw [← abs_of_nonneg hS, ← abs_mul]
    congr 1
    dsimp [D,S]
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  have E : A^2-B^2 = (2*V+c*D)*(c*D) := by
    dsimp [A,B,V,D]
    rw [plane_sq, plane_sq]
    simp only [shift_x, shift_y]
    ring
  have hcx : |c*D| = c*|D| := by rw [abs_mul, abs_of_nonneg hc]
  have hAB : |A^2-B^2| ≤ 3*c * B := by
    calc
      _ = |2*V+c*D| *(c*|D|) := by rw [E, abs_mul, hcx]
      _ ≤ (2*|V|+c*|D|)*(c*|D|) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hcx] using abs_add_le (2*V) (c*D)
      _ ≤ (3*S)*(c*|D|) := by
        have h : c*|D| ≤ S := by
          calc
            _ ≤ 1*|D| := mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
            _ ≤ S := by simpa using hD
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 3*c*|px p-px q| := by rw [← hd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (coord_bounds p q).1 (by positivity)
  have ha : 0 ≤ A := dist_nonneg
  have hb : 0 ≤ B := dist_nonneg
  by_cases hn : A+B = 0
  · have h : A-B = 0 := by linarith
    rw [h, abs_zero]
    positivity
  · have hh : |A-B| *(A+B) ≤ (3*c)*(A+B) := by
      calc
        _ = |A^2-B^2| := by
          rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul]
          congr 1
          ring
        _ ≤ 3*c*B := hAB
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact le_of_mul_le_mul_right hh (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hn))

lemma plane_between (x y z : Plane) (h : dist x z + dist z y = dist x y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = mix t x y := by
  by_cases e : x = y
  · subst y
    have H : dist x z = 0 := by
      rw [dist_self, dist_comm z x] at h
      linarith
    exact ⟨0, le_rfl, zero_le_one, by simpa using (dist_eq_zero.mp H).symm⟩
  have H : 0 < dist x y := dist_pos.mpr e
  have Hn : 0 ≤ dist z y := dist_nonneg
  let t := dist x z / dist x y
  have ht : 0 ≤ t := div_nonneg dist_nonneg H.le
  have ht' : t ≤ 1 := (div_le_one H).2 (by linarith)
  have E₀ : dist z x = t * dist x y := by
    dsimp [t]
    rw [div_mul_cancel₀ _ H.ne', dist_comm]
  have E₁ : dist z y = (1-t) * dist x y := by
    rw [dist_comm x z, E₀] at h
    linarith
  refine ⟨t, ht, ht', dist_eq_zero.mp ?_⟩
  have E := mix_sq t x y z
  rw [E₀, E₁] at E
  have E' : dist z (mix t x y)^2 = 0 := by rw [E]; ring
  nlinarith

def axis : Set (region 0) := {p | py p = 0}

lemma axis_conv : GeodesicallyConvex axis := by
  intro x hx y hy z h
  change dist (x : Plane) z + dist (z : Plane) y = dist (x : Plane) y at h
  obtain ⟨t, _, _, E⟩ := plane_between x y z h
  change py (x : Plane) = 0 at hx
  change py (y : Plane) = 0 at hy
  change py (z : Plane) = 0
  simp [E, mix, hx, hy]

lemma mix_mem_conv (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (C : Set (region c))
    (hC : GeodesicallyConvex C) (v w : region c) (hv : v ∈ C) (hw : w ∈ C)
    (t : unitInterval) : (⟨mix t v w, region_mix c hc hc' t v w⟩ : region c) ∈ C := by
  apply hC v hv w hw
  change dist (v : Plane) (mix t v w) + dist (mix t v w) (w : Plane) = dist (v : Plane) w
  have E₀ := mix_dist 0 (t : ℝ) (v : Plane) w
  have E₁ := mix_dist (t : ℝ) 1 (v : Plane) w
  rw [mix_zero, zero_sub, abs_neg, abs_of_nonneg t.property.1] at E₀
  rw [mix_one, abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub] at E₁
  rw [E₀, E₁]
  ring

lemma axis_point (r : ℝ) (hr : 0 ≤ r) :
    point r 0 ∈ region 0 := by
  change 0 ≤ r ∧ (0-1)*Real.sqrt r ≤ 0 ∧ 0 ≤ (0+1)*Real.sqrt r
  exact ⟨hr, by linarith [Real.sqrt_nonneg r], by linarith [Real.sqrt_nonneg r]⟩

lemma coords_close {p q : Plane} (h : dist p q < 2) :
    px q-2 < px p ∧ px p < px q+2 ∧ py q-2 < py p ∧ py p < py q+2 := by
  obtain ⟨h₁,h₂⟩ := coord_bounds p q
  obtain ⟨h₁a,h₁b⟩ := abs_lt.mp (h₁.trans_lt h)
  obtain ⟨h₂a,h₂b⟩ := abs_lt.mp (h₂.trans_lt h)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma nearby_point {Z : Type} [MetricSpace Z] {s t : Set Z} {x : Z}
    (h : x ∈ s) (H : Metric.hausdorffEDist s t ≤ ENNReal.ofReal 1) :
    ∃ y ∈ t, dist x y < 2 := by
  have hh : Metric.infEDist x t ≤ Metric.hausdorffEDist s t :=
    Metric.infEDist_le_hausdorffEDist_of_mem h
  have H' : Metric.infEDist x t < ENNReal.ofReal 2 :=
    lt_of_le_of_lt (hh.trans H) (by norm_num)
  have ee : ∃ y ∈ t, edist x y < ENNReal.ofReal 2 := lt_biInf_iff.mp H'
  obtain ⟨y,hy,he⟩ := ee
  refine ⟨y,hy,?_⟩
  rw [edist_dist] at he
  by_contra hn
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hn))) he

lemma axis_far (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1)
    (C : Set (region c)) (hC : GeodesicallyConvex C)
    (H : Metric.hausdorffEDist (shiftHomeo c '' axis) C ≤ ENNReal.ofReal 1) : False := by
  let R : ℝ := 16/c
  have hR : 0 < R := div_pos (by norm_num) hc
  have hRc : c*R = 16 := by dsimp [R]; field_simp
  have hR' : 16 ≤ R := by nlinarith [mul_nonneg (sub_nonneg.mpr hc') hR.le]
  let p : region 0 := ⟨point 0 0, axis_point 0 le_rfl⟩
  let q : region 0 := ⟨point (4*R^2) 0, axis_point _ (by positivity)⟩
  have hp : shiftHomeo c p ∈ shiftHomeo c '' axis := ⟨p, rfl, rfl⟩
  have hq : shiftHomeo c q ∈ shiftHomeo c '' axis := ⟨q, rfl, rfl⟩
  obtain ⟨v,hv,hvd⟩ := nearby_point hp H
  obtain ⟨w,hw,hwd⟩ := nearby_point hq H
  change dist (shift c p) (v : Plane) < 2 at hvd
  change dist (shift c q) (w : Plane) < 2 at hwd
  have hvb := coords_close hvd
  have hwb := coords_close hwd
  have E : Real.sqrt (4*R^2) = 2*R := by
    rw [show 4*R^2 = (2*R)^2 by ring, Real.sqrt_sq (by positivity)]
  simp only [shift_x, shift_y, p, px_point, py_point, Real.sqrt_zero, mul_zero, add_zero] at hvb
  simp only [shift_x, shift_y, q, px_point, py_point, E, zero_add] at hwb
  let t : unitInterval := ⟨1/4, by constructor <;> norm_num⟩
  let m : region c := ⟨mix t v w, region_mix c hc.le hc' t v w⟩
  have hm : m ∈ C := mix_mem_conv c hc.le hc' C hC v w hv hw t
  rw [Metric.hausdorffEDist_comm] at H
  obtain ⟨k,⟨u,hu,rfl⟩,hkd⟩ := nearby_point hm H
  change dist (m : Plane) (shift c u) < 2 at hkd
  have hkb := coords_close hkd
  change py (u : Plane) = 0 at hu
  simp only [m, mix, px_point, py_point, shift_x, shift_y, hu, zero_add] at hkb
  have ht : (t : ℝ) = 1/4 := rfl
  rw [ht] at hkb
  obtain ⟨_,hvx,hvy,_⟩ := hvb
  obtain ⟨_,hwx,hwy,_⟩ := hwb
  obtain ⟨_,hkx,hky,_⟩ := hkb
  have hux : R^2-4 < px u := by linarith
  have huy : c*Real.sqrt (px u) < 12 := by nlinarith
  have hlow : (3*R/4)^2 ≤ px u := by
    nlinarith [sq_nonneg (R-16)]
  have hs : 3*R/4 ≤ Real.sqrt (px u) := by
    rw [← Real.sqrt_sq (show 0 ≤ 3*R/4 by positivity)]
    exact Real.sqrt_le_sqrt hlow
  have hh := mul_le_mul_of_nonneg_left hs hc.le
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389326.main) := by
  intro H
  obtain ⟨a,ha,H⟩ := H (region 0) (plane_cat _ (region_mix 0 le_rfl zero_le_one))
    axis axis_conv 1 zero_lt_one
  let c := min 1 (a/3)
  have hc : 0 < c := lt_min zero_lt_one (div_pos ha (by norm_num))
  have hc' : c ≤ 1 := min_le_left _ _
  have hca : 3*c ≤ a := by
    change 3*min 1 (a/3) ≤ a
    linarith [min_le_right 1 (a/3)]
  obtain ⟨C,hC,hD⟩ := H (region c) (plane_cat _ (region_mix c hc.le hc'))
    (shiftHomeo c) (fun p q => (shift_dist c hc.le hc' p q).trans hca)
  exact axis_far c hc hc' C hC hD
