import OMAStatements.S_mo_457256
import Mathlib.Tactic

namespace OMA.Mo457256
open OMA.S_mo_457256

variable {K : Type*} [Field K]

private def C (p q u r j v k s t X : K) : K :=
  t * X ^ 2 + (p * s ^ 2 + q * s * t + u * t ^ 2) * X +
    (r * s ^ 3 + j * s ^ 2 * t + v * s * t ^ 2 + k * t ^ 3)

private def A (p q r j a : K) : K :=
  r ^ 2 - p * q * r + p ^ 2 * (a + j)

private def B (p q u r v a : K) : K :=
  -2 * r * a + p * q * a - p * u * r + p ^ 2 * v

private def E (p q u r j v a : K) : K :=
  p * r * v + 2 * p * j * a + 2 * p * a ^ 2 - q * r * a - u * r ^ 2

private def W (p q u r j v s t X a : K) : K :=
  -2 * r * X + q * (p * X - r * s) - u * r * t + p * (2 * (a + j) * s + v * t)

private def F (p q u r j v k a : K) : K :=
  -4 * a ^ 3 + (q ^ 2 - 4 * p * u - 4 * j) * a ^ 2 -
    2 * (2 * p ^ 2 * k - p * q * v + 2 * p * u * j - q * u * r + 2 * r * v) * a +
    (p ^ 2 * v ^ 2 - 4 * p ^ 2 * j * k + 4 * p * q * r * k -
      2 * p * u * r * v + u ^ 2 * r ^ 2 - 4 * r ^ 2 * k)

private def I (p q u r j v a b : K) : K × K × K :=
  (p * b - B p q u r v a, 2 * A p q r j a, E p q u r j v a - r * b)

set_option maxHeartbeats 0 in
private theorem inverse_id (p q u r j v k a b : K) :
    let i := I p q u r j v a b
    C p q u r j v k i.1 i.2.1 i.2.2 =
      2 * A p q r j a ^ 2 * (b ^ 2 - F p q u r j v k a) ∧
    p * i.2.2 + r * i.1 = a * i.2.1 ∧
    W p q u r j v i.1 i.2.1 i.2.2 a = b * i.2.1 := by
  dsimp [I]
  constructor
  · unfold C A B E F
    ring
  constructor <;> simp only [A, B, E, W] <;> ring

private theorem forward_id (p q u r j v k s t X : K) (ht : t ≠ 0)
    (hc : C p q u r j v k s t X = 0) :
    let a := (p * X + r * s) / t
    W p q u r j v s t X a ^ 2 = F p q u r j v k a * t ^ 2 := by
  have he :
      W p q u r j v s t X ((p * X + r * s) / t) ^ 2 * t ^ 2 -
        F p q u r j v k ((p * X + r * s) / t) * t ^ 4 =
      4 * (X * p ^ 3 + j * p ^ 2 * t + p ^ 2 * r * s - p * q * r * t + r ^ 2 * t) *
        C p q u r j v k s t X := by
    unfold W F C
    field_simp
    ring
  dsimp
  apply mul_right_cancel₀ (pow_ne_zero 2 ht)
  rw [hc, mul_zero] at he
  linear_combination he

private theorem linear_id (p q u r j v s t X a : K)
    (ha : p * X + r * s = a * t) :
    p * W p q u r j v s t X a = 2 * A p q r j a * s + B p q u r v a * t ∧
    r * W p q u r j v s t X a + 2 * A p q r j a * X = E p q u r j v a * t := by
  constructor
  · unfold W A B
    linear_combination (-2 * r + p * q) * ha
  · unfold W A E
    linear_combination (-q * r + 2 * p * (a + j)) * ha

private theorem C_scale (p q u r j v k s t X c : K) :
    C p q u r j v k (c * s) (c * t) (c * X) = c ^ 3 * C p q u r j v k s t X := by
  unfold C
  ring

private theorem W_scale (p q u r j v s t X a c : K) :
    W p q u r j v (c * s) (c * t) (c * X) a = c * W p q u r j v s t X a := by
  unfold W
  ring

private theorem short_id (D : ConicDelPezzoData K) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (x y z : K) :
    4 * (z ^ 3 + gPoly D x y * z + hPoly D x y) =
      F (P0 D x y) (P1 D x y) (P2 D x y)
        (R0 D x y) (R1 D x y) (R2 D x y) (R3 D x y) (-z + a2Poly D x y / 3) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 ^ 2 by ring]
    exact pow_ne_zero 2 h2
  have h27 : (27 : K) ≠ 0 := by
    rw [show (27 : K) = 3 ^ 3 by ring]
    exact pow_ne_zero 3 h3
  unfold gPoly hPoly a2Poly a4Poly a6Poly F
  field_simp [h2, h3, h4, h27]
  ring

private def scale (c : K) (i : K × K × K) : K × K × K :=
  (c * i.1, c * i.2.1, c * i.2.2)

private theorem scaled_inverse (p q u r j v k a b c : K)
    (hb : b ^ 2 = F p q u r j v k a) :
    let i := scale c (I p q u r j v a b)
    C p q u r j v k i.1 i.2.1 i.2.2 = 0 ∧
    p * i.2.2 + r * i.1 = a * i.2.1 ∧
    W p q u r j v i.1 i.2.1 i.2.2 a = b * i.2.1 := by
  obtain ⟨hc, hl, hw⟩ := inverse_id p q u r j v k a b
  dsimp only [scale]
  refine ⟨?_, ?_, ?_⟩
  · rw [C_scale, hc, hb, sub_self, mul_zero, mul_zero]
  · linear_combination c * hl
  · rw [W_scale, hw]
    ring

private def J (p q u r j v s t X a : K) : K × K × K :=
  (-A p q r j a * s - B p q u r v a * t, A p q r j a * t,
    A p q r j a * X + r * W p q u r j v s t X a)

private theorem J_as_inverse (p q u r j v s t X a : K) (ht : t ≠ 0)
    (ha : p * X + r * s = a * t) (h2 : (2 : K) ≠ 0) :
    J p q u r j v s t X a =
      scale (t / 2) (I p q u r j v a (-(W p q u r j v s t X a / t))) := by
  obtain ⟨h₁, h₂⟩ := linear_id p q u r j v s t X a ha
  dsimp only [J, scale, I]
  apply Prod.ext
  · field_simp
    linear_combination h₁
  · apply Prod.ext
    · field_simp
      <;> ring
    · field_simp
      linear_combination h₂

private theorem J_twice (p q u r j v s t X a : K)
    (hw : let i := J p q u r j v s t X a
          W p q u r j v i.1 i.2.1 i.2.2 a =
            -(W p q u r j v s t X a / t) * i.2.1)
    (ht : t ≠ 0) :
    let i := J p q u r j v s t X a
    J p q u r j v i.1 i.2.1 i.2.2 a =
      (A p q r j a ^ 2 * s, A p q r j a ^ 2 * t, A p q r j a ^ 2 * X) := by
  dsimp only [J] at hw ⊢
  rw [hw]
  apply Prod.ext
  · ring
  · apply Prod.ext
    · ring
    · field_simp
      ring

private theorem coordinates (D : ConicDelPezzoData K) (h2 : (2 : K) ≠ 0)
    (x y s t X a b : K) (ht : t ≠ 0)
    (hl : P0 D x y * X + R0 D x y * s = a * t)
    (hw : wNum D s t X x y a = b * t) :
    zSec D s t X x y = -a + a2Poly D x y / 3 ∧ wSec D s t X x y = b / 2 := by
  have ha : z0Sec D s t X x y = a := (div_eq_iff ht).2 hl
  unfold zSec wSec
  rw [ha, hw]
  constructor
  · rfl
  · field_simp

private theorem scale_forms (D : ConicDelPezzoData K) (x y c : K) :
    P0 D (c * x) (c * y) = c * P0 D x y ∧
    P1 D (c * x) (c * y) = c * P1 D x y ∧
    P2 D (c * x) (c * y) = c * P2 D x y ∧
    R0 D (c * x) (c * y) = c ^ 2 * R0 D x y ∧
    R1 D (c * x) (c * y) = c ^ 2 * R1 D x y ∧
    R2 D (c * x) (c * y) = c ^ 2 * R2 D x y ∧
    R3 D (c * x) (c * y) = c ^ 2 * R3 D x y := by
  simp only [P0, P1, P2, R0, R1, R2, R3]
  repeat' constructor
  all_goals ring

private theorem scale_coeffs (D : ConicDelPezzoData K) (x y c : K) :
    a2Poly D (c * x) (c * y) = c ^ 2 * a2Poly D x y ∧
    a4Poly D (c * x) (c * y) = c ^ 4 * a4Poly D x y ∧
    a6Poly D (c * x) (c * y) = c ^ 6 * a6Poly D x y := by
  obtain ⟨hp, hq, hu, hr, hj, hv, hk⟩ := scale_forms D x y c
  simp only [a2Poly, a4Poly, a6Poly, hp, hq, hu, hr, hj, hv, hk]
  repeat' constructor
  all_goals ring

private theorem hom_eq (D : ConicDelPezzoData K) (s t X x y l m : K)
    (hl : l ≠ 0) :
    conicEq D (l * s) (l * t) (m * X) (l⁻¹ * m * x) (l⁻¹ * m * y) =
      l * m ^ 2 * conicEq D s t X x y := by
  obtain ⟨hp, hq, hu, hr, hj, hv, hk⟩ := scale_forms D x y (l⁻¹ * m)
  simp only [conicEq, hp, hq, hu, hr, hj, hv, hk]
  simp only [← div_eq_inv_mul]
  field_simp

private theorem hom_sections (D : ConicDelPezzoData K) (s t X x y l m : K)
    (hl : l ≠ 0) (ht : t ≠ 0) :
    zSec D (l * s) (l * t) (m * X) (l⁻¹ * m * x) (l⁻¹ * m * y) =
      (l⁻¹ * m) ^ 2 * zSec D s t X x y ∧
    wSec D (l * s) (l * t) (m * X) (l⁻¹ * m * x) (l⁻¹ * m * y) =
      (l⁻¹ * m) ^ 3 * wSec D s t X x y := by
  obtain ⟨hp, hq, hu, hr, hj, hv, _⟩ := scale_forms D x y (l⁻¹ * m)
  obtain ⟨ha, _, _⟩ := scale_coeffs D x y (l⁻¹ * m)
  have hz : z0Sec D (l * s) (l * t) (m * X) (l⁻¹ * m * x) (l⁻¹ * m * y) =
      (l⁻¹ * m) ^ 2 * z0Sec D s t X x y := by
    simp only [z0Sec, hp, hr]
    simp only [← div_eq_inv_mul]
    field_simp
  constructor
  · simp only [zSec, hz, ha]
    ring
  · simp only [wSec, wNum, hz, hp, hq, hu, hr, hj, hv]
    simp only [← div_eq_inv_mul]
    field_simp

private theorem hom_short (D : ConicDelPezzoData K) (x y c : K) :
    gPoly D (c * x) (c * y) = c ^ 4 * gPoly D x y ∧
    hPoly D (c * x) (c * y) = c ^ 6 * hPoly D x y := by
  obtain ⟨h2, h4, h6⟩ := scale_coeffs D x y c
  simp only [gPoly, hPoly, h2, h4, h6]
  constructor <;> ring

private theorem on_conic (D : ConicDelPezzoData K) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (s t X x y : K) (ht : t ≠ 0)
    (hc : conicEq D s t X x y = 0) :
    wSec D s t X x y ^ 2 =
      zSec D s t X x y ^ 3 + gPoly D x y * zSec D s t X x y + hPoly D x y := by
  let a := z0Sec D s t X x y
  let Z := zSec D s t X x y
  have ha : -Z + a2Poly D x y / 3 = a := by
    dsimp [Z, zSec, a]
    ring
  have hf := short_id D h2 h3 x y Z
  rw [ha] at hf
  have hw : wNum D s t X x y a ^ 2 =
      F (P0 D x y) (P1 D x y) (P2 D x y)
        (R0 D x y) (R1 D x y) (R2 D x y) (R3 D x y) a * t ^ 2 :=
    forward_id _ _ _ _ _ _ _ _ _ _ ht hc
  change (wNum D s t X x y a / (2 * t)) ^ 2 =
    Z ^ 3 + gPoly D x y * Z + hPoly D x y
  rw [div_pow, hw, ← hf]
  field_simp
  ring

private theorem on_sextic (D : ConicDelPezzoData K) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (x y z w : K)
    (hw : w ^ 2 = z ^ 3 + gPoly D x y * z + hPoly D x y) :
    let i := invMap D x y z w
    conicEq D i.1 i.2.1 i.2.2 x y = 0 ∧
      (i.2.1 ≠ 0 → zSec D i.1 i.2.1 i.2.2 x y = z ∧ wSec D i.1 i.2.1 i.2.2 x y = w) := by
  let p := P0 D x y
  let q := P1 D x y
  let u := P2 D x y
  let r := R0 D x y
  let j := R1 D x y
  let v := R2 D x y
  let k := R3 D x y
  let a := -z + a2Poly D x y / 3
  let i := I p q u r j v a (2 * w)
  have hf : (2 * w) ^ 2 = F p q u r j v k a := by
    linear_combination 4 * hw + short_id D h2 h3 x y z
  have hi := inverse_id p q u r j v k a (2 * w)
  change C p q u r j v k i.1 i.2.1 i.2.2 =
      2 * A p q r j a ^ 2 * ((2 * w) ^ 2 - F p q u r j v k a) ∧
    p * i.2.2 + r * i.1 = a * i.2.1 ∧ W p q u r j v i.1 i.2.1 i.2.2 a = (2 * w) * i.2.1 at hi
  obtain ⟨hc, hl, hW⟩ := hi
  rw [hf, sub_self, mul_zero] at hc
  change conicEq D i.1 i.2.1 i.2.2 x y = 0 ∧
    (i.2.1 ≠ 0 → zSec D i.1 i.2.1 i.2.2 x y = z ∧ wSec D i.1 i.2.1 i.2.2 x y = w)
  refine ⟨hc, fun ht => ?_⟩
  obtain ⟨hz, hws⟩ := coordinates D h2 x y i.1 i.2.1 i.2.2 a (2 * w) ht hl hW
  constructor
  · rw [hz]
    dsimp [a]
    ring
  · rw [hws]
    field_simp

private theorem bertini (D : ConicDelPezzoData K) (h2 : (2 : K) ≠ 0)
    (s t X x y : K) (ht : t ≠ 0) (hc : conicEq D s t X x y = 0) :
    let α := alphaCoeff D x y (z0Sec D s t X x y)
    α ≠ 0 →
    let i := bertiniMap D s t X x y
    let ii := bertiniMap D i.1 i.2.1 i.2.2 x y
    conicEq D i.1 i.2.1 i.2.2 x y = 0 ∧
    zSec D i.1 i.2.1 i.2.2 x y = zSec D s t X x y ∧
    wSec D i.1 i.2.1 i.2.2 x y = -wSec D s t X x y ∧
    ii = (α ^ 2 * s, α ^ 2 * t, α ^ 2 * X) := by
  let p := P0 D x y
  let q := P1 D x y
  let u := P2 D x y
  let r := R0 D x y
  let j := R1 D x y
  let v := R2 D x y
  let k := R3 D x y
  let a := z0Sec D s t X x y
  let α := A p q r j a
  let i := J p q u r j v s t X a
  let b := -(W p q u r j v s t X a / t)
  change α ≠ 0 → _
  intro hα
  have hti : i.2.1 ≠ 0 := mul_ne_zero hα ht
  have hlin : p * X + r * s = a * t := (eq_div_iff ht).mp rfl |>.symm
  have hj : i = scale (t / 2) (I p q u r j v a b) :=
    J_as_inverse p q u r j v s t X a ht hlin h2
  have hf : W p q u r j v s t X a ^ 2 = F p q u r j v k a * t ^ 2 :=
    forward_id p q u r j v k s t X ht hc
  have hb : b ^ 2 = F p q u r j v k a := by
    dsimp only [b]
    rw [neg_sq, div_pow, hf, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht)]
  have hi : C p q u r j v k i.1 i.2.1 i.2.2 = 0 ∧
      p * i.2.2 + r * i.1 = a * i.2.1 ∧ W p q u r j v i.1 i.2.1 i.2.2 a = b * i.2.1 := by
    rw [hj]
    exact scaled_inverse p q u r j v k a b (t / 2) hb
  obtain ⟨hci, hli, hwi⟩ := hi
  have hzi : z0Sec D i.1 i.2.1 i.2.2 x y = a := (div_eq_iff hti).2 hli
  obtain ⟨hzi', hwi'⟩ := coordinates D h2 x y i.1 i.2.1 i.2.2 a b hti hli hwi
  change conicEq D i.1 i.2.1 i.2.2 x y = 0 ∧
    zSec D i.1 i.2.1 i.2.2 x y = zSec D s t X x y ∧
    wSec D i.1 i.2.1 i.2.2 x y = -wSec D s t X x y ∧
    J p q u r j v i.1 i.2.1 i.2.2 (z0Sec D i.1 i.2.1 i.2.2 x y) =
      (α ^ 2 * s, α ^ 2 * t, α ^ 2 * X)
  refine ⟨hci, hzi', ?_, ?_⟩
  · rw [hwi']
    change -(W p q u r j v s t X a / t) / 2 = -(W p q u r j v s t X a / (2 * t))
    field_simp
  · rw [hzi]
    exact J_twice p q u r j v s t X a hwi ht

end OMA.Mo457256

open OMA.S_mo_457256 OMA.Mo457256

theorem OMA.solution : type_of% @OMA.S_mo_457256.main := by
  intro K _ h2 h3 D
  refine ⟨⟨hom_eq D, ?_⟩, ⟨hom_sections D, hom_short D, on_conic D h2 h3⟩,
    on_sextic D h2 h3, bertini D h2⟩
  intro s t X hX
  have h : conicEq D s t X 0 0 = t * X ^ 2 := by
    simp [conicEq, P0, P1, P2, R0, R1, R2, R3]
  rw [h]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hX), fun h => by simp [h]⟩
