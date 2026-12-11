import OMAStatements.S_mo_138244
import Mathlib.Tactic
namespace BolzaHelper
open OMA.S_mo_138244

private def mat (a b c d e f g h j : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => a
  | 0, 1 => b
  | 0, 2 => c
  | 1, 0 => d
  | 1, 1 => e
  | 1, 2 => f
  | 2, 0 => g
  | 2, 1 => h
  | _, _ => j

private def boost (q s e : ℝ) (k : Fin 4) : Fin 3 → Fin 3 → ℝ :=
  let c := 5 + 4 * q
  let a := 3 + 2 * q
  let b := 2 + 2 * q
  let u := e * 2 * (1 + q) * s
  let v := e * (2 + q) * s
  match k with
  | 0 => mat c 0 u 0 1 0 u 0 c
  | 1 => mat a b v b a v v v c
  | 2 => mat 1 0 0 0 c u 0 u c
  | _ => mat a (-b) (-v) (-b) a v (-v) v c

set_option maxHeartbeats 800000 in
private lemma gen_eq {q s : ℝ} (hq : q ^ 2 = 2) (k : Fin 4) :
    bolzaGen q s k = boost q s 1 k := by
  funext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [bolzaGen, boost, mat, mat3Mul, bolzaT, rot45, rot45Inv] <;> ring_nf <;> grind only

set_option maxHeartbeats 800000 in
private lemma genInv_eq {q s : ℝ} (hq : q ^ 2 = 2) (k : Fin 4) :
    bolzaGenInv q s k = boost q s (-1) k := by
  funext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [bolzaGenInv, boost, mat, mat3Mul, bolzaTInv, rot45, rot45Inv] <;> ring_nf <;> grind only

set_option maxHeartbeats 800000 in
private lemma boost_mink {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q)
    (k : Fin 4) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (boost q s 1 k) u) (mat3Vec (boost q s 1 k) v) = minkInner u v := by
  fin_cases k <;> simp [boost, mat, minkInner, mat3Vec] <;> ring_nf <;> grind only

set_option maxHeartbeats 800000 in
private lemma boost_inv {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q)
    (k : Fin 4) :
    mat3Mul (boost q s 1 k) (boost q s (-1) k) = mat3Id ∧
    mat3Mul (boost q s (-1) k) (boost q s 1 k) = mat3Id := by
  constructor <;> funext i j
  all_goals
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [boost, mat, mat3Mul, mat3Id] <;> ring_nf <;> grind only

set_option maxHeartbeats 800000 in
private lemma left_symm {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    let L := mat3Mul (boost q s 1 0) (mat3Mul (boost q s (-1) 1)
      (mat3Mul (boost q s 1 2) (boost q s (-1) 3)))
    ∀ i j, L i j = L j i := by
  dsimp only
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, mat, mat3Mul] <;> ring_nf <;> grind only

private def transpose (A : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => A j i

private lemma mul_assoc3 (A B C : Fin 3 → Fin 3 → ℝ) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  funext i j
  simp only [mat3Mul]
  ring

private lemma id_mul3 (A : Fin 3 → Fin 3 → ℝ) : mat3Mul mat3Id A = A := by
  funext i j
  fin_cases i <;> simp [mat3Mul, mat3Id]

private lemma transpose_mul (A B : Fin 3 → Fin 3 → ℝ) :
    transpose (mat3Mul A B) = mat3Mul (transpose B) (transpose A) := by
  funext i j
  simp only [transpose, mat3Mul]
  ring

private lemma transpose_boost (q s e : ℝ) (k : Fin 4) :
    transpose (boost q s e k) = boost q s e k := by
  funext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

private lemma surface_word {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    let a := bolzaGen q s 0
    let b := bolzaGenInv q s 1
    let c := bolzaGen q s 2
    let d := bolzaGenInv q s 3
    let A := bolzaGenInv q s 0
    let B := bolzaGen q s 1
    let C := bolzaGenInv q s 2
    let D := bolzaGen q s 3
    mat3Mul a (mat3Mul b (mat3Mul c (mat3Mul d
      (mat3Mul A (mat3Mul B (mat3Mul C D)))))) = mat3Id := by
  simp only [gen_eq hq, genInv_eq hq]
  let a := boost q s 1 0
  let b := boost q s (-1) 1
  let c := boost q s 1 2
  let d := boost q s (-1) 3
  let A := boost q s (-1) 0
  let B := boost q s 1 1
  let C := boost q s (-1) 2
  let D := boost q s 1 3
  let L := mat3Mul a (mat3Mul b (mat3Mul c d))
  let R := mat3Mul A (mat3Mul B (mat3Mul C D))
  have hsym : L = transpose L := by
    funext i j
    exact left_symm hq hs i j
  have ha : mat3Mul a A = mat3Id := (boost_inv hq hs 0).1
  have hb : mat3Mul b B = mat3Id := (boost_inv hq hs 1).2
  have hc : mat3Mul c C = mat3Id := (boost_inv hq hs 2).1
  have hd : mat3Mul d D = mat3Id := (boost_inv hq hs 3).2
  change mat3Mul a (mat3Mul b (mat3Mul c (mat3Mul d R))) = mat3Id
  calc
    _ = mat3Mul L R := by simp only [L, mul_assoc3]
    _ = mat3Mul (mat3Mul d (mat3Mul c (mat3Mul b a))) R := by
      rw [hsym]
      simp only [L, a, b, c, d, transpose_mul, transpose_boost, mul_assoc3]
    _ = mat3Id := by
      simp only [R, mul_assoc3]
      rw [← mul_assoc3 a A, ha, id_mul3, ← mul_assoc3 b B, hb, id_mul3,
        ← mul_assoc3 c C, hc, id_mul3, hd]

private lemma abs_sum_max (x y : ℝ) :
    |x| + |y| = max |x + y| |y - x| := by
  have ha := abs_add_le x y
  have hb : |y - x| ≤ |x| + |y| := by
    simpa [sub_eq_add_neg, add_comm] using abs_add_le y (-x)
  apply le_antisymm _ (max_le ha hb)
  all_goals
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · simpa only [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy),
        neg_add] using le_max_left |x + y| |y - x|
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, le_max_iff]
      exact Or.inr (by rw [abs_of_nonneg (sub_nonneg.mpr (hx.trans hy))]; ring_nf; linarith)
    · rw [abs_of_nonneg hx, abs_of_nonpos hy, le_max_iff]
      exact Or.inr (by rw [abs_of_nonpos (sub_nonpos.mpr (hy.trans hx))]; ring_nf; linarith)
    · simpa only [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
        using le_max_left |x + y| |y - x|

private lemma slab {a x t : ℝ} (ha : 0 < a) :
    (t ≤ (1 + 4 * a) * t - a * x ∧ t ≤ (1 + 4 * a) * t + a * x) ↔
      |x| ≤ 4 * t := by
  rw [abs_le]
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · have h : a * (-(4 * t)) ≤ a * x := by linarith only [hr]
      exact le_of_mul_le_mul_left h ha
    · have h : a * x ≤ a * (4 * t) := by linarith only [hl]
      exact le_of_mul_le_mul_left h ha
  · rintro ⟨hl, hr⟩
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hr ha.le],
      by linarith only [mul_le_mul_of_nonneg_left hl ha.le]⟩

private def edge (q s : ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ
  | 0 => 2 * s * p 0
  | 1 => q * s * (p 0 + p 1)
  | 2 => 2 * s * p 1
  | _ => q * s * (p 1 - p 0)

private lemma origin_inner (p : Fin 3 → ℝ) : -minkInner p bolzaOrigin = p 2 := by
  simp [minkInner, bolzaOrigin]

private lemma domain {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs0 : 0 < s)
    (p : Fin 3 → ℝ) :
    inDirichlet q s p ↔ s * |p 0| ≤ 2 * p 2 ∧ s * |p 1| ≤ 2 * p 2 ∧
      s * |p 0| + s * |p 1| ≤ 2 * q * p 2 := by
  have hplus (k : Fin 4) :
      -minkInner p (mat3Vec (bolzaGen q s k) bolzaOrigin) =
        (1 + 4 * (1 + q)) * p 2 - (1 + q) * edge q s p k := by
    rw [gen_eq hq]
    fin_cases k <;> simp [boost, mat, edge, minkInner, mat3Vec, bolzaOrigin] <;> ring_nf <;> grind only
  have hminus (k : Fin 4) :
      -minkInner p (mat3Vec (bolzaGenInv q s k) bolzaOrigin) =
        (1 + 4 * (1 + q)) * p 2 + (1 + q) * edge q s p k := by
    rw [genInv_eq hq]
    fin_cases k <;> simp [boost, mat, edge, minkInner, mat3Vec, bolzaOrigin] <;> ring_nf <;> grind only
  have hslab : inDirichlet q s p ↔ ∀ k, |edge q s p k| ≤ 4 * p 2 := by
    unfold inDirichlet
    simp only [origin_inner, hplus, hminus, slab (show 0 < 1 + q by linarith)]
  have hs2 : 0 < 2 * s := by positivity
  have hqs : 0 < q * s := mul_pos hq0 hs0
  have axes (x : ℝ) : |2 * s * x| ≤ 4 * p 2 ↔ s * |x| ≤ 2 * p 2 := by
    rw [abs_mul, abs_of_pos hs2]
    constructor <;> intro h <;> linarith only [h]
  have diag : (|q * s * (p 0 + p 1)| ≤ 4 * p 2 ∧
       |q * s * (p 1 - p 0)| ≤ 4 * p 2) ↔
        s * |p 0| + s * |p 1| ≤ 2 * q * p 2 := by
    rw [abs_mul (q * s) (p 0 + p 1), abs_mul (q * s) (p 1 - p 0),
      abs_of_pos hqs, ← max_le_iff,
      ← mul_max_of_nonneg _ _ hqs.le, ← abs_sum_max, mul_add]
    have heq : q * (2 * q * p 2) = 4 * p 2 := by
      linear_combination 2 * p 2 * hq
    rw [← heq, mul_assoc q s, mul_assoc q s, ← mul_add, mul_le_mul_iff_of_pos_left hq0]
  rw [hslab]
  constructor
  · intro h
    exact ⟨(axes _).mp (h 0), (axes _).mp (h 2), diag.mp ⟨h 1, h 3⟩⟩
  · rintro ⟨hx, hy, hxy⟩ k
    have d := diag.mpr hxy
    fin_cases k
    · exact (axes _).mpr hx
    · exact d.1
    · exact (axes _).mpr hy
    · exact d.2

private lemma squared_corner {x y a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hya : y ≤ a)
    (hxy : x + y ≤ a + b) (hb : 0 < b) (hba : b < a) :
    x ^ 2 + y ^ 2 ≤ a ^ 2 + b ^ 2 ∧
      (x ^ 2 + y ^ 2 = a ^ 2 + b ^ 2 ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  have side {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hua : u ≤ a) (hva : v ≤ a)
      (huv : u + v ≤ a + b) (hvu : v ≤ u) :
      u ^ 2 + v ^ 2 ≤ a ^ 2 + b ^ 2 ∧
        (u ^ 2 + v ^ 2 = a ^ 2 + b ^ 2 → u = a ∧ v = b) := by
    by_cases hub : b ≤ u
    · have h₁ : 0 ≤ a + b - u - v := by linarith
      have h₂ : 0 < a + b - u + v := by linarith
      have h₃ : 0 ≤ 2 * (a - u) := by linarith
      have h₄ : 0 ≤ u - b := sub_nonneg.mpr hub
      have h₅ := mul_nonneg h₁ h₂.le
      have h₆ := mul_nonneg h₃ h₄
      have hid : a ^ 2 + b ^ 2 - (u ^ 2 + v ^ 2) =
          (a + b - u - v) * (a + b - u + v) + 2 * (a - u) * (u - b) := by ring
      refine ⟨by linarith only [hid, h₅, h₆], ?_⟩
      intro heq
      have e₁ : (a + b - u - v) * (a + b - u + v) = 0 := by
        linarith only [hid, h₆, h₅, heq]
      have e₂ : 2 * (a - u) * (u - b) = 0 := by
        linarith only [hid, h₆, h₅, heq]
      have e₃ := (mul_eq_zero.mp e₁).resolve_right h₂.ne'
      rcases mul_eq_zero.mp e₂ with e | e
      · exact ⟨by linarith, by linarith⟩
      · exfalso
        linarith only [e, e₃, hvu, hba]
    · have hu' := (sq_lt_sq₀ hu hb.le).mpr (lt_of_not_ge hub)
      have hv' := (sq_le_sq₀ hv (hu.trans hua)).mpr hva
      refine ⟨by linarith only [hu', hv'], ?_⟩
      intro he
      linarith only [hu', hv', he]
  have hforward : x ^ 2 + y ^ 2 ≤ a ^ 2 + b ^ 2 ∧
      (x ^ 2 + y ^ 2 = a ^ 2 + b ^ 2 → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    rcases le_total y x with h | h
    · have hh := side hx hy hxa hya hxy h
      exact ⟨hh.1, fun he => Or.inl (hh.2 he)⟩
    · have hh := side hy hx hya hxa (by linarith only [hxy]) h
      rw [add_comm (y ^ 2) (x ^ 2)] at hh
      exact ⟨hh.1, fun he => Or.inr (hh.2 he).symm⟩
  refine ⟨hforward.1, hforward.2, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private lemma vertex_scales {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    s * ((1 + q) * s) = 2 * (3 + 2 * q) ∧
    s * s = 2 * (q - 1) * (3 + 2 * q) := by
  constructor <;> ring_nf <;> grind only

private lemma vertex_mem {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hs0 : 0 < s) (p : Fin 3 → ℝ)
    (hp : isBolzaVertex q s p) : onH2 p ∧ inDirichlet q s p := by
  rcases hp with ⟨ht, hv⟩
  have he := vertex_scales hq hs
  have hsmall : s * s ≤ 2 * p 2 := by rw [ht]; nlinarith only [hs, hq0]
  have hlarge : s * ((1 + q) * s) = 2 * p 2 := ht ▸ he.1
  have hsum : s * ((1 + q) * s) + s * s = 2 * q * p 2 := by
    rw [ht, he.1, he.2]
    ring
  have hunit : ((1 + q) * s) ^ 2 + s ^ 2 - (3 + 2 * q) ^ 2 = -1 := by
    ring_nf
    grind only
  constructor
  · refine ⟨?_, by rw [ht]; positivity⟩
    rcases hv with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp only [minkInner, ← sq, ← sq_abs (p 0), ← sq_abs (p 1), hx, hy, ht]
    · exact hunit
    · simpa only [add_comm (s ^ 2)] using hunit
  · apply (domain hq hq0 hs0 p).mpr
    rcases hv with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
    · exact ⟨hlarge.le, hsmall, hsum.le⟩
    · exact ⟨hsmall, hlarge.le, (add_comm _ _).le.trans hsum.le⟩

private lemma radius {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hs0 : 0 < s) (p : Fin 3 → ℝ)
    (hp : onH2 p) (hd : inDirichlet q s p) :
    -minkInner p bolzaOrigin ≤ 3 + 2 * q ∧
      (-minkInner p bolzaOrigin = 3 + 2 * q ↔ isBolzaVertex q s p) := by
  rw [origin_inner]
  obtain ⟨hx, hy, hxy⟩ := (domain hq hq0 hs0 p).mp hd
  let x := s * |p 0|
  let y := s * |p 1|
  let a := 2 * p 2
  let b := 2 * (q - 1) * p 2
  have ht := hp.2
  have hq1 : 1 < q := (sq_lt_sq₀ (by norm_num) hq0.le).mp (by rw [hq]; norm_num)
  have hq2 : q < 2 := (sq_lt_sq₀ hq0.le (by norm_num)).mp (by rw [hq]; norm_num)
  have hb : 0 < b := mul_pos (mul_pos (by norm_num) (sub_pos.mpr hq1)) ht
  have hba : b < a := by
    dsimp [a, b]
    nlinarith only [mul_pos (sub_pos.mpr hq2) ht]
  have hsum : x + y ≤ a + b := by
    dsimp [x, y, a, b]
    linarith only [hxy]
  have hc := squared_corner (mul_nonneg hs0.le (abs_nonneg (p 0)))
    (mul_nonneg hs0.le (abs_nonneg (p 1))) hx hy hsum hb hba
  have hnorm : p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2 - 1 := by
    have h := hp.1
    simp only [minkInner, ← sq] at h
    linarith only [h]
  have hxsq : x ^ 2 + y ^ 2 = (2 + 2 * q) * (p 2 ^ 2 - 1) := by
    calc
      _ = s ^ 2 * (|p 0| ^ 2 + |p 1| ^ 2) := by dsimp [x, y]; ring
      _ = _ := by rw [sq_abs, sq_abs, hs, hnorm]
  have hfactor : (5 * q + 7) * (a ^ 2 + b ^ 2 - (x ^ 2 + y ^ 2)) =
      2 * ((3 + 2 * q) ^ 2 - p 2 ^ 2) := by
    rw [hxsq]
    dsimp [a, b]
    ring_nf
    grind only
  have hpos : 0 < 5 * q + 7 := by positivity
  have hprod := mul_nonneg hpos.le (sub_nonneg.mpr hc.1)
  have hsqle : p 2 ^ 2 ≤ (3 + 2 * q) ^ 2 := by linarith only [hprod, hfactor]
  refine ⟨(sq_le_sq₀ ht.le (by positivity)).mp hsqle, ⟨?_, fun hv => hv.1⟩⟩
  intro heq
  have hzero : (5 * q + 7) * (a ^ 2 + b ^ 2 - (x ^ 2 + y ^ 2)) = 0 := by
    rw [hfactor, heq, sub_self, mul_zero]
  have hcorner := hc.2.mp (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hpos.ne')).symm
  have hA : a = s * ((1 + q) * s) := by dsimp [a]; rw [heq, (vertex_scales hq hs).1]
  have hB : b = s * s := by dsimp [b]; rw [heq, (vertex_scales hq hs).2]
  refine ⟨heq, ?_⟩
  rcases hcorner with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨mul_left_cancel₀ hs0.ne' (h₁.trans hA), mul_left_cancel₀ hs0.ne' (h₂.trans hB)⟩
  · exact Or.inr ⟨mul_left_cancel₀ hs0.ne' (h₁.trans hB), mul_left_cancel₀ hs0.ne' (h₂.trans hA)⟩

private lemma vertex_images {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hs0 : 0 < s) :
    isBolzaVertex q s (bolzaV0 q s) ∧
    isBolzaVertex q s (mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s)) ∧
    isBolzaVertex q s (mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s)) := by
  have h0 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) =
      ![-((1 + q) * s), s, 3 + 2 * q] := by
    rw [genInv_eq hq]
    funext i
    fin_cases i <;> simp [boost, mat, mat3Vec, bolzaV0] <;> ring_nf <;> grind only
  have h1 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) =
      ![-s, -((1 + q) * s), 3 + 2 * q] := by
    rw [genInv_eq hq]
    funext i
    fin_cases i <;> simp [boost, mat, mat3Vec, bolzaV0] <;> ring_nf <;> grind only
  have hlarge : 0 < (1 + q) * s := by positivity
  rw [h0, h1]
  simp [isBolzaVertex, bolzaV0, abs_of_pos hs0, abs_of_pos hlarge]

private lemma midpoints {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hs0 : 0 < s) :
    onH2 (bolzaM0 q s) ∧ inDirichlet q s (bolzaM0 q s) ∧
    onH2 (bolzaM2 q s) ∧ inDirichlet q s (bolzaM2 q s) ∧
    -minkInner (bolzaM0 q s) bolzaOrigin = 1 + q ∧
    -minkInner (bolzaM2 q s) bolzaOrigin = 1 + q ∧
    -minkInner (bolzaM0 q s) (bolzaM2 q s) = 3 + 2 * q ∧
    -minkInner (bolzaM0 q s) (bolzaM2 q s) = -minkInner bolzaOrigin (bolzaV0 q s) := by
  have hp : 0 < 1 + q := by positivity
  have hunit : s * s - (1 + q) * (1 + q) = -1 := by
    linear_combination hs - hq
  have ha : s * s = 2 * (1 + q) := by linear_combination hs
  have hb : s * s ≤ 2 * q * (1 + q) := by
    rw [ha]
    nlinarith only [hq]
  have hc : (1 + q) * (1 + q) = 3 + 2 * q := by linear_combination hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa [minkInner, bolzaM0] using hunit, hp⟩
  · rw [domain hq hq0 hs0]
    simp [bolzaM0, abs_of_pos hs0, ha.le, hb, hp.le]
  · exact ⟨by simpa [minkInner, bolzaM2] using hunit, hp⟩
  · rw [domain hq hq0 hs0]
    simp [bolzaM2, abs_of_pos hs0, ha.le, hb, hp.le]
  · exact origin_inner _
  · exact origin_inner _
  · simpa [minkInner, bolzaM0, bolzaM2] using hc
  · simpa [minkInner, bolzaM0, bolzaM2, bolzaOrigin, bolzaV0] using hc

end BolzaHelper

open OMA.S_mo_138244 BolzaHelper

theorem OMA.solution : type_of% @OMA.S_mo_138244.main := by
  intro q s hq hq0 hs hs0
  refine ⟨⟨?_, ?_, surface_word hq hs⟩,
    ⟨vertex_mem hq hq0 hs hs0, vertex_images hq hq0 hs hs0⟩,
    radius hq hq0 hs hs0, midpoints hq hq0 hs hs0⟩
  · intro k u v
    rw [gen_eq hq]
    exact boost_mink hq hs k u v
  · intro k
    rw [gen_eq hq, genInv_eq hq]
    exact boost_inv hq hs k
