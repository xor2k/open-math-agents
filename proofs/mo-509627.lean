import OMAStatements.S_mo_509627
import Mathlib

namespace OMA.Mo509627

open OMA.S_mo_509627

private theorem eqCoords {K : Type*} {u v : CubicAlg K}
    (h0 : u.a0 = v.a0) (h1 : u.a1 = v.a1) (h2 : u.a2 = v.a2) : u = v := by
  cases u
  cases v
  cases h0
  cases h1
  cases h2
  rfl

variable {K : Type*} [Field K] {x y : K}

private theorem four_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  simpa only [show (4 : K) = 2 * 2 by ring] using mul_ne_zero h2 h2

private theorem sigma_mul (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u v : CubicAlg K) :
    algSigma x y (algMul x y u v) =
      algMul x y (algSigma x y u) (algSigma x y v) := by
  have h4 := four_ne_zero h2
  apply eqCoords <;>
    dsimp [algSigma, algMul, normForm] <;>
    field_simp [h2, h4, hy] <;> ring

private theorem sigma_cube (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y (algSigma x y (algSigma x y u)) = u := by
  have h4 := four_ne_zero h2
  apply eqCoords <;> dsimp [algSigma, normForm] <;>
    field_simp [h2, h4, hy] <;> ring

private theorem sigma_scalar (c : K) : algSigma x y (algScalar c) = algScalar c := by
  apply eqCoords <;> simp [algSigma, algScalar]

private theorem trace_gen (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algTrace x y algGen = algScalar 0 := by
  have h4 := four_ne_zero h2
  apply eqCoords <;> dsimp [algTrace, algAdd, algSigma, algGen, algScalar, normForm] <;>
    field_simp [h2, h4, hy] <;> ring

private theorem norm_gen (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algNorm x y algGen = algScalar (normForm x y * x / 4) := by
  have h4 := four_ne_zero h2
  apply eqCoords <;> dsimp [algNorm, algMul, algSigma, algGen, algScalar, normForm] <;>
    field_simp [h2, h4, hy] <;> ring

private theorem mul_assoc (u v w : CubicAlg K) :
    algMul x y (algMul x y u v) w = algMul x y u (algMul x y v w) := by
  apply eqCoords <;> dsimp [algMul] <;> ring

private theorem mul_comm (u v : CubicAlg K) : algMul x y u v = algMul x y v u := by
  apply eqCoords <;> dsimp [algMul] <;> ring

private instance : Std.Associative (algMul x y) := ⟨mul_assoc⟩
private instance : Std.Commutative (algMul x y) := ⟨mul_comm⟩

private theorem one_mul (u : CubicAlg K) : algMul x y (algScalar 1) u = u := by
  apply eqCoords <;> simp [algMul, algScalar]

private theorem mul_add (u v w : CubicAlg K) :
    algMul x y u (algAdd v w) = algAdd (algMul x y u v) (algMul x y u w) := by
  apply eqCoords <;> dsimp [algMul, algAdd] <;> ring

private theorem add_cycle (u v w : CubicAlg K) :
    algAdd u (algAdd v w) = algAdd v (algAdd w u) := by
  apply eqCoords <;> dsimp [algAdd] <;> ring

private theorem sigma_add (u v : CubicAlg K) :
    algSigma x y (algAdd u v) = algAdd (algSigma x y u) (algSigma x y v) := by
  apply eqCoords <;> dsimp [algAdd, algSigma] <;> ring

private theorem mul_scalar (a b : K) :
    algMul x y (algScalar a) (algScalar b) = algScalar (a * b) := by
  apply eqCoords <;> simp [algMul, algScalar]

private theorem fixed (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y u = u ↔ ∃ c : K, u = algScalar c := by
  constructor
  · intro h
    have h4 := four_ne_zero h2
    have e1 := congrArg CubicAlg.a1 h
    have e2 := congrArg CubicAlg.a2 h
    dsimp [algSigma, normForm] at e1 e2
    field_simp [h2, h4, hy] at e1 e2
    have t : (2 * (2 * 2 * 3 * y ^ 2)) * u.a2 = 0 := by
      linear_combination -2 * (x + 3 * y) * e2 - e1
    have tz := (mul_eq_zero.mp t).resolve_left
      (mul_ne_zero h2 (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) (pow_ne_zero _ hy)))
    have s : 2 * u.a1 = 0 := by
      rw [tz] at e2
      linear_combination e2
    exact ⟨u.a0, eqCoords rfl ((mul_eq_zero.mp s).resolve_left h2) tz⟩
  · rintro ⟨c, rfl⟩
    exact sigma_scalar c

private theorem hilbert (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u w : CubicAlg K)
    (hn : algNorm x y u = algScalar 1) :
    ht90Resolvent x y u w = algMul x y u (algSigma x y (ht90Resolvent x y u w)) := by
  have hc : algMul x y u (algMul x y (algSigma x y u)
      (algMul x y (algSigma x y (algSigma x y u)) (algSigma x y (algSigma x y w)))) =
        algSigma x y (algSigma x y w) := by
    calc
      _ = algMul x y (algNorm x y u) (algSigma x y (algSigma x y w)) := by
        simp only [algNorm, mul_assoc]
      _ = _ := by rw [hn, one_mul]
  have hr : ht90Resolvent x y u w = algAdd (algMul x y u w)
      (algAdd (algMul x y u (algMul x y (algSigma x y u) (algSigma x y w)))
        (algSigma x y (algSigma x y w))) := by
    dsimp only [ht90Resolvent]
    rw [mul_assoc u (algSigma x y u) (algSigma x y (algSigma x y u)),
      ← algNorm, hn, one_mul, mul_assoc]
  rw [hr]
  simp only [sigma_add, sigma_mul h2 hy, sigma_cube h2 hy, mul_add, hc]
  exact add_cycle _ _ _

private theorem norm_scaled (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (q : K) (v : CubicAlg K) :
    algNorm x y (algMul x y (algScalar q) v) =
      algMul x y (algScalar (q ^ 3)) (algNorm x y v) := by
  simp only [algNorm, sigma_mul h2 hy, sigma_scalar]
  calc
    _ = algMul x y
        (algMul x y (algScalar q) (algMul x y (algScalar q) (algScalar q)))
        (algMul x y v (algMul x y (algSigma x y v) (algSigma x y (algSigma x y v)))) := by
      ac_rfl
    _ = _ := by rw [mul_scalar, mul_scalar, show q * (q * q) = q ^ 3 by ring]

private theorem coboundary (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hy : y ≠ 0)
    (v vInv u w : CubicAlg K) (hv : algMul x y v vInv = algScalar 1)
    (hu : u = algMul x y v (algSigma x y vInv)) :
    ∃ q : K, ht90Resolvent x y u w = algMul x y (algScalar q) v ∧
      algNorm x y (ht90Resolvent x y u w) =
        algMul x y (algScalar (q ^ 3)) (algNorm x y v) := by
  have hv1 : algMul x y (algSigma x y v) (algSigma x y vInv) = algScalar 1 := by
    rw [← sigma_mul h2 hy, hv, sigma_scalar]
  have hv2 : algMul x y (algSigma x y (algSigma x y v))
      (algSigma x y (algSigma x y vInv)) = algScalar 1 := by
    rw [← sigma_mul h2 hy, hv1, sigma_scalar]
  have hn : algNorm x y u = algScalar 1 := by
    simp only [hu, algNorm, sigma_mul h2 hy, sigma_cube h2 hy]
    calc
      _ = algMul x y (algMul x y v vInv)
          (algMul x y (algMul x y (algSigma x y v) (algSigma x y vInv))
            (algMul x y (algSigma x y (algSigma x y v))
              (algSigma x y (algSigma x y vInv)))) := by ac_rfl
      _ = _ := by rw [hv, hv1, hv2, one_mul, one_mul]
  let c := ht90Resolvent x y u w
  have hc : c = algMul x y u (algSigma x y c) := hilbert h2 hy u w hn
  have hf : algSigma x y (algMul x y vInv c) = algMul x y vInv c := by
    calc
      _ = algMul x y (algSigma x y vInv) (algSigma x y c) := sigma_mul h2 hy _ _
      _ = algMul x y (algMul x y v vInv)
            (algMul x y (algSigma x y vInv) (algSigma x y c)) := by rw [hv, one_mul]
      _ = algMul x y vInv (algMul x y u (algSigma x y c)) := by rw [hu]; ac_rfl
      _ = _ := by rw [← hc]
  obtain ⟨q, hq⟩ := (fixed h2 h3 hy _).mp hf
  have hcq : c = algMul x y (algScalar q) v := by
    rw [← hq]
    calc
      _ = algMul x y (algMul x y v vInv) c := by rw [hv, one_mul]
      _ = _ := by ac_rfl
  exact ⟨q, hcq, by change algNorm x y c = _; rw [hcq, norm_scaled h2 hy]⟩

end OMA.Mo509627

open OMA.S_mo_509627 OMA.Mo509627 in
theorem OMA.solution : type_of% @OMA.S_mo_509627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ x y
    unfold cubicDisc normForm
    ring
  · intro K _ x y h2 hy
    exact ⟨sigma_mul h2 hy, sigma_cube h2 hy, sigma_scalar, trace_gen h2 hy, norm_gen h2 hy⟩
  · intro K _ x y h2 h3 hy
    exact ⟨fixed h2 h3 hy, hilbert h2 hy⟩
  · intro K _ x y h2 h3 hy
    exact coboundary h2 h3 hy
  · intro R _ a b x y
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold normForm <;> ring
  · intro K _ a b x y h2 ha _ _ hy
    by_cases hp : a * y + b * x = 0
    · right
      intro hm
      have hz : (2 : K) * (a * y) = 0 := by linear_combination hp + hm
      exact mul_ne_zero h2 (mul_ne_zero ha hy) hz
    · exact Or.inl hp
