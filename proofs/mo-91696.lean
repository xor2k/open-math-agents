import OMAStatements.S_mo_91696

namespace OMA.Mo91696
open OMA.S_mo_91696

private theorem fourth_add {F R : Type} [Field F] [CharP F 2]
    [CommRing R] [Algebra F R] (x y : R) :
    (x + y)^4 = x^4 + y^4 := by
  have ht : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hr : (2 : R) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F R) ht
  have sq (s t : R) : (s + t)^2 = s^2 + t^2 := by
    calc
      (s + t)^2 = s^2 + t^2 + 2 * (s * t) := by ring
      _ = s^2 + t^2 := by simp [hr]
  calc
    (x + y)^4 = ((x + y)^2)^2 := by ring
    _ = (x^2 + y^2)^2 := by rw [sq x y]
    _ = (x^2)^2 + (y^2)^2 := sq _ _
    _ = x^4 + y^4 := by ring

private theorem p_add (R : Type) [CommRing R] [Algebra K R] (c : R)
    (v w : R × R) : P c (v + w) = P c v + P c w := by
  change (v.1 + w.1)^4 + (v.1 + w.1) + c * (v.2 + w.2)^4 = _
  rw [fourth_add (F := K), fourth_add (F := K)]
  unfold P
  ring

private theorem fiber_bijective (R : Type) [CommRing R]
    [Algebra (AlgebraicClosure K) R] {a b : R} (ha : IsUnit a) :
    Function.Bijective (fun v : {v : R × R // P (a^4) v = b} =>
      v.val.1 + a * v.val.2) := by
  have form (v : R × R) : P (a^4) v = (v.1 + a * v.2)^4 + v.1 := by
    rw [fourth_add (F := AlgebraicClosure K), mul_pow]
    unfold P
    ring
  constructor
  · intro v w h
    change v.val.1 + a * v.val.2 = w.val.1 + a * w.val.2 at h
    have e := v.property.trans w.property.symm
    rw [form, form, h] at e
    have h₁ := add_left_cancel e
    have h₂ := ha.mul_left_cancel (add_left_cancel (by simpa only [h₁] using h))
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro z
    obtain ⟨d, hd⟩ := ha.exists_right_inv
    let x := b - z^4
    let y := d * (z - x)
    have h : x + a * y = z := by
      dsimp only [y]
      rw [← mul_assoc, hd, one_mul]
      ring
    refine ⟨⟨(x, y), ?_⟩, h⟩
    rw [form]
    change (x + a * y)^4 + x = b
    rw [h]
    dsimp only [x]
    ring

private theorem degree_pow (x : K) (hx : x ≠ 0) (n : ℕ) :
    (x^n).intDegree = n * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

private theorem degree_add_le (x y : K) :
    (x + y).intDegree ≤ max 0 (max x.intDegree y.intDegree) := by
  by_cases hy : y = 0
  · rw [hy, add_zero]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  by_cases hs : x + y = 0
  · rw [hs, RatFunc.intDegree_zero]
    exact le_max_left _ _
  exact le_trans (RatFunc.intDegree_add_le hy hs) (le_max_right _ _)

private theorem degree_add_of_lt {x y : K} (h : x.intDegree < y.intDegree)
    (hy : 0 < y.intDegree) : (x + y).intDegree = y.intDegree := by
  have h₁ := degree_add_le x y
  rw [max_eq_right h.le, max_eq_right hy.le] at h₁
  have h₂ := degree_add_le (-x) (x + y)
  rw [neg_add_cancel_left, RatFunc.intDegree_neg] at h₂
  omega

private theorem no_point : ¬ ∃ v : K × K, P t v = t^2 := by
  rintro ⟨⟨x, y⟩, h⟩
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have dt : t.intDegree = 1 := RatFunc.intDegree_X
  have dt₂ : (t^2).intDegree = 2 := by rw [degree_pow t ht, dt]; norm_num
  have e : x^4 + x = t^2 + -(t * y^4) := by
    apply eq_add_neg_of_add_eq
    exact h
  have rhs : ∃ k : ℤ, 2 ≤ (t^2 + -(t * y^4)).intDegree ∧
      ((t^2 + -(t * y^4)).intDegree = 2 ∨
        (t^2 + -(t * y^4)).intDegree = 1 + 4 * k) := by
    by_cases hy : y = 0
    · refine ⟨0, ?_⟩
      simp [hy, dt₂]
    have dy : (-(t * y^4)).intDegree = 1 + 4 * y.intDegree := by
      rw [RatFunc.intDegree_neg, RatFunc.intDegree_mul ht (pow_ne_zero _ hy),
        degree_pow y hy, dt]
      norm_num
    refine ⟨y.intDegree, ?_⟩
    by_cases hpos : 0 < y.intDegree
    · have hlt : (t^2).intDegree < (-(t * y^4)).intDegree := by omega
      rw [degree_add_of_lt hlt (by omega), dy]
      exact ⟨by omega, Or.inr rfl⟩
    · have hlt : (-(t * y^4)).intDegree < (t^2).intDegree := by omega
      rw [add_comm, degree_add_of_lt hlt (by omega), dt₂]
      exact ⟨le_rfl, Or.inl rfl⟩
  rw [← e] at rhs
  obtain ⟨k, hlo, hmod⟩ := rhs
  by_cases hx : x = 0
  · simp [hx, RatFunc.intDegree_zero] at hlo
  have dx : (x^4).intDegree = 4 * x.intDegree := by
    simpa using degree_pow x hx 4
  by_cases hpos : 0 < x.intDegree
  · have hlt : x.intDegree < (x^4).intDegree := by omega
    rw [add_comm, degree_add_of_lt hlt (by omega), dx] at hmod
    omega
  · have hle := degree_add_le (x^4) x
    rw [dx] at hle
    omega

end OMA.Mo91696

open OMA.S_mo_91696 OMA.Mo91696 in
theorem OMA.solution : type_of% @OMA.S_mo_91696.main := by
  refine ⟨?_, ?_, no_point⟩
  · intro R _ _
    dsimp only
    let c := algebraMap K R t
    have hadd := p_add R c
    refine ⟨hadd, ?_⟩
    intro v w hv hw
    change P c v = c^2 at hv
    change P c w = c^2 at hw
    refine ⟨w - v, ⟨?_, sub_add_cancel _ _⟩, ?_⟩
    · have h := hadd (w - v) v
      rw [sub_add_cancel, hv, hw] at h
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    · intro g hg
      exact eq_sub_of_add_eq hg.2
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure K) t) (n := 4) (by decide)
    have hne : u ≠ 0 := by
      intro h
      apply (RatFunc.X_ne_zero : t ≠ 0)
      apply (algebraMap K (AlgebraicClosure K)).injective
      simpa [h] using hu.symm
    refine ⟨u, hne, hu, ?_⟩
    intro R _ _ b
    exact fiber_bijective R ((isUnit_iff_ne_zero.mpr hne).map
      (algebraMap (AlgebraicClosure K) R))
