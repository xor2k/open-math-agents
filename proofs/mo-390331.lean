import OMAStatements.S_mo_390331
open OMA.S_mo_390331

namespace OMA.Mo390331Proof

def evalAffine (q : TropicalAffine) (p : ℝ × ℝ) : ℝ :=
  (q.i : ℝ) * p.1 + (q.j : ℝ) * p.2 + q.c

def subAffine (q r : TropicalAffine) : TropicalAffine :=
  ⟨q.i - r.i, q.j - r.j, q.c - r.c⟩

lemma eval_sub (q r : TropicalAffine) (p : ℝ × ℝ) :
    evalAffine (subAffine q r) p = evalAffine q p - evalAffine r p := by
  simp [evalAffine, subAffine]
  ring

lemma rational_pieces (f : ℝ × ℝ → ℝ) (hf : IsTropicalRational f) :
    ∃ S : Finset TropicalAffine, ∀ p, ∃ q ∈ S, f p = evalAffine q p := by
  classical
  rcases hf with ⟨g, h, ⟨S, _, hS⟩, ⟨T, _, hT⟩, hfg⟩
  refine ⟨(S.product T).image (fun qr => subAffine qr.1 qr.2), ?_⟩
  intro p
  obtain ⟨q, hq, hg⟩ := (hS p).2
  obtain ⟨r, hr, hh⟩ := (hT p).2
  refine ⟨subAffine q r, Finset.mem_image.mpr ⟨(q, r), ?_, rfl⟩, ?_⟩
  · exact Finset.mem_product.mpr ⟨hq, hr⟩
  · rw [hfg p, eval_sub]
    exact congrArg₂ (· - ·) hg hh

def leftForm (q : TropicalAffine) : TropicalAffine :=
  ⟨1 + 2 * q.i, 2 * q.j, 2 * q.c⟩

def rightForm (q : TropicalAffine) : TropicalAffine :=
  ⟨2 * q.i, 1 + 2 * q.j, 2 * q.c⟩

lemma eval_leftForm (q : TropicalAffine) (p : ℝ × ℝ) :
    evalAffine (leftForm q) p = p.1 + 2 * evalAffine q p := by
  simp [evalAffine, leftForm]
  ring

lemma eval_rightForm (q : TropicalAffine) (p : ℝ × ℝ) :
    evalAffine (rightForm q) p = p.2 + 2 * evalAffine q p := by
  simp [evalAffine, rightForm]
  ring

def parabola (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (p.1 + t, p.2 + t ^ 2)

lemma finite_quadratic_roots (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  by_cases ha : a = 0
  · have hb := hne.resolve_left (fun h => h ha)
    apply (Set.finite_singleton (-c / b)).subset
    intro t ht
    change a * t ^ 2 + b * t + c = 0 at ht
    change t = -c / b
    apply (eq_div_iff hb).2
    rw [ha, zero_mul, zero_add] at ht
    linarith
  · by_cases hex : ∃ r : ℝ, a * r ^ 2 + b * r + c = 0
    · obtain ⟨r, hr⟩ := hex
      apply ((Set.finite_singleton r).union (Set.finite_singleton (-b / a - r))).subset
      intro t ht
      change a * t ^ 2 + b * t + c = 0 at ht
      have hfactor : (t - r) * (a * (t + r) + b) = 0 := by
        calc
          _ = (a * t ^ 2 + b * t + c) - (a * r ^ 2 + b * r + c) := by ring
          _ = 0 := by rw [ht, hr, sub_self]
      rcases mul_eq_zero.mp hfactor with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · right
        change t = -b / a - r
        apply (eq_sub_iff_add_eq).2
        apply (eq_div_iff ha).2
        linarith
    · apply Set.finite_empty.subset
      intro t ht
      exact (hex ⟨t, ht⟩).elim

lemma finite_curve_zeros (q : TropicalAffine) (p : ℝ × ℝ)
    (hq : q.i ≠ 0 ∨ q.j ≠ 0) :
    {t : ℝ | evalAffine q (parabola p t) = 0}.Finite := by
  have hcast : (q.j : ℝ) ≠ 0 ∨ (q.i : ℝ) ≠ 0 := by
    exact_mod_cast hq.symm
  apply (finite_quadratic_roots (q.j : ℝ) (q.i : ℝ) (evalAffine q p) hcast).subset
  intro t ht
  change evalAffine q (parabola p t) = 0 at ht
  change (q.j : ℝ) * t ^ 2 + (q.i : ℝ) * t + evalAffine q p = 0
  convert ht using 1
  simp [evalAffine, parabola]
  ring

lemma conic_equalities (X Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hp : p ∈ sectionGraph X Y) :
    p.1 + 2 * X p = p.2 + 2 * Y p ∨
      p.1 + 2 * X p = 0 ∨ p.2 + 2 * Y p = 0 := by
  simp [sectionGraph, TropConic] at hp
  tauto

end OMA.Mo390331Proof

open OMA.Mo390331Proof

theorem OMA.solution : type_of% @OMA.S_mo_390331.main := by
  classical
  intro X Y hX hY
  obtain ⟨S, hS⟩ := rational_pieces X hX
  obtain ⟨T, hT⟩ := rational_pieces Y hY
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  let Z (q : TropicalAffine) : Set ℝ :=
    {t | evalAffine q (parabola p t) = 0}
  let E (i : ↥S × ↥T) : Set ℝ :=
    Z (subAffine (leftForm i.1.val) (rightForm i.2.val)) ∪
      (Z (leftForm i.1.val) ∪ Z (rightForm i.2.val))
  have hfinite : (⋃ i, E i).Finite := by
    apply Set.finite_iUnion
    intro i
    apply Set.Finite.union
    · apply finite_curve_zeros
      left
      change (1 + 2 * i.1.val.i) - 2 * i.2.val.i ≠ 0
      omega
    · apply Set.Finite.union
      · apply finite_curve_zeros
        left
        change 1 + 2 * i.1.val.i ≠ 0
        omega
      · apply finite_curve_zeros
        right
        change 1 + 2 * i.2.val.j ≠ 0
        omega
  let U := (parabola p) ⁻¹' interior (sectionGraph X Y)
  have hc : Continuous (parabola p) := by
    unfold parabola
    exact (continuous_const.add continuous_id).prodMk
      (continuous_const.add (continuous_id.pow 2))
  have ho : IsOpen U := isOpen_interior.preimage hc
  have hzero : (0 : ℝ) ∈ U := by
    change parabola p 0 ∈ interior (sectionGraph X Y)
    simpa [parabola] using hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 hzero
  have hsub : Set.Ioo (-ε) ε ⊆ ⋃ i, E i := by
    intro t ht
    have htu : t ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht)
    let w := parabola p t
    have hw : w ∈ sectionGraph X Y := interior_subset htu
    obtain ⟨q, hq, hx⟩ := hS w
    obtain ⟨r, hr, hy⟩ := hT w
    apply Set.mem_iUnion.mpr
    refine ⟨(⟨q, hq⟩, ⟨r, hr⟩), ?_⟩
    have ha := eval_leftForm q w
    have hb := eval_rightForm r w
    rw [← hx] at ha
    rw [← hy] at hb
    rcases conic_equalities X Y w hw with h | h | h
    · left
      change evalAffine (subAffine (leftForm q) (rightForm r)) w = 0
      rw [eval_sub, ha, hb, h, sub_self]
    · right
      left
      change evalAffine (leftForm q) w = 0
      exact ha.trans h
    · right
      right
      change evalAffine (rightForm r) w = 0
      exact hb.trans h
  exact (Set.Ioo_infinite (show -ε < ε by linarith)).not_finite (hfinite.subset hsub)
