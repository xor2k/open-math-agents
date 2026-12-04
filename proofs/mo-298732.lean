import OMAStatements.S_mo_298732

open OMA.S_mo_298732

namespace OMA298732

def z : Space 1 := 0

def w : Space 1 := fun _ => ((1 / 2 : ℚ) : ℝ)

lemma w_apply (i : Fin 1) : w i = 1 / 2 := by norm_num [w]

def P : Set (Space 1) := segment ℝ z w

def p : MarkedPolytope 1 := (z, P)

def q : MarkedPolytope 1 := (w, P)

lemma segment_bounds {x : Space 1} (hx : x ∈ P) : 0 ≤ x 0 ∧ x 0 ≤ 1 / 2 := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  change 0 ≤ a * 0 + b * w 0 ∧ a * 0 + b * w 0 ≤ 1 / 2
  rw [w_apply]
  constructor <;> linarith

lemma simplex_one (x : Space 1) : x ∈ simplex 1 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp [simplex, Fin.forall_fin_one]

lemma z_ne_w : z ≠ w := by
  intro h
  have he := congrFun h 0
  change (0 : ℝ) = w 0 at he
  norm_num [w_apply] at he

lemma p_ne_q : p ≠ q := by
  intro h
  exact z_ne_w (congrArg Prod.fst h)

lemma z_extreme : z ∈ P.extremePoints ℝ := by
  refine ⟨left_mem_segment ℝ z w, ?_⟩
  intro x hx y hy h
  rcases h with ⟨a, b, ha, hb, hab, he⟩
  have he0 := congrFun he 0
  change a * x 0 + b * y 0 = 0 at he0
  have hx0 := (segment_bounds hx).1
  have hy0 := (segment_bounds hy).1
  have hax : 0 ≤ a * x 0 := mul_nonneg ha.le hx0
  have hby : 0 ≤ b * y 0 := mul_nonneg hb.le hy0
  have hxz : x 0 = 0 := by
    rcases mul_eq_zero.mp (show a * x 0 = 0 by linarith) with h | h
    · exact (ha.ne' h).elim
    · exact h
  ext i
  fin_cases i
  exact hxz

lemma w_extreme : w ∈ P.extremePoints ℝ := by
  refine ⟨right_mem_segment ℝ z w, ?_⟩
  intro x hx y hy h
  rcases h with ⟨a, b, ha, hb, hab, he⟩
  have he0 := congrFun he 0
  change a * x 0 + b * y 0 = w 0 at he0
  rw [w_apply] at he0
  have hx0 := (segment_bounds hx).2
  have hy0 := (segment_bounds hy).2
  have hax := mul_nonneg ha.le (sub_nonneg.mpr hx0)
  have hby := mul_nonneg hb.le (sub_nonneg.mpr hy0)
  have hzero : a * (1 / 2 - x 0) = 0 := by nlinarith
  have hxw : x 0 = 1 / 2 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact (ha.ne' h).elim
    · linarith
  ext i
  fin_cases i
  change x 0 = w 0
  rw [w_apply]
  exact hxw

lemma admissible_f : Admissible (fun x : Space 1 => max 0 (x 0 - 1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (continuous_const.max ((continuous_apply (0 : Fin 1)).sub continuous_const)).continuousOn
  · refine ⟨z, (simplex_one z).2 ?_, (fun _ => 1), (simplex_one _).2 ?_, ?_⟩
    · norm_num [z]
    · norm_num
    · norm_num [z, max_def]
  · intro x hx y hy t ht
    change
      (max 0 (x 0 - 1 / 2) = max 0 (y 0 - 1 / 2) →
        max 0 (t * x 0 + (1 - t) * y 0 - 1 / 2) = max 0 (x 0 - 1 / 2)) ∧
      (max 0 (y 0 - 1 / 2) < max 0 (x 0 - 1 / 2) →
        max 0 (t * x 0 + (1 - t) * y 0 - 1 / 2) < max 0 (x 0 - 1 / 2))
    have ht0 := ht.1
    have ht1 := ht.2
    constructor
    · intro he
      by_cases h : x 0 - 1 / 2 ≤ 0
      · rw [max_eq_left h] at he ⊢
        have hy' : y 0 - 1 / 2 ≤ 0 := he ▸ le_max_right 0 (y 0 - 1 / 2)
        have hx'' := mul_nonneg ht0.le (neg_nonneg.mpr h)
        have hy'' := mul_nonneg (sub_nonneg.mpr ht1.le) (neg_nonneg.mpr hy')
        exact max_eq_left (by nlinarith)
      · have hx' : max 0 (x 0 - 1 / 2) = x 0 - 1 / 2 :=
          max_eq_right (le_of_lt (lt_of_not_ge h))
        rw [hx'] at he ⊢
        have hy' : 0 ≤ y 0 - 1 / 2 := by
          by_contra hn
          rw [max_eq_left (le_of_lt (lt_of_not_ge hn))] at he
          exact h (le_of_eq he)
        rw [max_eq_right hy'] at he
        have hxy : x 0 = y 0 := by linarith
        rw [hxy]
        rw [show t * y 0 + (1 - t) * y 0 - 1 / 2 = y 0 - 1 / 2 by ring]
        exact max_eq_right hy'
    · intro he
      have hh : 0 < max 0 (x 0 - 1 / 2) :=
        lt_of_le_of_lt (le_max_left _ _) he
      have hx' : 0 < x 0 - 1 / 2 := by
        by_contra hn
        rw [max_eq_left (le_of_not_gt hn)] at hh
        exact (lt_irrefl _ hh)
      rw [max_eq_right hx'.le] at he ⊢
      have hxy : y 0 < x 0 := by linarith [le_max_right 0 (y 0 - 1 / 2)]
      exact max_lt hx' (by nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hxy)])

lemma constant_on_P {x : Space 1} (hx : x ∈ P) : max 0 (x 0 - 1 / 2) = 0 :=
  max_eq_left (sub_nonpos.mpr (segment_bounds hx).2)

lemma data_condition (r : MarkedPolytope 1) (hr : r = p ∨ r = q) :
    (∃ vertices : Finset (Space 1), r.2 = convexHull ℝ (vertices : Set (Space 1))) ∧
      r.2 ⊆ simplex 1 ∧ r.1 ∈ r.2.extremePoints ℝ := by
  classical
  have he : P = convexHull ℝ (({z, w} : Finset (Space 1)) : Set (Space 1)) := by
    simp [P, convexHull_pair]
  have hs : P ⊆ simplex 1 := by
    intro x hx
    apply (simplex_one x).2
    obtain ⟨h0, h1⟩ := segment_bounds hx
    exact ⟨h0, by linarith⟩
  rcases hr with rfl | rfl
  · exact ⟨⟨{z, w}, he⟩, hs, z_extreme⟩
  · exact ⟨⟨{z, w}, he⟩, hs, w_extreme⟩

lemma no_sections (D : Finset (MarkedPolytope 1)) (hp : p ∈ D) (hq : q ∈ D) :
    ¬ OrderedSupportingSections D := by
  rintro ⟨m, level, a, b, _, ha, hs, ho⟩
  let i := level ⟨p, hp⟩
  let j := level ⟨q, hq⟩
  have hi : a i z = b i ∧ ∀ x ∈ P, a i x ≤ b i := hs ⟨p, hp⟩
  have hj : a j w = b j ∧ ∀ x ∈ P, a j x ≤ b j := hs ⟨q, hq⟩
  have hzw := z_extreme.1
  have hwz := w_extreme.1
  have hsub : P ⊆ simplex 1 := (data_condition p (Or.inl rfl)).2.1
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (not_lt_of_ge (hi.2 w hwz)) ((ho i j hij).2 w (hsub hwz) hj.1)
  · have h0 : a i w = 0 := by
      calc
        a i w = b i := by simpa only [hij] using hj.1
        _ = a i z := hi.1.symm
        _ = 0 := map_zero _
    apply ha i
    apply LinearMap.ext
    intro x
    change a i x = 0
    have hx : x = (2 * x 0) • w := by
      ext k
      fin_cases k
      change x 0 = (2 * x 0) * w 0
      rw [w_apply]
      ring
    rw [hx, map_smul, h0]
    simp
  · exact (not_lt_of_ge (hj.2 z hzw)) ((ho j i hij).2 z (hsub hzw) hi.1)

end OMA298732

open OMA298732

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298732.main) := by
  classical
  intro h
  let f (x : Space 1) : ℝ := max 0 (x 0 - 1 / 2)
  let D : Finset (MarkedPolytope 1) := {p, q}
  have hD (r : MarkedPolytope 1) : r ∈ D ↔ r = p ∨ r = q := by simp [D]
  have hd : D.card = 2 := by simp [D, p_ne_q]
  have hm : ∀ r ∈ D, ∀ x ∈ r.2, f x ≤ f r.1 := by
    intro r hr x hx
    rcases (hD r).mp hr with rfl | rfl
    · exact le_of_eq ((constant_on_P hx).trans (constant_on_P z_extreme.1).symm)
    · exact le_of_eq ((constant_on_P hx).trans (constant_on_P w_extreme.1).symm)
  obtain ⟨S, hsub, hc, hsec⟩ := (h 1 2 D (by omega)
    (fun r hr => data_condition r ((hD r).mp hr))).mp
      ⟨f, D, admissible_f, Finset.Subset.rfl, hd, hm⟩
  have hSD : S = D := Finset.eq_of_subset_of_card_le hsub (by omega)
  subst S
  exact no_sections D ((hD p).2 (Or.inl rfl)) ((hD q).2 (Or.inr rfl)) hsec
