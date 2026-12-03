import OMAStatements.S_mo_500323

namespace OMA.P_mo_500323

open OMA.S_mo_500323

lemma coneDist_nonneg {X : Type} (d : X → X → ℝ) (p q : ConePt X) :
    0 ≤ coneDist d p q := by
  cases p with
  | apex =>
    cases q with
    | apex => exact le_rfl
    | pt _ _ hr => exact hr.le
  | pt _ _ hr =>
    cases q with
    | apex => exact hr.le
    | pt _ _ _ => exact Real.sqrt_nonneg _

lemma suspDist_le_pi {X : Type} (d : X → X → ℝ) (s₁ s₂ : SuspPt X) :
    suspDist d s₁ s₂ ≤ Real.pi := by
  cases s₁ with
  | north =>
    cases s₂ with
    | north => exact Real.pi_nonneg
    | south => exact le_rfl
    | mid _ _ hθ => exact hθ.2.le
  | south =>
    cases s₂ with
    | north => exact le_rfl
    | south => exact Real.pi_nonneg
    | mid _ _ hθ => dsimp [suspDist]; linarith [hθ.1]
  | mid _ α hα =>
    cases s₂ with
    | north => exact hα.2.le
    | south => dsimp [suspDist]; linarith [hα.1]
    | mid _ _ _ => exact Real.arccos_le_pi _

lemma cos_mid_mem_Icc {α β c : ℝ} (hα : 0 < α ∧ α < Real.pi) (hβ : 0 < β ∧ β < Real.pi)
    (hc : -1 ≤ c ∧ c ≤ 1) :
    Real.cos α * Real.cos β + Real.sin α * Real.sin β * c ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsinα : 0 ≤ Real.sin α := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).le
  have hsinβ : 0 ≤ Real.sin β := (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).le
  have hprod : 0 ≤ Real.sin α * Real.sin β := mul_nonneg hsinα hsinβ
  constructor
  · have h1 : Real.cos (α + β) ≤ Real.cos α * Real.cos β + Real.sin α * Real.sin β * c := by
      rw [Real.cos_add]
      nlinarith [hc.1]
    exact le_trans (Real.neg_one_le_cos _) h1
  · have h2 : Real.cos α * Real.cos β + Real.sin α * Real.sin β * c ≤ Real.cos (α - β) := by
      rw [Real.cos_sub]
      nlinarith [hc.2]
    exact le_trans h2 (Real.cos_le_one _)

noncomputable def stepToFun {X : Type} : ConePt (SuspPt X) → ℝ × ConePt X
  | .apex => (0, .apex)
  | .pt .north r _ => (r, .apex)
  | .pt .south r _ => (-r, .apex)
  | .pt (.mid x θ hθ) r hr =>
      (r * Real.cos θ, .pt x (r * Real.sin θ) (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)))

noncomputable def stepInvFun {X : Type} : ℝ × ConePt X → ConePt (SuspPt X)
  | (t, .apex) =>
      if ht0 : t = 0 then .apex
      else if ht : 0 < t then .pt .north t ht
      else .pt .south (-t) (by linarith [lt_of_le_of_ne (not_lt.mp ht) ht0])
  | (t, .pt x r' hr') =>
      let r := Real.sqrt (t ^ 2 + r' ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hratio_lt : |t / r| < 1 := by
        rw [abs_div, abs_of_pos hr, div_lt_one hr]
        have hsq : t ^ 2 < r ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith [sq_pos_of_pos hr']
        nlinarith [sq_abs t, abs_nonneg t]
      have hθ : 0 < Real.arccos (t / r) ∧ Real.arccos (t / r) < Real.pi := by
        have hlt := (abs_lt.mp hratio_lt)
        exact ⟨Real.arccos_pos.mpr hlt.2, Real.arccos_lt_pi.mpr hlt.1⟩
      .pt (.mid x (Real.arccos (t / r)) hθ) r hr

lemma step_left_inv {X : Type} (p : ConePt (SuspPt X)) : stepInvFun (stepToFun p) = p := by
  rcases p with _ | ⟨s, r, hr⟩
  · simp [stepToFun, stepInvFun]
  · rcases s with _ | _ | ⟨x, θ, hθ⟩
    · simp [stepToFun, stepInvFun, hr.ne', hr]
    · have hne : -r ≠ 0 := by linarith
      have hnot : ¬ (0 < -r) := by linarith
      simp [stepToFun, stepInvFun, hne, hnot]
    · simp only [stepToFun, stepInvFun]
      have hsq : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
        have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
        rw [h1, Real.sqrt_sq hr.le]
      have hdiv : r * Real.cos θ / Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = Real.cos θ := by
        rw [hsq, mul_div_cancel_left₀ _ hr.ne']
      have harc : Real.arccos (r * Real.cos θ / Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) = θ := by
        rw [hdiv, Real.arccos_cos hθ.1.le hθ.2.le]
      simp only [ConePt.pt.injEq, SuspPt.mid.injEq, true_and]
      exact ⟨harc, hsq⟩

lemma step_right_inv {X : Type} (q : ℝ × ConePt X) : stepToFun (stepInvFun q) = q := by
  rcases q with ⟨t, c⟩
  rcases c with _ | ⟨x, r', hr'⟩
  · simp only [stepInvFun]
    split_ifs with ht0 ht
    · subst ht0; simp [stepToFun]
    · simp [stepToFun]
    · simp [stepToFun]
  · simp only [stepInvFun, stepToFun]
    set r := Real.sqrt (t ^ 2 + r' ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hratio : |t / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      have hsq : t ^ 2 ≤ r ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        linarith [sq_nonneg r']
      nlinarith [sq_abs t, abs_nonneg t]
    have hcos : r * Real.cos (Real.arccos (t / r)) = t := by
      rw [Real.cos_arccos (abs_le.mp hratio).1 (abs_le.mp hratio).2]
      exact mul_div_cancel₀ t hr.ne'
    have hsin : r * Real.sin (Real.arccos (t / r)) = r' := by
      rw [Real.sin_arccos]
      have h1 : 1 - (t / r) ^ 2 = (r' / r) ^ 2 := by
        have hr2 : r ^ 2 = t ^ 2 + r' ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hr.ne']
        linarith
      rw [h1, Real.sqrt_sq (div_nonneg hr'.le hr.le)]
      exact mul_div_cancel₀ r' hr.ne'
    simp only [Prod.mk.injEq, ConePt.pt.injEq, true_and]
    exact ⟨hcos, hsin⟩

noncomputable def stepEquiv (X : Type) : ConePt (SuspPt X) ≃ ℝ × ConePt X where
  toFun := stepToFun
  invFun := stepInvFun
  left_inv := step_left_inv
  right_inv := step_right_inv

lemma coneDist_pt_pt_sq {X : Type} (d : X → X → ℝ) (x y : X) (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    coneDist d (.pt x r₁ hr₁) (.pt y r₂ hr₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min (d x y) Real.pi) := by
  simp only [coneDist]
  apply Real.sq_sqrt
  have hcos : Real.cos (min (d x y) Real.pi) ≤ 1 := Real.cos_le_one _
  nlinarith [sq_nonneg (r₁ - r₂), mul_nonneg hr₁.le hr₂.le]

lemma step_dist_sq {X : Type} (d : X → X → ℝ) (p q : ConePt (SuspPt X)) :
    coneDist (suspDist d) p q ^ 2 =
      dist (stepToFun p).1 (stepToFun q).1 ^ 2 +
        coneDist d (stepToFun p).2 (stepToFun q).2 ^ 2 := by
  rcases p with _ | ⟨s₁, r₁, hr₁⟩ <;> rcases q with _ | ⟨s₂, r₂, hr₂⟩
  · simp [coneDist, stepToFun]
  · rcases s₂ with _ | _ | ⟨x₂, θ₂, hθ₂⟩
    · simp [coneDist, stepToFun]
    · simp [coneDist, stepToFun]
    · simp only [coneDist, stepToFun, Real.dist_eq, zero_sub, abs_neg, sq_abs]
      linear_combination -r₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂
  · rcases s₁ with _ | _ | ⟨x₁, θ₁, hθ₁⟩
    · simp [coneDist, stepToFun]
    · simp [coneDist, stepToFun]
    · simp only [coneDist, stepToFun, Real.dist_eq, sub_zero, sq_abs]
      linear_combination -r₁ ^ 2 * Real.cos_sq_add_sin_sq θ₁
  · rw [coneDist_pt_pt_sq, min_eq_left (suspDist_le_pi d s₁ s₂)]
    rcases s₁ with _ | _ | ⟨x₁, θ₁, hθ₁⟩ <;> rcases s₂ with _ | _ | ⟨x₂, θ₂, hθ₂⟩
    · simp [suspDist, stepToFun, coneDist, Real.dist_eq, sq_abs]
      ring
    · simp [suspDist, stepToFun, coneDist, Real.dist_eq, sq_abs]
      ring
    · simp only [suspDist, stepToFun, coneDist, Real.dist_eq, sq_abs]
      linear_combination -r₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂
    · simp [suspDist, stepToFun, coneDist, Real.dist_eq, sq_abs]
      ring
    · simp [suspDist, stepToFun, coneDist, Real.dist_eq, sq_abs]
      ring
    · simp only [suspDist, stepToFun, coneDist, Real.dist_eq, sq_abs, Real.cos_pi_sub]
      linear_combination -r₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂
    · simp only [suspDist, stepToFun, coneDist, Real.dist_eq, sq_abs]
      linear_combination -r₁ ^ 2 * Real.cos_sq_add_sin_sq θ₁
    · simp only [suspDist, stepToFun, coneDist, Real.dist_eq, sq_abs, Real.cos_pi_sub]
      linear_combination -r₁ ^ 2 * Real.cos_sq_add_sin_sq θ₁
    · simp only [suspDist, stepToFun, Real.dist_eq, sq_abs]
      rw [coneDist_pt_pt_sq]
      have hmem := cos_mid_mem_Icc hθ₁ hθ₂
        ⟨Real.neg_one_le_cos (min (d x₁ x₂) Real.pi), Real.cos_le_one (min (d x₁ x₂) Real.pi)⟩
      rw [Real.cos_arccos hmem.1 hmem.2]
      linear_combination -r₁ ^ 2 * Real.cos_sq_add_sin_sq θ₁ - r₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂

def finConsEquiv (k : ℕ) : ℝ × EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
  invFun v := (WithLp.ofLp v 0, WithLp.toLp 2 (Fin.tail (WithLp.ofLp v)))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv v := by
    ext i
    exact congrFun (Fin.cons_self_tail (WithLp.ofLp v)) i

lemma dist_finConsEquiv_sq (k : ℕ) (p q : ℝ × EuclideanSpace ℝ (Fin k)) :
    dist (finConsEquiv k p) (finConsEquiv k q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [finConsEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma main_aux (k : ℕ) (X : Type) [MetricSpace X] :
    ∃ e : ConePt (IterSusp k X) ≃ EuclideanSpace ℝ (Fin k) × ConePt X,
      ∀ p q : ConePt (IterSusp k X),
        coneDist (iterSuspDist k dist) p q =
          Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist dist (e p).2 (e q).2 ^ 2) := by
  induction k generalizing X with
  | zero =>
    refine ⟨⟨fun c => (0, c), fun p => p.2, fun _ => rfl, fun ⟨v, c⟩ => ?_⟩, ?_⟩
    · exact Prod.ext (Subsingleton.elim _ _) rfl
    · intro p q
      change coneDist (dist : X → X → ℝ) p q =
        Real.sqrt (dist (0 : EuclideanSpace ℝ (Fin 0)) 0 ^ 2 + coneDist (dist : X → X → ℝ) p q ^ 2)
      rw [dist_self, zero_pow two_ne_zero, zero_add]
      exact (Real.sqrt_sq (coneDist_nonneg (dist : X → X → ℝ) p q)).symm
  | succ k ih =>
    obtain ⟨ek, hek⟩ := ih X
    let e : ConePt (IterSusp (k + 1) X) ≃ EuclideanSpace ℝ (Fin (k + 1)) × ConePt X :=
      (stepEquiv (IterSusp k X)).trans
        ((Equiv.prodCongr (Equiv.refl ℝ) ek).trans
          ((Equiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin k)) (ConePt X)).symm.trans
            (Equiv.prodCongr (finConsEquiv k) (Equiv.refl (ConePt X)))))
    refine ⟨e, fun p q => ?_⟩
    have hstep := step_dist_sq (iterSuspDist k (dist : X → X → ℝ)) p q
    have h1 := hek (stepToFun p).2 (stepToFun q).2
    have h1sq : coneDist (iterSuspDist k dist) (stepToFun p).2 (stepToFun q).2 ^ 2 =
        dist (ek (stepToFun p).2).1 (ek (stepToFun q).2).1 ^ 2 +
          coneDist dist (ek (stepToFun p).2).2 (ek (stepToFun q).2).2 ^ 2 := by
      rw [h1, Real.sq_sqrt (by positivity)]
    have hcons := dist_finConsEquiv_sq k
      ((stepToFun p).1, (ek (stepToFun p).2).1)
      ((stepToFun q).1, (ek (stepToFun q).2).1)
    have he1 (x : ConePt (IterSusp (k + 1) X)) :
        (e x).1 = finConsEquiv k ((stepToFun x).1, (ek (stepToFun x).2).1) := rfl
    have he2 (x : ConePt (IterSusp (k + 1) X)) :
        (e x).2 = (ek (stepToFun x).2).2 := rfl
    have hsq : coneDist (iterSuspDist (k + 1) dist) p q ^ 2 =
        dist (e p).1 (e q).1 ^ 2 + coneDist dist (e p).2 (e q).2 ^ 2 := by
      change coneDist (suspDist (iterSuspDist k dist)) p q ^ 2 = _
      rw [hstep, h1sq, he1, he1, he2, he2, hcons]
      ring
    rw [← hsq, Real.sqrt_sq (coneDist_nonneg _ p q)]

end OMA.P_mo_500323

theorem OMA.solution : type_of% @OMA.S_mo_500323.main :=
  OMA.P_mo_500323.main_aux
