import OMAReductions.R_Green17_green_17_variants_bklm_R2
import Mathlib

/-! The restricted progression correlation is bounded by a power of the averaged swap form. -/

open scoped BigOperators

namespace Green17Swap

private abbrev Word (n : ℕ) (A : Type*) := Fin n → A

private noncomputable def wt {n : ℕ} {A : Type*} (p : A → ℝ) (x : Word n A) :=
  ∏ i, p (x i)

private lemma wt_mul {n : ℕ} {A : Type*} (p q : A → ℝ) (x : Word n A) :
    wt (fun a => p a * q a) x = wt p x * wt q x := by
  simp [wt, Finset.prod_mul_distrib]

private lemma wt_sum {n : ℕ} {B : Type*} [Fintype B] (p : Fin n → B → ℝ) :
    (∑ y : Word n B, ∏ i, p i (y i)) = ∏ i, ∑ b, p i b := by
  classical
  simpa using (Finset.prod_univ_sum (fun _ => Finset.univ) p).symm

private lemma wt_total {n : ℕ} {A : Type*} [Fintype A] (p : A → ℝ) :
    ∑ x : Word n A, wt p x = (∑ a, p a) ^ n := by
  simp [wt, wt_sum]

private lemma cs {A : Type*} [Fintype A] (w u v : A → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * u x * v x) ^ 2 ≤ (∑ x, w x * u x ^ 2) * (∑ x, w x * v x ^ 2) := by
  classical
  have e (x : A) : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt (hw x)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (w x) * u x) (fun x => Real.sqrt (w x) * v x)
  simp only [mul_pow, e] at h
  have he (x : A) : Real.sqrt (w x) * u x * (Real.sqrt (w x) * v x) =
      w x * u x * v x := by calc
        _ = Real.sqrt (w x) ^ 2 * u x * v x := by ring
        _ = _ := by rw [e]
  simpa only [he] using h

private lemma cs_one {A : Type*} [Fintype A] (w u v : A → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) (hv : ∀ x, |v x| ≤ 1) :
    (∑ x, w x * u x * v x) ^ 2 ≤ ∑ x, w x * u x ^ 2 := by
  have h : (∑ x, w x * v x ^ 2) ≤ 1 := by
    rw [← ht]
    exact Finset.sum_le_sum fun x _ => by
      have hh := abs_le.mp (hv x)
      have hplus : 0 ≤ 1 + v x := by linarith [hh.1]
      have hsq : v x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) hplus]
      simpa using mul_le_mul_of_nonneg_left hsq (hw x)
  exact (cs w u v hw).trans (by
    simpa using mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun x _ => by positivity [hw x]))

private abbrev Law (A B C : Type*) := A → B → C → ℝ

private noncomputable def leftMass {A B C : Type*} [Fintype A] [Fintype C]
    (p : Law A B C) (b : B) := ∑ c, ∑ a, p a b c

private noncomputable def rightMass {A B C : Type*} [Fintype A] [Fintype B]
    (p : Law A B C) (c : C) := ∑ b, ∑ a, p a b c

private noncomputable def labelMass {A B C : Type*} [Fintype B] [Fintype C]
    (p : Law A B C) (a : A) := ∑ b, ∑ c, p a b c

private noncomputable def corr {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (f : A → ℝ) (g : B → ℝ) (h : C → ℝ) :=
  ∑ b, ∑ c, ∑ a, p a b c * (f a * g b * h c)

private noncomputable def liftLaw {A B C : Type*} (n : ℕ) (p : Law A B C) :
    Law (Word n A) (Word n B) (Word n C) :=
  fun a b c => ∏ i, p (a i) (b i) (c i)

private lemma leftMass_lift {A B C : Type*} [Fintype A] [Fintype C] (n : ℕ)
    (p : Law A B C) (b : Word n B) :
    leftMass (liftLaw n p) b = wt (leftMass p) b := by
  simp only [leftMass, liftLaw, wt]
  simp_rw [fun (c : Word n C) => wt_sum (fun i a => p a (b i) (c i))]
  exact wt_sum (fun i c => ∑ a, p a (b i) c)

private lemma rightMass_lift {A B C : Type*} [Fintype A] [Fintype B] (n : ℕ)
    (p : Law A B C) (c : Word n C) :
    rightMass (liftLaw n p) c = wt (rightMass p) c := by
  simp only [rightMass, liftLaw, wt]
  simp_rw [fun (b : Word n B) => wt_sum (fun i a => p a (b i) (c i))]
  exact wt_sum (fun i b => ∑ a, p a b (c i))

private lemma labelMass_lift {A B C : Type*} [Fintype B] [Fintype C] (n : ℕ)
    (p : Law A B C) (a : Word n A) :
    labelMass (liftLaw n p) a = wt (labelMass p) a := by
  simp only [labelMass, liftLaw, wt]
  simp_rw [fun (b : Word n B) => wt_sum (fun i c => p (a i) (b i) c)]
  exact wt_sum (fun i b => ∑ c, p (a i) b c)

private noncomputable def walk {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) : Law (A × A × A) B C :=
  fun a b c => ∑ d : C, ∑ e : B,
    p a.1 b d * p a.2.1 e d * p a.2.2 e c / (rightMass p d * leftMass p e)

private lemma leftMass_ge {A B C : Type*} [Fintype A] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (a b c) : p a b c ≤ leftMass p b := by
  exact (Finset.single_le_sum (f := fun a => p a b c) (fun a _ => hp a b c)
    (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun c => ∑ a, p a b c)
      (fun c _ => Finset.sum_nonneg fun a _ => hp a b c) (Finset.mem_univ c))

private lemma rightMass_ge {A B C : Type*} [Fintype A] [Fintype B]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (a b c) : p a b c ≤ rightMass p c := by
  exact (Finset.single_le_sum (f := fun a => p a b c) (fun a _ => hp a b c)
    (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun b => ∑ a, p a b c)
      (fun b _ => Finset.sum_nonneg fun a _ => hp a b c) (Finset.mem_univ b))

private lemma walk_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (a b c) : 0 ≤ walk p a b c := by
  unfold walk
  apply Finset.sum_nonneg
  intro d _
  apply Finset.sum_nonneg
  intro e _
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (hp ..) (hp ..)) (hp ..)
  · exact mul_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hp ..)
      (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun a _ => hp ..)

private lemma walk_pos {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c)
    {a₁ a₂ a₃ : A} {b e : B} {c d : C}
    (h₁ : 0 < p a₁ b d) (h₂ : 0 < p a₂ e d) (h₃ : 0 < p a₃ e c) :
    0 < walk p (a₁, a₂, a₃) b c := by
  have hl := h₃.trans_le (leftMass_ge p hp a₃ e c)
  have hr := h₁.trans_le (rightMass_ge p hp a₁ b d)
  let F (d : C) (e : B) :=
    p a₁ b d * p a₂ e d * p a₃ e c / (rightMass p d * leftMass p e)
  have hF (d : C) (e : B) : 0 ≤ F d e := by
    unfold F
    exact div_nonneg (mul_nonneg (mul_nonneg (hp ..) (hp ..)) (hp ..))
      (mul_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hp ..)
        (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun a _ => hp ..))
  have hpos : 0 < F d e := by dsimp [F]; positivity
  exact hpos.trans_le ((Finset.single_le_sum (f := F d) (fun e _ => hF d e)
    (Finset.mem_univ e)).trans (Finset.single_le_sum (f := fun d => ∑ e, F d e)
      (fun d _ => Finset.sum_nonneg fun e _ => hF d e) (Finset.mem_univ d)))

private def zip3 {A B C : Type*} {n : ℕ} (a : Word n A) (b : Word n B) (c : Word n C) :
    Word n (A × B × C) := fun i => (a i, b i, c i)

private def zipEquiv (n : ℕ) (A B C : Type*) :
    Word n A × Word n B × Word n C ≃ Word n (A × B × C) where
  toFun v := zip3 v.1 v.2.1 v.2.2
  invFun v := (fun i => (v i).1, fun i => (v i).2.1, fun i => (v i).2.2)
  left_inv := by rintro ⟨_, _, _⟩; rfl
  right_inv := by intro v; funext i; simp [zip3]

private lemma walk_lift {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) (p : Law A B C) (a₁ a₂ a₃ : Word n A) (b : Word n B) (c : Word n C) :
    walk (liftLaw n p) (a₁, a₂, a₃) b c = liftLaw n (walk p) (zip3 a₁ a₂ a₃) b c := by
  unfold walk
  simp only [liftLaw, leftMass_lift, rightMass_lift, wt, zip3, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  simp_rw [fun (d : Word n C) => wt_sum (fun i e =>
    p (a₁ i) (b i) (d i) * p (a₂ i) e (d i) * p (a₃ i) e (c i) /
      (rightMass p (d i) * leftMass p e))]
  exact wt_sum (fun i d => ∑ e, p (a₁ i) (b i) d * p (a₂ i) e d *
    p (a₃ i) e (c i) / (rightMass p d * leftMass p e))

private noncomputable def K {A B C : Type*} [Fintype A]
    (p : Law A B C) (f : A → ℝ) (b : B) (c : C) :=
  ∑ a, p a b c * f a

private noncomputable def alongR {A B C : Type*} [Fintype A] [Fintype B]
    (p : Law A B C) (f : A → ℝ) (g : B → ℝ) (c : C) :=
  (∑ b, K p f b c * g b) / rightMass p c

private noncomputable def alongL {A B C : Type*} [Fintype A] [Fintype C]
    (p : Law A B C) (f : A → ℝ) (h : C → ℝ) (b : B) :=
  (∑ c, K p f b c * h c) / leftMass p b

private lemma abs_K {A B C : Type*} [Fintype A]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (f : A → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (b : B) (c : C) :
    |K p f b c| ≤ ∑ a, p a b c := by
  unfold K
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul, abs_of_nonneg (hp a b c)]
  simpa using mul_le_mul_of_nonneg_left (hf a) (hp a b c)

private lemma abs_along {A B : Type*} [Fintype A] [Fintype B]
    (p : A → B → ℝ) (k : A → ℝ) (g : A → ℝ)
    (_hp : ∀ a b, 0 ≤ p a b) (hk : ∀ a, |k a| ≤ ∑ b, p a b)
    (hg : ∀ a, |g a| ≤ 1) :
    |(∑ a, k a * g a)| ≤ ∑ a, ∑ b, p a b := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul]
  calc |k a| * |g a| ≤ |k a| * 1 := mul_le_mul_of_nonneg_left (hg a) (abs_nonneg _)
    _ ≤ _ := by simpa using hk a

private lemma div_weight {u v : ℝ} (h : |u| ≤ v) :
    v * (u / v) = u ∧ |u / v| ≤ 1 := by
  have hv := (abs_nonneg u).trans h
  rcases hv.eq_or_lt with he | he
  · have hu : u = 0 := abs_eq_zero.mp (le_antisymm (h.trans he.symm.le) (abs_nonneg _))
    simp [hu]
  · constructor
    · field_simp
    · rwa [abs_div, abs_of_pos he, div_le_one he]

private lemma alongR_spec {A B C : Type*} [Fintype A] [Fintype B]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (f : A → ℝ) (g : B → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (hg : ∀ b, |g b| ≤ 1) (c : C) :
    rightMass p c * alongR p f g c = ∑ b, K p f b c * g b ∧ |alongR p f g c| ≤ 1 :=
  div_weight (abs_along (fun b a => p a b c) _ _ (fun b a => hp a b c)
    (fun b => abs_K p hp f hf b c) hg)

private lemma alongL_spec {A B C : Type*} [Fintype A] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (f : A → ℝ) (h : C → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (hh : ∀ c, |h c| ≤ 1) (b : B) :
    leftMass p b * alongL p f h b = ∑ c, K p f b c * h c ∧ |alongL p f h b| ≤ 1 :=
  div_weight (abs_along (fun c a => p a b c) _ _ (fun c a => hp a b c)
    (fun c => abs_K p hp f hf b c) hh)

private lemma corr_K {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (f : A → ℝ) (g : B → ℝ) (h : C → ℝ) :
    corr p f g h = ∑ b, ∑ c, K p f b c * g b * h c := by
  simp only [corr, K, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma walk_corr {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (f₁ f₂ f₃ : A → ℝ) (g : B → ℝ) (h : C → ℝ) :
    corr (walk p) (fun a => f₁ a.1 * f₂ a.2.1 * f₃ a.2.2) g h =
      ∑ e, ∑ d, K p f₂ e d * alongR p f₁ g d * alongL p f₃ h e := by
  classical
  let e : B × C × A × A × A × C × B ≃ B × C × C × A × B × A × A :=
    { toFun := fun ⟨b,c,a₁,a₂,a₃,d,e⟩ => (e,d,c,a₃,b,a₁,a₂)
      invFun := fun ⟨e,d,c,a₃,b,a₁,a₂⟩ => (b,c,a₁,a₂,a₃,d,e)
      left_inv := by rintro ⟨_,_,_,_,_,_,_⟩; rfl
      right_inv := by rintro ⟨_,_,_,_,_,_,_⟩; rfl }
  have he := Fintype.sum_equiv e
    (fun ⟨b,c,a₁,a₂,a₃,d,e⟩ =>
      p a₁ b d * p a₂ e d * p a₃ e c * (rightMass p d * leftMass p e)⁻¹ *
        (f₁ a₁ * f₂ a₂ * f₃ a₃ * g b * h c))
    (fun ⟨e,d,c,a₃,b,a₁,a₂⟩ =>
      p a₂ e d * f₂ a₂ * (p a₁ b d * f₁ a₁ * g b * (rightMass p d)⁻¹) *
        (p a₃ e c * f₃ a₃ * h c * (leftMass p e)⁻¹))
    (by rintro ⟨_,_,_,_,_,_,_⟩; dsimp [e]; rw [mul_inv_rev]; ring)
  simpa only [corr, walk, K, alongR, alongL, div_eq_mul_inv, Finset.sum_mul,
    Finset.mul_sum, Fintype.sum_prod_type] using he

private lemma walk_ineq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (ht : ∑ b, leftMass p b = 1)
    (f : A → ℝ) (g : B → ℝ) (h : C → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (hg : ∀ b, |g b| ≤ 1) (hh : ∀ c, |h c| ≤ 1) :
    ∃ H : C → ℝ, (∀ c, |H c| ≤ 1) ∧
      (corr p f g h) ^ 4 ≤ corr (walk p) (fun a => f a.1 * f a.2.1 * f a.2.2) g H := by
  let H := alongR p f g
  let U := alongL p f H
  have hH := fun c => (alongR_spec p hp f g hf hg c).2
  have hU := fun b => (alongL_spec p hp f H hf hH b).1
  have hr : ∑ c, rightMass p c = 1 := by
    rw [← ht]; exact Finset.sum_comm
  have e₁ (h : C → ℝ) : corr p f g h = ∑ c, rightMass p c * H c * h c := by
    rw [corr_K, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, (alongR_spec p hp f g hf hg c).1]
  have e₂ : corr p f g H = ∑ b, leftMass p b * U b * g b := by
    rw [corr_K]
    apply Finset.sum_congr rfl
    intro b _
    rw [hU, Finset.sum_mul]
    congr with c
    ring
  have e₃ : corr (walk p) (fun a => f a.1 * f a.2.1 * f a.2.2) g H =
      ∑ b, leftMass p b * U b ^ 2 := by
    rw [walk_corr]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ c, K p f b c * H c * U b) = _
    rw [← Finset.sum_mul, ← hU]
    ring
  have hc₁ := cs_one (rightMass p) H h
    (fun c => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hp a b c) hr hh
  have hc₂ := cs_one (leftMass p) U g
    (fun b => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun a _ => hp a b c) ht hg
  rw [← e₁] at hc₁
  rw [← e₂, ← e₃] at hc₂
  refine ⟨H, hH, ?_⟩
  calc (corr p f g h) ^ 4 = ((corr p f g h) ^ 2) ^ 2 := by ring
    _ ≤ (corr p f g H) ^ 2 := by
      apply pow_le_pow_left₀ (sq_nonneg _) _
      calc (corr p f g h) ^ 2 ≤ ∑ c, rightMass p c * H c ^ 2 := hc₁
        _ = corr p f g H := by rw [e₁]; simp only [pow_two, mul_assoc]
    _ ≤ _ := hc₂

private lemma collapseL {A B C : Type*} [Fintype A] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (a b c) :
    p a b c * alongL p (fun _ => 1) (fun _ => 1) b = p a b c := by
  have e : alongL p (fun _ => 1) (fun _ => 1) b = leftMass p b / leftMass p b := by
    simp [alongL, K, leftMass]
  rw [e]
  by_cases hm : leftMass p b = 0
  · have hz := le_antisymm ((leftMass_ge p hp a b c).trans hm.le) (hp a b c)
    simp [hz]
  · simp [hm]

private lemma collapseR {A B C : Type*} [Fintype A] [Fintype B]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (a b c) :
    p a b c * alongR p (fun _ => 1) (fun _ => 1) c = p a b c := by
  have e : alongR p (fun _ => 1) (fun _ => 1) c = rightMass p c / rightMass p c := by
    simp [alongR, K, rightMass]
  rw [e]
  by_cases hm : rightMass p c = 0
  · have hz := le_antisymm ((rightMass_ge p hp a b c).trans hm.le) (hp a b c)
    simp [hz]
  · simp [hm]

private lemma walk_first {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (f : A → ℝ)
    (hf : ∀ a, |f a| ≤ 1) :
    corr (walk p) (fun a => f a.1) (fun _ => 1) (fun _ => 1) =
      corr p f (fun _ => 1) (fun _ => 1) := by
  have e := walk_corr p f (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at e
  have he (b : B) (c : C) :
      K p (fun _ => 1) b c * alongR p f (fun _ => 1) c *
        alongL p (fun _ => 1) (fun _ => 1) b =
      (∑ a, p a b c) * alongR p f (fun _ => 1) c := by
    rw [mul_right_comm]
    simp [K, Finset.sum_mul, collapseL p hp]
  rw [e]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ c, rightMass p c * alongR p f (fun _ => 1) c) = _
  simp_rw [fun c => (alongR_spec p hp f (fun _ => 1) hf (fun _ => by simp) c).1, mul_one]
  rw [corr_K, Finset.sum_comm]
  simp

private lemma walk_left {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (g : B → ℝ)
    (hg : ∀ b, |g b| ≤ 1) :
    corr (walk p) (fun _ => 1) g (fun _ => 1) =
      corr p (fun _ => 1) g (fun _ => 1) := by
  have e := walk_corr p (fun _ => 1) (fun _ => 1) (fun _ => 1) g (fun _ => 1)
  simp only [mul_one] at e
  have he (b : B) (c : C) :
      K p (fun _ => 1) b c * alongR p (fun _ => 1) g c *
        alongL p (fun _ => 1) (fun _ => 1) b =
      (∑ a, p a b c) * alongR p (fun _ => 1) g c := by
    rw [mul_right_comm]
    simp [K, Finset.sum_mul, collapseL p hp]
  rw [e]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ c, rightMass p c * alongR p (fun _ => 1) g c) = _
  simp_rw [fun c => (alongR_spec p hp (fun _ => 1) g (fun _ => by simp) hg c).1]
  rw [corr_K, Finset.sum_comm]
  simp

private lemma walk_last {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (f : A → ℝ)
    (hf : ∀ a, |f a| ≤ 1) :
    corr (walk p) (fun a => f a.2.2) (fun _ => 1) (fun _ => 1) =
      corr p f (fun _ => 1) (fun _ => 1) := by
  have e := walk_corr p (fun _ => 1) (fun _ => 1) f (fun _ => 1) (fun _ => 1)
  simp only [one_mul] at e
  have he (b : B) (c : C) :
      K p (fun _ => 1) b c * alongR p (fun _ => 1) (fun _ => 1) c *
        alongL p f (fun _ => 1) b =
      (∑ a, p a b c) * alongL p f (fun _ => 1) b := by
    simp [K, Finset.sum_mul, collapseR p hp]
  rw [e]
  simp_rw [he]
  simp_rw [← Finset.sum_mul]
  change (∑ b, leftMass p b * alongL p f (fun _ => 1) b) = _
  simp_rw [fun b => (alongL_spec p hp f (fun _ => 1) hf (fun _ => by simp) b).1, mul_one]
  rw [corr_K]
  simp

private lemma total_corr {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) :
    (∑ b, leftMass p b) = corr p (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  simp [corr, leftMass]

private lemma walk_total {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) :
    (∑ b, leftMass (walk p) b) = ∑ b, leftMass p b := by
  rw [total_corr, total_corr p]
  exact walk_first p hp (fun _ => 1) (fun _ => by simp)

private lemma corr_swap {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (f : A → ℝ) (g : B → ℝ) (h : C → ℝ) :
    corr (fun b a c => p a b c) g f h = corr p f g h := by
  simp only [corr]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma corr_turn {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (f : A → ℝ) (g : B → ℝ) (h : C → ℝ) :
    corr (fun c b a => p a b c) h g f = corr p f g h := by
  simp only [corr]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma corr_rotate {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (f : A → ℝ) (g : B → ℝ) (h : C → ℝ) :
    corr (fun c a b => p a b c) h f g = corr p f g h := by
  exact (corr_turn (fun b a c => p a b c) g f h).trans (corr_swap p f g h)

private lemma lift_total {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (n : ℕ)
    (p : Law A B C) (hp : ∑ b, leftMass p b = 1) :
    (∑ b, leftMass (liftLaw n p) b) = 1 := by
  simp_rw [leftMass_lift]
  rw [wt_total, hp, one_pow]

private lemma walk_word_ineq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (n : ℕ)
    (p : Law A B C) (hp : ∀ a b c, 0 ≤ p a b c) (ht : ∑ b, leftMass p b = 1)
    (f : Word n A → ℝ) (g : Word n B → ℝ) (h : Word n C → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (hg : ∀ b, |g b| ≤ 1) (hh : ∀ c, |h c| ≤ 1) :
    ∃ H : Word n C → ℝ, (∀ c, |H c| ≤ 1) ∧
      (corr (liftLaw n p) f g h) ^ 4 ≤
        corr (liftLaw n (walk p))
          (fun a => f (fun i => (a i).1) * f (fun i => (a i).2.1) * f (fun i => (a i).2.2)) g H := by
  obtain ⟨H, hH, hh⟩ := walk_ineq (liftLaw n p)
    (fun a b c => Finset.prod_nonneg fun i _ => hp ..) (lift_total n p ht) f g h hf hg hh
  refine ⟨H, hH, hh.trans_eq ?_⟩
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  exact Fintype.sum_equiv (zipEquiv n A A A) _ _ (by
    rintro ⟨a₁,a₂,a₃⟩
    change walk _ (a₁,a₂,a₃) b c * _ = liftLaw _ _ (zip3 a₁ a₂ a₃) b c * _
    rw [walk_lift]
    rfl)

private lemma bounded_triple {A : Type*} (f : A → ℝ) (hf : ∀ a, |f a| ≤ 1)
    (a b c : A) : |f a * f b * f c| ≤ 1 := by
  simp only [abs_mul]
  calc |f a| * |f b| * |f c| ≤ 1 * 1 * 1 := by gcongr <;> apply hf
    _ = 1 := by norm_num

private def patch {n : ℕ} {A : Type*} (s : Word n Bool) (x y : Word n A) : Word n A :=
  fun i => if s i then x i else y i

private def flip {n : ℕ} {A : Type*} (s : Word n Bool) :
    Word n A × Word n A ≃ Word n A × Word n A where
  toFun x := (patch s x.2 x.1, patch s x.1 x.2)
  invFun x := (patch s x.2 x.1, patch s x.1 x.2)
  left_inv x := by
    apply Prod.ext <;> funext i <;> cases hs : s i <;> simp [patch, hs]
  right_inv x := by
    apply Prod.ext <;> funext i <;> cases hs : s i <;> simp [patch, hs]

private def toggle {n : ℕ} (s : Word n Bool) : Word n Bool ≃ Word n Bool where
  toFun t i := s i ^^ t i
  invFun t i := s i ^^ t i
  left_inv t := by funext i; cases hs : s i <;> cases ht : t i <;> simp [hs, ht]
  right_inv t := by funext i; cases hs : s i <;> cases ht : t i <;> simp [hs, ht]

private lemma flip_comp {n : ℕ} {A : Type*} (s t : Word n Bool)
    (x : Word n A × Word n A) : flip (toggle s t) x = flip t (flip s x) := by
  apply Prod.ext <;> funext i <;> cases hs : s i <;> cases ht : t i <;>
    simp [flip, toggle, patch, hs, ht]

private noncomputable def sym {n : ℕ} {A : Type*} (u : Word n A × Word n A → ℝ)
    (x : Word n A × Word n A) := 𝔼 s : Word n Bool, u (flip s x)

private lemma sym_flip {n : ℕ} {A : Type*} (u : Word n A × Word n A → ℝ)
    (s : Word n Bool) (x : Word n A × Word n A) : sym u (flip s x) = sym u x := by
  unfold sym
  exact (Fintype.expect_equiv (toggle s)
    (fun t => u (flip t (flip s x))) (fun t => u (flip t x))
    (fun t => congrArg u (flip_comp s t x).symm))

private noncomputable def swapForm {n : ℕ} {A : Type*} [Fintype A]
    (f g : Word n A → ℝ) :=
  𝔼 s : Word n Bool, 𝔼 x : Word n A × Word n A,
    f x.1 * g x.2 * (f (flip s x).1 * g (flip s x).2)

private lemma sym_sq {n : ℕ} {A : Type*} [Fintype A]
    (f g : Word n A → ℝ) :
    (𝔼 x : Word n A × Word n A, sym (fun x => f x.1 * g x.2) x ^ 2) = swapForm f g := by
  let u : Word n A × Word n A → ℝ := fun x => f x.1 * g x.2
  change (𝔼 x, sym u x ^ 2) = 𝔼 s : Word n Bool, 𝔼 x, u x * u (flip s x)
  calc
    (𝔼 x, sym u x ^ 2) = 𝔼 x, 𝔼 s : Word n Bool, u (flip s x) * sym u x := by
      simp only [← Finset.expect_mul, sym, pow_two]
    _ = 𝔼 s : Word n Bool, 𝔼 x, u (flip s x) * sym u x := Finset.expect_comm _ _ _
    _ = 𝔼 s : Word n Bool, 𝔼 x, u x * sym u x := by
      refine Finset.expect_congr rfl fun s _ => ?_
      exact (Fintype.expect_equiv (flip s) (fun x => u (flip s x) * sym u x)
        (fun x => u x * sym u x) (fun x => by rw [sym_flip]))
    _ = 𝔼 x, 𝔼 s : Word n Bool, u x * u (flip s x) := by
      rw [Finset.expect_comm Finset.univ Finset.univ (fun (_ : Word n Bool) x => u x * sym u x)]
      simp only [Fintype.expect_const, ← Finset.mul_expect, sym]
    _ = _ := Finset.expect_comm _ _ _

private noncomputable def rect {n : ℕ} {A : Type*} [Fintype A]
    (s : Word n Bool) (f : Word n A → ℝ) (x : Word n A × Word n A) :=
  𝔼 z : Word n A, f (patch s x.1 z) * f (patch s x.2 z)

private lemma expect_prod {A B : Type*} [Fintype A] [Fintype B] (F : A × B → ℝ) :
    (𝔼 x, F x) = 𝔼 a, 𝔼 b, F (a,b) := by
  simpa using Finset.expect_product (Finset.univ : Finset A) (Finset.univ : Finset B) F

private lemma rect_identity {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (s : Word n Bool) (f g : Word n A → ℝ) :
    (𝔼 x : Word n A × Word n A, f x.1 * g x.2 * (f (flip s x).1 * g (flip s x).2)) =
      𝔼 x, rect s f x * rect s g x := by
  let U : Type _ := Word n A × Word n A
  let M : U → ℝ := fun x => f x.1 * g x.2 * (f (flip s x).1 * g (flip s x).2)
  let e : U × U ≃ U × U :=
    { toFun := fun x =>
        ((patch s x.1.1 x.2.1, patch s x.1.2 x.2.2),
         (patch s x.2.1 x.1.1, patch s x.2.2 x.1.2))
      invFun := fun x =>
        ((patch s x.1.1 x.2.1, patch s x.1.2 x.2.2),
         (patch s x.2.1 x.1.1, patch s x.2.2 x.1.2))
      left_inv := by
        intro x; apply Prod.ext <;> apply Prod.ext <;> funext i <;>
          cases hs : s i <;> simp [patch, hs]
      right_inv := by
        intro x; apply Prod.ext <;> apply Prod.ext <;> funext i <;>
          cases hs : s i <;> simp [patch, hs] }
  have h (x : U × U) :
    M (e x).1 = (f (patch s x.1.1 x.2.1) * f (patch s x.1.2 x.2.1)) *
      (g (patch s x.1.1 x.2.2) * g (patch s x.1.2 x.2.2)) := by
    have e₁ : (flip s (e x).1).1 = patch s x.1.2 x.2.1 := by
      funext i; cases hs : s i <;> simp [e, flip, patch, hs]
    have e₂ : (flip s (e x).1).2 = patch s x.1.1 x.2.2 := by
      funext i; cases hs : s i <;> simp [e, flip, patch, hs]
    dsimp only [M]
    rw [e₁, e₂]
    dsimp [e]
    ring
  change (𝔼 x, M x) = _
  calc
    (𝔼 x, M x) = 𝔼 x : U, 𝔼 _ : U, M x := by simp only [Fintype.expect_const]
    _ = 𝔼 x : U × U, M x.1 := (expect_prod (fun x : U × U => M x.1)).symm
    _ = 𝔼 x : U × U, M (e x).1 := (Fintype.expect_equiv e _ _ fun _ => rfl).symm
    _ = _ := by
      simp only [h, expect_prod (A := U) (B := U)]
      apply Finset.expect_congr rfl
      intro x _
      change (𝔼 z : Word n A × Word n A, _) = _
      rw [expect_prod]
      simp only [rect, ← Finset.mul_expect, ← Finset.expect_mul]

private lemma swap_mixed {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (f g : Word n A → ℝ) : swapForm f g ≤ (swapForm f f + swapForm g g) / 2 := by
  unfold swapForm
  simp_rw [fun s => rect_identity s f g, fun s => rect_identity s f f,
    fun s => rect_identity s g g]
  have hp (s : Word n Bool) (x : Word n A × Word n A) :
      rect s f x * rect s g x ≤ (rect s f x * rect s f x + rect s g x * rect s g x) / 2 := by
    nlinarith [sq_nonneg (rect s f x - rect s g x)]
  have hh := Finset.expect_le_expect (s := Finset.univ) fun s _ =>
    Finset.expect_le_expect (s := Finset.univ) fun x _ => hp s x
  simpa only [div_eq_mul_inv, ← Finset.expect_mul, Finset.expect_add_distrib] using hh

private noncomputable def expectation {A : Type*} [Fintype A] (p F : A → ℝ) :=
  ∑ x, p x * F x

private noncomputable def push {A B : Type*} [Fintype A] (p : A → ℝ) (m : A → B) (b : B) : ℝ := by
  classical
  exact ∑ a, if m a = b then p a else 0

private lemma push_expect {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (m : A → B) (F : B → ℝ) :
    expectation (push p m) F = expectation p (F ∘ m) := by
  classical
  unfold expectation push
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private lemma push_wt {A B : Type*} [Fintype A] (n : ℕ) (p : A → ℝ) (m : A → B) :
    push (wt (n := n) p) (fun (x : Word n A) i => m (x i)) = wt (push p m) := by
  classical
  funext b
  unfold push wt
  rw [← wt_sum (fun i a => if m a = b i then p a else 0)]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (fun i => m (a i)) = b
  · have he (i : Fin n) : m (a i) = b i := congrFun h i
    simp [h, wt, he]
  · have he : ∃ i, m (a i) ≠ b i := by simpa [funext_iff] using h
    obtain ⟨i, hi⟩ := he
    rw [if_neg h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

private noncomputable def joint {A B C : Type*} (p : Law A B C) (x : A × B × C) :=
  p x.1 x.2.1 x.2.2

private lemma joint_corr {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (n : ℕ)
    (p : Law A B C) (f : Word n A → ℝ) (g : Word n B → ℝ) (h : Word n C → ℝ) :
    corr (liftLaw n p) f g h =
      expectation (wt (n := n) (joint p))
        (fun x => f (fun i => (x i).1) * g (fun i => (x i).2.1) * h (fun i => (x i).2.2)) := by
  let e : Word n B × Word n C × Word n A ≃ Word n (A × B × C) :=
    { toFun := fun x => zip3 x.2.2 x.1 x.2.1
      invFun := fun x => (fun i => (x i).2.1, fun i => (x i).2.2, fun i => (x i).1)
      left_inv := by rintro ⟨_,_,_⟩; rfl
      right_inv := by intro x; funext i; simp [zip3] }
  simpa only [corr, expectation, Fintype.sum_prod_type] using
    Fintype.sum_equiv e
      (fun x => liftLaw n p x.2.2 x.1 x.2.1 * (f x.2.2 * g x.1 * h x.2.1))
      (fun x => wt (joint p) x *
        (f (fun i => (x i).1) * g (fun i => (x i).2.1) * h (fun i => (x i).2.2))) (fun _ => rfl)

private lemma expectation_const {A : Type*} [Fintype A] (p : A → ℝ) (c : ℝ) :
    expectation p (fun _ => c) = (∑ a, p a) * c := by simp [expectation, Finset.sum_mul]

private lemma mass_joint {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) : (∑ x, joint p x) = ∑ b, leftMass p b := by
  simp only [joint, Fintype.sum_prod_type, leftMass]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

private lemma proj_joint {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) (f : A → ℝ) :
    expectation (joint p) (fun x => f x.1) = corr p f (fun _ => 1) (fun _ => 1) := by
  simp only [expectation, joint, corr, Fintype.sum_prod_type, mul_one]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

private abbrev Z := ZMod 3
private abbrev Z3 := Z × Z × Z

private def step (b : Bool) : Z := if b then 1 else 0

private def ap (x : Z × Bool) : Z3 := (x.1, x.1 + step x.2, x.1 + 2 • step x.2)

private noncomputable def p₀ : Law Z Z Z := fun x y z =>
  push (fun _ : Z × Bool => (1 / 6 : ℝ)) ap (x,y,z)

private lemma p₀_nn (x y z : Z) : 0 ≤ p₀ x y z := by
  classical
  unfold p₀ push
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma push_pos {A B : Type*} [Fintype A] (w : A → ℝ) (m : A → B)
    (hw : ∀ a, 0 ≤ w a) (a : A) (ha : 0 < w a) : 0 < push w m (m a) := by
  classical
  unfold push
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset A)) (f := fun u => if m u = m a then w u else 0)
    (fun u _ => by split_ifs <;> first | apply hw | rfl) (Finset.mem_univ a)
  exact ha.trans_le (by simpa using h)

private lemma p₀_pos (x : Z) (b : Bool) : 0 < p₀ x (x + step b) (x + 2 • step b) := by
  change 0 < push (fun _ : Z × Bool => (1 / 6 : ℝ)) ap (ap (x,b))
  exact push_pos _ _ (fun _ => by norm_num) (x,b) (by norm_num)

private lemma p₀_total : (∑ b, leftMass p₀ b) = 1 := by
  rw [← mass_joint]
  have e : joint p₀ = push (fun _ : Z × Bool => (1/6 : ℝ)) ap := by
    funext x; rcases x with ⟨a,b,c⟩; rfl
  rw [e]
  have h := push_expect (fun _ : Z × Bool => (1/6 : ℝ)) ap (fun _ => 1)
  simpa [expectation, Fintype.card_prod, Z, ZMod.card, Function.comp_def] using h

private noncomputable def p₁ : Law Z Z3 Z :=
  fun x y z => walk (fun a b c => p₀ b a c) y x z

private noncomputable def p₂ : Law Z Z3 Z3 :=
  fun x y z => walk (fun a b c => p₁ b c a) z x y

private noncomputable def p₃ : Law Z3 Z3 Z3 := walk p₂

private lemma p₁_nn (x : Z) (y : Z3) (z : Z) : 0 ≤ p₁ x y z :=
  walk_nonneg _ (fun a b c => p₀_nn b a c) y x z

private lemma p₂_nn (x : Z) (y z : Z3) : 0 ≤ p₂ x y z :=
  walk_nonneg _ (fun a b c => p₁_nn b c a) z x y

private lemma p₃_nn (x y z : Z3) : 0 ≤ p₃ x y z := walk_nonneg _ p₂_nn x y z

private lemma swap_total {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) : (∑ a, leftMass (fun b a c => p a b c) a) = ∑ b, leftMass p b := by
  simpa only [total_corr] using corr_swap p (fun _ => 1) (fun _ => 1) (fun _ => 1)

private lemma turn_total {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) : (∑ b, leftMass (fun c b a => p a b c) b) = ∑ b, leftMass p b := by
  simpa only [total_corr] using corr_turn p (fun _ => 1) (fun _ => 1) (fun _ => 1)

private lemma p₁_total : (∑ b, leftMass p₁ b) = 1 := by
  have e := (swap_total p₁).symm
  change (∑ b, leftMass p₁ b) = ∑ a, leftMass (walk (fun b a c => p₀ a b c)) a at e
  rw [e, walk_total _ (fun a b c => p₀_nn b a c), swap_total, p₀_total]

private lemma rotate_total {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A B C) : (∑ a, leftMass (fun c a b => p a b c) a) = ∑ b, leftMass p b := by
  simpa only [total_corr] using corr_rotate p (fun _ => 1) (fun _ => 1) (fun _ => 1)

private lemma p₂_total : (∑ b, leftMass p₂ b) = 1 := by
  have e := (rotate_total p₂).symm
  change (∑ b, leftMass p₂ b) = ∑ a, leftMass (walk (fun c a b => p₁ a b c)) a at e
  rw [e, walk_total _ (fun a b c => p₁_nn b c a), rotate_total, p₁_total]

private lemma p₃_total : (∑ b, leftMass p₃ b) = 1 := by
  rw [p₃, walk_total _ p₂_nn, p₂_total]

private lemma p₂_proj (f : Z → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    corr p₂ f (fun _ => 1) (fun _ => 1) = corr p₀ f (fun _ => 1) (fun _ => 1) := by
  calc corr p₂ f (fun _ => 1) (fun _ => 1) =
      corr (walk (fun c a b => p₁ a b c)) (fun _ => 1) f (fun _ => 1) :=
        (corr_rotate p₂ f (fun _ => 1) (fun _ => 1)).symm
    _ = corr (fun c a b => p₁ a b c) (fun _ => 1) f (fun _ => 1) :=
      walk_left _ (fun c a b => p₁_nn a b c) f hf
    _ = corr p₁ f (fun _ => 1) (fun _ => 1) := corr_rotate p₁ f _ _
    _ = corr (walk (fun b a c => p₀ a b c)) (fun _ => 1) f (fun _ => 1) :=
        (corr_swap p₁ f (fun _ => 1) (fun _ => 1)).symm
    _ = corr (fun b a c => p₀ a b c) (fun _ => 1) f (fun _ => 1) :=
      walk_left _ (fun b a c => p₀_nn a b c) f hf
    _ = _ := corr_swap p₀ f _ _

private lemma p₁_repeat {x y z : Z} (h : 0 < p₀ x y z) :
    0 < p₁ x (y,y,y) z :=
  walk_pos (fun a b c => p₀ b a c) (fun a b c => p₀_nn b a c) h h h

private lemma p₁_full (x z : Z) : ∃ y, 0 < p₁ x y z := by
  have he : ∀ x z : Z, ∃ b₁ b₂ b₃ : Bool,
      z = (x + 2 • step b₁ - 2 • step b₂) + 2 • step b₃ := by decide
  obtain ⟨b₁,b₂,b₃,rfl⟩ := he x z
  let e := x + 2 • step b₁ - 2 • step b₂
  have h₁ := p₀_pos x b₁
  have h₂ : 0 < p₀ e (e + step b₂) (x + 2 • step b₁) := by
    simpa [e] using p₀_pos e b₂
  have h₃ := p₀_pos e b₃
  exact ⟨_, walk_pos (fun a b c => p₀ b a c) (fun a b c => p₀_nn b a c) h₁ h₂ h₃⟩

private lemma p₂_full (a b : Z) (y : Z3) (z : Z) (h : 0 < p₁ b y z) :
    ∃ v, 0 < p₂ a y v := by
  have he : ∀ a b : Z, ∃ d e : Bool, a + step d = b + step e := by decide
  obtain ⟨d,e,hde⟩ := he a b
  let k := b + step e
  have h₁ := p₁_repeat (p₀_pos a d)
  change 0 < p₁ a (a + step d,a + step d,a + step d) (a + 2 • step d) at h₁
  rw [hde] at h₁
  have h₂ := p₁_repeat (p₀_pos b e)
  refine ⟨(a + 2 • step d,b + 2 • step e,z), ?_⟩
  change 0 < walk (fun c a b => p₁ a b c) _ a y
  exact walk_pos (fun c a b => p₁ a b c) (fun c a b => p₁_nn a b c)
    (b := a) (e := b) (c := y) (d := (k,k,k)) h₁ h₂ h

private lemma p₂_repeat {x z : Z} {y : Z3} (h : 0 < p₁ x y z) :
    0 < p₂ x y (z,z,z) :=
  walk_pos (fun c a b => p₁ a b c) (fun c a b => p₁_nn a b c) h h h

private noncomputable def yGood (b : Z) : Z3 := Classical.choose (p₁_full b 0)

private lemma yGood_pos (b : Z) : 0 < p₁ b (yGood b) 0 := Classical.choose_spec (p₁_full b 0)

private abbrev T := Z3 × Z3 × Z3
private abbrev G := Z × Z × Bool

private def goodLabel (a b : Z) (s : Bool) : Z3 :=
  if s then (b,a,a) else (a,a,b)

private noncomputable def goodMap (x : G) : T :=
  (goodLabel x.1 x.2.1 x.2.2, yGood x.2.1, (0,0,0))

private lemma good_pos (x : G) : 0 < joint p₃ (goodMap x) := by
  rcases x with ⟨a,b,s⟩
  have ha := p₂_repeat (yGood_pos a)
  have hb := p₂_repeat (yGood_pos b)
  obtain ⟨v,hv⟩ := p₂_full a b (yGood b) 0 (yGood_pos b)
  cases s
  · exact walk_pos p₂ p₂_nn hv hv hb
  · exact walk_pos p₂ p₂_nn hb ha ha

private lemma p₀_expect (n : ℕ) (f g h : 𝔽₃ n → ℝ) :
    corr (liftLaw n p₀) f g h =
      (∑ x : 𝔽₃ n, ∑ b : Word n Bool,
        f x * g (x + fun i => step (b i)) * h (x + 2 • fun i => step (b i))) / (6 : ℝ) ^ n := by
  rw [joint_corr]
  change expectation (wt (push (fun _ : Z × Bool => (1/6 : ℝ)) ap)) _ = _
  rw [← push_wt, push_expect]
  let e : (𝔽₃ n × Word n Bool) ≃ Word n (Z × Bool) :=
    { toFun := fun x i => (x.1 i,x.2 i)
      invFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      left_inv := by rintro ⟨_,_⟩; rfl
      right_inv := by intro x; funext i; apply Prod.ext <;> rfl }
  unfold expectation
  refine (Fintype.sum_equiv e.symm _ (fun x => (1 / 6 : ℝ) ^ n *
    (f x.1 * g (x.1 + fun i => step (x.2 i)) * h (x.1 + 2 • fun i => step (x.2 i)))) ?_).trans ?_
  · intro x
    simp [wt, ap, e]
    rfl
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
    simp [div_eq_mul_inv, mul_comm, inv_pow]

private lemma progression_paths (n : ℕ) (f g h : 𝔽₃ n → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) :
    ∃ U V : Word n Z3 → ℝ, (∀ x, |U x| ≤ 1) ∧ (∀ x, |V x| ≤ 1) ∧
      (corr (liftLaw n p₀) f g h) ^ 64 ≤
        corr (liftLaw n p₃) (fun x => f (fun i => (x i).1) *
          f (fun i => (x i).2.1) * f (fun i => (x i).2.2)) U V := by
  obtain ⟨H,hH,h₁⟩ := walk_word_ineq n (fun a b c => p₀ b a c)
    (fun a b c => p₀_nn b a c) ((swap_total p₀).trans p₀_total) g f h hg hf hh
  let U : Word n Z3 → ℝ := fun x => g (fun i => (x i).1) * g (fun i => (x i).2.1) *
    g (fun i => (x i).2.2)
  have hU : ∀ x, |U x| ≤ 1 := fun x => bounded_triple g hg _ _ _
  change (corr (fun a b c => liftLaw n p₀ b a c) g f h) ^ 4 ≤
    corr (fun a b c => liftLaw n p₁ b a c) U f H at h₁
  rw [corr_swap (liftLaw n p₀) f g h, corr_swap (liftLaw n p₁) f U H] at h₁
  obtain ⟨U',hU',h₂⟩ := walk_word_ineq n (fun c a b => p₁ a b c)
    (fun c a b => p₁_nn a b c) ((rotate_total p₁).trans p₁_total) H f U hH hf hU
  let V : Word n Z3 → ℝ := fun x => H (fun i => (x i).1) * H (fun i => (x i).2.1) *
    H (fun i => (x i).2.2)
  have hV : ∀ x, |V x| ≤ 1 := fun x => bounded_triple H hH _ _ _
  change (corr (fun c a b => liftLaw n p₁ a b c) H f U) ^ 4 ≤
    corr (fun c a b => liftLaw n p₂ a b c) V f U' at h₂
  rw [corr_rotate (liftLaw n p₁) f U H, corr_rotate (liftLaw n p₂) f U' V] at h₂
  obtain ⟨W,hW,h₃⟩ := walk_word_ineq n p₂ p₂_nn p₂_total f U' V hf hU' hV
  refine ⟨U',W,hU',hW,?_⟩
  calc (corr (liftLaw n p₀) f g h) ^ 64 =
      (((corr (liftLaw n p₀) f g h) ^ 4) ^ 4) ^ 4 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h₁ 4).trans h₂) 4).trans h₃

private noncomputable def uniform (A : Type*) [Fintype A] : A → ℝ :=
  fun _ => (Fintype.card A : ℝ)⁻¹

private lemma uniform_total (A : Type*) [Fintype A] [Nonempty A] :
    ∑ a, uniform A a = 1 := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform, h]

private lemma uniform_nn (A : Type*) [Fintype A] (x : A) : 0 ≤ uniform A x := by
  unfold uniform
  positivity

private lemma uniform_expect {A : Type*} [Fintype A] (F : A → ℝ) :
    expectation (uniform A) F = 𝔼 a, F a := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [expectation, uniform, ← Finset.mul_sum, div_eq_inv_mul]

private lemma uniform_wt (n : ℕ) (A : Type*) [Fintype A] :
    wt (n := n) (uniform A) = uniform (Word n A) := by
  funext x
  simp [wt, uniform, Fintype.card_fun, inv_pow]

private lemma expectation_prod {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (F : A × B → ℝ) :
    expectation (fun x => p x.1 * q x.2) F =
      expectation p (fun a => expectation q (fun b => F (a,b))) := by
  simp [expectation, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

private def zip₂ {n : ℕ} {A B : Type*} :
    Word n A × Word n B ≃ Word n (A × B) where
  toFun x i := (x.1 i, x.2 i)
  invFun x := (fun i => (x i).1, fun i => (x i).2)
  left_inv := by rintro ⟨_,_⟩; rfl
  right_inv := by intro x; funext i; apply Prod.ext <;> rfl

private lemma wt_expect_prod {n : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (F : Word n (A × B) → ℝ) :
    expectation (wt (fun x => p x.1 * q x.2)) F =
      expectation (wt p) (fun a => expectation (wt q) (fun b => F (zip₂ (a,b)))) := by
  rw [← expectation_prod (wt p) (wt q) (fun x => F (zip₂ x))]
  apply Fintype.sum_equiv zip₂.symm
  intro x
  simp [wt, zip₂, Finset.prod_mul_distrib]

private lemma expect_cs {A : Type*} [Fintype A] (p F G : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) (hG : ∀ a, |G a| ≤ 1) :
    (expectation p (fun a => F a * G a)) ^ 2 ≤ expectation p (fun a => F a ^ 2) := by
  simpa only [expectation, mul_assoc] using cs_one p F G hp ht hG

private lemma expectation_mono {A : Type*} [Fintype A] (p F G : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (h : ∀ a, F a ≤ G a) :
    expectation p F ≤ expectation p G :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hp a)

private lemma expectation_mean {A : Type*} [Fintype A] (p F G : A → ℝ) :
    expectation p (fun a => (F a + G a) / 2) =
      (expectation p F + expectation p G) / 2 := by
  simp [expectation, mul_add, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]

private def end₁ (t : T) : Z := t.1.1
private def end₃ (t : T) : Z := t.1.2.2

private lemma good_marginal (j : Z → ℝ) :
    expectation (uniform G) (j ∘ end₁ ∘ goodMap) = expectation (uniform Z) j ∧
    expectation (uniform G) (j ∘ end₃ ∘ goodMap) = expectation (uniform Z) j := by
  have e : (∑ a : Z, ∑ b : Z, (j a + j b)) = 6 * ∑ a, j a := by
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_add_distrib)]
    simp [Finset.sum_add_distrib, Z, ZMod.card]
    rw [← Finset.mul_sum Finset.univ j (3 : ℝ)]
    ring
  constructor <;>
    simp [expectation, uniform, Function.comp_def, goodMap, end₁, end₃, goodLabel,
      Fintype.card_prod, Fintype.sum_prod_type, Fintype.sum_bool, Z, ZMod.card,
      ← mul_add, ← Finset.mul_sum, add_comm, e] <;> ring

private lemma original_marginal (j : Z → ℝ) :
    corr p₀ j (fun _ => 1) (fun _ => 1) = expectation (uniform Z) j := by
  rw [← proj_joint]
  change expectation (push (fun _ : Z × Bool => (1/6 : ℝ)) ap) _ = _
  rw [push_expect]
  simp [expectation, Fintype.sum_prod_type, Fintype.sum_bool, Function.comp_def,
    ap, uniform, Z, ZMod.card]
  apply Finset.sum_congr rfl
  intro x _
  ring

private lemma final_marginals (j : Z → ℝ) (hj : ∀ a, |j a| ≤ 1) :
    expectation (joint p₃) (j ∘ end₁) = expectation (uniform Z) j ∧
    expectation (joint p₃) (j ∘ end₃) = expectation (uniform Z) j := by
  constructor
  · change expectation (joint p₃) (fun a => (fun x : Z3 => j x.1) a.1) = _
    rw [proj_joint p₃ (fun x : Z3 => j x.1), p₃]
    exact (walk_first p₂ p₂_nn j hj).trans ((p₂_proj j hj).trans (original_marginal j))
  · change expectation (joint p₃) (fun a => (fun x : Z3 => j x.2.2) a.1) = _
    rw [proj_joint p₃ (fun x : Z3 => j x.2.2), p₃]
    exact (walk_last p₂ p₂_nn j hj).trans ((p₂_proj j hj).trans (original_marginal j))

private noncomputable def goodWeight : T → ℝ := push (uniform G) goodMap

private lemma goodWeight_nn (x : T) : 0 ≤ goodWeight x := by
  classical
  unfold goodWeight push
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> first | exact uniform_nn _ _ | rfl

private lemma goodWeight_total : ∑ a, goodWeight a = 1 := by
  have h := push_expect (uniform G) goodMap (fun _ => 1)
  simpa [goodWeight, expectation, Function.comp_def, uniform_total] using h

private lemma decomposition : ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    ∃ q : T → ℝ, (∀ t, 0 ≤ q t) ∧ (∑ t, q t) = 1 ∧
      (∀ t, joint p₃ t = α * goodWeight t + (1 - α) * q t) ∧
      push q end₁ = uniform Z ∧ push q end₃ = uniform Z := by
  classical
  have ht (x : T) : goodWeight x ≤ 1 := by
    rw [← goodWeight_total]
    exact Finset.single_le_sum (fun a _ => goodWeight_nn a) (Finset.mem_univ x)
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun a => joint p₃ (goodMap a))
    (Finset.univ_nonempty (α := G))
  let α := min (1/2 : ℝ) (joint p₃ (goodMap k))
  have hα : 0 < α := lt_min (by norm_num) (good_pos k)
  have hα' : α < 1 := (min_le_left ..).trans_lt (by norm_num)
  have hdom (t : T) : α * goodWeight t ≤ joint p₃ t := by
    by_cases h : ∃ a, goodMap a = t
    · obtain ⟨a,rfl⟩ := h
      calc α * goodWeight (goodMap a) ≤ α := by
            simpa using mul_le_mul_of_nonneg_left (ht (goodMap a)) hα.le
        _ ≤ _ := (min_le_right ..).trans (hk a (Finset.mem_univ a))
    · have hz : goodWeight t = 0 := by simp [goodWeight, push, fun a => not_exists.mp h a]
      rw [hz, mul_zero]
      exact p₃_nn _ _ _
  let q : T → ℝ := fun t => (joint p₃ t - α * goodWeight t) / (1 - α)
  have hq (t : T) : 0 ≤ q t := div_nonneg (sub_nonneg.mpr (hdom t)) (by linarith)
  have he (t : T) : joint p₃ t = α * goodWeight t + (1-α)*q t := by
    dsimp [q]
    have hn : 1 - α ≠ 0 := by linarith
    field_simp
    ring
  have hm : ∑ t, joint p₃ t = 1 := (mass_joint p₃).trans p₃_total
  have hq' : ∑ t, q t = 1 := by
    simp only [q, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hm,
      goodWeight_total, mul_one]
    exact div_self (by linarith)
  refine ⟨α,hα,hα',q,hq,hq',he,?_,?_⟩ <;>
    funext a
  all_goals
    let j : Z → ℝ := fun x => if x = a then 1 else 0
    have hj : ∀ x, |j x| ≤ 1 := by intro x; dsimp [j]; split_ifs <;> norm_num
    have aux (e : T → Z) (h₁ : expectation (joint p₃) (j ∘ e) = expectation (uniform Z) j)
        (h₂ : expectation (uniform G) (j ∘ e ∘ goodMap) = expectation (uniform Z) j) :
        push q e a = uniform Z a := by
      have h₃ : expectation (goodWeight) (j ∘ e) = expectation (uniform Z) j :=
        (push_expect _ _ _).trans h₂
      have h₄ : expectation q (j ∘ e) = expectation (uniform Z) j := by
        have eq := congrArg (fun w => expectation w (j ∘ e)) (funext he)
        simp only [expectation, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at eq
        change expectation (joint p₃) (j ∘ e) =
          α * expectation goodWeight (j ∘ e) + (1-α) * expectation q (j ∘ e) at eq
        rw [h₁,h₃] at eq
        exact (mul_left_cancel₀ (show 1 - α ≠ 0 by linarith) (by linarith))
      have h₅ := (push_expect q e j).trans h₄
      simpa [expectation, j, mul_ite] using h₅
  · exact aux end₁ (final_marginals j hj).1 (good_marginal j).1
  · exact aux end₃ (final_marginals j hj).2 (good_marginal j).2

private noncomputable def bern (α : ℝ) (s : Bool) := if s then α else 1 - α

private lemma bern_total (α : ℝ) : ∑ s, bern α s = 1 := by
  simp [Fintype.sum_bool, bern]

private noncomputable def outer (α : ℝ) (q : T → ℝ) (x : Bool × T) :=
  bern α x.1 * q x.2

private noncomputable def select (x : (Bool × T) × G) : T :=
  if x.1.1 then goodMap x.2 else x.1.2

private lemma push_select (α : ℝ) (q : T → ℝ) (hq : ∑ t, q t = 1)
    (he : ∀ t, joint p₃ t = α * goodWeight t + (1 - α) * q t) :
    push (fun x : (Bool × T) × G => outer α q x.1 * uniform G x.2) select = joint p₃ := by
  classical
  funext t
  let F : T → ℝ := fun x => if x = t then 1 else 0
  have hF (p : T → ℝ) : expectation p F = p t := by simp [expectation, F, mul_ite]
  calc push (fun x : (Bool × T) × G => outer α q x.1 * uniform G x.2) select t =
      expectation (fun x : (Bool × T) × G => outer α q x.1 * uniform G x.2) (F ∘ select) := by
        rw [← push_expect, hF]
    _ = (1 - α) * q t + α * goodWeight t := by
      have et (x : T) : expectation (uniform G) (fun a => F (select ((true,x),a))) =
          goodWeight t := by
        change expectation (uniform G) (F ∘ goodMap) = _
        exact (push_expect (uniform G) goodMap F).symm.trans (hF goodWeight)
      have ef (x : T) : expectation (uniform G) (fun a => F (select ((false,x),a))) =
          F x := by
        change expectation (uniform G) (fun _ => F x) = _
        rw [expectation_const, uniform_total, one_mul]
      rw [expectation_prod]
      change (∑ x : Bool × T, outer α q x *
        expectation (uniform G) (fun a => F (select (x,a)))) = _
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [et, ef, outer, bern, Bool.false_eq_true, if_false, if_true, mul_assoc,
        ← Finset.mul_sum, ← Finset.sum_mul, hq, one_mul]
      change α * goodWeight t + (1 - α) * expectation q F = _
      rw [hF, add_comm]
    _ = _ := by rw [he, add_comm]

private noncomputable def integrateGood {n : ℕ} (f : 𝔽₃ n → ℝ) (U V : Word n Z3 → ℝ)
    (k : Word n (Bool × T)) :=
  𝔼 a : Word n G,
    let t : Word n T := fun i => select (k i,a i)
    f (fun i => end₁ (t i)) * f (fun i => (t i).1.2.1) * f (fun i => end₃ (t i)) *
      U (fun i => (t i).2.1) * V (fun i => (t i).2.2)

private def restrictWord {n : ℕ} (f : 𝔽₃ n → ℝ) (k : Word n (Bool × T)) (e : T → Z) :=
  fun a => f (patch (fun i => (k i).1) a (fun i => e (k i).2))

private lemma conditional_swap {n : ℕ} (f : 𝔽₃ n → ℝ) (U V : Word n Z3 → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (hU : ∀ a, |U a| ≤ 1) (hV : ∀ a, |V a| ≤ 1)
    (k : Word n (Bool × T)) :
    integrateGood f U V k ^ 2 ≤
      (swapForm (restrictWord f k end₁) (restrictWord f k end₁) +
        swapForm (restrictWord f k end₃) (restrictWord f k end₃)) / 2 := by
  let e : (𝔽₃ n × 𝔽₃ n) × Word n Bool ≃ Word n G :=
    { toFun := fun x => zip3 x.1.1 x.1.2 x.2
      invFun := fun x => ((fun i => (x i).1, fun i => (x i).2.1), fun i => (x i).2.2)
      left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
      right_inv := by intro x; funext i; simp [zip3] }
  let q := fun i => (k i).1
  let D : 𝔽₃ n × 𝔽₃ n → ℝ := fun x =>
    f (patch q x.1 (fun i => (k i).2.1.2.1)) *
      U (patch q (fun i => yGood (x.2 i)) (fun i => (k i).2.2.1)) *
      V (patch q (fun _ => (0,0,0)) (fun i => (k i).2.2.2))
  let F := restrictWord f k end₁
  let H := restrictWord f k end₃
  let A : 𝔽₃ n × 𝔽₃ n → ℝ := fun x => sym (fun y => F y.1 * H y.2) x
  have he : integrateGood f U V k =
      𝔼 x : 𝔽₃ n × 𝔽₃ n, A x * D x := by
    unfold integrateGood
    rw [← Fintype.expect_equiv e _ _ (fun _ => rfl), expect_prod]
    apply Finset.expect_congr rfl
    intro x _
    change (𝔼 s : Word n Bool, _) = (𝔼 s : Word n Bool, F (flip s x).1 * H (flip s x).2) * D x
    rw [Finset.expect_mul]
    apply Finset.expect_congr rfl
    intro s _
    let t : Word n T := fun i => select (k i, (e (x,s)) i)
    have h₁ : (fun i => end₁ (t i)) = patch q (flip s x).1 (fun i => end₁ (k i).2) := by
      funext i; cases hk : (k i).1 <;> cases hs : s i <;>
        simp [t, e, zip3, select, goodMap, goodLabel, end₁, flip, patch, q, hk, hs]
    have h₂ : (fun i => (t i).1.2.1) = patch q x.1 (fun i => (k i).2.1.2.1) := by
      funext i; cases hk : (k i).1 <;> cases hs : s i <;>
        simp [t, e, zip3, select, goodMap, goodLabel, patch, q, hk, hs]
    have h₃ : (fun i => end₃ (t i)) = patch q (flip s x).2 (fun i => end₃ (k i).2) := by
      funext i; cases hk : (k i).1 <;> cases hs : s i <;>
        simp [t, e, zip3, select, goodMap, goodLabel, end₃, flip, patch, q, hk, hs]
    have h₄ : (fun i => (t i).2.1) = patch q (fun i => yGood (x.2 i)) (fun i => (k i).2.2.1) := by
      funext i; cases hk : (k i).1 <;> simp [t, e, zip3, select, goodMap, patch, q, hk]
    have h₅ : (fun i => (t i).2.2) = patch q (fun _ => (0,0,0)) (fun i => (k i).2.2.2) := by
      funext i; cases hk : (k i).1 <;> simp [t, e, zip3, select, goodMap, patch, q, hk]
    change f (fun i => end₁ (t i)) * f (fun i => (t i).1.2.1) * f (fun i => end₃ (t i)) *
      U (fun i => (t i).2.1) * V (fun i => (t i).2.2) = _
    rw [h₁,h₂,h₃,h₄,h₅]
    dsimp [F,H,D,restrictWord,q]
    ring
  rw [he]
  have hD (x : 𝔽₃ n × 𝔽₃ n) : |D x| ≤ 1 := by
    simp only [D, abs_mul]
    have h₁ := hf (patch q x.1 (fun i => (k i).2.1.2.1))
    have h₂ := hU (patch q (fun i => yGood (x.2 i)) (fun i => (k i).2.2.1))
    have h₃ := hV (patch q (fun _ => (0,0,0)) (fun i => (k i).2.2.2))
    have h₄ := mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one
    have h₅ := mul_le_mul h₄ h₃ (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ) * 1)
    simpa only [one_mul] using h₅
  have hc := expect_cs (uniform (𝔽₃ n × 𝔽₃ n)) A D (uniform_nn _) (uniform_total _) hD
  simp only [uniform_expect, A, sym_sq] at hc
  exact hc.trans (swap_mixed F H)

private lemma outer_swap {n : ℕ} (α : ℝ) (q : T → ℝ) (e : T → Z)
    (he : push q e = uniform Z) (f : 𝔽₃ n → ℝ) :
    expectation (wt (outer α q)) (fun k =>
      swapForm (restrictWord f k e) (restrictWord f k e)) =
      expectation (wt (bern α)) (fun s => 𝔼 z : 𝔽₃ n,
        swapForm (fun a => f (patch s a z)) (fun a => f (patch s a z))) := by
  unfold outer
  rw [wt_expect_prod]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (fun x : ℝ => wt (bern α) s * x)
  let F : 𝔽₃ n → ℝ := fun z =>
    swapForm (fun a => f (patch s a z)) (fun a => f (patch s a z))
  change expectation (wt q) (F ∘ (fun (b : Word n T) i => e (b i))) = 𝔼 z, F z
  rw [← push_expect, push_wt, he, uniform_wt, uniform_expect]

private lemma correlation_swap {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (q : T → ℝ) (hq : ∀ t, 0 ≤ q t) (hq' : ∑ t, q t = 1)
    (he : ∀ t, joint p₃ t = α * goodWeight t + (1 - α) * q t)
    (h₁ : push q end₁ = uniform Z) (h₃ : push q end₃ = uniform Z)
    (f : 𝔽₃ n → ℝ) (U V : Word n Z3 → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (hU : ∀ a, |U a| ≤ 1) (hV : ∀ a, |V a| ≤ 1) :
    (corr (liftLaw n p₃) (fun x => f (fun i => (x i).1) *
      f (fun i => (x i).2.1) * f (fun i => (x i).2.2)) U V) ^ 2 ≤
    expectation (wt (bern α)) (fun s => 𝔼 z : 𝔽₃ n,
      swapForm (fun a => f (patch s a z)) (fun a => f (patch s a z))) := by
  have eq : corr (liftLaw n p₃) (fun x => f (fun i => (x i).1) *
      f (fun i => (x i).2.1) * f (fun i => (x i).2.2)) U V =
        expectation (wt (outer α q)) (integrateGood f U V) := by
    rw [joint_corr, ← push_select α q hq' he, ← push_wt n _ select, push_expect, wt_expect_prod]
    apply Finset.sum_congr rfl
    intro k _
    simp only [uniform_wt, uniform_expect]
    rfl
  rw [eq]
  have hw (x : Word n (Bool × T)) : 0 ≤ wt (outer α q) x := by
    exact Finset.prod_nonneg fun i _ => mul_nonneg
      (by cases (x i).1 <;> simp [bern, hα, sub_nonneg.mpr hα']) (hq _)
  have htot : ∑ x : Word n (Bool × T), wt (outer α q) x = 1 := by
    rw [wt_total]
    simp [outer, Fintype.sum_prod_type, ← Finset.mul_sum, hq', bern, Fintype.sum_bool]
  have hc := expect_cs (wt (outer α q)) (integrateGood f U V) (fun _ => 1)
    hw htot (fun _ => by simp)
  simp only [mul_one] at hc
  refine hc.trans ((expectation_mono _ _ _ hw (conditional_swap f U V hf hU hV)).trans_eq ?_)
  rw [expectation_mean, outer_swap α q end₁ h₁, outer_swap α q end₃ h₃]
  ring

private def maskEquiv (n : ℕ) : Word n Bool ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter fun i => s i = true
  invFun J i := decide (i ∈ J)
  left_inv s := by funext i; cases hs : s i <;> simp [hs]
  right_inv J := by ext i; simp

private lemma mask_wt {n : ℕ} (α : ℝ) (J : Finset (Fin n)) :
    wt (bern α) ((maskEquiv n).symm J) = α ^ J.card * (1 - α) ^ (n - J.card) := by
  classical
  have e : (Finset.univ.filter fun i : Fin n => i ∈ J) = J := by ext i; simp
  have e' : (Finset.univ.filter fun i : Fin n => i ∉ J) = Jᶜ := by ext i; simp
  change (∏ i : Fin n, if decide (i ∈ J) = true then α else 1 - α) = _
  simp only [decide_eq_true_eq]
  rw [Finset.prod_ite, e, e', Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

private lemma swap_formula {n : ℕ} (J : Finset (Fin n)) (f : 𝔽₃ n → ℝ) :
    (𝔼 z : 𝔽₃ n, swapForm (fun a => f (patch ((maskEquiv n).symm J) a z))
      (fun a => f (patch ((maskEquiv n).symm J) a z))) =
      (∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
        f (fun i => if i ∈ J then x i else z i) *
        f (fun i => if i ∈ J then y i else z i) *
        f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
        f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n := by
  have h (a z : 𝔽₃ n) : patch ((maskEquiv n).symm J) a z =
      fun i => if i ∈ J then a i else z i := by
    funext i
    change (if decide (i ∈ J) = true then a i else z i) = _
    simp
  have e (s : Word n Bool) (x y : 𝔽₃ n) :
      flip s (x,y) = (patch s y x, patch s x y) := rfl
  unfold swapForm
  simp only [expect_prod, e, Prod.fst, Prod.snd, h, patch]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext z
    rw [Finset.sum_comm]
    arg 2
    ext x
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
  rw [show (54 : ℝ) = 3 * 3 * 3 * 2 by norm_num]
  simp only [mul_pow, mul_inv_rev]
  ring

private lemma solve : OMA.R_Green17_green_17_variants_bklm_R2.H1 := by
  obtain ⟨α,hα,hα',q,hq,hq',he,h₁,h₃⟩ := decomposition
  refine ⟨α,hα,hα'.le,1,one_pos,128,by norm_num,?_⟩
  intro n f g h hf hg hh
  obtain ⟨U,V,hU,hV,hp⟩ := progression_paths n f g h hf hg hh
  have hs := correlation_swap α hα.le hα'.le q hq hq' he h₁ h₃ f U V hf hU hV
  have hn : 0 ≤ (corr (liftLaw n p₀) f g h) ^ 64 := by positivity
  have hc := (pow_le_pow_left₀ hn hp 2).trans hs
  rw [← pow_mul] at hc
  norm_num at hc
  have habs (x : ℝ) : |x| ^ (128 : ℕ) = x ^ (128 : ℕ) := by
    rw [← abs_pow, abs_of_nonneg ((by decide : Even (128 : ℕ)).pow_nonneg x)]
  rw [p₀_expect, ← habs] at hc
  rw [one_mul]
  refine hc.trans_eq ?_
  unfold expectation
  refine Fintype.sum_equiv (maskEquiv n) _ _ ?_
  intro s
  let J := maskEquiv n s
  have e : (maskEquiv n).symm J = s := (maskEquiv n).symm_apply_apply s
  rw [← e, mask_wt, Equiv.apply_symm_apply]
  exact congrArg (fun x : ℝ => (α ^ J.card * (1 - α) ^ (n - J.card)) * x) (swap_formula J f)

end Green17Swap

theorem OMA.solution : OMA.R_Green17_green_17_variants_bklm_R2.H1 := by
  exact Green17Swap.solve
