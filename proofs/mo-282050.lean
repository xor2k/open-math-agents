import OMAStatements.S_mo_282050

open OMA.S_mo_282050
open scoped BigOperators Matrix

namespace Rigidity282050

def columns {R : Type*} (u v w : Coord → R) : Matrix Coord Coord R :=
  fun i => ![u i, v i, w i]

def bracket {R : Type*} [CommRing R] (u v w : Coord → R) : R :=
  (columns u v w).det

lemma bracket_formula {R : Type*} [CommRing R] (u v w : Coord → R) :
    bracket u v w =
      u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 +
      v 0 * w 1 * u 2 + w 0 * u 1 * v 2 - w 0 * v 1 * u 2 := by
  simp [bracket, Matrix.det_fin_three, columns]

lemma bracket_scale (a b c : ℂ) (u v w : Coord → ℂ) :
    bracket (a • u) (b • v) (c • w) = a * b * c * bracket u v w := by
  simp only [bracket_formula, Pi.smul_apply, smul_eq_mul]
  ring

lemma bracket_map (g : CoordinateEquiv) (u v w : Coord → ℂ) :
    bracket (g u) (g v) (g w) =
      (LinearMap.toMatrix' g.toLinearMap).det * bracket u v w := by
  have h : columns (g u) (g v) (g w) =
      LinearMap.toMatrix' g.toLinearMap * columns u v w := by
    ext i j
    fin_cases j
    · exact (congrFun (LinearMap.toMatrix'_mulVec g.toLinearMap u) i).symm
    · exact (congrFun (LinearMap.toMatrix'_mulVec g.toLinearMap v) i).symm
    · exact (congrFun (LinearMap.toMatrix'_mulVec g.toLinearMap w) i).symm
  simp only [bracket, h, Matrix.det_mul]

lemma bracket_expand (u v w x : Coord → ℂ) :
    bracket u v w • x =
      bracket x v w • u + bracket u x w • v + bracket u v x • w := by
  funext i
  fin_cases i <;>
    simp only [show (⟨0, by decide⟩ : Coord) = 0 from rfl,
      show (⟨1, by decide⟩ : Coord) = 1 from rfl,
      show (⟨2, by decide⟩ : Coord) = 2 from rfl,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, bracket_formula] <;> ring

def curve (t : ℂ) : Coord → ℂ := ![1, t, t ^ 2]

lemma bracket_curve (a b c : ℂ) :
    bracket (curve a) (curve b) (curve c) = (b - a) * (c - a) * (c - b) := by
  simp [bracket_formula, curve]
  ring

lemma curve_ne {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bracket (curve a) (curve b) (curve c) ≠ 0 := by
  rw [bracket_curve]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)

noncomputable def labelValue (i : Labels) : ℂ := (i.val : ℂ)

lemma labelValue_injective : Function.Injective labelValue := by
  intro i j h
  exact Fin.ext ((Nat.cast_injective (R := ℂ)) h)

noncomputable def B (i j k : Labels) : CoordinatePolynomial :=
  bracket (fun r => MvPolynomial.X (i, r)) (fun r => MvPolynomial.X (j, r))
    (fun r => MvPolynomial.X (k, r))

noncomputable def ev (p : Lifts) : CoordinatePolynomial →+* ℂ :=
  MvPolynomial.eval fun ij => p ij.1 ij.2

@[simp] lemma ev_B (p : Lifts) (i j k : Labels) :
    ev p (B i j k) = bracket (p i) (p j) (p k) := by
  simp [ev, B, bracket_formula]

lemma B_ne {i j k : Labels} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    B i j k ≠ 0 := by
  have h : ev (fun t => curve (labelValue t)) (B i j k) ≠ 0 := by
    rw [ev_B]
    exact curve_ne (fun h => hij (labelValue_injective h))
      (fun h => hik (labelValue_injective h)) (fun h => hjk (labelValue_injective h))
  intro hz
  exact h (by rw [hz, map_zero])

lemma scalars {p : Lifts} {hp : ∀ i, p i ≠ 0} (g : CoordinateEquiv)
    (σ : Equiv.Perm Labels)
    (h : ∀ i, projectiveAction g (Projectivization.mk ℂ (p i) (hp i)) =
      Projectivization.mk ℂ (p (σ i)) (hp (σ i))) :
    ∃ s : Labels → ℂ, (∀ i, s i ≠ 0) ∧ ∀ i, g (p i) = s i • p (σ i) := by
  classical
  have hex (i : Labels) : ∃ c : ℂ, c • p (σ i) = g (p i) := by
    have hi := h i
    rw [projectiveAction, Projectivization.map_mk] at hi
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hi
    exact ⟨(a : ℂ), ha⟩
  choose s hs using hex
  refine ⟨s, ?_, fun i => (hs i).symm⟩
  intro i hi
  have hh := hs i
  rw [hi, zero_smul] at hh
  exact hp i (g.injective (by simpa using hh.symm))

lemma bracket_relation (g : CoordinateEquiv) (p : Lifts) (σ : Equiv.Perm Labels)
    (s : Labels → ℂ) (hs : ∀ i, g (p i) = s i • p (σ i)) (i j k : Labels) :
    (LinearMap.toMatrix' g.toLinearMap).det * bracket (p i) (p j) (p k) =
      s i * s j * s k * bracket (p (σ i)) (p (σ j)) (p (σ k)) := by
  rw [← bracket_map, hs i, hs j, hs k, bracket_scale]

noncomputable def obstruction (σ : Equiv.Perm Labels) (a b c d e : Labels) :
    CoordinatePolynomial :=
  B a b d * B a c e * (B (σ a) (σ b) (σ e) * B (σ a) (σ c) (σ d)) -
  B a b e * B a c d * (B (σ a) (σ b) (σ d) * B (σ a) (σ c) (σ e))

lemma obstruction_vanish (g : CoordinateEquiv) (p : Lifts) (σ : Equiv.Perm Labels)
    (s : Labels → ℂ) (hs₀ : ∀ i, s i ≠ 0) (hs : ∀ i, g (p i) = s i • p (σ i))
    (a b c d e : Labels) : ev p (obstruction σ a b c d e) = 0 := by
  let D := (LinearMap.toMatrix' g.toLinearMap).det
  let C := fun i j k => bracket (p i) (p j) (p k)
  let C' := fun i j k => C (σ i) (σ j) (σ k)
  have hr (i j k : Labels) : D * C i j k = s i * s j * s k * C' i j k :=
    bracket_relation g p σ s hs i j k
  have H :
      (D * C a b d) * (D * C a c e) * (C a b e * C a c d) =
      (D * C a b e) * (D * C a c d) * (C a b d * C a c e) := by ring
  rw [hr a b d, hr a c e, hr a b e, hr a c d] at H
  have hn : s a * s a * s b * s c * s d * s e ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (hs₀ a) (hs₀ a)) (hs₀ b)) (hs₀ c)) (hs₀ d)) (hs₀ e)
  apply (mul_eq_zero.mp ?_).resolve_left hn
  simp only [obstruction, map_sub, map_mul, ev_B]
  change s a * s a * s b * s c * s d * s e *
    (C a b d * C a c e * (C' a b e * C' a c d) -
      C a b e * C a c d * (C' a b d * C' a c e)) = 0
  linear_combination -H

lemma fresh (S : Finset Labels) (hS : S.card < 7) : ∃ i : Labels, i ∉ S := by
  by_contra! h
  have hh : (Finset.univ : Finset Labels) ⊆ S := fun i _ => h i
  have hc := Finset.card_le_card hh
  simp at hc
  omega

lemma obstruction_exists (σ : Equiv.Perm Labels) (hσ : σ ≠ 1) :
    ∃ Q : CoordinatePolynomial, Q ≠ 0 ∧
      ∀ (g : CoordinateEquiv) (p : Lifts) (s : Labels → ℂ),
        (∀ i, s i ≠ 0) → (∀ i, g (p i) = s i • p (σ i)) → ev p Q = 0 := by
  classical
  have he : ∃ e : Labels, σ e ≠ e := by
    by_contra! h
    exact hσ (Equiv.Perm.ext h)
  obtain ⟨e, he⟩ := he
  have hc (i : Labels) (S : Finset Labels) : (insert i S).card ≤ S.card + 1 :=
    Finset.card_insert_le _ _
  obtain ⟨a, ha⟩ := fresh {σ e, e} (by
    have := hc (σ e) {e}
    simp at this
    omega)
  obtain ⟨b, hb⟩ := fresh {a, σ e, e} (by
    have h₁ := hc a {σ e, e}
    have h₂ := hc (σ e) {e}
    simp only [Finset.card_singleton] at h₂
    omega)
  obtain ⟨c, hcc⟩ := fresh {b, a, σ e, e} (by
    have h₁ := hc b {a, σ e, e}
    have h₂ := hc a {σ e, e}
    have h₃ := hc (σ e) {e}
    simp only [Finset.card_singleton] at h₃
    omega)
  obtain ⟨d, hd⟩ := fresh {c, b, a, σ e, e} (by
    have h₁ := hc c {b, a, σ e, e}
    have h₂ := hc b {a, σ e, e}
    have h₃ := hc a {σ e, e}
    have h₄ := hc (σ e) {e}
    simp only [Finset.card_singleton] at h₄
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hcc hd
  refine ⟨obstruction σ a b c d e, ?_, fun g p s h₀ h₁ =>
    obstruction_vanish g p σ s h₀ h₁ a b c d e⟩
  let t (i : Labels) := if i = σ e then labelValue (σ b) else labelValue i
  let p : Lifts := fun i => curve (t i)
  have keep (i : Labels) (h : i ≠ σ e) : t i = labelValue i := if_neg h
  have te : t (σ e) = labelValue (σ b) := if_pos rfl
  have h₀ : bracket (p (σ a)) (p (σ b)) (p (σ e)) = 0 := by
    change bracket (curve (t (σ a))) (curve (t (σ b))) (curve (t (σ e))) = 0
    rw [te, keep (σ b) (σ.injective.ne hb.2.2), bracket_curve, sub_self, mul_zero]
  have nz {i j k : Labels} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      bracket (curve (labelValue i)) (curve (labelValue j)) (curve (labelValue k)) ≠ 0 :=
    curve_ne (labelValue_injective.ne hij) (labelValue_injective.ne hik)
      (labelValue_injective.ne hjk)
  have h₁ : bracket (p a) (p b) (p e) ≠ 0 := by
    change bracket (curve (t a)) (curve (t b)) (curve (t e)) ≠ 0
    rw [keep a ha.1, keep b hb.2.1, keep e he.symm]
    exact nz (Ne.symm hb.1) ha.2 hb.2.2
  have h₂ : bracket (p a) (p c) (p d) ≠ 0 := by
    change bracket (curve (t a)) (curve (t c)) (curve (t d)) ≠ 0
    rw [keep a ha.1, keep c hcc.2.2.1, keep d hd.2.2.2.1]
    exact nz (Ne.symm hcc.2.1) (Ne.symm hd.2.2.1) (Ne.symm hd.1)
  have h₃ : bracket (p (σ a)) (p (σ b)) (p (σ d)) ≠ 0 := by
    change bracket (curve (t (σ a))) (curve (t (σ b))) (curve (t (σ d))) ≠ 0
    rw [keep _ (σ.injective.ne ha.2), keep _ (σ.injective.ne hb.2.2),
      keep _ (σ.injective.ne hd.2.2.2.2)]
    exact nz (σ.injective.ne (Ne.symm hb.1)) (σ.injective.ne (Ne.symm hd.2.2.1))
      (σ.injective.ne (Ne.symm hd.2.1))
  have h₄ : bracket (p (σ a)) (p (σ c)) (p (σ e)) ≠ 0 := by
    change bracket (curve (t (σ a))) (curve (t (σ c))) (curve (t (σ e))) ≠ 0
    rw [keep _ (σ.injective.ne ha.2), keep _ (σ.injective.ne hcc.2.2.2), te]
    exact nz (σ.injective.ne (Ne.symm hcc.2.1)) (σ.injective.ne (Ne.symm hb.1))
      (σ.injective.ne hcc.1)
  have hn : ev p (obstruction σ a b c d e) ≠ 0 := by
    simp only [obstruction, map_sub, map_mul, ev_B, h₀, zero_mul, mul_zero, zero_sub,
      neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero h₁ h₂) (mul_ne_zero h₃ h₄)
  intro hz
  exact hn (by rw [hz, map_zero])

lemma frame_fixed (p : Lifts)
    (hn : ∀ i j k : Labels, i ≠ j → i ≠ k → j ≠ k → bracket (p i) (p j) (p k) ≠ 0)
    (g : CoordinateEquiv) (s : Labels → ℂ) (hs₀ : ∀ i, s i ≠ 0)
    (hs : ∀ i, g (p i) = s i • p i) :
    ∀ x : ProjectivePlane, projectiveAction g x = x := by
  let D := (LinearMap.toMatrix' g.toLinearMap).det
  have hD (i j k : Labels) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      D = s i * s j * s k := by
    exact mul_right_cancel₀ (hn i j k hij hik hjk) (bracket_relation g p 1 s hs i j k)
  have h012 := hD 0 1 2 (by decide) (by decide) (by decide)
  have h013 := hD 0 1 3 (by decide) (by decide) (by decide)
  have h023 := hD 0 2 3 (by decide) (by decide) (by decide)
  have h123 := hD 1 2 3 (by decide) (by decide) (by decide)
  have e0 : s 0 = s 3 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (hs₀ 1) (hs₀ 2))
    linear_combination h123 - h012
  have e1 : s 1 = s 3 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (hs₀ 0) (hs₀ 2))
    linear_combination h023 - h012
  have e2 : s 2 = s 3 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (hs₀ 0) (hs₀ 1))
    linear_combination h013 - h012
  let B₀ := bracket (p 0) (p 1) (p 2)
  have hb₀ : B₀ ≠ 0 := hn 0 1 2 (by decide) (by decide) (by decide)
  have hg (x : Coord → ℂ) : g x = s 3 • x := by
    let A := bracket x (p 1) (p 2)
    let B₁ := bracket (p 0) x (p 2)
    let C₁ := bracket (p 0) (p 1) x
    have hex : B₀ • x = A • p 0 + B₁ • p 1 + C₁ • p 2 :=
      bracket_expand (p 0) (p 1) (p 2) x
    have hx : B₀ • g x = A • (s 3 • p 0) + B₁ • (s 3 • p 1) + C₁ • (s 3 • p 2) := by
      simpa only [map_add, map_smul, hs 0, hs 1, hs 2, e0, e1, e2] using congrArg g hex
    have heq : B₀ • g x = B₀ • (s 3 • x) := by
      rw [hx, smul_comm A (s 3), smul_comm B₁ (s 3), smul_comm C₁ (s 3),
        ← smul_add, ← smul_add, ← hex, smul_comm (s 3) B₀]
    simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hb₀, one_mul, one_smul] using
      congrArg (fun z : Coord → ℂ => B₀⁻¹ • z) heq
  intro q
  induction q using Projectivization.ind with
  | h x hx =>
    rw [projectiveAction, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
    exact ⟨Units.mk0 (s 3) (hs₀ 3), (hg x).symm⟩

end Rigidity282050

open Rigidity282050

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_282050.main := by
  classical
  have hex (σ : Equiv.Perm Labels) :
      ∃ Q : CoordinatePolynomial, Q ≠ 0 ∧
        (σ ≠ 1 → ∀ (g : CoordinateEquiv) (p : Lifts) (s : Labels → ℂ),
          (∀ i, s i ≠ 0) → (∀ i, g (p i) = s i • p (σ i)) → ev p Q = 0) := by
    by_cases h : σ = 1
    · exact ⟨1, one_ne_zero, fun h' => (h' h).elim⟩
    · obtain ⟨Q, hQ, hv⟩ := obstruction_exists σ h
      exact ⟨Q, hQ, fun _ => hv⟩
  choose Q hQ hvanish using hex
  let T : Finset (Labels × Labels × Labels) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let F : CoordinatePolynomial := ∏ t ∈ T, B t.1 t.2.1 t.2.2
  let G : CoordinatePolynomial := ∏ σ : Equiv.Perm Labels, Q σ
  have hF : F ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    have hh := (Finset.mem_filter.mp ht).2
    exact B_ne hh.1 hh.2.1 hh.2.2
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ => hQ σ
  have hP : F * G ≠ 0 := mul_ne_zero hF hG
  refine ⟨F * G, hP, ?_, ?_⟩
  · by_contra! h
    apply hP
    apply MvPolynomial.funext
    intro v
    simpa using h (fun i j => v (i, j))
  · intro p hp
    change ev p (F * G) ≠ 0 at hp
    rw [map_mul] at hp
    have hf : ev p F ≠ 0 := fun h => hp (by rw [h, zero_mul])
    have hg : ev p G ≠ 0 := fun h => hp (by rw [h, mul_zero])
    have hn (i j k : Labels) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
        bracket (p i) (p j) (p k) ≠ 0 := by
      have ht : (i, j, k) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩
      change ev p (∏ t ∈ T, B t.1 t.2.1 t.2.2) ≠ 0 at hf
      rw [map_prod] at hf
      simpa only [ev_B] using Finset.prod_ne_zero_iff.mp hf (i, j, k) ht
    have hp₀ (i : Labels) : p i ≠ 0 := by
      obtain ⟨j, hj⟩ := fresh {i} (by simp)
      obtain ⟨k, hk⟩ := fresh {i, j} (by
        have h := Finset.card_insert_le i ({j} : Finset Labels)
        simp at h
        omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj hk
      intro hi
      apply hn i j k (Ne.symm hj) (Ne.symm hk.1) (Ne.symm hk.2)
      simp [hi, bracket_formula]
    refine ⟨hp₀, ?_⟩
    intro g hg₀
    obtain ⟨σ, hσ⟩ := hg₀
    obtain ⟨s, hs₀, hs⟩ := scalars g σ hσ
    have hσ₀ : σ = 1 := by
      by_contra hnσ
      change ev p (∏ τ : Equiv.Perm Labels, Q τ) ≠ 0 at hg
      rw [map_prod] at hg
      exact (Finset.prod_ne_zero_iff.mp hg σ (Finset.mem_univ _))
        (hvanish σ hnσ g p s hs₀ hs)
    subst σ
    exact frame_fixed p hn g s hs₀ hs
