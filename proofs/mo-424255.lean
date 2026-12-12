import OMAStatements.S_mo_424255
import Mathlib

open OMA.S_mo_424255

namespace Projection424255

variable {k : Type} [Field k]

lemma scale {x y w X Y W t : k} (ht : t ≠ 0)
    (hx : X = t * x) (hy : Y = t * y) (hw : W = t ^ 2 * w) :
    equivP3 (veronese x y w) (veronese X Y W) := by
  subst X Y W
  exact ⟨t ^ 2, pow_ne_zero _ ht, mul_pow _ _ _, by dsimp [veronese]; ring,
    mul_pow _ _ _, rfl⟩

lemma ratio {x y X Y t : k} (hx : x ≠ 0) (ht : t ≠ 0)
    (ha : X ^ 2 = t * x ^ 2) (hb : X * Y = t * (x * y)) :
    ∃ r : k, r ≠ 0 ∧ X = r * x ∧ Y = r * y ∧ t = r ^ 2 := by
  have hX : X ≠ 0 := fun h => (mul_ne_zero ht (pow_ne_zero 2 hx))
    (ha.symm.trans (by simp [h]))
  refine ⟨X / x, div_ne_zero hX hx, (div_mul_cancel₀ _ hx).symm, ?_, ?_⟩
  · apply mul_left_cancel₀ hX
    rw [hb]
    field_simp
    linear_combination -y * ha
  · rw [div_pow, ha, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]

lemma liftCone {a b c d : k} (h : onQuadricCone a b c d)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ x y w : k, (x ≠ 0 ∨ y ≠ 0) ∧ equivP3 (veronese x y w) (a,b,c,d) := by
  by_cases ha : a = 0
  · subst a
    have hb := sq_eq_zero_iff.mp (h.2.symm.trans (zero_mul c))
    subst b
    have hc : c ≠ 0 := by simpa using hn
    exact ⟨0,c,c*d, Or.inr hc, c⁻¹, inv_ne_zero hc, by simp [veronese],
      by simp [veronese], by simp [veronese, pow_two, hc], by simp [veronese, hc]⟩
  · exact ⟨a,b,a*d, Or.inl ha, a⁻¹, inv_ne_zero ha,
      by simp [veronese, pow_two, ha], by simp [veronese, ha],
      by simp [veronese, ← h.2, ha], by simp [veronese, ha]⟩

lemma away {x y z w : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ¬ equivP1112 (0,0,1,0) (x,y,z,w) := by
  rintro ⟨t, _, hx, hy, _⟩
  simp [show x = 0 by simpa using hx, show y = 0 by simpa using hy] at h

lemma cone {x y : k} (w : k) (h : x ≠ 0 ∨ y ≠ 0) :
    onQuadricCone (x^2) (x*y) (y^2) w := by
  refine ⟨?_, (mul_pow x y 2).symm⟩
  exact h.imp (fun hx => pow_ne_zero _ hx) (fun hy => Or.inr (Or.inl (pow_ne_zero _ hy)))

lemma quadratic {a b f w : k} (h2 : (2 : k) ≠ 0) (ha : a ≠ 0) (z : k) :
    w^2 = a*z^2 + b*z + f ↔ (2*a*z+b)^2 = b^2 - 4*a*(f-w^2) := by
  constructor
  · intro h
    linear_combination -4 * a * h
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) ha)
    linear_combination -h

lemma quadScale (F : Fin 15 → k) (t x y : k) :
    quadricF4 F (t*x^2) (t*(x*y)) (t*y^2) = t^2 * evalF4 F x y := by
  unfold quadricF4 evalF4
  ring

end Projection424255

open Projection424255

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_424255.main := by
  intro k inst h2 F
  have singular : isSingularDP2 F 0 0 1 0 ↔ F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0 := by
    simp [isSingularDP2, onDelPezzo2, evalQuartic, evalQ2, evalC3, evalF4,
      dQuarticDx, dQuarticDy, dQuarticDz]
    grind
  refine ⟨?_, ?_, singular, ?_⟩
  · simp [onDelPezzo2, evalQuartic, evalQ2, evalC3, evalF4]
  · rintro x y z w ⟨⟨_, hw⟩, h, hd⟩
    have e := (mul_eq_zero.mp h).resolve_left h2
    exact ⟨e, hw.symm.trans (by simp [e]), hd⟩
  intro hs
  obtain ⟨h0,h1,h₂⟩ := singular.mp hs
  have form (x y z : k) : evalQuartic F x y z =
      evalQ2 F x y * z^2 + evalC3 F x y * z + evalF4 F x y := by
    simp [evalQuartic,h0,h1,h₂]
  have proj (x y z w : k) (p : onDelPezzo2 F x y z w)
      (hp : ¬ equivP1112 (0,0,1,0) (x,y,z,w)) : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    have hw : w = 0 := by simpa [form,evalQ2,evalC3,evalF4] using p.2
    subst w
    have hz : z ≠ 0 := by simpa using p.1
    exact hp ⟨z,hz, by simp, by simp, by simp, by simp⟩
  refine ⟨fun x y z w p hp => ⟨proj x y z w p hp, cone w (proj x y z w p hp)⟩,
    ?_, fun _ _ _ _ => liftCone, ?_, ?_, ?_, ?_⟩
  · rintro p q ⟨t, ht, hx, hy, _, hw⟩
    exact scale ht hx hy hw
  · intro x y w X Y W hn
    constructor
    · rintro ⟨t,ht,ha,hb,hc,hw⟩
      change X^2 = t*x^2 at ha
      change X*Y = t*(x*y) at hb
      change Y^2 = t*y^2 at hc
      change W = t*w at hw
      rcases hn with hx | hy
      · obtain ⟨r,hr,hx',hy',rfl⟩ := ratio hx ht ha hb
        exact ⟨r,hr,hx',hy',hw⟩
      · rw [mul_comm X Y, mul_comm x y] at hb
        obtain ⟨r,hr,hy',hx',rfl⟩ := ratio hy ht hc hb
        exact ⟨r,hr,hx',hy',hw⟩
    · rintro ⟨t,ht,hx,hy,hw⟩
      exact scale ht hx hy hw
  · intro x y w ha
    have hn : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h
      simp [evalQ2,h.1,h.2] at ha
    have iffD (z : k) : onDelPezzo2 F x y z w ↔
        (2 * evalQ2 F x y * z + evalC3 F x y)^2 = discrimDP2 F x y w := by
      have nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 := hn.imp_right Or.inl
      rw [onDelPezzo2, and_iff_right nz, form, discrimDP2]
      exact quadratic h2 ha z
    refine ⟨iffD, ?_, ?_, ?_⟩
    · intro z hz
      rw [iffD, ← (iffD z).mp hz]
      apply sq_eq_sq_iff_eq_or_eq_neg.mpr
      right
      field_simp
      <;> ring
    · intro u v hu hv
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (((iffD v).mp hv).trans
        ((iffD u).mp hu).symm) with h | h
      · left
        apply mul_left_cancel₀ (mul_ne_zero h2 ha)
        exact add_right_cancel h
      · right
        apply mul_left_cancel₀ (mul_ne_zero h2 ha)
        rw [mul_sub, mul_assoc (2 : k) (evalQ2 F x y) (_ / _),
          mul_div_cancel₀ _ ha]
        linear_combination h
    · intro d hd
      refine ⟨(d - evalC3 F x y) / (2 * evalQ2 F x y), ?_⟩
      rw [iffD, mul_div_cancel₀ _ (mul_ne_zero h2 ha), sub_add_cancel]
      exact ⟨hd,rfl⟩
  · rintro ⟨h3,h4,h5⟩ x y w hc
    have hn : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h
      simp [evalC3,h.1,h.2] at hc
    have hn' := hn.imp (fun hx => mul_ne_zero hx hc) (fun hy => mul_ne_zero hy hc)
    have eq (a b z : k) : evalQuartic F a b z = evalC3 F a b * z + evalF4 F a b := by
      simp [form,evalQ2,h3,h4,h5]
    have cub (t : k) : evalC3 F (x*t) (y*t) = evalC3 F x y * t^3 := by
      unfold evalC3
      ring
    have quart (t : k) : evalF4 F (x*t) (y*t) = evalF4 F x y * t^4 := by
      unfold evalF4
      ring
    dsimp only [tripleInverse]
    refine ⟨⟨hn'.imp_right Or.inl, ?_⟩, away hn', ?_, ?_⟩
    · rw [eq, cub, quart]
      ring
    · apply scale (inv_ne_zero hc)
      all_goals field_simp
    · intro z hz
      refine ⟨evalC3 F x y, hc, mul_comm _ _, mul_comm _ _, ?_, mul_comm _ _⟩
      have e := hz.2
      rw [eq] at e
      dsimp
      exact sub_eq_of_eq_add e
  · rintro ⟨h3,h4,h5,h6,h7,h8,h9⟩
    have eq (x y z : k) : evalQuartic F x y z = evalF4 F x y := by
      simp [form,evalQ2,evalC3,h3,h4,h5,h6,h7,h8,h9]
    have fiber (x y w : k) (hn : x ≠ 0 ∨ y ≠ 0) (hw : w^2 = evalF4 F x y) (z : k) :
        onDelPezzo2 F x y z w ∧ ¬ equivP1112 (0,0,1,0) (x,y,z,w) :=
      ⟨⟨hn.imp_right Or.inl, hw.trans (eq x y z).symm⟩, away hn⟩
    refine ⟨?_, fiber⟩
    intro a b c d
    constructor
    · rintro ⟨x,y,z,w,p,hp,t,ht,ha,hb,hc,hd⟩
      dsimp [veronese] at ha hb hc hd
      subst a b c d
      have hw := p.2
      rw [eq] at hw
      refine ⟨⟨?_, by ring⟩, by rw [quadScale, mul_pow, hw]⟩
      rcases proj x y z w p hp with hx | hy
      · exact Or.inl (mul_ne_zero ht (pow_ne_zero _ hx))
      · exact Or.inr (Or.inr (Or.inl (mul_ne_zero ht (pow_ne_zero _ hy))))
    · rintro ⟨p,hq⟩
      have hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
        by_contra! h
        obtain ⟨rfl,rfl,rfl⟩ := h
        have hd : d = 0 := by simpa [quadricF4] using hq
        simpa [hd] using p.1
      obtain ⟨x,y,w,hxy,e⟩ := liftCone p hn
      have hw : w^2 = evalF4 F x y := by
        obtain ⟨t,ht,ha,hb,hc,hd⟩ := e
        dsimp [veronese] at ha hb hc hd
        rw [ha,hb,hc,hd,quadScale,mul_pow] at hq
        exact mul_left_cancel₀ (pow_ne_zero _ ht) hq
      exact ⟨x,y,0,w,(fiber x y w hxy hw 0).1,(fiber x y w hxy hw 0).2,e⟩
