import OMAStatements.S_mo_423834
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_423834

namespace OMA.Mo423834Proof

variable {n : ℕ} {k X D R : Type*} [CommRing k] [AddCommGroup D] [CommGroup R]
variable (C : CurveModulusData n k X D R)

private theorem div_diff (f g : R) :
    C.divMap (f * g⁻¹) = C.divMap f - C.divMap g := by
  have h : C.divMap g + C.divMap g⁻¹ = 0 := by
    rw [← C.divMap_mul, mul_inv_cancel, C.divMap_one]
  rw [C.divMap_mul, eq_neg_of_add_eq_zero_right h, sub_eq_add_neg]

private theorem eval_diff (f g : R) (i : Fin n) :
    C.evalAt (f * g⁻¹) i = C.evalAt f i * (C.evalAt g i)⁻¹ := by
  have h : C.evalAt g i * C.evalAt g⁻¹ i = 1 := by
    rw [← C.evalAt_mul, mul_inv_cancel, C.evalAt_one]
  rw [C.evalAt_mul, eq_inv_of_mul_eq_one_right h]

private theorem iota_eval (f : R) :
    genJacIota C (Quotient.mk (torusSetoid n k) (C.evalAt f)) =
      Quotient.mk (genJacSetoid C) (C.divMap f) := by
  let g := Classical.choose (C.weak_approx (C.evalAt f))
  have hg : C.evalAt g = C.evalAt f := Classical.choose_spec (C.weak_approx (C.evalAt f))
  change Quotient.mk (genJacSetoid C) (C.divMap g) = _
  apply Quotient.sound
  refine ⟨g * f⁻¹, (div_diff C g f).symm, 1, fun i => ?_⟩
  rw [eval_diff C, hg, mul_inv_cancel]

private theorem eval_of_div_eq {f g : R} (h : C.divMap f = C.divMap g) :
    Quotient.mk (torusSetoid n k) (C.evalAt f) =
      Quotient.mk (torusSetoid n k) (C.evalAt g) := by
  have hzero : C.divMap (f * g⁻¹) = 0 := by rw [div_diff C, h, sub_self]
  obtain ⟨c, hc⟩ := C.ker_div_const _ hzero
  apply Quotient.sound
  refine ⟨c, fun i => ?_⟩
  have hi := hc i
  rw [eval_diff C] at hi
  rw [← hi, mul_assoc, inv_mul_cancel, mul_one]

private theorem iota_inj : Function.Injective (genJacIota C) := by
  intro t s
  refine Quotient.inductionOn₂ t s ?_
  intro u v
  obtain ⟨f, hf⟩ := C.weak_approx u
  obtain ⟨g, hg⟩ := C.weak_approx v
  subst u
  subst v
  rw [iota_eval C, iota_eval C]
  intro h
  obtain ⟨r, hr, c, hc⟩ := Quotient.exact h
  have heq : C.divMap f = C.divMap (r * g) := by
    rw [C.divMap_mul, ← hr, sub_add_cancel]
  exact (eval_of_div_eq C heq).trans (Quotient.sound ⟨c, fun i => by
    rw [C.evalAt_mul, hc i]⟩)

private theorem iota_mul (t s : Torus n k) :
    genJacIota C (torusMul t s) = genJacAdd C (genJacIota C t) (genJacIota C s) := by
  refine Quotient.inductionOn₂ t s ?_
  intro u v
  obtain ⟨f, hf⟩ := C.weak_approx u
  obtain ⟨g, hg⟩ := C.weak_approx v
  subst u
  subst v
  have he : (fun i => C.evalAt f i * C.evalAt g i) = C.evalAt (f * g) :=
    funext fun i => (C.evalAt_mul f g i).symm
  change genJacIota C (Quotient.mk (torusSetoid n k) _) = _
  rw [he, iota_eval C, iota_eval C, iota_eval C]
  change Quotient.mk (genJacSetoid C) (C.divMap (f * g)) =
    Quotient.mk (genJacSetoid C) (C.divMap f + C.divMap g)
  rw [C.divMap_mul]

private theorem iota_one : genJacIota C (torusOne n k) = genJacZero C := by
  have he : (fun _ : Fin n => (1 : Units k)) = C.evalAt 1 :=
    funext fun i => (C.evalAt_one i).symm
  unfold torusOne
  rw [he, iota_eval C, C.divMap_one]
  rfl

private theorem pi_surj : Function.Surjective (genJacPi C) := by
  intro x
  refine Quotient.inductionOn x fun d => ?_
  exact ⟨Quotient.mk (genJacSetoid C) d, rfl⟩

private theorem pi_kernel (x : GenJac C) :
    genJacPi C x = ordJacZero C ↔ ∃ t : Torus n k, genJacIota C t = x := by
  constructor
  · refine Quotient.inductionOn x fun d h => ?_
    change Quotient.mk (ordJacSetoid C) d = Quotient.mk (ordJacSetoid C) 0 at h
    obtain ⟨f, hf⟩ := Quotient.exact h
    rw [sub_zero] at hf
    exact ⟨Quotient.mk (torusSetoid n k) (C.evalAt f), (iota_eval C f).trans (by rw [hf])⟩
  · rintro ⟨t, rfl⟩
    refine Quotient.inductionOn t fun u => ?_
    obtain ⟨f, hf⟩ := C.weak_approx u
    subst u
    rw [iota_eval C]
    change Quotient.mk (ordJacSetoid C) (C.divMap f) = Quotient.mk (ordJacSetoid C) 0
    exact Quotient.sound ⟨f, sub_zero _⟩

private theorem torus_left {m : ℕ} (t : Torus (m + 1) k) :
    coordToTorus (torusToCoord t) = t := by
  refine Quotient.inductionOn t fun u => ?_
  change Quotient.mk (torusSetoid (m + 1) k)
    (Fin.snoc (fun i : Fin m => u i.castSucc * (u (Fin.last m))⁻¹) 1) = _
  apply Quotient.sound
  refine ⟨(u (Fin.last m))⁻¹, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, inv_mul_cancel]
  · rw [Fin.snoc_castSucc, mul_comm]

private theorem torus_right {m : ℕ} (w : Fin m → Units k) :
    torusToCoord (coordToTorus w) = w := by
  funext i
  change (Fin.snoc w 1 : Fin (m + 1) → Units k) i.castSucc *
    ((Fin.snoc w 1 : Fin (m + 1) → Units k) (Fin.last m))⁻¹ = w i
  simp

private theorem divisor_left {m : ℕ} (a : Div0Supported (m + 1)) :
    coordToDiv0 (div0ToCoord a) = a := by
  apply Subtype.ext
  funext i
  change (Fin.snoc (div0ToCoord a) (-∑ j : Fin m, div0ToCoord a j) :
    Fin (m + 1) → ℤ) i = a.val i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    have h := a.property
    rw [Fin.sum_univ_castSucc] at h
    exact (eq_neg_of_add_eq_zero_right h).symm
  · exact Fin.snoc_castSucc _ _ _

private theorem divisor_right {m : ℕ} (v : Fin m → ℤ) :
    div0ToCoord (coordToDiv0 v) = v := by
  funext i
  change (Fin.snoc v (-∑ j : Fin m, v j) : Fin (m + 1) → ℤ) i.castSucc = v i
  rw [Fin.snoc_castSucc]

private theorem aj_lift (x : {x : X // ∀ i : Fin n, x ≠ C.p i}) :
    genJacPi C (genAJ C x) = ordAJ C x.val :=
  Quotient.sound (C.classicalAJ_compat x)

private theorem pi_inj_one (C : CurveModulusData 1 k X D R) :
    Function.Injective (genJacPi C) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro d e h
  change Quotient.mk (ordJacSetoid C) d = Quotient.mk (ordJacSetoid C) e at h
  obtain ⟨f, hf⟩ := Quotient.exact h
  exact Quotient.sound ⟨f, hf, C.evalAt f 0, fun i =>
    congrArg (C.evalAt f) (Subsingleton.elim i 0)⟩

end OMA.Mo423834Proof

open OMA.Mo423834Proof

theorem OMA.solution : type_of% @OMA.S_mo_423834.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k X D R _ _ _ C
    exact ⟨iota_inj C, iota_mul C, iota_one C, pi_surj C, pi_kernel C⟩
  · intro m k _
    exact ⟨torus_left, torus_right, divisor_left, divisor_right⟩
  · intro n k X D R _ _ _ C
    refine ⟨aj_lift C, fun hinj x y h => ?_⟩
    apply Subtype.ext
    apply hinj
    rw [← aj_lift C x, ← aj_lift C y, h]
  · intro k X D R _ _ _ C
    refine ⟨⟨pi_inj_one C, pi_surj C⟩, fun h => ?_⟩
    obtain ⟨y, hy⟩ := pi_surj C (ordAJ C (C.p 0))
    refine ⟨y, hy, fun x hx => x.property 0 (h.1 ?_)⟩
    rw [← aj_lift C x, hx, hy]
  · intro n hn i
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : b ≠ a := by
      intro h
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    by_cases h : a = i
    · exact ⟨b, h ▸ hab, fun v s hi hj => by omega⟩
    · exact ⟨a, h, fun v s hi hj => by omega⟩
  · intro m k _ p hp
    refine ⟨?_, ?_, ?_⟩
    · intro z hz i
      exact div_ne_zero (sub_ne_zero.mpr (hz i.castSucc))
        (sub_ne_zero.mpr (hz (Fin.last (m + 1))))
    · intro z₁ z₂ h₁ h₂ h
      let i : Fin (m + 1) := 0
      have hi := congrFun h i
      simp only [harariVolochMap] at hi
      have hc := (div_eq_div_iff (sub_ne_zero.mpr (h₁ (Fin.last (m + 1))))
        (sub_ne_zero.mpr (h₂ (Fin.last (m + 1))))).mp hi
      have he : (z₁ - z₂) * (p i.castSucc - p (Fin.last (m + 1))) = 0 := by
        linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
        (sub_ne_zero.mpr (fun hh => Fin.castSucc_ne_last i (hp hh))))
    · intro z hz i j
      simp only [harariVolochMap]
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div,
        div_eq_iff (sub_ne_zero.mpr (hz (Fin.last (m + 1))))]
      ring
