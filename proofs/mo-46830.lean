import OMAStatements.S_mo_46830
import Mathlib

open OMA.S_mo_46830

namespace OMA_Helpers

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma splitMap (f : E →ₗ[ℝ] F) :
    ∃ s : F →ₗ[ℝ] E, (∀ x, f (s (f x)) = f x) ∧ (∀ y, s (f (s y)) = s y) := by
  obtain ⟨t, ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let p := (LinearMap.range f).subtype.leftInverse
  have hp (x : E) : p (f x) = f.rangeRestrict x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.range f).ker_subtype (f.rangeRestrict x)
  have he (z : LinearMap.range f) : f.rangeRestrict (t z) = z :=
    LinearMap.ext_iff.mp ht z
  refine ⟨t.comp p, fun x => ?_, fun y => ?_⟩
  · simp only [LinearMap.comp_apply, hp]
    exact congrArg Subtype.val (he (f.rangeRestrict x))
  · simp only [LinearMap.comp_apply, hp, he]

lemma zeroPair (b : MetricForm E) (x : E) : b.pair 0 x = 0 := by
  simpa using b.scale 0 x x

noncomputable def metric (a : MetricForm F) (b : MetricForm E)
    (u : E →ₗ[ℝ] F) (v w : E →ₗ[ℝ] E)
    (h : ∀ x, u x = 0 → v x = 0 → w x = 0 → x = 0) : MetricForm E where
  pair x y := a.pair (u x) (u y) + b.pair (v x) (v y) + b.pair (w x) (w y)
  sym x y := by rw [a.sym (u x), b.sym (v x), b.sym (w x)]
  add x y z := by simp only [map_add, a.add, b.add]; ring
  scale r x y := by simp only [map_smul, a.scale, b.scale]; ring
  nn x := add_nonneg (add_nonneg (a.nn _) (b.nn _)) (b.nn _)
  definite x hx := by
    have hu := a.nn (u x)
    have hv := b.nn (v x)
    have hw := b.nn (w x)
    exact h x (a.definite _ (by linarith)) (b.definite _ (by linarith))
      (b.definite _ (by linarith))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_46830.main := by
  intro C _ _ d hd b
  choose s hs ht using fun i => splitMap (d i)
  let δ := fun i => (s i).comp (LinearMap.id - (s (i+1)).comp (d (i+1)))
  have de (i) (x : C (i+1)) : δ i x = s i (x - s (i+1) (d (i+1) x)) := rfl
  have ds (i) (x : C i) : δ i (d i x) = s i (d i x) := by
    rw [de, hd, map_zero, sub_zero]
  have dd (i) (x : C i) : d i (δ i (d i x)) = d i x := by rw [ds, hs]
  have ee (i) (x : C (i+1)) : δ i (d i (δ i x)) = δ i x := by
    rw [ds, de i x, ht]
  have sq (i) (x : C (i+2)) : δ i (δ (i+1) x) = 0 := by
    rw [de i, de (i+1), ht, sub_self, map_zero]
  let P := fun i => (δ (i+1)).comp (d (i+1))
  let H := fun i => LinearMap.id - (d i).comp (δ i) - P i
  have he (i) (x : C (i+1)) : H i x = x - d i (δ i x) - δ (i+1) (d (i+1) x) := rfl
  have hb (i) (x : C i) : H i (d i x) = 0 := by
    rw [he, dd, hd, map_zero, sub_self, sub_zero]
  have hc (i) (y : C (i+2)) : H i (δ (i+1) y) = 0 := by
    rw [he, sq, map_zero, sub_zero, ee, sub_self]
  have inj (i) (x : C (i+1)) (hu : δ i x = 0) (hv : P i x = 0) (hw : H i x = 0) :
      x = 0 := by
    change δ (i+1) (d (i+1) x) = 0 at hv
    rwa [he, hu, hv, map_zero, sub_zero, sub_zero] at hw
  refine ⟨δ, fun i => metric (b i) (b (i+1)) (δ i) (P i) (H i) (inj i), sq, ?_, ?_⟩
  · intro i x y
    simp only [metric, P, LinearMap.comp_apply, hd, sq, ee, hb, hc, map_zero, zeroPair,
      add_zero]
    rw [(b i).sym _ 0, (b (i+1)).sym (H i x) 0, zeroPair, zeroPair, zero_add, add_zero]
  · intro i
    let Δ := fun x => d i (δ i x) + δ (i+1) (d (i+1) x)
    have char (x : C (i+1)) : Δ x = 0 ↔ d (i+1) x = 0 ∧ δ i x = 0 := by
      constructor
      · intro hx
        constructor
        · simpa only [Δ, map_add, hd, dd, zero_add, map_zero] using congrArg (d (i+1)) hx
        · simpa only [Δ, map_add, ee, sq, add_zero, map_zero] using congrArg (δ i) hx
      · rintro ⟨hx, hy⟩
        simp only [Δ, hx, hy, map_zero, add_zero]
    refine ⟨char, fun x hx => ⟨x - d i (δ i x), ⟨(char _).mpr ?_, δ i x, ?_⟩, ?_⟩⟩
    · simp only [map_sub, hx, hd, ee, sub_self, and_self]
    · abel
    · rintro z ⟨hz, y, hy⟩
      have hz₂ := ((char z).mp hz).2
      have eq := congrArg (δ i) hy
      rw [map_sub, hz₂, sub_zero] at eq
      rw [eq, dd, ← hy]
      abel
