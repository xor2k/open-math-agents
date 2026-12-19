import OMAStatements.S_mo_152748
import Mathlib.Analysis.CStarAlgebra.Basic

open OMA.S_mo_152748

namespace LiftHelpers

variable {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {n : ℕ}

private lemma entryMap {F : (Fin n → B) → Fin n → B} (hF : StarMap F) (i j : Fin n) :
    StarMap (fun b => F (singleAt j b) i) := by
  have hc : Continuous (singleAt j : B → Fin n → B) := by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · simp only [singleAt, h, if_true]
      exact continuous_id
    · simpa [singleAt, h] using (continuous_const : Continuous (fun _ : B => (0 : B)))
  refine ⟨(continuous_apply i).comp (hF.cont.comp hc), ?_, ?_, ?_, ?_, ?_⟩
  · have e : singleAt j (0 : B) = 0 := by
      funext k
      simp [singleAt]
    rw [e, hF.zero]
    rfl
  · intro x y
    have e : singleAt j (x - y) = singleAt j x - singleAt j y := by
      funext k
      by_cases h : k = j <;> simp [singleAt, h]
    rw [e, hF.sub]
    rfl
  · intro x y
    have e : singleAt j (x * y) = singleAt j x * singleAt j y := by
      funext k
      by_cases h : k = j <;> simp [singleAt, h]
    rw [e, hF.mul]
    rfl
  · intro x
    have e : singleAt j (star x) = star (singleAt j x) := by
      funext k
      by_cases h : k = j <;> simp [singleAt, h]
    rw [e, hF.adj]
    rfl
  · intro c x
    have e : singleAt j (c • x) = c • singleAt j x := by
      funext k
      by_cases h : k = j <;> simp [singleAt, h]
    rw [e, hF.scale]
    rfl

private lemma vanish (hs : SimpleTarget B) {f : B → B} (hf : StarMap f)
    {x : B} (hx : f x = 0) (hne : x ≠ 0) : f = fun _ => 0 := by
  funext b
  refine hs {y | f y = 0} (isClosed_eq hf.cont continuous_const) hf.zero
    ?_ ?_ ?_ ?_ ?_ ⟨x, hx, hne⟩ b
  · intro y hy z hz
    exact (hf.sub y z).trans (by rw [show f y = 0 from hy, show f z = 0 from hz, sub_zero])
  · intro c y hy
    exact (hf.scale c y).trans (by rw [show f y = 0 from hy, smul_zero])
  · intro y hy
    exact (hf.adj y).trans (by rw [show f y = 0 from hy, star_zero])
  · intro a y hy
    exact (hf.mul a y).trans (by rw [show f y = 0 from hy, mul_zero])
  · intro a y hy
    exact (hf.mul y a).trans (by rw [show f y = 0 from hy, zero_mul])

private lemma reflectZero (hs : SimpleTarget B) (K : KMaps A B n)
    {F : (Fin n → B) → Fin n → B} (hF : StarMap F) (i : Fin n)
    (hd : K.dst F (singleAt i 1) i ≠ 0)
    (x : Fin n → B) (hx : F x i = 0) : x i = 0 := by
  by_contra h
  have he : singleAt i (star (x i) * x i) = singleAt i (star (x i)) * x := by
    funext k
    by_cases hk : k = i <;> simp [singleAt, hk]
  have hz : F (singleAt i (star (x i) * x i)) i = 0 := by
    rw [he, hF.mul, Pi.mul_apply, hx, mul_zero]
  have hv := vanish hs (entryMap hF i i) hz
    (mt (CStarRing.star_mul_self_eq_zero_iff (x i)).mp h)
  apply hd
  rw [K.entry F hF, hv, K.factor_zero]

private def shear (i j : Fin n) (h : i ≠ j) : V n ≃+ V n where
  toFun x k := if k = i then x k + x j else x k
  invFun x k := if k = i then x k - x j else x k
  left_inv x := by
    funext k
    by_cases hk : k = i <;> simp [hk, Ne.symm h]
  right_inv x := by
    funext k
    by_cases hk : k = i <;> simp [hk, Ne.symm h]
  map_add' x y := by
    funext k
    by_cases hk : k = i <;> simp [hk, add_add_add_comm]

end LiftHelpers

open LiftHelpers

theorem OMA.solution : type_of% @OMA.S_mo_152748.main := by
  intro A B _ _ n hn hs K hr ψ hψ _ hcross
  rintro ⟨β, hβ, lift, comp⟩
  have induced (f : A → A) (hf : IsAut f) (x : V n) :
      K.dst (β f) x = K.src f x := by
    have e := K.post (β f) ψ (hβ f hf) hψ x
    rw [lift f hf, K.pre ψ f hψ hf.1, hcross, hcross] at e
    exact e.symm
  have hid : StarMap (id : A → A) :=
    ⟨continuous_id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have ha : IsAut (id : A → A) := ⟨hid, id, hid, rfl, rfl⟩
  have fixed (x : Fin n → B) (i : Fin n) : β id x i = x i := by
    have hd : K.dst (β id) (singleAt i 1) i ≠ 0 := by
      rw [induced id ha, K.src_id]
      simp [singleAt]
    have he : β id (β id x) = β id x :=
      congrFun (comp id id ha ha).symm x
    apply sub_eq_zero.mp
    change (β id x - x) i = 0
    apply reflectZero hs K (hβ id ha) i hd
    rw [(hβ id ha).sub, he, sub_self]
    rfl
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro e
    have : (0 : ℕ) = 1 := congrArg Fin.val e
    exact Nat.zero_ne_one this
  obtain ⟨f, hf, hsrc⟩ := hr (shear i j hij)
  obtain ⟨g, hg, hgf, hfg⟩ := hf.2
  have hga : IsAut g := ⟨hg, f, hf.1, hfg, hgf⟩
  have hfix : K.src f (singleAt i 1) = singleAt i 1 := by
    rw [hsrc]
    funext k
    simp [shear, singleAt, Ne.symm hij]
  have hd : K.dst (β g) (singleAt i 1) i ≠ 0 := by
    have e := K.src_comp g f hg hf.1 (singleAt i 1)
    rw [hgf, K.src_id, hfix] at e
    rw [induced g hga, ← e]
    simp [singleAt]
  have hz : (fun b => β f (singleAt j b) i) = fun _ => 0 := by
    funext b
    apply reflectZero hs K (hβ g hga) i hd
    change (β g ∘ β f) (singleAt j b) i = 0
    rw [← comp g f hga hf, hgf, fixed]
    simp [singleAt, hij]
  have e := K.entry (β f) (hβ f hf) i j 1
  rw [induced f hf, hsrc, hz, K.factor_zero] at e
  simpa [shear, singleAt, hij] using e
