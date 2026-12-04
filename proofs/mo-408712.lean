import OMAStatements.S_mo_408712

open OMA.S_mo_408712
open scoped Manifold ContDiff
open Topology

namespace TranslationExample

def Tr := Multiplicative ℝ
abbrev Plane := ℝ × ℝ

def coord (g : Tr) : ℝ := g
def shift (r : ℝ) : Tr := r

instance : Group Tr := (inferInstance : Group (Multiplicative ℝ))
instance : TopologicalSpace Tr := (inferInstance : TopologicalSpace ℝ)
instance : T2Space Tr := (inferInstance : T2Space ℝ)
instance : SecondCountableTopology Tr := (inferInstance : SecondCountableTopology ℝ)
instance : ChartedSpace ℝ Tr := (inferInstance : ChartedSpace ℝ ℝ)
instance : IsManifold 𝓘(ℝ, ℝ) ∞ Tr := (inferInstance : IsManifold 𝓘(ℝ, ℝ) ∞ ℝ)

instance : ContMDiffMul 𝓘(ℝ, ℝ) ∞ Tr := by
  constructor
  change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × ℝ => p.1 + p.2)
  exact contMDiff_fst.add contMDiff_snd

instance : LieGroup 𝓘(ℝ, ℝ) ∞ Tr := by
  constructor
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => -r)
  rw [contMDiff_iff_contDiff]
  fun_prop

instance : MulAction Tr Plane where
  smul g x := (x.1 + coord g, x.2)
  one_smul x := by
    change (x.1 + (0 : ℝ), x.2) = x
    rw [add_zero]
  mul_smul g h x := by
    change (x.1 + (coord g + coord h), x.2) = (x.1 + coord h + coord g, x.2)
    congr 1
    ring

instance : FaithfulSMul Tr Plane := by
  constructor
  intro g h e
  have hh := congrArg Prod.fst (e ((0, 0) : Plane))
  change (0 : ℝ) + coord g = 0 + coord h at hh
  rw [zero_add, zero_add] at hh
  exact hh

lemma tr_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) ∞
    (fun p : Tr × Plane => p.1 • p.2) := by
  change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) ∞
    (fun p : ℝ × Plane => (p.2.1 + p.1, p.2.2))
  have hi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (fun r : ℝ => (r, (0 : ℝ))) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × Plane → ℝ) := contMDiff_fst
  have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) ∞
      (Prod.snd : ℝ × Plane → Plane) := contMDiff_snd
  have h : (fun p : ℝ × Plane => p.2 + ((p.1, 0) : Plane)) =
      (fun p : ℝ × Plane => (p.2.1 + p.1, p.2.2)) := by
    funext p
    apply Prod.ext <;> simp
  rw [← h]
  exact h₂.add (hi.comp h₁)

instance : ProperSMul Tr Plane := by
  constructor
  apply isProperMap_iff_isCompact_preimage.mpr
  let f : Tr × Plane → Plane × Plane := fun p => (p.1 • p.2, p.2)
  let k : Plane × Plane → Tr × Plane := fun p => (shift (p.1.1 - p.2.1), p.2)
  have hf : Continuous f := tr_smooth.continuous.prodMk continuous_snd
  have hk : Continuous k := by
    change Continuous (fun p : Plane × Plane => (p.1.1 - p.2.1, p.2))
    fun_prop
  have hleft : Function.LeftInverse k f := by
    intro p
    change (shift (p.2.1 + coord p.1 - p.2.1), p.2) = p
    rw [add_sub_cancel_left]
    rfl
  refine ⟨hf, fun S hS => ?_⟩
  apply (hS.image hk).of_isClosed_subset (hS.isClosed.preimage hf)
  intro x hx
  exact ⟨f x, hx, hleft x⟩

abbrev R := MulAction.orbitRel Tr Plane

lemma orbit_coord {x y : Plane} (h : R x y) : x.2 = y.2 := by
  rcases MulAction.orbitRel_apply.mp h with ⟨g, hg⟩
  exact (congrArg Prod.snd hg).symm

noncomputable def step (r : ℝ) : ℝ := if r ≤ 0 then 0 else 1

def domain : Set Plane := {x | x.1 = step x.2}

lemma meets (x : Plane) : ∃ g : Tr, g • x ∈ domain := by
  refine ⟨shift (step x.2 - x.1), ?_⟩
  change x.1 + (step x.2 - x.1) = step x.2
  ring

abbrev SmallR := Setoid.comap (Subtype.val : domain → Plane) R

abbrev Big := Quotient R
abbrev Small := Quotient SmallR

noncomputable def bigMark : Big → ℝ :=
  Quotient.lift (fun x : Plane => step x.2) (fun _ _ h => congrArg step (orbit_coord h))

noncomputable def smallMark : Small → ℝ :=
  Quotient.lift (fun x : domain => x.1.1) (fun x y h =>
    x.property.trans ((congrArg step (orbit_coord h)).trans y.property.symm))

lemma smallMark_continuous : Continuous smallMark := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_fst.comp continuous_subtype_val


lemma binary_not_continuous {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (hr : ∀ x, f x = 0 ∨ f x = 1)
    (a b : X) (ha : f a = 0) (hb : f b = 1) : ¬ Continuous f := by
  intro hc
  have hclosed : IsClosed {x | f x = 0} := isClosed_singleton.preimage hc
  have hopen : IsOpen {x | f x = 0} := by
    have hc' : IsClosed {x | f x = 1} := isClosed_singleton.preimage hc
    convert hc'.isOpen_compl using 1
    ext x
    rcases hr x with hx | hx <;> simp [hx]
  have hu := (show IsClopen {x | f x = 0} from ⟨hclosed, hopen⟩).eq_univ ⟨a, ha⟩
  have hx : b ∈ {x | f x = 0} := hu ▸ Set.mem_univ _
  change f b = 0 at hx
  rw [hb] at hx
  norm_num at hx

lemma step_binary (r : ℝ) : step r = 0 ∨ step r = 1 := by
  by_cases h : r ≤ 0 <;> simp [step, h]

lemma bigMark_not_continuous : ¬ Continuous bigMark := by
  refine binary_not_continuous bigMark (fun x => ?_) (Quotient.mk R (0, 0))
    (Quotient.mk R (0, 1)) ?_ ?_
  · induction x using Quotient.inductionOn with
    | _ x => exact step_binary x.2
  · change step 0 = 0
    simp [step]
  · change step 1 = 1
    norm_num [step]

theorem notQuotient : ¬ IsQuotientMap (fun x : domain => Quotient.mk R x.val) := by
  intro h
  apply bigMark_not_continuous
  apply h.continuous_iff.mpr
  convert continuous_fst.comp continuous_subtype_val using 1
  funext x
  exact x.property.symm

lemma noHomeomorph : ¬ Nonempty (Small ≃ₜ Big) := by
  rintro ⟨e⟩
  let a : domain := ⟨(0, 0), by change 0 = step 0; simp [step]⟩
  let b : domain := ⟨(1, 1), by change 1 = step 1; norm_num [step]⟩
  have h : ¬ Continuous (smallMark ∘ e.symm) := by
    refine binary_not_continuous _ (fun x => ?_) (e (Quotient.mk SmallR a))
      (e (Quotient.mk SmallR b)) ?_ ?_
    · change smallMark (e.symm x) = 0 ∨ smallMark (e.symm x) = 1
      induction e.symm x using Quotient.inductionOn with
      | _ y =>
        change y.val.1 = 0 ∨ y.val.1 = 1
        rw [show y.val.1 = step y.val.2 from y.property]
        exact step_binary y.val.2
    · simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rfl
    · simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rfl
  exact h (smallMark_continuous.comp e.symm.continuous)

end TranslationExample

open TranslationExample

theorem OMA.solution : type_of% @OMA.S_mo_408712.main := by
  refine ⟨ℝ, Plane, Tr, Plane, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, tr_smooth, domain, meets, notQuotient, noHomeomorph⟩
