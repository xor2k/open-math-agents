import OMAStatements.S_mo_345677
import Mathlib

namespace MO345677

open CategoryTheory CategoryTheory.Limits OMA.S_mo_345677

abbrev O : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) PUnit.{1}
abbrev K : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

lemma hO : IsZero O := ModuleCat.isZero_of_subsingleton _

abbrev Z : Three := ShortComplex.mk (0 : O ⟶ O) (0 : O ⟶ O) (by simp)
abbrev E1 : Three := ShortComplex.mk (𝟙 K) (0 : K ⟶ O) (by simp)
abbrev E2 : Three := ShortComplex.mk (0 : O ⟶ K) (𝟙 K) (by simp)

lemma hZid : 𝟙 Z = 0 := by
  ext <;> exact hO.eq_of_src _ _

lemma hZ : IsZero Z := by
  rw [IsZero.iff_id_eq_zero]; exact hZid

def aMap : E2 ⟶ E1 where
  τ₁ := 0
  τ₂ := 𝟙 K
  τ₃ := 0
  comm₁₂ := hO.eq_of_src _ _
  comm₂₃ := hO.eq_of_tgt _ _

abbrev S : ShortComplex Three := ShortComplex.mk (0 : Z ⟶ E2) (𝟙 E2) (by simp)
abbrev T : ShortComplex Three := ShortComplex.mk (𝟙 E1) (0 : E1 ⟶ Z) (by simp)

def u : S ⟶ T where
  τ₁ := 0
  τ₂ := aMap
  τ₃ := 0
  comm₁₂ := hZ.eq_of_src _ _
  comm₂₃ := hZ.eq_of_tgt _ _

def spZ : Z.Splitting where
  r := 0
  s := 0
  f_r := hO.eq_of_src _ _
  s_g := hO.eq_of_src _ _
  id := hO.eq_of_src _ _

noncomputable def spE1 : E1.Splitting := ShortComplex.Splitting.ofIsIsoOfIsZero E1 (by infer_instance) hO
noncomputable def spE2 : E2.Splitting := ShortComplex.Splitting.ofIsZeroOfIsIso E2 hO (by infer_instance)

theorem disc : ∃ (S T : ShortComplex Three) (u : S ⟶ T),
    Nonempty S.Splitting ∧ Nonempty T.Splitting ∧
    Contracts u.τ₁ ∧ Contracts u.τ₃ ∧ ¬ Contracts u.τ₂ := by
  refine ⟨S, T, u, ⟨ShortComplex.Splitting.ofIsZeroOfIsIso S hZ (by infer_instance)⟩,
    ⟨ShortComplex.Splitting.ofIsIsoOfIsZero T (by infer_instance) hZ⟩, ?_, ?_, ?_⟩
  · exact ⟨spZ, spE1, hO.eq_of_src _ _, hO.eq_of_src _ _⟩
  · exact ⟨spE2, spZ, hO.eq_of_tgt _ _, hO.eq_of_tgt _ _⟩
  · rintro ⟨h, k, h1, -⟩
    have e1 : k.r = 𝟙 K := by
      have := k.f_r
      simpa using this
    have e2 : h.r ≫ (u.τ₂).τ₁ = 0 := by
      rw [hO.eq_of_src (u.τ₂).τ₁ 0]; simp
    have e3 : (u.τ₂).τ₂ = 𝟙 K := rfl
    rw [e2, e3, e1, Category.id_comp] at h1
    have := congrArg (fun φ : K ⟶ K => φ.hom (1 : ZMod 2)) h1
    simp at this

end MO345677

theorem OMA.solution : type_of% @OMA.S_mo_345677.main := MO345677.disc
