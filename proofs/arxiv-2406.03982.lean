import OMAStatements.S_arxiv_2406_03982
import Mathlib

open OMA.S_arxiv_2406_03982
open ContinuousLinearMap
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hclosed : IsClosed (pullback Q T : Set (Y × W)) := by
    change IsClosed ((Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)).ker : Set (Y × W))
    exact ContinuousLinearMap.isClosed_ker _
  have hcomp : CompleteSpace (pullback Q T) := hclosed.completeSpace_coe
  let s_base : X →L[ℝ] Y × W := (inl ℝ Y W).comp d
  have hs_mem : ∀ x, s_base x ∈ pullback Q T := by
    intro x
    change (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)) (d x, 0) = 0
    simp only [sub_apply, comp_apply, coe_fst', coe_snd', map_zero, sub_zero]
    have hx : d x ∈ d.range := ⟨x, rfl⟩
    rw [← hex] at hx
    exact hx
  let s : X →L[ℝ] pullback Q T := s_base.codRestrict (pullback Q T) hs_mem
  let p : pullback Q T →L[ℝ] W := (snd ℝ Y W).comp (Submodule.subtypeL (pullback Q T))
  refine ⟨hcomp, s, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ h
    have h1 : (s x₁).val.1 = (s x₂).val.1 := congrArg (fun z => z.val.1) h
    exact hd h1
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    have hyw : (y, w) ∈ pullback Q T := by
      change (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)) (y, w) = 0
      simp only [sub_apply, comp_apply, coe_fst', coe_snd', hy, sub_self]
    exact ⟨⟨(y, w), hyw⟩, rfl⟩
  · ext z
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
    constructor
    · intro hz
      have hz2 : z.val.2 = 0 := hz
      have hz1 : Q z.val.1 = 0 := by
        have hmem := z.2
        change (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)) z.val = 0 at hmem
        simp only [sub_apply, comp_apply, coe_fst', coe_snd', hz2, map_zero, sub_zero] at hmem
        exact hmem
      have hrange : z.val.1 ∈ d.range := by
        rw [← hex]
        exact hz1
      obtain ⟨x, hx⟩ := hrange
      refine ⟨x, Subtype.ext ?_⟩
      ext
      · exact hx
      · exact hz2.symm
    · rintro ⟨x, rfl⟩
      rfl
  · intro x
    rfl
  · intro z
    refine ⟨rfl, ?_⟩
    have hz := z.2
    change (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)) z.val = 0 at hz
    simp only [sub_apply, comp_apply, coe_fst', coe_snd', sub_eq_zero] at hz
    exact hz
  · rintro ⟨K, f, hf, hfQ⟩
    let g_base : W → Y × W := fun w => (f (T w), w)
    have hg_mem : ∀ w, g_base w ∈ pullback Q T := by
      intro w
      change (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)) (f (T w), w) = 0
      simp only [sub_apply, comp_apply, coe_fst', coe_snd', hfQ (T w), sub_self]
    refine ⟨max (K * ‖T‖₊) 1, fun w => ⟨g_base w, hg_mem w⟩, ?_, ?_⟩
    · have h1 : LipschitzWith (K * ‖T‖₊) (fun w => f (T w)) := hf.comp T.lipschitz
      have h2 : LipschitzWith 1 (id : W → W) := LipschitzWith.id
      exact h1.prodMk h2
    · intro w
      rfl
  · rintro ⟨f, hfQ⟩
    let g_base : W →L[ℝ] Y × W := (f.comp T).prod (ContinuousLinearMap.id ℝ W)
    have hg_mem : ∀ w, g_base w ∈ pullback Q T := by
      intro w
      change (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)) (f (T w), w) = 0
      simp only [sub_apply, comp_apply, coe_fst', coe_snd', hfQ (T w), sub_self]
    refine ⟨g_base.codRestrict (pullback Q T) hg_mem, ?_⟩
    intro w
    rfl
