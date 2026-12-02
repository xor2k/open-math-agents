import OMAStatements.S_mo_291886
import Mathlib

open OMA.S_mo_291886 in
theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have part1 : ∀ f ∈ coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨⟨a0, b0, hab0, hfab0⟩, hne, hcov⟩ := hf
    let C : SimpleGraph (Set.range f) :=
      { Adj := fun x y => quotientAdj G f x.val y.val
        symm := by
          refine ⟨?_⟩
          rintro x y ⟨a, b, h, ha, hb⟩
          exact ⟨b, a, h.symm, hb, ha⟩
        loopless := by
          refine ⟨?_⟩
          rintro x ⟨a, b, h, ha, hb⟩
          exact hne a b h (ha.trans hb.symm) }
    refine ⟨C, fun x y => Iff.rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨y, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro a b h
      exact ⟨a, b, h, rfl, rfl⟩
    · intro a y hy
      obtain ⟨w, hw, hfw, hu⟩ := hcov a y.val hy
      refine ⟨w, hw, Subtype.ext hfw, ?_⟩
      intro t ht hft
      exact hu t ht (congrArg Subtype.val hft)
    · intro hinj
      exact hab0 (hinj hfab0)
  refine ⟨part1, ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨C, -, hC, hni⟩ := part1 f hf
    exact ⟨_, C, _, hC, fun h => hni (fun a b hab => h (Subtype.ext hab))⟩
  · rintro ⟨V, C, f, ⟨hs, hadj, hc⟩, hni⟩
    classical
    let g : Fin n → Fin n := fun a =>
      (Finset.univ.filter (fun b => f b = f a)).min' ⟨a, by simp⟩
    have hg1 : ∀ a, f (g a) = f a := by
      intro a
      have := Finset.min'_mem (Finset.univ.filter (fun b => f b = f a)) ⟨a, by simp⟩
      exact (Finset.mem_filter.mp this).2
    have hg2 : ∀ a b, f a = f b → g a = g b := by
      intro a b h
      simp only [g, h]
    have hg : ∀ a b, g a = g b ↔ f a = f b := by
      intro a b
      constructor
      · intro h
        rw [← hg1 a, ← hg1 b, h]
      · exact hg2 a b
    refine ⟨g, ?_⟩
    simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Function.Injective, not_forall] at hni
      obtain ⟨a, b, hab, hne⟩ := hni
      exact ⟨a, b, hne, (hg a b).mpr hab⟩
    · intro a b h hgab
      exact (hadj a b h).ne ((hg a b).mp hgab)
    · rintro a y ⟨a', b', h, ha', hb'⟩
      have hfa : f a' = f a := (hg a' a).mp ha'
      have hC : C.Adj (f a) (f b') := hfa ▸ hadj a' b' h
      obtain ⟨w, hw, hfw, hu⟩ := hc a (f b') hC
      refine ⟨w, hw, ?_, ?_⟩
      · rw [← hb']
        exact (hg w b').mpr hfw
      · intro t ht hgt
        exact hu t ht ((hg t b').mp (hgt.trans hb'.symm))
