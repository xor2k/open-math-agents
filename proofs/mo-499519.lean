import OMAStatements.S_mo_499519
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_499519.main := by
  intro C D _ _ X Y e i p hi hp F
  have h : F.map i ≫ F.map p = 𝟙 (F.obj Y) := by
    rw [← F.map_comp, hi, F.map_id]
  have k : F.map p ≫ F.map i = F.map e := by
    rw [← F.map_comp, hp]
  constructor
  · have w : i ≫ e = i ≫ 𝟙 X := by
      rw [← hp, ← Category.assoc, hi, Category.id_comp, Category.comp_id]
    refine ⟨(isLimitMapConeForkEquiv F w).symm ?_⟩
    refine Fork.IsLimit.mk _ (fun s => s.ι ≫ F.map p) ?_ ?_
    · intro s
      rw [Fork.ι_ofι, Category.assoc, k, s.condition]
      simp
    · intro s m hm
      rw [Fork.ι_ofι] at hm
      rw [← hm, Category.assoc, h]
      exact (Category.comp_id m).symm
  · have w : e ≫ p = 𝟙 X ≫ p := by
      rw [← hp, Category.assoc, hi, Category.comp_id, Category.id_comp]
    refine ⟨(isColimitMapCoconeCoforkEquiv F w).symm ?_⟩
    refine Cofork.IsColimit.mk _ (fun s => F.map i ≫ s.π) ?_ ?_
    · intro s
      rw [Cofork.π_ofπ, ← Category.assoc, k, s.condition]
      simp
    · intro s m hm
      rw [Cofork.π_ofπ] at hm
      rw [← hm, ← Category.assoc, h]
      exact (Category.id_comp m).symm
