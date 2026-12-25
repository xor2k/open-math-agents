import OMAStatements.S_mo_366654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366654.main := by
  intro G K ι _ _ V _ _ ρ
  dsimp only
  let π : G →* (∀ i : ι, V i →ₗ[K] V i) :=
    { toFun := fun g i ↦ ρ i g
      map_one' := by funext i; exact map_one _
      map_mul' := fun g h ↦ by funext i; exact map_mul _ _ _ }
  have hker : π.ker = ⨅ i : ι, (ρ i).ker := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_iInf, funext_iff, Pi.one_apply]
    rfl
  refine ⟨hker, fun i ↦ ?_, fun q hq ↦ ?_, fun i W hW f ⟨g, hg⟩ w hw ↦ ?_⟩
  · have hle : π.ker ≤ (ρ i).ker := fun g hg ↦ by
      rw [hker] at hg; exact (Subgroup.mem_iInf.mp hg) i
    refine ⟨QuotientGroup.lift π.ker (ρ i) hle, MonoidHom.ext fun g ↦ rfl, fun ρb hρb ↦ ?_⟩
    refine MonoidHom.ext fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (fun φ : G →* (V i →ₗ[K] V i) ↦ φ g) hρb
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff]
    change π g = 1
    funext i
    exact hq i
  · rw [← hg]; exact hW g w hw
