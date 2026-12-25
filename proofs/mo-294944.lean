import OMAStatements.S_mo_294944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294944.main := by
  constructor
  · intro ℓ Y U _
    refine ⟨?_, ?_, ?_⟩
    · intro f g hfg
      funext ⟨y, hy⟩
      have := congrFun hfg y
      simpa [hy] using this
    · intro h
      refine ⟨fun y ↦ if hy : y ∈ U then 0 else h ⟨y, hy⟩, ?_⟩
      funext ⟨y, hy⟩
      simp [hy]
    · ext h
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨g, rfl⟩
        funext ⟨y, hy⟩
        simp [hy]
      · intro hk
        refine ⟨fun y ↦ h y.1, ?_⟩
        funext y
        by_cases hy : y ∈ U
        · simp [hy]
        · have hy0 := congrFun hk ⟨y, hy⟩
          simpa [hy] using hy0.symm
  · intro R _ HX HY HU HcX HcU _ _ _ _ _ _ _ _ _ _ fStar iStar jStar iShriek jShriek pushI pairX pairU hcomp hsh hadj
    constructor
    · intro α β
      rw [hadj]
      have h := congrArg (fun f : HY →ₗ[R] HU ↦ f α) hcomp
      change iStar (fStar α) = jStar α at h
      rw [h]
    · intro β γ
      rw [hadj]
      have h := congrArg (fun f : HcU →ₗ[R] HX ↦ f β) hsh
      change fStar (jShriek β) = iShriek β at h
      rw [h]
