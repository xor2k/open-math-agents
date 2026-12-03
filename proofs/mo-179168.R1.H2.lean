import OMAReductions.R_mo_179168_R1
import Mathlib

open Set

theorem OMA.solution : OMA.R_mo_179168_R1.H2 := by
  classical
  intro K V ι _ _ _ _ v hfinite
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := discreteTopology_bot K
  have : ContinuousConstSMul K K := ⟨fun _ => continuous_of_discreteTopology⟩
  let linear : Set (V → K) := Set.range fun f : V →ₗ[K] K => (f : V → K)
  have hcompact : IsCompact linear :=
    (LinearMap.isClosed_range_coe V K (RingHom.id K)).isCompact
  let avoid (i : ι) : Set (V → K) := (fun f => f (v i)) ⁻¹' {x | x ≠ 0}
  have hclosed (i : ι) : IsClosed (avoid i) :=
    (isClosed_discrete _).preimage (continuous_apply (v i))
  have hsubfamily (s : Finset ι) : (linear ∩ ⋂ i ∈ s, avoid i).Nonempty := by
    obtain ⟨f, hf⟩ := hfinite s
    refine ⟨(f : V → K), mem_range_self f, ?_⟩
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hf i hi
  obtain ⟨g, ⟨f, rfl⟩, hg⟩ := hcompact.inter_iInter_nonempty avoid hclosed hsubfamily
  exact ⟨f, fun i => mem_iInter.mp hg i⟩
