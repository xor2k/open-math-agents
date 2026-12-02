import OMAStatements.S_mo_85040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ f
    refine and_congr_right fun _ => ?_
    constructor
    · intro hf S
      have hc : Continuous (fun g : G → G => fun x : S => g x) :=
        continuous_pi fun x => continuous_apply _
      refine map_mem_closure (t := Set.range fun n : ℤ => fun x : S => (x : G) ^ n) hc hf ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · intro h
      rw [mem_closure_iff]
      intro U hU hfU
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hU f hfU
      have hS := h I
      let V : Set (I → G) := {g | ∀ x : I, g x ∈ u x}
      have hV : IsOpen V := by
        have : V = ⋂ x : I, (fun g : I → G => g x) ⁻¹' u x := by
          ext g; simp [V]
        rw [this]
        exact isOpen_iInter_of_finite fun x =>
          (hu x x.2).1.preimage (continuous_apply x)
      have hfV : (fun x : I => f x) ∈ V := fun x => (hu x x.2).2
      obtain ⟨g, hgV, n, rfl⟩ := mem_closure_iff.1 hS V hV hfV
      refine ⟨fun x : G => x ^ n, hsub ?_, n, rfl⟩
      intro a ha
      exact hgV ⟨a, ha⟩
  · intro G _ _ _ Y _ k
    show Continuous k ↔ _
    rw [Topology.IsInducing.subtypeVal.continuous_iff, continuous_pi_iff]
    rfl
