import OMAStatements.S_mo_236984
open OMA.S_mo_236984

theorem OMA.solution : type_of% @OMA.S_mo_236984.main := by
  intro V W _ _ _ _ E C H d P L L₂ closed pe pc ph comm cartan ψ h s _ hh hs
  have dH (x : V) (hx : x ∈ H) : d x = 0 := by
    apply LinearMap.mem_ker.mp
    rw [closed]
    exact (le_sup_right : H ≤ E ⊔ H) hx
  have memE (x : V) : x ∈ E ↔ d x = 0 ∧ P x = 0 := by
    constructor
    · intro hx
      refine ⟨LinearMap.mem_ker.mp ?_, pe x hx⟩
      rw [closed]
      exact (le_sup_left : E ≤ E ⊔ H) hx
    · rintro ⟨hd, hp⟩
      have hker : x ∈ d.ker := LinearMap.mem_ker.mpr hd
      rw [closed] at hker
      obtain ⟨e, he, z, hz, rfl⟩ := Submodule.mem_sup.mp hker
      have hz0 : z = 0 := by
        simpa only [map_add, pe e he, ph z hz, zero_add] using hp
      simpa only [hz0, add_zero] using he
  have hd (k : V) (hk : k ∈ H) :
      d (s + k + L (ψ + h)) = d s + L₂ (d ψ) := by
    simp only [map_add, comm, dH k hk, dH h hh, add_zero, map_zero]
  refine ⟨hd, ?_⟩
  intro k hk
  have hp : P (s + k + L (ψ + h)) = k + P (L ψ) := by
    simp only [map_add, pc s hs, ph k hk, pe (L h) (cartan h hh), zero_add, add_zero]
  rw [memE, hd k hk, hp]
  exact and_congr Iff.rfl add_eq_zero_iff_eq_neg
