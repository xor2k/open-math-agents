import OMAStatements.S_mo_406700
open OMA.S_mo_406700

theorem OMA.solution : type_of% @OMA.S_mo_406700.main := by
  intro A B _ _ _ c e f
  let g : A →+* ℝ := e.comp f
  have h : g.comp c = RingHom.id ℝ := by
    first | apply Subsingleton.elim | exact?
  constructor
  intro a ha
  have hga : IsUnit (g a) := ha.map e
  have hgc (r : ℝ) : g (c r) = r :=
    DFunLike.congr_fun h r
  by_contra hn
  have hd : ¬ IsUnit (a - c (g a)) := by
    intro hu
    have hz : IsUnit (g (a - c (g a))) := hu.map g
    simpa [hgc] using hz
  have hmem : c (g a) ∈ IsLocalRing.maximalIdeal A := by
    have h₁ : a ∈ IsLocalRing.maximalIdeal A := hn
    have h₂ : a - c (g a) ∈ IsLocalRing.maximalIdeal A := hd
    simpa using (IsLocalRing.maximalIdeal A).sub_mem h₁ h₂
  exact hmem (hga.map c)
