import OMAStatements.S_mo_84850

open OMA.S_mo_84850

theorem OMA.solution : type_of% @OMA.S_mo_84850.main := by
  intro V G _ _ Γ _ hEdge
  constructor
  · rintro ⟨_, hmul⟩ a b
    classical
    obtain ⟨e⟩ := hEdge
    have hlt : e.val.2 < e.val.1 := e.property.1
    let g : V → G := fun v => if v = e.val.2 then a⁻¹ else 1
    let h : V → G := fun v => if v = e.val.1 then b else 1
    have he := congrFun (hmul g h (fun _ => 1)) e
    simpa [shift, Pi.mul_apply, g, h, ne_of_lt hlt, ne_of_gt hlt] using he.symm
  · intro hcomm
    constructor
    · intro f
      funext e
      simp [shift]
    · intro g h f
      funext e
      simp only [shift, Pi.mul_apply, mul_inv_rev]
      calc
        (g e.val.1 * h e.val.1) * ((h e.val.2)⁻¹ * (g e.val.2)⁻¹) * f e =
            g e.val.1 * ((h e.val.1 * (h e.val.2)⁻¹) * (g e.val.2)⁻¹) * f e := by
              simp only [mul_assoc]
        _ = g e.val.1 * ((g e.val.2)⁻¹ * (h e.val.1 * (h e.val.2)⁻¹)) * f e := by
              rw [hcomm (h e.val.1 * (h e.val.2)⁻¹) (g e.val.2)⁻¹]
        _ = g e.val.1 * (g e.val.2)⁻¹ * (h e.val.1 * (h e.val.2)⁻¹ * f e) := by
              simp only [mul_assoc]
