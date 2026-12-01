import OMAStatements.S_arxiv_2104_02766

open OMA.S_arxiv_2104_02766

private theorem holonomy_gauge {V E G : Type} [Group G] {src dst : E → V}
    (g : V → G) (f : E → G) {u v : V} (w : Walk src dst u v) :
    holonomy (fun e => g (src e) * f e * (g (dst e))⁻¹) w =
      g u * holonomy f w * (g v)⁻¹ := by
  induction w with
  | nil v => simp [holonomy]
  | forward e w ih =>
      simp only [holonomy, ih]
      group
  | backward e w ih =>
      simp only [holonomy, ih]
      group

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  have preserves (g : V → G) (c : (E → G) × (P → X)) (hc : FullyFlat D c) :
      FullyFlat D (gaugeTransform D g c) := by
    constructor
    · intro p
      simp [gaugeTransform, holonomy_gauge, hc.1 p]
    · intro e
      have transported (p : P) {v : V} (w : Walk D.src D.dst (D.base p) v) :
          (holonomy (gaugeTransform D g c).1 w)⁻¹ • (gaugeTransform D g c).2 p =
            g v • ((holonomy c.1 w)⁻¹ • c.2 p) := by
        simp only [gaugeTransform, holonomy_gauge, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
      rw [transported, transported, hc.2 e]
  let action : MulAction (V → G) {c : (E → G) × (P → X) // FullyFlat D c} :=
    { smul := fun g c => ⟨gaugeTransform D g c.val, preserves g c.val c.property⟩
      one_smul := by
        intro c
        apply Subtype.ext
        change gaugeTransform D (1 : V → G) c.val = c.val
        apply Prod.ext
        · funext e
          simp [gaugeTransform]
        · funext p
          simp [gaugeTransform]
      mul_smul := by
        intro g h c
        apply Subtype.ext
        change gaugeTransform D (g * h) c.val =
          gaugeTransform D g (gaugeTransform D h c.val)
        apply Prod.ext
        · funext e
          simp only [gaugeTransform, Pi.mul_apply]
          group
        · funext p
          simp [gaugeTransform, mul_smul] }
  exact ⟨action, fun _ _ => rfl⟩
