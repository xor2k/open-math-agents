import OMAStatements.S_mo_270815

open Metric Set Topology OMA.S_mo_270815

theorem OMA.solution : type_of% @OMA.S_mo_270815.main := by
  refine ⟨⟨inferInstance, inferInstance⟩, isOpen_compl_singleton, dense_compl_singleton 0,
    by simp [TopLayer], isCompact_sphere _ _, closedBall_mem_nhds _ one_pos,
    ⟨homeomorphSphereProd ℂ 1 one_pos⟩, ?_⟩
  have hn (a : Cylinder) : ‖a.2.val • a.1.val‖ = a.2.val := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a.2.property.1,
      mem_sphere_zero_iff_norm.mp a.1.property, mul_one]
  let p : Cylinder → ↥Disk := fun a =>
    ⟨a.2.val • a.1.val, mem_closedBall_zero_iff.mpr ((hn a).le.trans a.2.property.2)⟩
  have hz (a : Cylinder) : (p a).val = 0 ↔ a.2.val = 0 := by
    rw [← norm_eq_zero]
    change ‖a.2.val • a.1.val‖ = 0 ↔ _
    rw [hn]
  refine ⟨p, ?_, fun _ => rfl, hz, ?_⟩
  · have hc : Continuous p := by
      unfold p
      fun_prop
    apply hc.isClosedMap.isQuotientMap hc
    intro z
    have hle : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    by_cases h : z.val = 0
    · refine ⟨(⟨1, by simp [Link]⟩, ⟨0, le_rfl, zero_le_one⟩), Subtype.ext ?_⟩
      change (0 : ℝ) • (1 : ℂ) = z.val
      rw [zero_smul, h]
    · have hpos := norm_pos_iff.mpr h
      refine ⟨(⟨‖z.val‖⁻¹ • z.val, ?_⟩, ⟨‖z.val‖, hpos.le, hle⟩), Subtype.ext ?_⟩
      · simp [Link, hpos.ne']
      · exact smul_inv_smul₀ hpos.ne' z.val
  · intro a b
    constructor
    · intro he
      have hr : a.2.val = b.2.val :=
        (hn a).symm.trans ((congrArg (fun z : ↥Disk => ‖z.val‖) he).trans (hn b))
      by_cases ha : a.2.val = 0
      · exact Or.inr ⟨ha, hr.symm.trans ha⟩
      left
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext hr)
      have hs : a.2.val • a.1.val = b.2.val • b.1.val := congrArg Subtype.val he
      rw [← hr] at hs
      have ht := congrArg (fun x : ℂ => a.2.val⁻¹ • x) hs
      simpa only [inv_smul_smul₀ ha] using ht
    · rintro (rfl | ⟨ha, hb⟩)
      · rfl
      · exact Subtype.ext (((hz a).mpr ha).trans ((hz b).mpr hb).symm)
