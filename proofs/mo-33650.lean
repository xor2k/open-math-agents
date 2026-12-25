import OMAStatements.S_mo_33650
import Mathlib

open OMA.S_mo_33650

theorem OMA.solution : type_of% @OMA.S_mo_33650.main := by
  intro G X _ _ hX
  have hmem_iff : ∀ g : G, g ∈ ineffKernel G X ↔ ∀ x : X, g • x = x := by
    intro g
    constructor
    · intro hg x
      have := congrFun (congrArg DFunLike.coe hg) x
      simpa [MulAction.toPermHom_apply] using this
    · intro hg
      change MulAction.toPermHom G X g = 1
      ext x
      simpa [MulAction.toPermHom_apply] using hg x
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff g).mpr ((hmem_iff g).mpr fun x => hq x)
  · refine ⟨Equiv.ofBijective
      (Quotient.lift (fun x => Quotient.mk'' x) fun x y hxy => by
        rcases hxy with ⟨g, hg⟩
        exact Quotient.sound' ⟨QuotientGroup.mk g, hg⟩)
      ⟨?_, ?_⟩⟩
    · intro a b hab
      refine Quotient.inductionOn₂' a b (fun x y h => ?_) hab
      have hrel : MulAction.orbitRel (G ⧸ ineffKernel G X) X x y := Quotient.exact' h
      rcases hrel with ⟨q, hq⟩
      refine Quotient.inductionOn' q (fun g hg => ?_) hq
      exact Quotient.sound' ⟨g, hg⟩
    · intro b
      refine Quotient.inductionOn' b fun y => ⟨Quotient.mk'' y, rfl⟩
  · intro G' hfree
    have hinf : G' ⊓ ineffKernel G X = ⊥ := by
      ext g
      constructor
      · intro ⟨hg', hgk⟩
        obtain ⟨x⟩ := hX
        exact Subgroup.mem_bot.mpr (hfree g hg' x ((hmem_iff g).mp hgk x))
      · intro hg
        rw [Subgroup.mem_bot.mp hg]
        exact ⟨G'.one_mem, (ineffKernel G X).one_mem⟩
    refine ⟨hinf, ?_, ?_⟩
    · intro hne htop
      rw [htop, top_inf_eq] at hinf
      exact hne hinf
    · intro hidx
      have hinj : Function.Injective (fun h : ineffKernel G X => (QuotientGroup.mk h.1 : G ⧸ G')) := by
        intro a b hab
        have hrel : a.1⁻¹ * b.1 ∈ G' := QuotientGroup.eq.mp hab
        have hk : a.1⁻¹ * b.1 ∈ ineffKernel G X := (ineffKernel G X).mul_mem ((ineffKernel G X).inv_mem a.2) b.2
        have hbot : a.1⁻¹ * b.1 ∈ (⊥ : Subgroup G) := hinf ▸ ⟨hrel, hk⟩
        have heq : a.1⁻¹ * b.1 = 1 := Subgroup.mem_bot.mp hbot
        exact Subtype.ext (eq_of_inv_mul_eq_one heq)
      have : Finite (G ⧸ G') := Nat.finite_of_card_ne_zero hidx
      exact Nat.card_le_card_of_injective _ hinj
  · intro E _ pi hpi
    constructor
    · intro htriv
      let sm : (G ⧸ ineffKernel G X) → E → E := fun q e =>
        Quotient.liftOn' q (fun g => g • e) fun a b hab => by
          have hk : a⁻¹ * b ∈ ineffKernel G X := QuotientGroup.leftRel_apply.mp hab
          have := congrArg (a • ·) (htriv _ hk e)
          simpa [mul_smul] using this.symm
      let act : MulAction (G ⧸ ineffKernel G X) E :=
        { smul := sm
          one_smul := fun e => one_smul G e
          mul_smul := fun q1 q2 e => Quotient.inductionOn₂' q1 q2 fun g1 g2 => mul_smul g1 g2 e }
      refine ⟨act, fun g e => rfl, fun q e => ?_⟩
      refine Quotient.inductionOn' q fun g => hpi g e
    · rintro ⟨act, hcomp, _⟩ h hh e
      have hq1 : (QuotientGroup.mk h : G ⧸ ineffKernel G X) = 1 :=
        (QuotientGroup.eq_one_iff h).mpr hh
      calc
        h • e = @SMul.smul _ _ act.toSMul (QuotientGroup.mk h) e := (hcomp h e).symm
        _ = @SMul.smul _ _ act.toSMul 1 e := by rw [hq1]
        _ = e := act.one_smul e
