import OMAStatements.S_mo_454748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454748.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ L₁ L₂ hle
    let π : (A ⧸ L₁) →+ (A ⧸ L₂) :=
      QuotientAddGroup.lift L₁ (QuotientAddGroup.mk' L₂) fun x hx ↦
        (QuotientAddGroup.eq_zero_iff x).mpr (hle hx)
    have hsurj : Function.Surjective π := fun y ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    let φ : L₂ →+ π.ker :=
      { toFun := fun x ↦ ⟨QuotientAddGroup.mk x.1, by
          change QuotientAddGroup.mk x.1 = (0 : A ⧸ L₂)
          exact (QuotientAddGroup.eq_zero_iff x.1).mpr x.2⟩
        map_zero' := Subtype.ext rfl
        map_add' := fun a b ↦ Subtype.ext rfl }
    have hφsurj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hx : x ∈ L₂ := (QuotientAddGroup.eq_zero_iff x).mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
    have hφker : φ.ker = L₁.addSubgroupOf L₂ := by
      ext ⟨x, hx⟩
      simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Subtype.ext_iff]
      change (QuotientAddGroup.mk x : A ⧸ L₁) = 0 ↔ x ∈ L₁
      exact QuotientAddGroup.eq_zero_iff x
    refine ⟨π, hsurj, fun _ ↦ rfl, ?_⟩
    exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hφker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφsurj)).symm⟩
  · intro D a b c d
    exact ⟨by ring, by ring, by ring⟩
  · intro p hp
    dsimp only
    let pL : AddSubgroup (ℤ × ℤ) :=
      { carrier := {q | (p : ℤ) ∣ q.1 ∧ (p : ℤ) ∣ q.2}
        add_mem' := fun ha hb ↦ ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
        zero_mem' := ⟨dvd_zero _, dvd_zero _⟩
        neg_mem' := fun ha ↦ ⟨dvd_neg.mpr ha.1, dvd_neg.mpr ha.2⟩ }
    let ψ : (ℤ × ℤ) →+ ZMod p × ZMod p :=
      { toFun := fun q ↦ ((q.1 : ZMod p), (q.2 : ZMod p))
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [Int.cast_add] }
    let : NeZero p := ⟨by omega⟩
    have hsurj : Function.Surjective ψ := fun ⟨x, y⟩ ↦
      ⟨((x.val : ℤ), (y.val : ℤ)), by
        change (((x.val : ℤ) : ZMod p), ((y.val : ℤ) : ZMod p)) = (x, y)
        exact Prod.ext (by simp [ZMod.natCast_zmod_val]) (by simp [ZMod.natCast_zmod_val])⟩
    have hker : ψ.ker = pL := by
      ext ⟨a, b⟩
      change ((a : ZMod p), (b : ZMod p)) = (0, 0) ↔ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
      simp [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hiso : ((ℤ × ℤ) ⧸ pL) ≃+ (ZMod p × ZMod p) :=
      (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
    rw [Nat.card_congr hiso.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, sq]
