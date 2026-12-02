import OMAStatements.S_mo_255073

open Finset
open scoped OMA.S_mo_255073

namespace OMA.S_mo_255073

private noncomputable def tally {A : Type*} (p : A → Prop) : ℤ :=
  Nat.card {a // p a}

private theorem tally_congr {A B : Type*} {p : A → Prop} {q : B → Prop}
    (e : {a // p a} ≃ {b // q b}) : tally p = tally q := by
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr e)

-- The fiber count is adapted from `Erdos1160.PresentationCount.card_le_of_fiber_bound` in
-- Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H1.lean.
private theorem tally_partition {A B : Type*} [Finite A] (f : A → B)
    (p : B → Prop) (s : Finset B) (hs : ∀ b, b ∈ s ↔ p b) :
    tally (fun a => p (f a)) = ∑ b ∈ s, tally (fun a => f a = b) := by
  classical
  let g : {a // p (f a)} → s := fun a => ⟨f a, (hs _).mpr a.property⟩
  have hc : Nat.card {a // p (f a)} = ∑ b : s, Nat.card {a // g a = b} := by
    rw [← Nat.card_sigma]
    exact (Nat.card_congr (Equiv.sigmaFiberEquiv g)).symm
  unfold tally
  rw [hc, Nat.cast_sum, ← Finset.sum_attach s]
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (fun n : ℕ => (n : ℤ))
  apply Nat.card_congr
  exact
    { toFun := fun a => ⟨a.val.val, congrArg Subtype.val a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.symm ▸ (hs b).mp b.property⟩,
        Subtype.ext a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem tally_prod {A B : Type*} (p : A → Prop) (q : B → Prop) :
    tally (fun x : A × B => p x.1 ∧ q x.2) = tally p * tally q := by
  unfold tally
  rw [Nat.card_congr Equiv.subtypeProdEquivProd, Nat.card_prod, Nat.cast_mul]

private theorem tally_nonneg {A : Type*} (p : A → Prop) : 0 ≤ tally p :=
  Int.natCast_nonneg _

private theorem tally_ne_zero {A : Type*} [Finite A] (p : A → Prop) :
    tally p ≠ 0 ↔ ∃ a, p a := by
  rw [tally, Nat.cast_ne_zero, Nat.card_ne_zero]
  exact ⟨fun ⟨⟨a, ha⟩, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨⟨⟨a, ha⟩⟩, inferInstance⟩⟩

private theorem tally_eq_zero {A : Type*} [Finite A] (p : A → Prop) :
    tally p = 0 ↔ ¬ ∃ a, p a := by
  rw [← not_ne_iff, tally_ne_zero]

variable {G : Type*} [Group G]

private theorem tableCount_tally (H J : Subgroup G) :
    tableCount H J =
      tally (fun f : {f : G →* G // ∀ x ∈ H, f x = x} => f.val.range ≤ J) := by
  apply tally_congr
  refine
    { toFun := fun f => ⟨⟨J.subtype.comp f.val, f.property⟩, ?_⟩
      invFun := fun f => ⟨f.val.val.codRestrict J (fun x =>
        f.property (MonoidHom.mem_range.mpr ⟨x, rfl⟩)), f.val.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro y hy
    obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hy
    exact (f.val x).property
  · intro f
    apply Subtype.ext
    ext x
    rfl
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    ext x
    rfl

variable [Finite G]

private theorem tableCount_partition (H J : Subgroup G) :
    tableCount H J = ∑ K ∈ Iic J,
      tally (fun f : {f : G →* G // ∀ x ∈ H, f x = x} => f.val.range = K) := by
  let : Finite (G →* G) := Finite.of_injective (fun f : G →* G => (f : G → G))
    DFunLike.coe_injective
  rw [tableCount_tally]
  exact tally_partition _ _ _ (fun _ => mem_Iic)

private theorem containingCount_tally (H : Subgroup G) :
    containingCount H = tally (fun f : G ≃* G => H ≤ fixedSubgroup f) := by
  classical
  unfold containingCount lowerTransform
  rw [← IncidenceAlgebra.moebius_inversion_bot _ _ (tableCount_partition H)]
  apply tally_congr
  refine
    { toFun := fun f => ⟨MulEquiv.ofBijective f.val.val
        (MonoidHom.range_eq_top.mp f.property).bijective_of_finite, f.val.property⟩
      invFun := fun f => ⟨⟨f.val.toMonoidHom, f.property⟩, f.val.range_eq_top⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    ext x
    rfl
  · intro f
    apply Subtype.ext
    ext x
    rfl

private theorem containingCount_partition (H : Subgroup G) :
    containingCount H = ∑ J ∈ Ici H, tally (fun f : G ≃* G => fixedSubgroup f = J) := by
  rw [containingCount_tally]
  exact tally_partition _ _ _ (fun _ => mem_Ici)

private theorem exactCount_tally (H : Subgroup G) :
    exactCount H = tally (fun f : G ≃* G => fixedSubgroup f = H) := by
  classical
  exact (IncidenceAlgebra.moebius_inversion_top _ _ containingCount_partition H).symm

private theorem containedCount_tally (H : Subgroup G) :
    containedCount H = tally (fun f : G ≃* G => fixedSubgroup f ≤ H) := by
  unfold containedCount
  simp_rw [exactCount_tally]
  exact (tally_partition _ _ _ (fun _ => mem_Iic)).symm

private theorem meet_partition (H : Subgroup G) :
    containingCount H ^ 2 = ∑ J ∈ Ici H,
      tally (fun fg : (G ≃* G) × (G ≃* G) =>
        fixedSubgroup fg.1 ⊓ fixedSubgroup fg.2 = J) := by
  rw [containingCount_tally, pow_two, ← tally_prod]
  simpa only [le_inf_iff] using
    tally_partition (fun fg : (G ≃* G) × (G ≃* G) =>
      fixedSubgroup fg.1 ⊓ fixedSubgroup fg.2)
      (fun J => H ≤ J) (Ici H) (fun _ => mem_Ici)

private theorem join_partition (H : Subgroup G) :
    containedCount H ^ 2 = ∑ J ∈ Iic H,
      tally (fun fg : (G ≃* G) × (G ≃* G) =>
        fixedSubgroup fg.1 ⊔ fixedSubgroup fg.2 = J) := by
  rw [containedCount_tally, pow_two, ← tally_prod]
  simpa only [sup_le_iff] using
    tally_partition (fun fg : (G ≃* G) × (G ≃* G) =>
      fixedSubgroup fg.1 ⊔ fixedSubgroup fg.2)
      (fun J => J ≤ H) (Iic H) (fun _ => mem_Iic)

private theorem meet_transform (H : Subgroup G) :
    upperTransform (fun J => containingCount J ^ 2) H =
      tally (fun fg : (G ≃* G) × (G ≃* G) =>
        fixedSubgroup fg.1 ⊓ fixedSubgroup fg.2 = H) := by
  classical
  exact (IncidenceAlgebra.moebius_inversion_top _ _ meet_partition H).symm

private theorem join_transform (H : Subgroup G) :
    lowerTransform (fun J => containedCount J ^ 2) H =
      tally (fun fg : (G ≃* G) × (G ≃* G) =>
        fixedSubgroup fg.1 ⊔ fixedSubgroup fg.2 = H) := by
  classical
  exact (IncidenceAlgebra.moebius_inversion_bot _ _ join_partition H).symm

private theorem exactCount_ne_zero (H : Subgroup G) :
    exactCount H ≠ 0 ↔ H ∈ Set.range (fixedSubgroup (G := G)) := by
  rw [exactCount_tally, tally_ne_zero]
  rfl

private theorem obstruction_zero_iff :
    obstruction G = 0 ↔ ∀ H : Subgroup G, exactCount H = 0 →
      (¬ ∃ fg : (G ≃* G) × (G ≃* G), fixedSubgroup fg.1 ⊓ fixedSubgroup fg.2 = H) ∧
      (¬ ∃ fg : (G ≃* G) × (G ≃* G), fixedSubgroup fg.1 ⊔ fixedSubgroup fg.2 = H) := by
  classical
  unfold obstruction
  simp_rw [meet_transform, join_transform]
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [mem_univ, true_implies, ite_eq_right_iff,
      add_eq_zero_iff_of_nonneg (tally_nonneg _) (tally_nonneg _),
      tally_eq_zero]
  · intro H _
    split
    · exact add_nonneg (tally_nonneg _) (tally_nonneg _)
    · exact le_rfl

end OMA.S_mo_255073

open OMA.S_mo_255073

theorem OMA.solution : type_of% @OMA.S_mo_255073.main := by
  intro G _ _
  classical
  rw [obstruction_zero_iff]
  constructor
  · intro h H hH
    constructor
    · rintro ⟨⟨f, g⟩, rfl⟩
      exact (exactCount_ne_zero _).2 (h.2 (Set.mem_range_self f) (Set.mem_range_self g)) hH
    · rintro ⟨⟨f, g⟩, rfl⟩
      exact (exactCount_ne_zero _).2 (h.1 (Set.mem_range_self f) (Set.mem_range_self g)) hH
  · intro h
    constructor
    · intro A hA B hB
      obtain ⟨f, rfl⟩ := hA
      obtain ⟨g, rfl⟩ := hB
      apply (exactCount_ne_zero _).1
      intro hz
      exact (h _ hz).2 ⟨(f, g), rfl⟩
    · intro A hA B hB
      obtain ⟨f, rfl⟩ := hA
      obtain ⟨g, rfl⟩ := hB
      apply (exactCount_ne_zero _).1
      intro hz
      exact (h _ hz).1 ⟨(f, g), rfl⟩
