import OMAStatements.S_mo_395779

namespace OMA.S_mo_395779_helper

open Classical
open scoped Pointwise

private lemma card_ne_one {α : Type*} [One α] [Finite α] :
    Nat.card {x : α // x ≠ 1} = Nat.card α - 1 := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite {x : α // x ≠ 1}
  have e : Option {x : α // x ≠ 1} ≃ α :=
    { toFun := fun
        | none => 1
        | some x => x.1
      invFun := fun x => if h : x = 1 then none else some ⟨x, h⟩
      left_inv := fun
        | none => by simp
        | some ⟨x, hx⟩ => by simp [hx]
      right_inv := fun x => by
        by_cases h : x = 1 <;> simp [h] }
  have h := Fintype.card_congr e
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  omega

private lemma conj_inv_conj {G : Type*} [Group G] (g x : G) :
    (MulAut.conj g⁻¹) ((MulAut.conj g) x) = x := by
  simp only [MulAut.conj_apply]
  group

private lemma conj_conj_inv {G : Type*} [Group G] (g x : G) :
    (MulAut.conj g) ((MulAut.conj g⁻¹) x) = x := by
  simp only [MulAut.conj_apply]
  group

private lemma mem_smul_sylow_iff {G : Type*} [Group G] {p : ℕ} {g x : G} {P : Sylow p G} :
    x ∈ (g • P : Sylow p G) ↔ (MulAut.conj g⁻¹) x ∈ P := by
  rw [Sylow.smul_def]
  change x ∈ (MulAut.conj g • (P : Subgroup G)) ↔ _
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [MulAut.smul_def, conj_inv_conj]
    exact hy
  · intro hx
    exact ⟨(MulAut.conj g⁻¹) x, hx, by rw [MulAut.smul_def, conj_conj_inv]⟩

private lemma sylow_disjoint {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G)
    (hTI : ∀ g : G, g ∈ Subgroup.normalizer (P : Set G) ∨
      (P : Subgroup G) ⊓ (P : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊥)
    {Q₁ Q₂ : Sylow p G} (hQ : Q₁ ≠ Q₂) :
    (Q₁ : Subgroup G) ⊓ (Q₂ : Subgroup G) = ⊥ := by
  obtain ⟨g₁, rfl⟩ := MulAction.exists_smul_eq G P Q₁
  obtain ⟨g₂, rfl⟩ := MulAction.exists_smul_eq G P Q₂
  have hne : g₁⁻¹ * g₂ ∉ Subgroup.normalizer (P : Set G) := by
    rw [← Sylow.smul_eq_iff_mem_normalizer]
    intro h
    apply hQ
    calc g₁ • P = g₁ • ((g₁⁻¹ * g₂) • P) := by rw [h]
      _ = g₂ • P := by rw [smul_smul, mul_inv_cancel_left]
  have hbot : (P : Subgroup G) ⊓
      (P : Subgroup G).map (MulAut.conj (g₁⁻¹ * g₂)).toMonoidHom = ⊥ :=
    (hTI (g₁⁻¹ * g₂)).resolve_left hne
  rw [eq_bot_iff]
  intro x hx
  simp only [Subgroup.mem_inf] at hx
  have h1 : (MulAut.conj g₁⁻¹) x ∈ (P : Subgroup G) :=
    mem_smul_sylow_iff.mp hx.1
  have h2 : (MulAut.conj g₁⁻¹) x ∈
      (P : Subgroup G).map (MulAut.conj (g₁⁻¹ * g₂)).toMonoidHom := by
    have hx2 : (MulAut.conj g₂⁻¹) x ∈ P := mem_smul_sylow_iff.mp hx.2
    refine ⟨(MulAut.conj g₂⁻¹) x, hx2, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  have hmem : (MulAut.conj g₁⁻¹) x ∈ (⊥ : Subgroup G) := hbot ▸ ⟨h1, h2⟩
  rw [Subgroup.mem_bot] at hmem
  have : x = 1 := (MulAut.conj g₁⁻¹).injective (by simpa using hmem)
  simp [this]

private lemma exists_sylow_of_pow_eq_one {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {x : G} (hxk : ∃ k : ℕ, x ^ (p ^ k) = 1) :
    ∃ Q : Sylow p G, x ∈ Q := by
  obtain ⟨k, hk⟩ := hxk
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Fact.out).mp (orderOf_dvd_of_pow_eq_one hk)
  have hp : IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.of_card ((Nat.card_zpowers x).trans hm)
  obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
  exact ⟨Q, hQ (Subgroup.mem_zpowers x)⟩

private noncomputable def equivSylowSigma {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hTI : ∀ g : G, g ∈ Subgroup.normalizer (P : Set G) ∨
      (P : Subgroup G) ⊓ (P : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊥) :
    (Σ Q : Sylow p G, {y : G // y ∈ Q ∧ y ≠ 1}) ≃
      {x : G // x ≠ 1 ∧ ∃ k : ℕ, x ^ (p ^ k) = 1} := by
  let f : (Σ Q : Sylow p G, {y : G // y ∈ Q ∧ y ≠ 1}) →
      {x : G // x ≠ 1 ∧ ∃ k : ℕ, x ^ (p ^ k) = 1} := fun qy =>
    ⟨qy.2.1, qy.2.2.2, by
      obtain ⟨k, hk⟩ := isPGroup_iff_pow_pow_eq_one.mp qy.1.isPGroup' ⟨qy.2.1, qy.2.2.1⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨Q₁, ⟨y₁, hy₁Q, hy₁⟩⟩ ⟨Q₂, ⟨y₂, hy₂Q, hy₂⟩⟩ h
    have hy : y₁ = y₂ := congrArg Subtype.val h
    subst hy
    have hQ : Q₁ = Q₂ := by
      by_contra hne
      have hxbot : y₁ ∈ (⊥ : Subgroup G) :=
        (sylow_disjoint P hTI hne) ▸ ⟨hy₁Q, hy₂Q⟩
      rw [Subgroup.mem_bot] at hxbot
      exact hy₁ hxbot
    subst hQ
    rfl
  · rintro ⟨x, hx1, hxk⟩
    obtain ⟨Q, hxQ⟩ := exists_sylow_of_pow_eq_one hxk
    exact ⟨⟨Q, ⟨x, hxQ, hx1⟩⟩, rfl⟩

private def equivMemConj {G : Type*} [Group G] {p : ℕ} {P Q : Sylow p G} {g : G}
    (hg : g • P = Q) :
    {y : G // y ∈ Q ∧ y ≠ 1} ≃ {y : P // y ≠ 1} where
  toFun y := ⟨⟨(MulAut.conj g⁻¹) y.1,
    mem_smul_sylow_iff.mp (hg ▸ y.2.1)⟩, fun h => y.2.2 (by
      have h1 : (MulAut.conj g⁻¹) y.1 = 1 := congrArg Subtype.val h
      exact (MulAut.conj g⁻¹).injective (by simpa using h1))⟩
  invFun y := ⟨(MulAut.conj g) y.1.1, by
    rw [← hg, mem_smul_sylow_iff, conj_inv_conj]
    exact y.1.2,
    fun h => y.2 (Subtype.ext ((MulAut.conj g).injective (by simpa using h)))⟩
  left_inv y := Subtype.ext (conj_conj_inv g y.1)
  right_inv y := Subtype.ext (Subtype.ext (conj_inv_conj g y.1.1))

end OMA.S_mo_395779_helper

theorem OMA.solution : type_of% @OMA.S_mo_395779.main := by
  intro G _ _ p _ P hTI
  have e1 := (OMA.S_mo_395779_helper.equivSylowSigma P hTI).symm
  have e2 : (Σ Q : Sylow p G, {y : G // y ∈ Q ∧ y ≠ 1}) ≃
      (Sylow p G) × {y : P // y ≠ 1} :=
    Equiv.sigmaEquivProdOfEquiv fun Q =>
      OMA.S_mo_395779_helper.equivMemConj
        (Classical.choose_spec (MulAction.exists_smul_eq G P Q))
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod,
    Sylow.card_eq_card_quotient_normalizer P, ← Subgroup.index_eq_card,
    OMA.S_mo_395779_helper.card_ne_one]
  rfl
