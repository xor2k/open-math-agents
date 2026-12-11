import OMAStatements.S_mo_224887
import Mathlib

namespace OMA.S_mo_224887.Proof

theorem part1 :
    ∀ (k : Type) [Field k] (a b c : k), (2 : k) ≠ 0 → a * a + b * c ≠ 0 →
      (∀ p : k × k,
        invAct a b c (invAct a b c p) = ((a * a + b * c) * p.1, (a * a + b * c) * p.2) ∧
        projEq1 (invAct a b c (invAct a b c p)) p) ∧
      ((∃ p : k × k, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ projEq1 (invAct a b c p) p) ↔
        ∃ s : k, s * s = a * a + b * c) := by
  intro k _ a b c _ _
  refine ⟨fun p => ?_, ?_⟩
  · constructor
    · ext <;> simp [invAct] <;> ring
    · simp [invAct, projEq1]; ring
  · constructor
    · rintro ⟨⟨x, y⟩, hne, hfix⟩
      simp only [invAct, projEq1] at hfix
      by_cases hc : c = 0
      · refine ⟨a, ?_⟩
        rw [hc, mul_zero, add_zero]
      · have hy : y ≠ 0 := by
          intro hy0
          subst hy0
          have hx : x ≠ 0 := by
            rcases hne with h | h
            · exact h
            · exact absurd rfl h
          have hcx : c * (x * x) = 0 := by linear_combination -hfix
          rcases mul_eq_zero.mp hcx with hc0 | hxx
          · exact hc hc0
          · exact hx (mul_self_eq_zero.mp hxx)
        refine ⟨(c * x - a * y) / y, ?_⟩
        field_simp [hy]
        linear_combination -c * hfix
    · rintro ⟨s, hs⟩
      by_cases hc : c = 0
      · refine ⟨(1, 0), Or.inl one_ne_zero, ?_⟩
        simp [invAct, projEq1, hc]
      · refine ⟨(a + s, c), Or.inr hc, ?_⟩
        simp only [invAct, projEq1]
        linear_combination -c * hs

theorem part2 :
    ∀ (k : Type) [Field k] (a b c : k), (2 : k) ≠ 0 →
      (∀ s : k, s * s ≠ a * a + b * c) →
      let Δ : k := a * a + b * c
      let P₁ : (k × k) × (k × k) := ((a, 1), (c, 0))
      let P₂ : (k × k) × (k × k) := ((a, -1), (c, 0))
      (b ≠ 0 ∧ c ≠ 0 ∧ Δ ≠ 0) ∧
      (∀ x y z : k × k, quadMul Δ (quadMul Δ x y) z = quadMul Δ x (quadMul Δ y z)) ∧
      (∀ x y : k × k, quadMul Δ x y = quadMul Δ y x) ∧
      (∀ x : k × k, quadMul Δ (1, 0) x = x) ∧
      (∀ x y z : k × k,
        quadMul Δ x (quadAdd y z) = quadAdd (quadMul Δ x y) (quadMul Δ x z)) ∧
      (∀ z : k × k, (z.1 ≠ 0 ∨ z.2 ≠ 0) → ∃ w : k × k, quadMul Δ z w = (1, 0)) ∧
      quadProjEq Δ (quadInvAct Δ a b c P₁) P₁ ∧
      quadProjEq Δ (quadInvAct Δ a b c P₂) P₂ ∧
      (¬ quadProjEq Δ P₁ P₂) ∧
      (∀ P : (k × k) × (k × k),
        ((P.1.1 ≠ 0 ∨ P.1.2 ≠ 0) ∨ (P.2.1 ≠ 0 ∨ P.2.2 ≠ 0)) →
        quadProjEq Δ (quadInvAct Δ a b c P) P →
        quadProjEq Δ P P₁ ∨ quadProjEq Δ P P₂) ∧
      (quadConj (1, (0 : k)) = (1, 0) ∧
        (∀ x y : k × k, quadConj (quadAdd x y) = quadAdd (quadConj x) (quadConj y)) ∧
        (∀ x y : k × k, quadConj (quadMul Δ x y) = quadMul Δ (quadConj x) (quadConj y)) ∧
        (∀ x : k, quadConj (x, 0) = (x, 0)) ∧
        (∀ P : (k × k) × (k × k),
          (quadConj (quadInvAct Δ a b c P).1, quadConj (quadInvAct Δ a b c P).2) =
            quadInvAct Δ a b c (quadConj P.1, quadConj P.2)) ∧
        (quadConj P₁.1, quadConj P₁.2) = P₂ ∧
        (quadConj P₂.1, quadConj P₂.2) = P₁) := by
  intro k _ a b c h2 hns
  dsimp only
  set Δ : k := a * a + b * c
  have hb : b ≠ 0 := by
    intro hb0
    exact hns a (by simp [Δ, hb0])
  have hc : c ≠ 0 := by
    intro hc0
    exact hns a (by simp [Δ, hc0])
  have hΔ : Δ ≠ 0 := by
    intro hΔ0
    exact hns 0 (by simp [hΔ0])
  have hAssoc : ∀ x y z : k × k, quadMul Δ (quadMul Δ x y) z = quadMul Δ x (quadMul Δ y z) := by
    intro x y z; ext <;> simp [quadMul] <;> ring
  have hComm : ∀ x y : k × k, quadMul Δ x y = quadMul Δ y x := by
    intro x y; ext <;> simp [quadMul] <;> ring
  have hOne : ∀ x : k × k, quadMul Δ (1, 0) x = x := by
    intro x; ext <;> simp [quadMul]
  have hInv : ∀ z : k × k, (z.1 ≠ 0 ∨ z.2 ≠ 0) → ∃ w : k × k, quadMul Δ z w = (1, 0) := by
    intro ⟨u, v⟩ hz
    have hnorm : u * u - Δ * (v * v) ≠ 0 := by
      intro h0
      by_cases hv : v = 0
      · rcases hz with hu | hv'
        · have h00 : u * u = 0 := by rw [hv] at h0; linear_combination h0
          exact hu (mul_self_eq_zero.mp h00)
        · exact hv' hv
      · apply hns (u / v)
        field_simp [hv]
        linear_combination h0
    have hN := mul_inv_cancel₀ hnorm
    refine ⟨(u * (u * u - Δ * (v * v))⁻¹, -v * (u * u - Δ * (v * v))⁻¹), ?_⟩
    simp only [quadMul, Prod.mk.injEq]
    constructor
    · linear_combination hN
    · ring
  refine ⟨⟨hb, hc, hΔ⟩, hAssoc, hComm, hOne, ?_, hInv, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; ext <;> simp [quadMul, quadAdd] <;> ring
  · ext <;> simp [quadInvAct, quadMul, quadAdd] <;> ring
  · ext <;> simp [quadInvAct, quadMul, quadAdd] <;> ring
  · intro heq
    have h2' := congrArg Prod.snd heq
    simp only [quadMul] at h2'
    have h2c : (2 : k) * c = 0 := by linear_combination h2'
    rcases mul_eq_zero.mp h2c with h2z | hcz
    · exact h2 h2z
    · exact hc hcz
  · intro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ _ hfix
    simp only [quadProjEq, quadInvAct, quadMul, quadAdd] at hfix
    have hfix1 := congrArg Prod.fst hfix
    have hfix2 := congrArg Prod.snd hfix
    dsimp only at hfix1 hfix2
    let D₁ : k × k := (c * x1 - a * y1 - Δ * y2, c * x2 - a * y2 - y1)
    let D₂ : k × k := (c * x1 - a * y1 + Δ * y2, c * x2 - a * y2 + y1)
    have hprod : quadMul Δ D₁ D₂ = (0, 0) := by
      ext <;> simp only [quadMul, D₁, D₂]
      · linear_combination -c * hfix1
      · linear_combination -c * hfix2
    by_cases hD1 : D₁.1 = 0 ∧ D₁.2 = 0
    · left
      ext <;> simp only [quadMul]
      · linear_combination hD1.1
      · linear_combination hD1.2
    · right
      have hne : D₁.1 ≠ 0 ∨ D₁.2 ≠ 0 := by
        by_contra h
        exact hD1 ⟨not_not.mp (fun h' => h (Or.inl h')), not_not.mp (fun h' => h (Or.inr h'))⟩
      rcases hInv D₁ hne with ⟨w, hw⟩
      have hD2 : D₂ = (0, 0) := by
        calc D₂ = quadMul Δ (1, 0) D₂ := (hOne D₂).symm
          _ = quadMul Δ (quadMul Δ w D₁) D₂ := by rw [hComm w D₁, hw]
          _ = quadMul Δ w (quadMul Δ D₁ D₂) := hAssoc w D₁ D₂
          _ = quadMul Δ w (0, 0) := by rw [hprod]
          _ = (0, 0) := by ext <;> simp [quadMul]
      have hD2_1 := congrArg Prod.fst hD2
      have hD2_2 := congrArg Prod.snd hD2
      ext <;> simp only [quadMul]
      · linear_combination hD2_1
      · linear_combination hD2_2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext <;> simp [quadConj]
    · intro x y; ext <;> simp [quadConj, quadAdd] <;> ring
    · intro x y; ext <;> simp [quadConj, quadMul] <;> ring
    · intro x; ext <;> simp [quadConj]
    · intro P; ext <;> simp [quadConj, quadInvAct, quadMul, quadAdd] <;> ring
    · ext <;> simp [quadConj]
    · ext <;> simp [quadConj]

theorem part3 :
    (∃ (k : Type) (_ : Field k), (1 : k) + 1 + 1 = 0 ∧ ∀ x : k, x = 0 ∨ x = 1 ∨ x = -1) ∧
    (∀ (k : Type) [Field k], (1 : k) + 1 + 1 = 0 → (∀ x : k, x = 0 ∨ x = 1 ∨ x = -1) →
      (2 : k) ≠ 0 ∧ (∀ s : k, s * s ≠ -1) ∧
      ¬ ∃ lt : k → k → Prop,
        (∀ x, ¬ lt x x) ∧
        (∀ x y z, lt x y → lt y z → lt x z) ∧
        (∀ x y z, lt x y → lt (x + z) (y + z)) ∧
        (lt 0 1 ∨ lt 1 0)) := by
  constructor
  · refine ⟨ZMod 3, inferInstance, by decide, ?_⟩
    decide
  · intro k _ h111 h3
    have h2 : (2 : k) ≠ 0 := by
      intro h20
      have h10 : (1 : k) = 0 := by linear_combination h111 - h20
      exact one_ne_zero h10
    refine ⟨h2, ?_, ?_⟩
    · intro s hs
      rcases h3 s with rfl | rfl | rfl
      · have : (1 : k) = 0 := by linear_combination hs
        exact one_ne_zero this
      · have : (2 : k) = 0 := by linear_combination hs
        exact h2 this
      · have : (2 : k) = 0 := by linear_combination hs
        exact h2 this
    · rintro ⟨lt, hirr, htrans, hadd, h01⟩
      rcases h01 with hlt | hlt
      · have h12 : lt (1 : k) (1 + 1) := by
          simpa using hadd 0 1 1 hlt
        have h20 : lt ((1 : k) + 1) 0 := by
          have := hadd 1 (1 + 1) 1 h12
          rwa [show (1 : k) + 1 + 1 = 0 from h111] at this
        exact hirr 0 (htrans 0 1 0 hlt (htrans 1 (1 + 1) 0 h12 h20))
      · have h21 : lt ((1 : k) + 1) 1 := by
          have := hadd 1 0 1 hlt
          simpa [add_comm] using this
        have h02 : lt (0 : k) (1 + 1) := by
          have := hadd (1 + 1) 1 1 h21
          rwa [show (1 : k) + 1 + 1 = 0 from h111] at this
        exact hirr 0 (htrans 0 (1 + 1) 0 h02 (htrans (1 + 1) 1 0 h21 hlt))

private lemma key (r m : ℕ) (hr : r.Prime) (hm : ¬ r ∣ m) :
    ∀ q : ℕ, q ≠ 0 → ∀ p : ℕ, p * p ≠ r * m * (q * q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq p hpq
    have hrp : r ∣ p := by
      have : r ∣ p * p := ⟨m * (q * q), by rw [hpq]; ring⟩
      rcases hr.dvd_mul.mp this with h | h <;> exact h
    obtain ⟨p', rfl⟩ := hrp
    have hr0 : 0 < r := hr.pos
    have h2 : r * (p' * p') = m * (q * q) := by
      apply Nat.eq_of_mul_eq_mul_left hr0
      calc r * (r * (p' * p')) = r * p' * (r * p') := by ring
        _ = r * m * (q * q) := hpq
        _ = r * (m * (q * q)) := by ring
    have hrq : r ∣ q := by
      have : r ∣ m * (q * q) := ⟨p' * p', h2.symm⟩
      rcases hr.dvd_mul.mp this with h | h
      · exact absurd h hm
      · rcases hr.dvd_mul.mp h with h' | h' <;> exact h'
    obtain ⟨q', rfl⟩ := hrq
    have hq' : q' ≠ 0 := by rintro rfl; simp at hq
    have h3 : p' * p' = r * m * (q' * q') := by
      apply Nat.eq_of_mul_eq_mul_left hr0
      calc r * (p' * p') = m * (r * q' * (r * q')) := h2
        _ = r * (r * m * (q' * q')) := by ring
    have hlt : q' < r * q' := by
      have := hr.two_le
      have := Nat.pos_of_ne_zero hq'
      nlinarith
    exact ih q' hlt hq' p' h3

theorem part4 :
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      (∀ s : k, s * s ≠ 2 ∧ s * s ≠ 3 ∧ s * s ≠ 6) →
      ∀ u v : k, quadMul 2 (u, v) (u, v) ≠ (3, 0)) ∧
    (∀ p q : Int, q ≠ 0 →
      p * p ≠ 2 * (q * q) ∧ p * p ≠ 3 * (q * q) ∧ p * p ≠ 6 * (q * q)) := by
  constructor
  · intro k _ h2 hns u v h
    have h1 := congrArg Prod.fst h
    have h2' := congrArg Prod.snd h
    simp only [quadMul] at h1 h2'
    have huv : u * v = 0 := by
      have : (2 : k) * (u * v) = 0 := by linear_combination h2'
      exact (mul_eq_zero.mp this).resolve_left h2
    rcases mul_eq_zero.mp huv with rfl | rfl
    · apply (hns (2 * v)).2.2
      linear_combination 2 * h1
    · apply (hns u).2.1
      linear_combination h1
  · intro p q hq
    have hqa : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hn : p.natAbs * p.natAbs = 2 * 1 * (q.natAbs * q.natAbs) := by
        have := congrArg Int.natAbs h
        simpa [Int.natAbs_mul] using this
      exact key 2 1 Nat.prime_two (by decide) q.natAbs hqa p.natAbs hn
    · intro h
      have hn : p.natAbs * p.natAbs = 3 * 1 * (q.natAbs * q.natAbs) := by
        have := congrArg Int.natAbs h
        simpa [Int.natAbs_mul] using this
      exact key 3 1 Nat.prime_three (by decide) q.natAbs hqa p.natAbs hn
    · intro h
      have hn : p.natAbs * p.natAbs = 2 * 3 * (q.natAbs * q.natAbs) := by
        have := congrArg Int.natAbs h
        simpa [Int.natAbs_mul] using this
      exact key 2 3 Nat.prime_two (by decide) q.natAbs hqa p.natAbs hn

end OMA.S_mo_224887.Proof

theorem OMA.solution : type_of% @OMA.S_mo_224887.main :=
  ⟨OMA.S_mo_224887.Proof.part1, OMA.S_mo_224887.Proof.part2,
   OMA.S_mo_224887.Proof.part3, OMA.S_mo_224887.Proof.part4⟩
