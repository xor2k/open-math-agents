import OMAStatements.S_mo_302089
import Mathlib.Tactic

namespace OMA.S_mo_302089_Proof

open OMA.S_mo_302089

private lemma fps4Monom_inSegre {a b c d : ℕ} (h : a + b = c + d) :
    InSegreRing (fps4Monom a b c d) := by
  intro i j k l hijkl
  simp only [fps4Monom]
  split_ifs with h1
  · exfalso
    apply hijkl
    omega
  · rfl

private lemma fps4Mul_monom (a1 b1 c1 d1 a2 b2 c2 d2 : ℕ) :
    fps4Mul (fps4Monom a1 b1 c1 d1) (fps4Monom a2 b2 c2 d2) =
      fps4Monom (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) := by
  funext ⟨i, j, k, l⟩
  simp only [fps4Mul, fps4Monom]
  split_ifs with h
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rw [Finset.sum_eq_single a1]
    · rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single c1]
        · rw [Finset.sum_eq_single d1]
          · simp
          · intro l' _ hl'
            simp [hl']
          · intro hl'
            exfalso
            apply hl'
            rw [Finset.mem_range]
            omega
        · intro k' _ hk'
          apply Finset.sum_eq_zero
          intro l' _
          simp [hk']
        · intro hk'
          exfalso
          apply hk'
          rw [Finset.mem_range]
          omega
      · intro j' _ hj'
        apply Finset.sum_eq_zero
        intro k' _
        apply Finset.sum_eq_zero
        intro l' _
        simp [hj']
      · intro hj'
        exfalso
        apply hj'
        rw [Finset.mem_range]
        omega
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro j' _
      apply Finset.sum_eq_zero
      intro k' _
      apply Finset.sum_eq_zero
      intro l' _
      simp [hi']
    · intro hi'
      exfalso
      apply hi'
      rw [Finset.mem_range]
      omega
  · apply Finset.sum_eq_zero
    intro i' hi'
    apply Finset.sum_eq_zero
    intro j' hj'
    apply Finset.sum_eq_zero
    intro k' hk'
    apply Finset.sum_eq_zero
    intro l' hl'
    rw [Finset.mem_range] at hi' hj' hk' hl'
    split_ifs with h1 h2
    · exfalso
      apply h
      omega
    · simp
    · simp
    · simp

private lemma inSegreRing_mul (f g : FPS4) (hf : InSegreRing f) (hg : InSegreRing g) :
    InSegreRing (fps4Mul f g) := by
  intro i j k l hijkl
  apply Finset.sum_eq_zero
  intro i1 hi1
  apply Finset.sum_eq_zero
  intro j1 hj1
  apply Finset.sum_eq_zero
  intro k1 hk1
  apply Finset.sum_eq_zero
  intro l1 hl1
  rw [Finset.mem_range] at hi1 hj1 hk1 hl1
  change i1 < i + 1 at hi1
  change j1 < j + 1 at hj1
  change k1 < k + 1 at hk1
  change l1 < l + 1 at hl1
  by_cases h1 : i1 + j1 = k1 + l1
  · have h2 : (i - i1) + (j - j1) ≠ (k - k1) + (l - l1) := by omega
    rw [hg _ _ _ _ h2, mul_zero]
  · rw [hf _ _ _ _ h1, zero_mul]

private lemma inSymbPower_monom (m k l : ℕ) (h : m = k + l) :
    InSymbPower m (fps4Monom m 0 k l) := by
  refine ⟨fps4Monom_inSegre (by omega), ?_⟩
  intro i j k' l' hi
  simp only [fps4Monom]
  split_ifs with h1
  · exfalso
    omega
  · rfl

private lemma fps4Mul_symb_eval {m k l : ℕ} {g u : FPS4}
    (hg : InSymbPower m g) (hkl : k + l = m) :
    fps4Mul g u (m, 0, k, l) = g (m, 0, k, l) * u (0, 0, 0, 0) := by
  simp only [fps4Mul]
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro l' hl' hl'ne
          rw [Finset.mem_range] at hl'
          have hne : m + 0 ≠ k + l' := by omega
          rw [hg.1 m 0 k l' hne, zero_mul]
        · intro hl
          exfalso
          apply hl
          rw [Finset.mem_range]
          omega
      · intro k' hk' hk'ne
        apply Finset.sum_eq_zero
        intro l' hl'
        rw [Finset.mem_range] at hk' hl'
        have hne : m + 0 ≠ k' + l' := by omega
        rw [hg.1 m 0 k' l' hne, zero_mul]
      · intro hk
        exfalso
        apply hk
        rw [Finset.mem_range]
        omega
    · intro j' hj' hj'ne
      rw [Finset.mem_range] at hj'
      omega
    · intro hj
      exfalso
      apply hj
      simp
  · intro i' hi' hi'ne
    apply Finset.sum_eq_zero
    intro j' _
    apply Finset.sum_eq_zero
    intro k' _
    apply Finset.sum_eq_zero
    intro l' _
    rw [Finset.mem_range] at hi'
    have him : i' < m := by omega
    rw [hg.2 i' j' k' l' him, zero_mul]
  · intro hm
    exfalso
    apply hm
    rw [Finset.mem_range]
    omega

private lemma part1 :
    InSegreRing segreX ∧ InSegreRing segreY ∧ InSegreRing segreZ ∧ InSegreRing segreW ∧
      fps4Mul segreX segreY = fps4Mul segreZ segreW ∧
      (∀ f g : FPS4, InSegreRing f → InSegreRing g → InSegreRing (fps4Mul f g)) ∧
      (∀ m : ℕ, 1 ≤ m →
        InSymbPower m (fps4Monom m 0 m 0) ∧
        InSymbPower m (fps4Monom m 0 0 m) ∧
        ¬ ∃ g u v : FPS4, InSymbPower m g ∧ InSegreRing u ∧ InSegreRing v ∧
          fps4Mul g u = fps4Monom m 0 m 0 ∧ fps4Mul g v = fps4Monom m 0 0 m) := by
  refine ⟨fps4Monom_inSegre rfl, fps4Monom_inSegre rfl, fps4Monom_inSegre rfl,
    fps4Monom_inSegre rfl, ?_, inSegreRing_mul, ?_⟩
  · simp only [segreX, segreY, segreZ, segreW, fps4Mul_monom]
  · intro m hm
    refine ⟨inSymbPower_monom m m 0 rfl, inSymbPower_monom m 0 m (by omega), ?_⟩
    rintro ⟨g, u, v, hg, -, -, hgu, hgv⟩
    have h1 : g (m, 0, m, 0) * u (0, 0, 0, 0) = 1 := by
      have := congrFun hgu (m, 0, m, 0)
      rw [fps4Mul_symb_eval hg (by omega)] at this
      simpa [fps4Monom] using this
    have h2 : g (m, 0, 0, m) * v (0, 0, 0, 0) = 1 := by
      have := congrFun hgv (m, 0, 0, m)
      rw [fps4Mul_symb_eval hg (by omega)] at this
      simpa [fps4Monom] using this
    have h3 : g (m, 0, 0, m) * u (0, 0, 0, 0) = 0 := by
      have := congrFun hgu (m, 0, 0, m)
      rw [fps4Mul_symb_eval hg (by omega)] at this
      simp only [fps4Monom] at this
      split_ifs at this with h
      · exfalso
        omega
      · exact this
    have hu : u (0, 0, 0, 0) ≠ 0 := right_ne_zero_of_mul_eq_one h1
    have hg0 : g (m, 0, 0, m) ≠ 0 := left_ne_zero_of_mul_eq_one h2
    exact mul_ne_zero hg0 hu h3

private lemma quadricCone_ne_origin_iff (p : QuadricCone) :
    p ≠ coneOrigin ↔ p.x ≠ 0 ∨ p.y ≠ 0 ∨ p.z ≠ 0 ∨ p.w ≠ 0 := by
  cases p
  simp [coneOrigin]
  tauto

private lemma part2_XMinus_bij (p : QuadricCone) (hp : p ≠ coneOrigin) :
    ∃! q : AtiyahXMinus, fMinus q = p := by
  have hp' := (quadricCone_ne_origin_iff p).mp hp
  by_cases hxw : p.x = 0 ∧ p.w = 0
  · refine ⟨⟨p, .infty, hxw⟩, rfl, ?_⟩
    rintro ⟨pt, s, hs⟩ hpt
    simp only [fMinus] at hpt
    subst hpt
    cases s with
    | infty => rfl
    | finite t =>
      exfalso
      rcases hs with ⟨hz, hy⟩
      rw [hxw.1, zero_mul] at hz
      rw [hxw.2, zero_mul] at hy
      rcases hp' with h | h | h | h
      · exact h hxw.1
      · exact h hy
      · exact h hz
      · exact h hxw.2
  · by_cases hx : p.x ≠ 0
    · refine ⟨⟨p, .finite (p.z / p.x), ⟨?_, ?_⟩⟩, rfl, ?_⟩
      · field_simp [hx]
      · have hcone := p.eq_cone
        field_simp [hx]
        linarith
      · rintro ⟨pt, s, hs⟩ hpt
        simp only [fMinus] at hpt
        subst hpt
        cases s with
        | infty => exact absurd hs.1 hx
        | finite t =>
          congr 2
          have hz := hs.1
          field_simp [hx]
          linarith
    · push Not at hx
      have hw : p.w ≠ 0 := fun hw0 => hxw ⟨hx, hw0⟩
      have hcone := p.eq_cone
      rw [hx, zero_mul] at hcone
      have hz0 : p.z = 0 := by
        rcases mul_eq_zero.mp hcone.symm with h | h
        · exact h
        · exact absurd h hw
      refine ⟨⟨p, .finite (p.y / p.w), ⟨?_, ?_⟩⟩, rfl, ?_⟩
      · rw [hx, zero_mul, hz0]
      · field_simp [hw]
      · rintro ⟨pt, s, hs⟩ hpt
        simp only [fMinus] at hpt
        subst hpt
        cases s with
        | infty => exact absurd hs.2 hw
        | finite t =>
          congr 2
          have hy := hs.2
          field_simp [hw]
          linarith

private lemma part2_XPlus_bij (p : QuadricCone) (hp : p ≠ coneOrigin) :
    ∃! q : AtiyahXPlus, fPlus q = p := by
  have hp' := (quadricCone_ne_origin_iff p).mp hp
  by_cases hxz : p.x = 0 ∧ p.z = 0
  · refine ⟨⟨p, .infty, hxz⟩, rfl, ?_⟩
    rintro ⟨pt, s, hs⟩ hpt
    simp only [fPlus] at hpt
    subst hpt
    cases s with
    | infty => rfl
    | finite t =>
      exfalso
      rcases hs with ⟨hw, hy⟩
      rw [hxz.1, zero_mul] at hw
      rw [hxz.2, zero_mul] at hy
      rcases hp' with h | h | h | h
      · exact h hxz.1
      · exact h hy
      · exact h hxz.2
      · exact h hw
  · by_cases hx : p.x ≠ 0
    · refine ⟨⟨p, .finite (p.w / p.x), ⟨?_, ?_⟩⟩, rfl, ?_⟩
      · field_simp [hx]
      · have hcone := p.eq_cone
        field_simp [hx]
        linarith
      · rintro ⟨pt, s, hs⟩ hpt
        simp only [fPlus] at hpt
        subst hpt
        cases s with
        | infty => exact absurd hs.1 hx
        | finite t =>
          congr 2
          have hw := hs.1
          field_simp [hx]
          linarith
    · push Not at hx
      have hz : p.z ≠ 0 := fun hz0 => hxz ⟨hx, hz0⟩
      have hcone := p.eq_cone
      rw [hx, zero_mul] at hcone
      have hw0 : p.w = 0 := by
        rcases mul_eq_zero.mp hcone.symm with h | h
        · exact absurd h hz
        · exact h
      refine ⟨⟨p, .finite (p.y / p.z), ⟨?_, ?_⟩⟩, rfl, ?_⟩
      · rw [hx, zero_mul, hw0]
      · field_simp [hz]
      · rintro ⟨pt, s, hs⟩ hpt
        simp only [fPlus] at hpt
        subst hpt
        cases s with
        | infty => exact absurd hs.2 hz
        | finite t =>
          congr 2
          have hy := hs.2
          field_simp [hz]
          linarith

private lemma part2 :
    (∀ x1 w1 t1 x2 w2 t2 : ℚ,
        chartMinusU0 x1 w1 t1 = chartMinusU0 x2 w2 t2 → x1 = x2 ∧ w1 = w2 ∧ t1 = t2) ∧
      (∀ p : QuadricCone, p ≠ coneOrigin → ∃! q : AtiyahXMinus, fMinus q = p) ∧
      (∀ s : P1Point, ∃! q : AtiyahXMinus, fMinus q = coneOrigin ∧ q.slope = s) ∧
      (∀ p : QuadricCone, p ≠ coneOrigin → ∃! q : AtiyahXPlus, fPlus q = p) ∧
      (∀ s : P1Point, ∃! q : AtiyahXPlus, fPlus q = coneOrigin ∧ q.slope = s) := by
  refine ⟨?_, part2_XMinus_bij, ?_, part2_XPlus_bij, ?_⟩
  · intro x1 w1 t1 x2 w2 t2 h
    simp only [chartMinusU0, AtiyahXMinus.mk.injEq, QuadricCone.mk.injEq, P1Point.finite.injEq] at h
    exact ⟨h.1.1, h.1.2.2.2, h.2⟩
  · intro s
    have hs : match s with
        | .finite t => coneOrigin.z = coneOrigin.x * t ∧ coneOrigin.y = coneOrigin.w * t
        | .infty => coneOrigin.x = 0 ∧ coneOrigin.w = 0 := by
      cases s <;> simp [coneOrigin]
    refine ⟨⟨coneOrigin, s, hs⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨pt, s', hs'⟩ ⟨hpt, hs'eq⟩
    simp only [fMinus] at hpt
    subst hpt hs'eq
    rfl
  · intro s
    have hs : match s with
        | .finite t => coneOrigin.w = coneOrigin.x * t ∧ coneOrigin.y = coneOrigin.z * t
        | .infty => coneOrigin.x = 0 ∧ coneOrigin.z = 0 := by
      cases s <;> simp [coneOrigin]
    refine ⟨⟨coneOrigin, s, hs⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨pt, s', hs'⟩ ⟨hpt, hs'eq⟩
    simp only [fPlus] at hpt
    subst hpt hs'eq
    rfl

private lemma part3 :
    (∀ q : BlowupOrigin, fMinus (toXMinus q) = fOrig q ∧ fPlus (toXPlus q) = fOrig q) ∧
      (∀ p : QuadricCone, p ≠ coneOrigin → ∃! q : BlowupOrigin, fOrig q = p) ∧
      (∀ s1 s2 : P1Point, ∃! q : BlowupOrigin,
        fOrig q = coneOrigin ∧ q.sMinus = s1 ∧ q.sPlus = s2) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro p hp
    rcases part2_XMinus_bij p hp with ⟨qm, hqm, hqmu⟩
    rcases part2_XPlus_bij p hp with ⟨qp, hqp, hqpu⟩
    have hm' : match qm.slope with
        | .finite t => p.z = p.x * t ∧ p.y = p.w * t
        | .infty => p.x = 0 ∧ p.w = 0 := by
      rw [← hqm]
      exact qm.eq_minus
    have hp' : match qp.slope with
        | .finite t => p.w = p.x * t ∧ p.y = p.z * t
        | .infty => p.x = 0 ∧ p.z = 0 := by
      rw [← hqp]
      exact qp.eq_plus
    refine ⟨⟨p, qm.slope, qp.slope, hm', hp'⟩, rfl, ?_⟩
    rintro ⟨pt, s1, s2, hs1, hs2⟩ hpt
    simp only [fOrig] at hpt
    subst hpt
    have h1 := hqmu ⟨pt, s1, hs1⟩ rfl
    have h2 := hqpu ⟨pt, s2, hs2⟩ rfl
    have hs1eq : s1 = qm.slope := congrArg AtiyahXMinus.slope h1
    have hs2eq : s2 = qp.slope := congrArg AtiyahXPlus.slope h2
    subst hs1eq hs2eq
    rfl
  · intro s1 s2
    have hs1 : match s1 with
        | .finite t => coneOrigin.z = coneOrigin.x * t ∧ coneOrigin.y = coneOrigin.w * t
        | .infty => coneOrigin.x = 0 ∧ coneOrigin.w = 0 := by
      cases s1 <;> simp [coneOrigin]
    have hs2 : match s2 with
        | .finite t => coneOrigin.w = coneOrigin.x * t ∧ coneOrigin.y = coneOrigin.z * t
        | .infty => coneOrigin.x = 0 ∧ coneOrigin.z = 0 := by
      cases s2 <;> simp [coneOrigin]
    refine ⟨⟨coneOrigin, s1, s2, hs1, hs2⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨pt, s1', s2', hs1', hs2'⟩ ⟨hpt, hs1eq, hs2eq⟩
    simp only [fOrig] at hpt
    subst hpt hs1eq hs2eq
    rfl

private lemma part4 :
    (∀ (data : SmallContractionData) (H : data.ClX),
        0 < data.intC H →
        ∀ (m : ℕ) (L : data.PicY), 1 ≤ m → data.smulY m (data.fPush H) ≠ data.toCl L) ∧
      ∃ (data : SmallContractionData) (H : data.ClX), 0 < data.intC H := by
  refine ⟨?_, ?_⟩
  · intro data H hH m L hm heq
    have h1 : data.fPush (data.smulX m H) = data.fPush (data.fPull L) := by
      rw [data.fPush_smul, data.fPush_fPull, heq]
    have h2 : data.smulX m H = data.fPull L := data.fPush_injective h1
    have h3 : (m : ℤ) * data.intC H = 0 := by
      calc
        (m : ℤ) * data.intC H = data.intC (data.smulX m H) := (data.intC_smul m H).symm
        _ = data.intC (data.fPull L) := by rw [h2]
        _ = 0 := data.intC_fPull L
    have hm_pos : (0 : ℤ) < m := by omega
    nlinarith
  · refine ⟨⟨ℤ, ℤ, Unit, fun m x => (m : ℤ) * x, fun m y => (m : ℤ) * y,
      id, fun _ => 0, fun _ => 0, id, fun _ _ h => h, fun _ _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, 1, ?_⟩
    change (0 : ℤ) < 1
    omega

end OMA.S_mo_302089_Proof

theorem OMA.solution : type_of% @OMA.S_mo_302089.main :=
  ⟨OMA.S_mo_302089_Proof.part1, OMA.S_mo_302089_Proof.part2,
    OMA.S_mo_302089_Proof.part3, OMA.S_mo_302089_Proof.part4⟩
