import OMAStatements.S_mo_426338
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The proof compiled with clean axioms against the supplied definitions
and proposition. The available prebuilt module contains a different
statement about rational elliptic curves and lacks these definitions. -/

open OMA.S_mo_426338

namespace Mo426338

lemma parity (rank : ℕ) (h : SatisfiesParity (primeConductorRootNumber true) rank) :
    rank % 2 = 0 ∧ rank ≠ 1 := by
  change (1 : ℤ) = if rank % 2 = 0 then 1 else -1 at h
  split at h <;> omega

lemma divisor {p k : ℕ} (hp : Nat.Prime p) {d : ℤ} (h : d ∣ (p : ℤ) ^ k) :
    d.natAbs = 1 ∨ (p : ℤ) ∣ d := by
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases i with
  | zero => left; simpa using hi
  | succ i =>
    right
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hi, pow_succ]
    exact dvd_mul_left _ _

lemma sqrtTwo (p : ℕ) (hp : Nat.Prime p) (h : p % 8 = 1) :
    ∃ z : ℤ, (p : ℤ) ∣ z * z - 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inl h)
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  refine ⟨z, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  exact sub_eq_zero.mpr hx.symm

lemma nonsplit : HasNonSplitMultReductionAt curve37a1 37 := by
  refine ⟨by unfold HasMultReductionAt; decide, ?_⟩
  intro r hr
  have hn : ∀ x : ZMod 37, x * x + 48 * (-216) ≠ 0 := by decide
  change (37 : ℤ) ∣ r * r + 48 * (-216) at hr
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mpr hr
  push_cast at hz
  exact hn _ hz

lemma setzer (u : ℤ) (p : ℕ) (hu : u % 4 = 1) (hp : Nat.Prime p)
    (he : (p : ℤ) = u * u + 64) :
    (setzerNeumann u).discriminant = (p : ℤ) ∧
    HasSplitMultReductionAt (setzerNeumann u) p := by
  have hb : (setzerNeumann u).b2 = u := by
    change 1 * 1 + 4 * ((u - 1) / 4) = u
    omega
  have hd : (setzerNeumann u).discriminant = (p : ℤ) := by
    unfold WeierstrassCurve.discriminant
    rw [hb, he]
    simp only [WeierstrassCurve.b8, WeierstrassCurve.b4, WeierstrassCurve.b6, setzerNeumann]
    ring
  have h4 : (setzerNeumann u).c4 = u * u + 48 := by
    unfold WeierstrassCurve.c4
    rw [hb]
    rfl
  have h6 : (setzerNeumann u).c6 = -(u ^ 3) - 72 * u := by
    unfold WeierstrassCurve.c6
    rw [hb]
    change -(u * u * u) + 36 * u * (-2) - 216 * 0 = _
    ring
  refine ⟨hd, ⟨by rw [hd], ?_⟩, ?_⟩
  · rw [h4]
    intro h
    have hh : (p : ℤ) ∣ 16 := by
      have hs := dvd_sub (dvd_refl (p : ℤ)) h
      rwa [show (p : ℤ) - (u * u + 48) = 16 by omega] at hs
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 16) hh
    nlinarith [sq_nonneg u]
  · have hm : p % 8 = 1 := by
      let v := (u - 1) / 4
      have hv : u = 4 * v + 1 := by dsimp [v]; omega
      have he' : (p : ℤ) = 8 * (2 * v ^ 2 + v + 8) + 1 := by
        rw [he, hv]
        ring
      omega
    obtain ⟨z, t, ht⟩ := sqrtTwo p hp hm
    use 2 * z * (u - 8)
    use 4 * t * (u - 8) ^ 2 + 8 - u * (u ^ 2 + 56)
    rw [h4, h6, he]
    rw [he] at ht
    linear_combination 4 * (u - 8) ^ 2 * ht

lemma tateUnit {p k : ℕ} (hp : Nat.Prime p) (a : ℤ)
    (hd : a ^ 3 - 27 ∣ (p : ℤ) ^ k) :
    ∃ r : ℤ, (p : ℤ) ∣ r * r + (a ^ 4 - 24 * a) * (-(a ^ 6) + 36 * a ^ 3 - 216) := by
  have hq : a ^ 2 + 3 * a + 9 ∣ a ^ 3 - 27 := by
    use a - 3
    ring
  rcases divisor hp (hq.trans hd) with h | h
  · have : 1 < a ^ 2 + 3 * a + 9 := by nlinarith [sq_nonneg (2 * a + 3)]
    omega
  · refine ⟨3 * (a - 3), h.trans ?_⟩
    use -a ^ 8 + 3 * a ^ 7 + 33 * a ^ 5 - 99 * a ^ 4 - 189 * a ^ 2 + 567 * a + 9
    ring

lemma tate {p k : ℕ} (hp : Nat.Prime p) (a c : ℤ)
    (hd : (tateThreeTorsion a c).discriminant ∣ (p : ℤ) ^ k) :
    ∃ r : ℤ, (p : ℤ) ∣ r * r + (tateThreeTorsion a c).c4 * (tateThreeTorsion a c).c6 := by
  have hd' : c ^ 3 * (a ^ 3 - 27 * c) ∣ (p : ℤ) ^ k := by
    rw [show (tateThreeTorsion a c).discriminant = c ^ 3 * (a ^ 3 - 27 * c) by
      simp only [WeierstrassCurve.discriminant, WeierstrassCurve.b2, WeierstrassCurve.b4,
        WeierstrassCurve.b6, WeierstrassCurve.b8, tateThreeTorsion]
      ring] at hd
    exact hd
  have hc : c ∣ c ^ 3 * (a ^ 3 - 27 * c) := by
    use c ^ 2 * (a ^ 3 - 27 * c)
    ring
  simp only [WeierstrassCurve.c4, WeierstrassCurve.c6, WeierstrassCurve.b2,
    WeierstrassCurve.b4, WeierstrassCurve.b6, tateThreeTorsion]
  rcases divisor hp (hc.trans hd') with h | h
  · have he : c = 1 ∨ c = -1 := by omega
    have hc2 : c ^ 2 = 1 := by rcases he with rfl | rfl <;> decide
    have hpow : (a * c) ^ 3 - 27 ∣ (p : ℤ) ^ k := by
      rw [show (a * c) ^ 3 - 27 = c ^ 3 * (a ^ 3 - 27 * c) by
        linear_combination 27 * (c ^ 2 + 1) * hc2]
      exact hd'
    obtain ⟨r, hr⟩ := tateUnit hp (a * c) hpow
    refine ⟨r, ?_⟩
    rcases he with rfl | rfl <;> ring_nf at hr ⊢ <;> exact hr
  · refine ⟨a ^ 5, h.trans ?_⟩
    use 60 * a ^ 7 - 1080 * a ^ 4 * c + 5184 * a * c ^ 2
    ring

end Mo426338

open Mo426338

theorem OMA.solution : type_of% @OMA.S_mo_426338.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u p hu hp he
    obtain ⟨hd, hs⟩ := setzer u p hu (Nat.prime_def.mpr hp) he
    exact ⟨hd, hs, parity⟩
  · intro p a c k hp _ _ hm hd
    have h : (tateThreeTorsion a c).discriminant ∣ (p : ℤ) ^ k := by
      rcases hd with hd | hd <;> simp [hd]
    exact ⟨⟨hm, tate (Nat.prime_def.mpr hp) a c h⟩, parity⟩
  · refine ⟨by decide, ⟨?_, 8, by decide⟩, by decide, ⟨?_, 1, by decide⟩⟩ <;>
      unfold HasMultReductionAt <;> decide
  · exact ⟨by decide, nonsplit, by unfold SatisfiesParity; decide⟩
