import OMAStatements.S_mo_167442
import Mathlib.Tactic

namespace OMA.S_mo_167442.Aux

private lemma not_eq_unit_mul_pow {W : Type*} [CommRing W] [IsDomain W]
    {p : ℕ} (hp : 2 ≤ p) (hp0 : (p : W) ≠ 0) (hpu : ¬ IsUnit (p : W))
    (u : W) (h : (p : W) = u * (p : W) ^ p) : False := by
  have hp1 : 1 ≤ p - 1 := by omega
  have hp_eq : p = 1 + (p - 1) := by omega
  have h1 : (p : W) * 1 = (p : W) * (u * (p : W) ^ (p - 1)) := by
    calc
      (p : W) * 1 = (p : W) := mul_one _
      _ = u * (p : W) ^ p := h
      _ = u * ((p : W) ^ 1 * (p : W) ^ (p - 1)) := by rw [← pow_add, ← hp_eq]
      _ = (p : W) * (u * (p : W) ^ (p - 1)) := by rw [pow_one]; ring
  have h2 := mul_left_cancel₀ hp0 h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp1
  rw [hm, pow_add, pow_one] at h2
  have h3 : (p : W) * (u * (p : W) ^ m) = 1 := by
    calc
      (p : W) * (u * (p : W) ^ m) = u * ((p : W) ^ m * (p : W)) := by ring
      _ = 1 := h2.symm
  exact hpu (IsUnit.of_mul_eq_one (u * (p : W) ^ m) h3)

private lemma cauchySum_hkFrob_not_dvd {W : Type*} [CommRing W] (σ : W →+* W)
    (f g : ℕ → W) {p m : ℕ} (hm : ¬ p ∣ m) :
    ∀ k ≤ m, cauchySum (hkFrob σ p f) (hkFrob σ p g) m k = 0 := by
  intro k hk
  induction k with
  | zero =>
    simp [cauchySum, hkFrob, hm]
  | succ k ih =>
    rw [cauchySum, ih (Nat.le_of_succ_le hk), zero_add]
    simp only [hkFrob]
    split_ifs with h1 h2
    · exfalso
      apply hm
      have hsub : k + 1 + (m - (k + 1)) = m := Nat.add_sub_of_le hk
      rw [← hsub]
      exact Nat.dvd_add h1 h2
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

private lemma div_succ_of_dvd {p k : ℕ} (hp : 0 < p) (h : p ∣ k + 1) :
    (k + 1) / p = k / p + 1 := by
  obtain ⟨q, hq⟩ := h
  cases q with
  | zero => simp at hq
  | succ q =>
    have h2 : k = p * q + (p - 1) := by
      rw [Nat.mul_succ] at hq
      omega
    conv_lhs => rw [hq, Nat.mul_div_cancel_left _ hp]
    rw [h2, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]

private lemma div_succ_of_not_dvd {p k : ℕ} (hp : 0 < p) (h : ¬ p ∣ k + 1) :
    (k + 1) / p = k / p := by
  have hmod : (k + 1) % p ≠ 0 := fun hc => h (Nat.dvd_of_mod_eq_zero hc)
  have hk : k + 1 = p * ((k + 1) / p) + (k + 1) % p := (Nat.div_add_mod (k + 1) p).symm
  have hk2 : k = p * ((k + 1) / p) + ((k + 1) % p - 1) := by omega
  have hlt : (k + 1) % p - 1 < p := by
    have := Nat.mod_lt (k + 1) hp
    omega
  conv_rhs => rw [hk2]
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]

private lemma cauchySum_hkFrob_dvd {W : Type*} [CommRing W] (σ : W →+* W)
    {p : ℕ} (hp : 2 ≤ p) (f g : ℕ → W) (q : ℕ) :
    ∀ k ≤ p * q, cauchySum (hkFrob σ p f) (hkFrob σ p g) (p * q) k =
      σ (cauchySum f g q (k / p)) := by
  have hp0 : 0 < p := by omega
  intro k hk
  induction k with
  | zero =>
    simp [cauchySum, hkFrob, Nat.mul_div_cancel_left _ hp0]
  | succ k ih =>
    rw [cauchySum, ih (Nat.le_of_succ_le hk)]
    by_cases h1 : p ∣ k + 1
    · have hdiv : (k + 1) / p = k / p + 1 := div_succ_of_dvd hp0 h1
      have h2 : p ∣ p * q - (k + 1) := by
        obtain ⟨r, hr⟩ := h1
        rw [hr, ← Nat.mul_sub_left_distrib]
        exact dvd_mul_right p _
      have hsub : (p * q - (k + 1)) / p = q - (k + 1) / p := by
        obtain ⟨r, hr⟩ := h1
        rw [hr, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ hp0,
          Nat.mul_div_cancel_left _ hp0]
      simp only [hkFrob, h1, ↓reduceIte, h2, hsub, hdiv]
      rw [← map_mul, ← map_add, cauchySum]
    · have hdiv : (k + 1) / p = k / p := div_succ_of_not_dvd hp0 h1
      simp only [hkFrob, h1, ↓reduceIte, zero_mul, add_zero, hdiv]

private lemma hkFrob_constSeries {W : Type*} [CommRing W] (σ : W →+* W) (p : ℕ) (c : W) :
    hkFrob σ p (constSeries c) = constSeries (σ c) := by
  funext m
  by_cases hm : m = 0
  · subst m
    simp [hkFrob, constSeries]
  · by_cases hdiv : p ∣ m
    · have hq : m / p ≠ 0 := by
        intro h
        have hprod := Nat.div_mul_cancel hdiv
        rw [h, zero_mul] at hprod
        exact hm hprod.symm
      simp [hkFrob, constSeries, hdiv, hq, hm]
    · simp [hkFrob, constSeries, hdiv, hm]

private lemma hkFrob_tPow {W : Type*} [CommRing W] (σ : W →+* W)
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    hkFrob σ p (tPow n) = tPow (p * n) := by
  funext m
  by_cases hm : m = p * n
  · subst m
    simp [hkFrob, tPow, Nat.mul_div_cancel_left _ hp]
  · by_cases hdiv : p ∣ m
    · have hq : m / p ≠ n := by
        intro h
        have hprod := Nat.div_mul_cancel hdiv
        rw [h, mul_comm n p] at hprod
        exact hm hprod.symm
      simp [hkFrob, tPow, hdiv, hq, hm]
    · simp [hkFrob, tPow, hdiv, hm]

private lemma evalTrunc_tPow_const {W : Type*} [CommRing W] (a : W)
    {p : ℕ} (hp : 0 < p) :
    evalTrunc (seriesAdd (tPow p) (constSeries (-a))) a p = -a + a ^ p := by
  have hlow : ∀ d < p, evalTrunc (seriesAdd (tPow p) (constSeries (-a))) a d = -a := by
    intro d hd
    induction d with
    | zero =>
      simp [evalTrunc, seriesAdd, tPow, constSeries, Nat.ne_of_lt hp]
    | succ d ih =>
      rw [evalTrunc, ih (by omega)]
      have hne : d + 1 ≠ p := by omega
      simp [seriesAdd, tPow, constSeries, hne]
  cases p with
  | zero => omega
  | succ d =>
    rw [evalTrunc, hlow d (by omega)]
    simp [seriesAdd, tPow, constSeries]

end OMA.S_mo_167442.Aux

open OMA.S_mo_167442 OMA.S_mo_167442.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_167442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp k _ φ hφ
    have hp0 : p ≠ 0 := by omega
    have hscaled : ∀ m : ℕ, 1 ≤ m → isLogPointEndo φ (scaledLogFrob p m) := by
      intro m hm
      refine ⟨?_, ?_, ?_⟩
      · ext <;> simp [scaledLogFrob]
      · intro x y
        ext
        · simp [scaledLogFrob, stdLogMul, mul_pow]
        · simp [scaledLogFrob, stdLogMul, Nat.mul_add]
      · intro x
        simp only [scaledLogFrob, stdLogMap, hφ]
        have hm0 : m ≠ 0 := by omega
        by_cases hx : x.2 = 0
        · simp [hx]
        · have hmx : m * x.2 ≠ 0 := mul_ne_zero hm0 hx
          simp [hx, hmx, zero_pow hp0]
    refine ⟨hscaled, hscaled 1 le_rfl, hscaled p (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · intro h01 ⟨_, _, hmap⟩
      have h := hmap (1, 1)
      simp [scaledLogFrob, stdLogMap, hφ, zero_pow hp0] at h
      exact h01 h.symm
    · intro x
      simp [wittInducedLogFrob, scaledLogFrob]
    · intro n₁ n₂ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    · rintro ⟨n, hn⟩
      have : p ≤ 1 := Nat.le_of_dvd (by omega) ⟨n, hn.symm⟩
      omega
    · intro h
      have h2 := congrArg Prod.snd h
      simp [wittInducedLogFrob, absLogFrob, scaledLogFrob] at h2
      omega
  · intro p hp W _ σ
    refine ⟨map_natCast σ p, ?_, ?_, ?_⟩
    · intro f₁ f₂ h₁ h₂
      funext x
      apply Subtype.ext
      exact (h₁ x).trans (h₂ x).symm
    · intro k _ π φ hφ hπ u n
      refine ⟨?_, ?_⟩
      · rw [map_mul, map_pow, map_natCast σ p]
        rfl
      · ext
        · change π (σ (u : W)) = π (u : W) ^ p
          exact (hπ (u : W)).trans (hφ (π (u : W)))
        · simp [exactImmersionRed, wittInducedLogFrob, scaledLogFrob]
    · intro hD hp0 hpu ⟨u, hu⟩
      let : IsDomain W := hD
      rw [map_natCast σ p] at hu
      exact not_eq_unit_mul_pow hp hp0 hpu (u : W) hu
  · intro d p hd hp
    refine ⟨?_, ?_, ?_⟩
    · intro g
      constructor
      · intro h n
        have hn := congrFun (h n) ⟨0, hd⟩
        exact hn.symm
      · intro h n
        funext i
        simp [semistableChartFrob, semistableChart, h n]
    · intro n
      rfl
    · intro h
      have h0 := congrFun h ⟨0, hd⟩
      simp [semistableChartFrob, semistableChart] at h0
      omega
  · intro p hp W _ σ
    have hp_pos : 0 < p := by omega
    refine ⟨?_, ?_, hkFrob_constSeries σ p, ?_, ?_, hkFrob_tPow σ hp_pos, ?_⟩
    · rw [hkFrob_constSeries, map_zero]
    · rw [hkFrob_constSeries, map_one]
    · intro f g
      funext m
      by_cases hm : p ∣ m <;> simp [hkFrob, seriesAdd, hm]
    · intro f g
      funext m
      simp only [hkFrob, seriesMul]
      by_cases hm : p ∣ m
      · obtain ⟨q, rfl⟩ := hm
        rw [cauchySum_hkFrob_dvd σ hp f g q (p * q) le_rfl]
        simp [Nat.mul_div_cancel_left _ hp_pos]
      · rw [cauchySum_hkFrob_not_dvd σ f g hm m le_rfl]
        simp [hm]
    · intro hD hp0 hpu heval
      let : IsDomain W := hD
      rw [hkFrob_tPow σ hp_pos, mul_one, evalTrunc_tPow_const _ hp_pos] at heval
      have heq : (p : W) = 1 * (p : W) ^ p := by
        rw [one_mul]
        exact neg_add_eq_zero.mp heval
      exact not_eq_unit_mul_pow hp hp0 hpu 1 heq
  · intro p hp
    refine ⟨Int.natCast_ne_zero.mpr (by omega), ?_⟩
    intro hunit
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> omega
