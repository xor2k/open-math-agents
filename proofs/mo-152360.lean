import OMAStatements.S_mo_152360

/-
Source: https://mathoverflow.net/questions/152360
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_152360

theorem OMA.S_mo_152360.part1 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] :
    (∃ u : Kˣ, ∀ v : Rˣ, algebraMap R K (v : R) ≠ (u : K)) ∧
    (∃ a : K, ∀ r : R, algebraMap R K r ≠ a) ∧
    (∀ n : ℕ, 0 < n → ∀ z : K, z ^ n = 1 → ∃! r : R, r ^ n = 1 ∧ algebraMap R K r = z) := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp0 : algebraMap R K p ≠ 0 := by
    intro h
    exact hp.ne_zero (hinj (by rw [h, map_zero]))
  refine ⟨⟨Units.mk0 (algebraMap R K p) hp0, ?_⟩, ⟨(algebraMap R K p)⁻¹, ?_⟩, ?_⟩
  · intro v hv
    rw [Units.val_mk0] at hv
    have h1 : (v : R) = p := hinj hv
    apply hp.not_isUnit
    rw [← h1]
    exact v.isUnit
  · intro r hr
    have h1 : algebraMap R K (r * p) = algebraMap R K 1 := by
      rw [map_mul, hr, inv_mul_cancel₀ hp0, map_one]
    have h2 : r * p = 1 := hinj h1
    have h3 : p * r = 1 := by rw [mul_comm]; exact h2
    exact hp.not_isUnit ⟨⟨p, r, h3, h2⟩, rfl⟩
  · intro n hn z hz
    have hint : IsIntegral R z := IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    refine ⟨r, ⟨?_, hr⟩, ?_⟩
    · apply hinj
      rw [map_pow, hr, hz, map_one]
    · rintro s ⟨-, hs⟩
      exact hinj (hs.trans hr.symm)

theorem OMA.S_mo_152360.twist_sum {V : Type} [Fintype V] (n : V → V → ℕ)
    (hs : ∀ i j, n i j = n j i) (c : V → ℤ) : ∑ i, twist n c i = 0 := by
  show ∑ i, ∑ j, (n i j : ℤ) * (c j - c i) = 0
  have h1 : ∑ i, ∑ j, (n i j : ℤ) * (c j - c i)
      = (∑ i, ∑ j, (n i j : ℤ) * c j) - ∑ i, ∑ j, (n i j : ℤ) * c i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i, ∑ j, (n i j : ℤ) * c j = ∑ i, ∑ j, (n i j : ℤ) * c i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
  rw [h1, h2, sub_self]

theorem OMA.S_mo_152360.twist_single {V : Type} [Fintype V] [DecidableEq V] (n : V → V → ℕ)
    (i0 : V) (m : ℤ) :
    twist n (fun j => if j = i0 then m else 0) i0
      = -(m * ∑ j, if j = i0 then (0 : ℤ) else (n i0 j : ℤ)) := by
  show ∑ j, (n i0 j : ℤ) * ((if j = i0 then m else 0) - (if i0 = i0 then m else 0))
      = -(m * ∑ j, if j = i0 then (0 : ℤ) else (n i0 j : ℤ))
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i0
  · subst h
    simp
  · rw [if_neg h, if_neg h, if_pos rfl]
    ring

theorem OMA.S_mo_152360.twist_infinite {V : Type} [Fintype V] (n : V → V → ℕ)
    (h : ∃ i j, i ≠ j ∧ 0 < n i j) : (Set.range (twist n)).Infinite := by
  classical
  obtain ⟨i0, j0, hij, hpos⟩ := h
  have hD : (0 : ℤ) < ∑ j, if j = i0 then (0 : ℤ) else (n i0 j : ℤ) := by
    have h1 : (if j0 = i0 then (0 : ℤ) else (n i0 j0 : ℤ))
        ≤ ∑ j, if j = i0 then (0 : ℤ) else (n i0 j : ℤ) :=
      Finset.single_le_sum (f := fun j => if j = i0 then (0 : ℤ) else (n i0 j : ℤ))
        (fun j _ => by
          split_ifs
          · exact le_refl 0
          · exact Int.natCast_nonneg _) (Finset.mem_univ j0)
    rw [if_neg (Ne.symm hij)] at h1
    have h2 : (0 : ℤ) < (n i0 j0 : ℤ) := by exact_mod_cast hpos
    linarith
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℤ => twist n (fun j => if j = i0 then m else 0)) ?_
    (fun m => Set.mem_range_self _)
  intro m m2 hmm
  have h3 : twist n (fun j => if j = i0 then m else 0) i0
      = twist n (fun j => if j = i0 then m2 else 0) i0 := congrFun hmm i0
  rw [twist_single, twist_single] at h3
  exact mul_right_cancel₀ hD.ne.symm (neg_inj.mp h3)

theorem OMA.S_mo_152360.twist_bool (k : ℕ) (c : Bool → ℤ) :
    twist (twoComp k) c true = (k : ℤ) * (c false - c true) ∧
    twist (twoComp k) c false = (k : ℤ) * (c true - c false) := by
  constructor
  · unfold twist twoComp
    rw [Fintype.sum_bool]
    simp
  · unfold twist twoComp
    rw [Fintype.sum_bool]
    simp

theorem OMA.S_mo_152360.window (k : ℕ) (hk : 0 < k) (d : Bool → ℤ) (a : ℤ) :
    ∃! e : Bool → ℤ, (∃ c : Bool → ℤ, e = fun i => d i + twist (twoComp k) c i) ∧
      a ≤ e true ∧ e true < a + (k : ℤ) := by
  have hk2 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hmod : (d true - a) % (k : ℤ) + (k : ℤ) * ((d true - a) / (k : ℤ)) = d true - a :=
    Int.emod_add_mul_ediv (d true - a) (k : ℤ)
  have h0 : 0 ≤ (d true - a) % (k : ℤ) := Int.emod_nonneg (d true - a) hk2.ne.symm
  have h1 : (d true - a) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos (d true - a) hk2
  obtain ⟨c, hc⟩ : ∃ c : Bool → ℤ, c false - c true = -((d true - a) / (k : ℤ)) :=
    ⟨fun b => if b = true then (d true - a) / (k : ℤ) else 0, by simp⟩
  have hval : (k : ℤ) * (c false - c true) = -((k : ℤ) * ((d true - a) / (k : ℤ))) := by
    rw [hc]
    ring
  have hA : a ≤ d true + (k : ℤ) * (c false - c true) := by linarith
  have hB : d true + (k : ℤ) * (c false - c true) < a + (k : ℤ) := by linarith
  refine ⟨fun i => d i + twist (twoComp k) c i, ⟨⟨c, rfl⟩, ?_, ?_⟩, ?_⟩
  · show a ≤ d true + twist (twoComp k) c true
    rw [(twist_bool k c).1]
    exact hA
  · show d true + twist (twoComp k) c true < a + (k : ℤ)
    rw [(twist_bool k c).1]
    exact hB
  · rintro e ⟨⟨c2, rfl⟩, hlo, hhi⟩
    have hlo2 : a ≤ d true + twist (twoComp k) c2 true := hlo
    have hhi2 : d true + twist (twoComp k) c2 true < a + (k : ℤ) := hhi
    rw [(twist_bool k c2).1] at hlo2 hhi2
    have hm : c2 false - c2 true = c false - c true := by
      rcases lt_trichotomy (c2 false - c2 true) (c false - c true) with h | h | h
      · exfalso
        have h5 : (k : ℤ) * (c2 false - c2 true + 1) ≤ (k : ℤ) * (c false - c true) :=
          mul_le_mul_of_nonneg_left (by omega) hk2.le
        have h6 : (k : ℤ) * (c2 false - c2 true + 1) = (k : ℤ) * (c2 false - c2 true) + (k : ℤ) := by
          ring
        linarith
      · exact h
      · exfalso
        have h5 : (k : ℤ) * (c false - c true + 1) ≤ (k : ℤ) * (c2 false - c2 true) :=
          mul_le_mul_of_nonneg_left (by omega) hk2.le
        have h6 : (k : ℤ) * (c false - c true + 1) = (k : ℤ) * (c false - c true) + (k : ℤ) := by
          ring
        linarith
    funext i
    cases i
    · show d false + twist (twoComp k) c2 false = d false + twist (twoComp k) c false
      rw [(twist_bool k c2).2, (twist_bool k c).2]
      have h7 : c2 true - c2 false = c true - c false := by linarith
      rw [h7]
    · show d true + twist (twoComp k) c2 true = d true + twist (twoComp k) c true
      rw [(twist_bool k c2).1, (twist_bool k c).1, hm]

theorem OMA.solution : type_of% @OMA.S_mo_152360.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ _ K _ _ _
    exact OMA.S_mo_152360.part1 R K
  · intro V _ n hs
    exact ⟨fun c => OMA.S_mo_152360.twist_sum n hs c, fun h => OMA.S_mo_152360.twist_infinite n h⟩
  · intro k hk d a
    exact OMA.S_mo_152360.window k hk d a
