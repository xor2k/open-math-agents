import OMAStatements.S_mo_495827
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_495827 OMA.S_mo_495827.FixedLine PowerSeries

theorem trace_pull (n k : ℕ) (z : ℂ) (E : Type) [AddCommGroup E] [Module ℂ E]
    (e : E ≃ₗ[ℂ] (Fin k → ℂ)) : LinearMap.trace ℂ E (pull n z E) = z ^ n * (k : ℂ) := by
  haveI : Module.Finite ℂ E := Module.Finite.equiv e.symm
  have h : Module.finrank ℂ E = k := by rw [e.finrank_eq, Module.finrank_fin_fun]
  unfold pull
  rw [map_smul, LinearMap.trace_id, h, smul_eq_mul]

theorem fin_mem (a : ℤ → ℂ) (h : (Function.support a).Finite) : a ∈ overlap := by
  intro x _
  apply summable_of_finite_support
  apply h.subset
  intro i hi h0
  apply hi
  simp only [h0, zero_mul]

theorem ind_mem (a : ℤ → ℂ) (h : a ∈ overlap) (s : Set ℤ) : s.indicator a ∈ overlap := by
  intro x hx
  have := (h x hx).indicator s
  refine this.congr ?_
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

theorem h0 (n : ℕ) : Nonempty (H0 n ≃ₗ[ℂ] (Fin (if n = 0 then 1 else 0) → ℂ)) := by
  let f : H0 n →ₗ[ℂ] (Fin (if n = 0 then 1 else 0) → ℂ) :=
    { toFun := fun a _ => a.val.val 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change a.val.val i = 0
    have h1 : ∀ i : ℤ, i < 0 → a.val.val i = 0 := a.property.1
    have h2 : ∀ i : ℤ, -(n : ℤ) - i < 0 → a.val.val i = 0 := a.property.2
    by_cases hi : i < 0
    · exact h1 i hi
    by_cases hi2 : -(n : ℤ) - i < 0
    · exact h2 i hi2
    have hn : n = 0 := by omega
    have hi0 : i = 0 := by omega
    subst hi0
    exact congrFun ha ⟨0, by simp [hn]⟩
  · intro b
    by_cases hn : n = 0
    · have hk : 0 < (if n = 0 then 1 else 0) := by simp [hn]
      let c : ℤ → ℂ := Pi.single 0 (b ⟨0, hk⟩)
      have hc : c ∈ overlap := fin_mem _ ((Set.finite_singleton (0 : ℤ)).subset
        Pi.support_single_subset)
      refine ⟨⟨⟨c, hc⟩, ?_, ?_⟩, ?_⟩
      · intro i hi
        have hi : i < 0 := hi
        exact Pi.single_eq_of_ne (by omega) _
      · intro i hi
        have hi : -(n : ℤ) - i < 0 := hi
        exact Pi.single_eq_of_ne (by omega) _
      · funext j
        have hj : j = ⟨0, hk⟩ := by
          apply Fin.ext
          have := j.isLt
          simp only [hn, if_true] at this
          change j.val = 0
          omega
        rw [hj]
        change c 0 = b ⟨0, hk⟩
        simp [c]
    · refine ⟨0, ?_⟩
      funext j
      have := j.isLt
      simp [hn] at this

theorem h1 (n : ℕ) : Nonempty (H1 n ≃ₗ[ℂ] (Fin (n - 1) → ℂ)) := by
  let f : overlap →ₗ[ℂ] (Fin (n - 1) → ℂ) :=
    { toFun := fun a j => a.val (-((j.val : ℤ) + 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Function.Surjective f := by
    intro b
    let c : ℤ → ℂ := fun i => if h : i < 0 ∧ -(n : ℤ) < i then b ⟨(-i - 1).toNat, by omega⟩ else 0
    have hc : c ∈ overlap := by
      apply fin_mem
      apply (Set.finite_Ioo (-(n : ℤ)) 0).subset
      intro i hi
      by_contra h
      apply hi
      apply dif_neg
      intro h'
      exact h ⟨h'.2, h'.1⟩
    refine ⟨⟨c, hc⟩, ?_⟩
    funext j
    have := j.isLt
    change c (-((j.val : ℤ) + 1)) = b j
    have hh : -((j.val : ℤ) + 1) < 0 ∧ -(n : ℤ) < -((j.val : ℤ) + 1) := by omega
    simp only [c]
    rw [dif_pos hh]
    congr 1
    apply Fin.ext
    change (-(-((j.val : ℤ) + 1)) - 1).toNat = j.val
    omega
  have hk : boundaries n = LinearMap.ker f := by
    apply le_antisymm
    · apply sup_le
      · intro a ha
        funext j
        exact ha _ (by change -((j.val : ℤ) + 1) < 0; omega)
      · intro a ha
        funext j
        have := j.isLt
        exact ha _ (by change -(n : ℤ) - (-((j.val : ℤ) + 1)) < 0; omega)
    · intro a ha
      refine Submodule.mem_sup.2 ⟨⟨_, ind_mem a.val a.property {i | 0 ≤ i}⟩, ?_,
        ⟨_, ind_mem a.val a.property {i | 0 ≤ i}ᶜ⟩, ?_, ?_⟩
      · intro i hi
        have hi : i < 0 := hi
        apply Set.indicator_of_notMem
        simpa using hi
      · intro i hi
        have hi : -(n : ℤ) - i < 0 := hi
        by_cases h : 0 ≤ i
        · apply Set.indicator_of_notMem
          simpa using h
        · refine (Set.indicator_of_mem (by simpa using h) _).trans ?_
          have := congrFun (LinearMap.mem_ker.1 ha) ⟨(-i - 1).toNat, by omega⟩
          change a.val (-(((-i - 1).toNat : ℤ) + 1)) = 0 at this
          rwa [show -(((-i - 1).toNat : ℤ) + 1) = i by omega] at this
      · apply Subtype.ext
        exact Set.indicator_self_add_compl _ _
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs)⟩

theorem c0 : character H0 = 1 := by
  ext n
  obtain ⟨e⟩ := h0 n
  rw [character, coeff_mk]
  refine (trace_pull n _ 1 (H0 n) e).trans ?_
  rw [coeff_one]
  split_ifs <;> simp

theorem c1 : character H1 = PowerSeries.mk fun n => ((n - 1 : ℕ) : ℂ) := by
  ext n
  obtain ⟨e⟩ := h1 n
  rw [character, coeff_mk, coeff_mk]
  refine (trace_pull n _ 1 (H1 n) e).trans ?_
  simp

theorem c2 : character H1 * (1 - X)^2 = X^2 := by
  rw [c1]
  generalize hF : (PowerSeries.mk fun n => ((n - 1 : ℕ) : ℂ)) = F
  have hc : ∀ n, coeff n F = ((n - 1 : ℕ) : ℂ) := by
    intro n; rw [← hF, coeff_mk]
  rw [show F * (1 - X)^2 = F - F * X - F * X + F * X * X by ring]
  ext n
  rcases n with _ | _ | n
  · simp only [map_add, map_sub, hc, coeff_X_pow, coeff_zero_mul_X]
    norm_num
  · simp only [map_add, map_sub, coeff_succ_mul_X, hc, coeff_X_pow, coeff_zero_mul_X]
    norm_num
  · simp only [map_add, map_sub, coeff_succ_mul_X, hc, coeff_X_pow]
    rcases n with _ | n
    · norm_num
    · simp <;> ring

end OMA_Helpers

open OMA.S_mo_495827 OMA.S_mo_495827.FixedLine PowerSeries OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_495827.main := by
  refine ⟨?_, ?_, ?_, c0, c2, ?_⟩
  · intro a b c hb hc
    constructor <;> field_simp
  · intro n i x u z hx
    constructor
    · have : (x⁻¹) ^ secondExponent n i = x ^ i * x ^ n := by
        rw [inv_zpow', secondExponent, show -(-(n : ℤ) - i) = i + n by ring,
          zpow_add₀ hx, zpow_natCast]
      rw [this, div_pow]
      field_simp
    · change _ = z ^ n * (x ^ i * u ^ n)
      rw [mul_pow]
      ring
  · intro n
    refine ⟨h0 n, h1 n, fun z => ⟨?_, ?_⟩⟩
    · obtain ⟨e⟩ := h0 n
      refine (trace_pull n _ z (H0 n) e).trans ?_
      by_cases hn : n = 0 <;> simp [hn]
    · obtain ⟨e⟩ := h1 n
      exact trace_pull n _ z (H1 n) e
  · rw [c2]
    intro h
    have h2 := congrArg (coeff 1) h
    rw [show (X : PowerSeries ℂ) * (1 - X) = X - X ^ 2 by ring] at h2
    simp [coeff_X_pow, coeff_X] at h2
