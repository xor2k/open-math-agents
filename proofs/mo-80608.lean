import OMAStatements.S_mo_80608
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_80608 Module

variable {k K I : Type} [Field k] [Field K] [Algebra k K]

lemma mem_sec {A : I → Subalgebra k K} {h : I → K} {m : ℕ} {f : K} :
    f ∈ sec A h m ↔ ∀ i, h i ^ m * f ∈ A i := by
  simp [sec, Submodule.mem_iInf]

lemma sec_pow {A : I → Subalgebra k K} {h : I → K} {a : ℕ} {f : K}
    (hf : f ∈ sec A h a) (j : ℕ) : f ^ j ∈ sec A h (j * a) := by
  rw [mem_sec]
  intro i
  rw [Nat.mul_comm, pow_mul, ← mul_pow]
  exact pow_mem (mem_sec.mp hf i) j

lemma frob_le (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p]
    (S : Submodule k K) [FiniteDimensional k S] {V : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (ι : V →ₗ[k] K) (hS : ∀ g ∈ S, ∃ v, ι v = g ^ p) : finrank k S ≤ finrank k V := by
  classical
  let b := Module.finBasis k S
  choose v hv using fun l => hS (b l) (b l).2
  have hli : LinearIndependent k v := by
    apply LinearIndependent.of_comp ι
    rw [linearIndependent_iff']
    intro s c hc l hl
    have hb := b.linearIndependent.map' S.subtype S.ker_subtype
    rw [linearIndependent_iff'] at hb
    let d := fun l => (frobeniusEquiv k p).symm (c l)
    have hcd : ∀ l, c l = d l ^ p := fun l =>
      (frobenius_apply_frobeniusEquiv_symm k p (c l)).symm
    have key : (∑ l ∈ s, d l • S.subtype (b l)) ^ p = 0 := by
      rw [← hc, sum_pow_char]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply, hv, hcd, smul_pow, Submodule.subtype_apply]
    have := hb s d ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1 key) l hl
    rw [hcd, this, zero_pow (Fact.out : p.Prime).ne_zero]
  simpa using hli.fintype_card_le_finrank

end OMA_Helpers

open OMA.S_mo_80608 Module LinearMap OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_80608.main := by
  intro k K I _ _ _ p _ _ _ _ A h hh x hx δ hδ n hfin hforms M E
  have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
  have hMK : (M : K) = 0 := by simp [M]
  have hDp : ∀ g : K, KaehlerDifferential.D k K (g ^ p) = 0 := by
    intro g
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, hpK]; simp
  have hδp : ∀ g : K, δ (g ^ p) = 0 := by
    intro g
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, hpK]; simp
  have hD1 : ∀ i, ∀ f : K, h i ^ M • KaehlerDifferential.D k K f
      = KaehlerDifferential.D k K (h i ^ M * f) := by
    intro i f
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, hMK]; simp
  have hE : ∀ w ∈ E, ∃ f ∈ sec A h M, w = KaehlerDifferential.D k K f := by
    rintro w ⟨⟨f, hf⟩, rfl⟩; exact ⟨f, hf, rfl⟩
  have := hfin M
  have := hfin n
  have hEle : E ≤ forms A h M := by
    intro w hw
    obtain ⟨f, hf, rfl⟩ := hE w hw
    simp only [forms, Submodule.mem_iInf, Submodule.mem_comap]
    intro i
    rw [LinearMap.smul_apply, LinearMap.id_apply, hD1]
    exact Submodule.subset_span ⟨⟨_, mem_sec.1 hf i⟩, rfl⟩
  have hgen : ∀ j : ℕ, j + 1 < p → ∀ g : K,
      δ (((j + 1 : ℕ) : k)⁻¹ • (x ^ (j + 1) * g ^ p)) = x ^ j * g ^ p := by
    intro j hj g
    have hne : ((j + 1 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [Derivation.map_smul, Derivation.leibniz, hδp, Derivation.leibniz_pow, hδ,
      ← Nat.cast_smul_eq_nsmul K]
    simp only [zero_add, smul_eq_mul, mul_zero, mul_one, Nat.add_sub_cancel]
    rw [Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
  refine ⟨fun w hw i => ?_, ?_, Submodule.finrank_mono hEle, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := hE w hw
    exact ⟨h i ^ M * f, mem_sec.1 hf i, hD1 i f⟩
  · let F : ℕ → Submodule k K := fun m =>
      Submodule.span k {y | ∃ j < m, ∃ g ∈ sec A h n, y = x ^ j * g ^ p}
    have genmem (m j : ℕ) (hj : j < m) (g : K) (hg : g ∈ sec A h n) :
        x ^ j * g ^ p ∈ F m := Submodule.subset_span ⟨j, hj, g, hg, rfl⟩
    have hFle : ∀ m ≤ p, F m ≤ sec A h M := by
      intro m hm
      rw [Submodule.span_le]
      rintro y ⟨j, hj, g, hg, rfl⟩
      apply mem_sec.mpr
      intro i
      have he : M = (p - j) + j + p * n := by unfold M; rw [Nat.mul_add]; omega
      rw [he, pow_add, pow_add, mul_mul_mul_comm]
      apply mul_mem _ (mem_sec.mp (sec_pow hg p) i)
      rw [mul_assoc, ← mul_pow]
      exact mul_mem (pow_mem (hh i) _) (pow_mem (by simpa using mem_sec.mp hx i) _)
    have chain : ∀ m, m ≤ p - 1 → m * finrank k (sec A h n) ≤ finrank k (F m) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have : FiniteDimensional k (F (m + 1)) :=
          Submodule.finiteDimensional_of_le (hFle (m + 1) (by omega))
        let T : F (m + 1) →ₗ[k] K := δ.toLinearMap ∘ₗ (F (m + 1)).subtype
        have h1 := LinearMap.finrank_range_add_finrank_ker T
        have h2 : F m ≤ range T := by
          rw [Submodule.span_le]
          rintro y ⟨j, hj, g, hg, rfl⟩
          apply LinearMap.mem_range.mpr
          exact ⟨⟨_, (F (m+1)).smul_mem (((j+1 : ℕ) : k)⁻¹)
            (genmem _ (j+1) (by omega) g hg)⟩, hgen j (by omega) g⟩
        have h3 := Submodule.finrank_mono h2
        have h4 : finrank k (sec A h n) ≤ finrank k (ker T) :=
          frob_le (V := ↥(ker T)) p (sec A h n) ((F (m + 1)).subtype ∘ₗ (ker T).subtype) (by
            intro g hg
            have hz : g ^ p ∈ F (m+1) := by simpa using genmem (m+1) 0 (by omega) g hg
            exact ⟨⟨⟨_, hz⟩, LinearMap.mem_ker.mpr (hδp g)⟩, rfl⟩)
        rw [Nat.succ_mul, ← h1]
        exact Nat.add_le_add ((ih (by omega)).trans h3) h4
    let φ : KaehlerDifferential k K →ₗ[k] K := δ.liftKaehlerDifferential.restrictScalars k
    have h5 : F (p - 1) ≤ E.map φ := by
      rw [Submodule.span_le]
      rintro y ⟨j, hj, g, hg, rfl⟩
      have hz := (sec A h M).smul_mem (((j + 1 : ℕ) : k)⁻¹)
        (hFle p le_rfl (genmem p (j+1) (by omega) g hg))
      apply Submodule.mem_map.mpr
      refine ⟨_, LinearMap.mem_range_self (diff A h M) ⟨_, hz⟩, ?_⟩
      show δ.liftKaehlerDifferential (KaehlerDifferential.D k K _) = _
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact hgen j (by omega) g
    exact (chain _ le_rfl).trans ((Submodule.finrank_mono h5).trans (Submodule.finrank_map_le φ E))
  · have := hfin (n+1)
    have h4 := LinearMap.finrank_range_add_finrank_ker (diff A h M)
    have : finrank k (sec A h (n + 1)) ≤ finrank k (ker (diff A h M)) :=
      frob_le (V := ↥(ker (diff A h M))) p (sec A h (n+1))
        ((sec A h M).subtype ∘ₗ (ker (diff A h M)).subtype) (by
          intro g hg
          exact ⟨⟨⟨_, sec_pow hg p⟩, LinearMap.mem_ker.mpr (hDp g)⟩, rfl⟩)
    exact (Nat.add_le_add_left this _).trans h4.le
