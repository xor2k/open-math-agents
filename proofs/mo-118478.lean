import OMAStatements.S_mo_118478
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

open OMA.S_mo_118478

namespace OMA.Mo118478Proof
open Fin.NatCast

private lemma mulVec_succ {n : ℕ} (d v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((Matrix.diagonal d * cyc n).mulVec v) (i + 1) = d (i + 1) * v i := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  congr 1
  simp [Matrix.mulVec, dotProduct, cyc, ite_mul]

private def weightProduct {n : ℕ} (d : Fin (n + 1) → ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, d ((j : Fin (n + 1)) + 1)

private lemma weightProduct_succ {n : ℕ} (d : Fin (n + 1) → ℂ) (k : ℕ) :
    weightProduct d (k + 1) = weightProduct d k * d ((k : Fin (n + 1)) + 1) :=
  Finset.prod_range_succ _ _

private lemma weightProduct_cycle {n : ℕ} (d : Fin (n + 1) → ℂ) :
    weightProduct d (n + 1) = ∏ i, d i := by
  rw [weightProduct, ← Fin.prod_univ_eq_prod_range]
  have h := Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1))) d
  change (∏ i : Fin (n + 1), d (i + 1)) = _ at h
  simpa only [Fin.cast_val_eq_self] using h

/-- One traversal of the cycle multiplies the coordinates by the product of the weights. -/
private lemma mem_spec_iff {n : ℕ} (d : Fin (n + 1) → ℂ) (hd : ∀ i, d i ≠ 0) (μ : ℂ) :
    μ ∈ spec (Matrix.diagonal d * cyc n) ↔ μ ^ (n + 1) = ∏ i, d i := by
  rw [← weightProduct_cycle]
  change (∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ (Matrix.diagonal d * cyc n).mulVec v = μ • v) ↔ _
  constructor
  · rintro ⟨v, hv, he⟩
    have step (i : Fin (n + 1)) : μ * v (i + 1) = d (i + 1) * v i := by
      simpa only [mulVec_succ, Pi.smul_apply, smul_eq_mul] using (congrFun he (i + 1)).symm
    have hμ : μ ≠ 0 := by
      rintro rfl
      apply hv
      funext i
      have h := (step i).symm
      rw [zero_mul, mul_eq_zero] at h
      exact h.resolve_left (hd _)
    have iterate (k : ℕ) : μ ^ k * v (↑k) = weightProduct d k * v 0 := by
      induction k with
      | zero => simp [weightProduct]
      | succ k ih =>
        rw [weightProduct_succ, Nat.cast_succ, pow_succ, mul_assoc, step]
        calc
          μ ^ k * (d (↑k + 1) * v (↑k)) = (μ ^ k * v (↑k)) * d (↑k + 1) := by ring
          _ = _ := by rw [ih, mul_right_comm]
    have h0 : v 0 ≠ 0 := by
      intro h
      apply hv
      funext i
      have hi := iterate i.val
      rw [Fin.cast_val_eq_self, h, mul_zero, mul_eq_zero] at hi
      exact hi.resolve_left (pow_ne_zero _ hμ)
    exact mul_right_cancel₀ h0 (by simpa only [Fin.natCast_self] using iterate (n + 1))
  · intro he
    have hp : weightProduct d (n + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hd _
    have hμ : μ ≠ 0 := by
      rintro rfl
      exact hp (he.symm.trans (zero_pow (Nat.succ_ne_zero n)))
    let f (k : ℕ) := weightProduct d k / μ ^ k
    have f0 : f 0 = 1 := by simp [f, weightProduct]
    have fcycle : f (n + 1) = 1 := by simp [f, he, hp]
    let v (i : Fin (n + 1)) := f i.val
    have hv (k : ℕ) (hk : k ≤ n + 1) : v (↑k) = f k := by
      rcases hk.eq_or_lt with rfl | hk
      · simpa [v, f0] using fcycle.symm
      · simp only [v, Fin.val_cast_of_lt hk]
    refine ⟨v, ?_, ?_⟩
    · intro h
      have h' := congrFun h 0
      simp [v, f0] at h'
    · funext j
      let i := j - 1
      have hij : i + 1 = j := sub_add_cancel j 1
      rw [← hij, mulVec_succ]
      change d (i + 1) * f i.val = μ * v (i + 1)
      have hcast : ((i.val + 1 : ℕ) : Fin (n + 1)) = i + 1 := by rw [Nat.cast_succ, Fin.cast_val_eq_self]
      rw [← hcast, hv _ i.isLt, hcast]
      simp only [f, weightProduct_succ, Fin.cast_val_eq_self, pow_succ]
      field_simp

/-- The exponents from one to the order represent all roots of unity. -/
private lemma power_fiber {n : ℕ} {w a p : ℂ} (hw : IsPrimitiveRoot w (n + 1))
    (ha : a ≠ 0) (hap : a ^ (n + 1) = p) :
    {z : ℂ | z ^ (n + 1) = p} = {z | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} := by
  ext z
  change z ^ (n + 1) = p ↔ ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a
  constructor
  · intro hz
    have hza : (z / a) ^ (n + 1) = 1 := by
      rw [div_pow, hz, ← hap, div_self (pow_ne_zero _ ha)]
    obtain ⟨k, hk, he⟩ := hw.eq_pow_of_pow_eq_one hza
    have hz' := (eq_div_iff ha).mp he
    -- adapted from `hvals` in mo-284994.lean
    by_cases h : k = 0
    · refine ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩, ?_⟩
      simpa [h, hw.pow_eq_one] using hz'.symm
    · exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h, hk.le⟩, hz'.symm⟩
  · rintro ⟨k, _, rfl⟩
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow, one_mul, hap]

end OMA.Mo118478Proof

open OMA.Mo118478Proof

theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by
  intro n
  ext s
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, d i) (Nat.succ_pos n)
    have had : ‖a‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg a) zero_le_one (Nat.succ_ne_zero n)).mp
      rw [← norm_pow, ha, Complex.norm_prod]
      simp [hd]
    have hne (i : Fin (n + 1)) : d i ≠ 0 := by
      exact norm_ne_zero_iff.mp (by rw [hd i]; exact one_ne_zero)
    have hw := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
    have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (by rw [had]; exact one_ne_zero)
    refine ⟨a, _, had, hw, ?_⟩
    rw [← power_fiber hw ha₀ ha]
    exact Set.ext fun z => mem_spec_iff d hne z
  · rintro ⟨a, w, ha, hw, rfl⟩
    have hne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
    refine ⟨fun _ => a, fun _ => ha, ?_⟩
    have hp : a ^ (n + 1) = (∏ _ : Fin (n + 1), a) := by simp
    rw [← power_fiber hw hne hp]
    exact Set.ext fun z => (mem_spec_iff (fun _ => a) (fun _ => hne) z).symm
