import OMAStatements.S_mo_425432
import Mathlib

open OMA.S_mo_425432
open scoped Matrix

namespace OMA_Helpers
open Matrix

def litv {n : ℕ} : Wire n → ℝ
  | .lit c => c
  | _ => 0

def lits {n : ℕ} (C : List (Gate n)) : List ℝ := C.flatMap (fun g => [litv g.lhs, litv g.rhs])

lemma lits_cons {n : ℕ} (g : Gate n) (gs : List (Gate n)) :
    lits (g :: gs) = litv g.lhs :: litv g.rhs :: lits gs := by simp [lits]

lemma lits_length {n : ℕ} (C : List (Gate n)) : (lits C).length = 2 * C.length := by
  induction C with
  | nil => simp [lits]
  | cons g gs ih => rw [lits_cons]; simp [ih]; ring

lemma run_mem {n : ℕ} (K : IntermediateField ℚ ℝ) (x : Vec n) (hx : ∀ i, x i ∈ K)
    (C : List (Gate n)) (hC : ∀ c ∈ lits C, c ∈ K) (r : ℕ → ℝ) (hr : ∀ k, r k ∈ K) :
    ∀ k, run x C r k ∈ K := by
  induction C generalizing r with
  | nil => exact hr
  | cons g gs ih =>
    simp only [run]
    rw [lits_cons] at hC
    apply ih (fun c hc => hC c (by simp [hc]))
    intro k
    rw [Function.update_apply]
    split_ifs
    · have hw : ∀ w : Wire n, litv w ∈ K → readWire x r w ∈ K := by
        intro w hw
        cases w with
        | input i => exact hx i
        | reg i => exact hr i
        | lit c => exact hw
      have h1 := hw g.lhs (hC _ (by simp))
      have h2 := hw g.rhs (hC _ (by simp))
      cases g.op <;> simp only [operate]
      · exact add_mem h1 h2
      · exact sub_mem h1 h2
      · exact mul_mem h1 h2
      · exact div_mem h1 h2
      · rcases max_choice 0 (readWire x r g.lhs) with h | h <;> rw [h]
        · exact zero_mem _
        · exact h1
    · exact hr k

noncomputable def blk {n : ℕ} (M : Mat n) (p : Fin n × Fin n) : List (Gate n) :=
  [⟨n, Op.mul, Wire.lit (M p.1 p.2), Wire.input p.2⟩,
   ⟨p.1.val, Op.add, Wire.reg p.1.val, Wire.reg n⟩]

lemma run_append {n : ℕ} (x : Vec n) (C D : List (Gate n)) (r : ℕ → ℝ) :
    run x (C ++ D) r = run x D (run x C r) := by
  induction C generalizing r with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, run]; exact ih _

lemma run_blk {n : ℕ} (M : Mat n) (x : Vec n) (p : Fin n × Fin n) (r : ℕ → ℝ) (k : ℕ)
    (hk : k ≠ n) :
    run x (blk M p) r k = r k + if p.1.val = k then M p.1 p.2 * x p.2 else 0 := by
  have hp : p.1.val ≠ n := p.1.isLt.ne
  simp only [blk, run, readWire, operate, Function.update_apply]
  by_cases h : k = p.1.val
  · subst h; simp [hp]
  · simp [h, hk, Ne.symm h]

lemma run_blks {n : ℕ} (M : Mat n) (x : Vec n) (L : List (Fin n × Fin n)) (r : ℕ → ℝ)
    (k : ℕ) (hk : k ≠ n) :
    run x (L.flatMap (blk M)) r k =
      r k + (L.map (fun p => if p.1.val = k then M p.1 p.2 * x p.2 else 0)).sum := by
  induction L generalizing r with
  | nil => simp [run]
  | cons p L ih =>
    rw [List.flatMap_cons, run_append, ih, run_blk M x p r k hk]
    simp only [List.map_cons, List.sum_cons]; ring

noncomputable def dg {n : ℕ} (v : Vec n) (i : Fin n) : Gate n :=
  ⟨i.val, Op.mul, Wire.lit (v i), Wire.input i⟩

lemma run_dg {n : ℕ} (v x : Vec n) (L : List (Fin n)) (r : ℕ → ℝ) (k : Fin n) :
    run x (L.map (dg v)) r k = if k ∈ L then v k * x k else r k := by
  induction L generalizing r with
  | nil => simp [run]
  | cons a L ih =>
    simp only [List.map_cons, run]
    rw [ih]
    by_cases h : k = a
    · subst h; simp [dg, readWire, operate]
    · have : (k : ℕ) ≠ a := fun e => h (Fin.ext e)
      simp [dg, h, this, Function.update_apply]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_425432.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M
    have hQ : (1 + Mᵀ * M).PosDef := Matrix.PosDef.one.add_posSemidef
      (by simpa using Matrix.posSemidef_conjTranspose_mul_self M)
    have hP : (1 + M * Mᵀ).PosDef := Matrix.PosDef.one.add_posSemidef
      (by simpa using Matrix.posSemidef_self_mul_conjTranspose M)
    set P := 1 + M * Mᵀ with hPdef
    set Q := 1 + Mᵀ * M with hQdef
    have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
    have hQu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
    have hPt : Pᵀ = P := by simp [P, Matrix.transpose_add, Matrix.transpose_mul]
    have key : Mᵀ * P⁻¹ = Q⁻¹ * Mᵀ := by
      have h1 : Q * Mᵀ = Mᵀ * P := by
        simp [P, Q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      calc Mᵀ * P⁻¹ = Q⁻¹ * (Q * Mᵀ) * P⁻¹ := by
            rw [← Matrix.mul_assoc Q⁻¹, Matrix.nonsing_inv_mul _ hQu, Matrix.one_mul]
        _ = Q⁻¹ * Mᵀ := by
            rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPu,
              Matrix.mul_one]
    have hH : (P⁻¹ * M)ᵀ = Mᵀ * P⁻¹ := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hPt]
    have hid0 : Mᵀ * P⁻¹ * P * (P⁻¹ * M) + Q⁻¹ = 1 := by
      rw [Matrix.mul_assoc (Mᵀ * P⁻¹) P,
        ← Matrix.mul_assoc P P⁻¹ M, Matrix.mul_nonsing_inv _ hPu, Matrix.one_mul, key]
      calc Q⁻¹ * Mᵀ * M + Q⁻¹ = Q⁻¹ * Q := by
            simp [Q, Matrix.mul_add, Matrix.mul_assoc, add_comm]
        _ = 1 := Matrix.nonsing_inv_mul _ hQu
    have hid : (P⁻¹ * M)ᵀ * P * (P⁻¹ * M)ᵀᵀ + Q⁻¹ = 1 := by
      rw [Matrix.transpose_transpose, hH]; exact hid0
    refine ⟨P, (P⁻¹ * M)ᵀ, Q⁻¹, hP, hQ.inv,
      fun i j => ProbabilityTheory.covariance_eval_multivariateGaussian hP.posSemidef i j,
      fun i j => ProbabilityTheory.covariance_eval_multivariateGaussian hQ.inv.posSemidef i j,
      hid, ?_⟩
    unfold gain
    rw [hid, inv_one, Matrix.mul_one, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hPu, Matrix.one_mul]
  · intro M C out hM hC
    set L : Set ℝ := {c | c ∈ lits C} with hL
    set K := IntermediateField.adjoin ℚ L with hKdef
    have hK : ∀ i j, M i j ∈ K := by
      intro i j
      have h := hC (Pi.single j 1) i
      have hx : ∀ k, (Pi.single j (1:ℝ) : Vec n) k ∈ K := by
        intro k
        by_cases hk : k = j
        · subst hk; simp [one_mem]
        · simp [hk, zero_mem]
      have hr := run_mem K _ hx C (fun c hc => IntermediateField.subset_adjoin _ _ hc) 0
        (fun _ => zero_mem _)
      have hval : M i j = readWire (Pi.single j 1) (run (Pi.single j 1) C 0) (out i) := by
        rw [h]; simp [Matrix.mulVec_single_one]
      rw [hval]
      cases hout : out i with
      | input k => exact hx k
      | reg k => exact hr k
      | lit c =>
        have h0 := hC 0 i
        rw [hout] at h0
        simp only [readWire, Matrix.mulVec_zero, Pi.zero_apply] at h0
        simp only [readWire, h0]
        exact zero_mem _
    have hind : (AlgebraicIndependent.matroid ℚ ℝ).Indep
        (Set.range (fun ij : Fin n × Fin n => M ij.1 ij.2)) :=
      AlgebraicIndependent.matroid_indep_iff.mpr hM.to_subtype_range
    have hsub : Set.range (fun ij : Fin n × Fin n => M ij.1 ij.2) ⊆
        (AlgebraicIndependent.matroid ℚ ℝ).closure L := by
      rw [AlgebraicIndependent.matroid_closure_eq]
      rintro _ ⟨ij, rfl⟩
      have := hK ij.1 ij.2
      rw [IntermediateField.mem_adjoin_iff_div] at this
      obtain ⟨a, ha, b, hb, hab⟩ := this
      rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
      simp only
      rw [hab]
      by_cases hb0 : b = 0
      · simp only [hb0, div_zero]; exact isAlgebraic_zero
      · refine ⟨Polynomial.C (⟨b, hb⟩ : Algebra.adjoin ℚ L) * Polynomial.X -
          Polynomial.C ⟨a, ha⟩, ?_, ?_⟩
        · intro h0
          have := congrArg (fun p => p.coeff 1) h0
          simp at this
          exact hb0 (congrArg Subtype.val this)
        · simp [Polynomial.aeval_def]
          field_simp
          ring
    have hLc : L = ↑(lits C).toFinset := by ext; simp [L]
    have h1 : ((n * n : ℕ) : ℕ∞) ≤ ((2 * C.length : ℕ) : ℕ∞) := by
      calc ((n * n : ℕ) : ℕ∞) = (Set.range (fun ij : Fin n × Fin n => M ij.1 ij.2)).encard := by
            rw [← Set.image_univ, hM.injective.encard_image, Set.encard_univ]; simp
        _ = (AlgebraicIndependent.matroid ℚ ℝ).eRk
              (Set.range (fun ij : Fin n × Fin n => M ij.1 ij.2)) := hind.eRk_eq_encard.symm
        _ ≤ (AlgebraicIndependent.matroid ℚ ℝ).eRk
              ((AlgebraicIndependent.matroid ℚ ℝ).closure L) := Matroid.eRk_mono _ hsub
        _ = (AlgebraicIndependent.matroid ℚ ℝ).eRk L := Matroid.eRk_closure_eq _ _
        _ ≤ L.encard := Matroid.eRk_le_encard _ _
        _ ≤ ((lits C).length : ℕ∞) := by
            rw [hLc, Set.encard_coe_eq_coe_finsetCard]
            exact_mod_cast List.toFinset_card_le _
        _ = _ := by rw [lits_length]
    exact_mod_cast h1
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
    have hinf : Infinite s := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      haveI := hs.isAlgebraic_field
      have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
        (IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
      have h2 := IntermediateField.cardinalMk_adjoin_le ℚ (Set.range ((↑) : s → ℝ))
      have h3 : Cardinal.mk (Set.range ((↑) : s → ℝ)) ≤ Cardinal.aleph0 :=
        Cardinal.mk_le_aleph0_iff.mpr inferInstance
      rw [Cardinal.mk_real] at h1
      have h5 : Cardinal.continuum ≤ Cardinal.aleph0 :=
        h1.trans (max_le (h2.trans (max_le (max_le Cardinal.mkRat.le h3) le_rfl)) le_rfl)
      exact absurd h5 (not_le.mpr Cardinal.aleph0_lt_continuum)
    let f : Fin n × Fin n → s := fun p => Infinite.natEmbedding s (finProdFinEquiv p).val
    have hf : Function.Injective f := by
      intro a b hab
      have := (Infinite.natEmbedding s).injective hab
      exact finProdFinEquiv.injective (Fin.ext this)
    exact ⟨fun i j => (f (i, j) : ℝ), hs.1.comp f hf⟩
  · intro M
    refine ⟨(Finset.univ : Finset (Fin n × Fin n)).toList.flatMap (blk M),
      fun i => Wire.reg i.val, ?_, ?_⟩
    · intro x i
      simp only [readWire]
      rw [run_blks _ _ _ _ _ i.isLt.ne, Finset.sum_map_toList]
      simp [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Fin.val_inj]
    · simp [List.length_flatMap, blk]
      linarith
  · intro v
    refine ⟨(List.finRange n).map (dg v), fun i => Wire.reg i.val, ?_, ?_⟩
    · intro x i
      simp only [readWire]
      rw [run_dg]
      simp [Matrix.mulVec_diagonal]
    · simp
