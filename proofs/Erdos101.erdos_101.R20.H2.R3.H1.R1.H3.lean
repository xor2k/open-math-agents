import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1
open scoped BigOperators

lemma erdos101_select_spanning_family {ι V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : ι → V) :
    ∃ (k : ℕ) (a : Fin k → ι), Function.Injective a ∧
      Submodule.span ℝ (Set.range (v ∘ a)) = Submodule.span ℝ (Set.range v) ∧
      LinearIndependent ℝ (v ∘ a) := by
  classical
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℝ v
  letI : Finite κ := hind.finite
  letI : Fintype κ := Fintype.ofFinite κ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hrange : Set.range (v ∘ (a ∘ e)) = Set.range (v ∘ a) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  refine ⟨Fintype.card κ, a ∘ e, ha.comp e.injective, ?_, hind.comp e e.injective⟩
  rw [hrange, hspan]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1.H3 := by
  classical
  unfold H3
  intro I J instJ A D hBound
  obtain ⟨k, r, _, hRowSpan, hRowInd⟩ := erdos101_select_spanning_family A.row
  let B : Matrix (Fin k) J ℝ := A.submatrix r id
  have hRows : LinearIndependent ℝ B.row := hRowInd
  have hRank : B.rank = k := by
    simpa only [Fintype.card_fin] using LinearIndependent.rank_matrix hRows
  have hRange : Module.finrank ℝ (LinearMap.range B.mulVecLin) = k := by
    calc
      _ = B.rank := by
        first
        | exact Matrix.finrank_range_mulVecLin B
        | rfl
      _ = k := hRank

  let K := LinearMap.ker B.mulVecLin
  have hAnn : ∀ (v : K) (i : I), (∑ p, A i p * v.val p) = 0 := by
    intro v i
    let g : (J → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ).flip v.val
    have hg : Submodule.span ℝ (Set.range (A.row ∘ r)) ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply LinearMap.mem_ker.mpr
      have hv : B.mulVecLin v.val = 0 := LinearMap.mem_ker.mp v.property
      have hj := congrFun hv j
      change (∑ p, A (r j) p * v.val p) = 0 at hj
      change (∑ p, A (r j) p * v.val p) = 0
      exact hj
    have hi : A.row i ∈ Submodule.span ℝ (Set.range (A.row ∘ r)) := by
      rw [hRowSpan]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hz : g (A.row i) = 0 := LinearMap.mem_ker.mp (hg hi)
    exact hz

  let m := Module.finrank ℝ K
  let b : Module.Basis (Fin m) ℝ K := Module.finBasis ℝ K
  have hm : (m : ℝ) ≤ D := by
    apply le_of_not_gt
    intro hD
    obtain ⟨a, ha, hsum⟩ :=
      hBound m (fun j => (b j).val) (fun j i => hAnn (b j) i) hD
    have hzero : (∑ j, a j • b j) = 0 := by
      apply Subtype.ext
      change K.subtype (∑ j, a j • b j) = K.subtype 0
      rw [map_sum, map_zero]
      funext p
      simpa only [map_smul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        Submodule.subtype_apply, smul_eq_mul] using hsum p
    have hcoeff : ∀ j, a j = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent a hzero
    exact ha (funext hcoeff)
  have hDim : k + m = Fintype.card J := by
    calc
      k + m = Module.finrank ℝ (J → ℝ) := by
        rw [← hRange]
        exact LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      _ = Fintype.card J := Module.finrank_pi ℝ
  have hDimReal : (k : ℝ) + (m : ℝ) = (Fintype.card J : ℝ) := by
    exact_mod_cast hDim

  obtain ⟨l, c, hc, hColSpan, hCols⟩ := erdos101_select_spanning_family B.col
  have hl : l = k := by
    calc
      l = Module.finrank ℝ (Submodule.span ℝ (Set.range (B.col ∘ c))) := by
        simpa only [Fintype.card_fin] using (finrank_span_eq_card hCols).symm
      _ = Module.finrank ℝ (LinearMap.range B.mulVecLin) := by
        rw [hColSpan, Matrix.range_mulVecLin]
      _ = k := hRange
  subst l
  refine ⟨k, r, c, ?_, hc, ?_⟩
  · rw [← hDimReal]
    exact add_le_add le_rfl hm
  · let M : Matrix (Fin k) (Fin k) ℝ := A.submatrix r c
    have hM : LinearIndependent ℝ M.col := hCols
    have hInjective : Function.Injective M.mulVec :=
      Matrix.mulVec_injective_iff.mpr hM
    have hUnit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hInjective
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hUnit)
