import OMAReductions.R_Erdos101_erdos_101_R38
import Mathlib

/-!
The signed minors of the three-row Vandermonde matrix annihilate every quadratic
in a line parameter. Conversely, multiplying the equation of the line through
two points by each coordinate gives relations that force the other two points
onto the same line.
-/

open EuclideanGeometry
open scoped BigOperators Classical

namespace OMA.R_Erdos101_erdos_101_R38

private def QuadraticMoments (q : Fin 4 → ℝ²) (w : Fin 4 → ℝ) : Prop :=
  (∑ i, w i) = 0 ∧
  (∀ j : Fin 2, (∑ i, w i * q i j) = 0) ∧
  (∀ j k : Fin 2, (∑ i, w i * (q i j * q i k)) = 0)

private lemma quadraticMoments_iff (q : Fin 4 → ℝ²) (w : Fin 4 → ℝ) :
    QuadraticMoments q w ↔
      (∑ i, w i) = 0 ∧
      (∑ i, w i * q i 0) = 0 ∧
      (∑ i, w i * q i 1) = 0 ∧
      (∑ i, w i * q i 0 ^ 2) = 0 ∧
      (∑ i, w i * (q i 0 * q i 1)) = 0 ∧
      (∑ i, w i * q i 1 ^ 2) = 0 := by
  simp only [QuadraticMoments, Fin.forall_fin_two, pow_two]
  constructor
  · rintro ⟨h₀, ⟨hx, hy⟩, ⟨hxx, hxy⟩, _, hyy⟩
    exact ⟨h₀, hx, hy, hxx, hxy, hyy⟩
  · rintro ⟨h₀, hx, hy, hxx, hxy, hyy⟩
    refine ⟨h₀, ⟨hx, hy⟩, ⟨hxx, hxy⟩, ?_, hyy⟩
    simpa only [mul_comm (q _ 1) (q _ 0)] using hxy

private noncomputable def vandermonde3 (a b c : ℝ) : ℝ :=
  (b - a) * (c - a) * (c - b)

private noncomputable def cofactorWeights (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-vandermonde3 (t 1) (t 2) (t 3), vandermonde3 (t 0) (t 2) (t 3),
    -vandermonde3 (t 0) (t 1) (t 3), vandermonde3 (t 0) (t 1) (t 2)]

private lemma sum_cofactor_mul_quadratic (t : Fin 4 → ℝ) (a b c : ℝ) :
    (∑ i, cofactorWeights t i * (a + b * t i + c * t i ^ 2)) = 0 := by
  simp [Fin.sum_univ_four, cofactorWeights, vandermonde3]
  ring

private lemma cofactor_moments (p v : ℝ²) (t : Fin 4 → ℝ) :
    QuadraticMoments (fun i => t i • v + p) (cofactorWeights t) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using sum_cofactor_mul_quadratic t 1 0 0
  · intro j
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm, add_comm] using
      sum_cofactor_mul_quadratic t (p j) (v j) 0
  · intro j k
    convert sum_cofactor_mul_quadratic t (p j * p k) (v j * p k + p j * v k)
      (v j * v k) using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change cofactorWeights t i * ((t i * v j + p j) * (t i * v k + p k)) = _
    ring

private lemma cofactor_ne_zero {t : Fin 4 → ℝ} (ht : Function.Injective t) (i : Fin 4) :
    cofactorWeights t i ≠ 0 := by
  fin_cases i <;> simp [cofactorWeights, vandermonde3, mul_eq_zero, sub_eq_zero, ht.eq_iff]

private lemma cofactor_signs {t : Fin 4 → ℝ} (ht : StrictMono t) :
    cofactorWeights t 0 < 0 ∧ 0 < cofactorWeights t 1 ∧
      cofactorWeights t 2 < 0 ∧ 0 < cofactorWeights t 3 := by
  have pos {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
      0 < vandermonde3 (t i) (t j) (t k) :=
    mul_pos (mul_pos (sub_pos.mpr (ht hij)) (sub_pos.mpr (ht (hij.trans hjk))))
      (sub_pos.mpr (ht hjk))
  exact ⟨neg_neg_of_pos (pos (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)),
    pos (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    neg_neg_of_pos (pos (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)),
    pos (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)⟩

private lemma sum_affine_form {q : Fin 4 → ℝ²} {w : Fin 4 → ℝ} (h : QuadraticMoments q w)
    (a b c : ℝ) :
    (∑ i, w i * (a * q i 0 + b * q i 1 + c)) = 0 := by
  calc
    _ = a * (∑ i, w i * q i 0) + b * (∑ i, w i * q i 1) + c * (∑ i, w i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [h.1, h.2.1]

private lemma sum_affine_form_mul_coord {q : Fin 4 → ℝ²} {w : Fin 4 → ℝ}
    (h : QuadraticMoments q w) (a b c : ℝ) (j : Fin 2) :
    (∑ i, w i * (a * q i 0 + b * q i 1 + c) * q i j) = 0 := by
  calc
    _ = a * (∑ i, w i * (q i 0 * q i j)) + b * (∑ i, w i * (q i 1 * q i j)) +
        c * (∑ i, w i * q i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [h.2.1, h.2.2]

private lemma mem_line_of_det_zero {a b p : ℝ²} (hab : a ≠ b)
    (h : (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0) = 0) :
    p ∈ line[ℝ, a, b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  by_cases hx : b 0 - a 0 = 0
  · have hy : b 1 - a 1 ≠ 0 := by
      intro hy
      exact hab (PiLp.ext (Fin.forall_fin_two.mpr
        ⟨(sub_eq_zero.mp hx).symm, (sub_eq_zero.mp hy).symm⟩))
    refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    constructor
    · apply (eq_sub_iff_add_eq).mp
      rw [div_mul_eq_mul_div, div_eq_iff hy]
      linear_combination h
    · rw [div_mul_cancel₀ _ hy, sub_add_cancel]
  · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    constructor
    · rw [div_mul_cancel₀ _ hx, sub_add_cancel]
    · apply (eq_sub_iff_add_eq).mp
      rw [div_mul_eq_mul_div, div_eq_iff hx]
      linear_combination -h

/-- After multiplication by the line equation, the surviving two coefficients give an affine
dependence of a pair of distinct points, so both coefficients vanish. -/
private lemma collinear_of_moments {q : Fin 4 → ℝ²} {w : Fin 4 → ℝ} (h : QuadraticMoments q w)
    (h01 : q 0 ≠ q 1) (h23 : q 2 ≠ q 3) (hw₀ : w 0 ≠ 0) (hw₁ : w 1 ≠ 0) :
    Collinear ℝ ({q 0, q 1, q 2, q 3} : Set ℝ²) := by
  let a := q 2 1 - q 3 1
  let b := q 3 0 - q 2 0
  let c := -(a * q 2 0 + b * q 2 1)
  let f (p : ℝ²) := a * p 0 + b * p 1 + c
  have hf₂ : f (q 2) = 0 := by
    dsimp [f, c]
    ring
  have hf₃ : f (q 3) = 0 := by
    dsimp [f, a, b, c]
    ring
  have hsum : w 0 * f (q 0) + w 1 * f (q 1) = 0 := by
    have hh : (∑ i, w i * f (q i)) = 0 := sum_affine_form h a b c
    simpa [Fin.sum_univ_four, hf₂, hf₃] using hh
  have hcoord (j : Fin 2) : w 0 * f (q 0) * q 0 j + w 1 * f (q 1) * q 1 j = 0 := by
    have hh : (∑ i, w i * f (q i) * q i j) = 0 := sum_affine_form_mul_coord h a b c j
    simpa [Fin.sum_univ_four, hf₂, hf₃] using hh
  have hv : (w 0 * f (q 0)) • (q 0 - q 1) = 0 := by
    apply PiLp.ext
    intro j
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply]
    linear_combination hcoord j - q 1 j * hsum
  have hz₀ : w 0 * f (q 0) = 0 := (smul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr h01)
  have hz₁ : w 1 * f (q 1) = 0 := by simpa [hz₀] using hsum
  have on_line (p : ℝ²) (hp : f p = 0) : p ∈ line[ℝ, q 2, q 3] := by
    apply mem_line_of_det_zero h23
    dsimp [f, a, b, c] at hp
    linear_combination hp
  exact collinear_insert_insert_of_mem_affineSpan_pair
    (on_line _ ((mul_eq_zero.mp hz₀).resolve_left hw₀))
    (on_line _ ((mul_eq_zero.mp hz₁).resolve_left hw₁))

/-- Pull back the four points to real line parameters and enumerate them in increasing order. -/
private lemma four_point_line_weights {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ (q : Fin 4 → ℝ²) (w : Fin 4 → ℝ),
      S.filter (fun p => p ∈ L) = {q 0, q 1, q 2, q 3} ∧
      w 0 < 0 ∧ 0 < w 1 ∧ w 2 < 0 ∧ 0 < w 3 ∧ QuadraticMoments q w := by
  let T := S.filter (fun p => p ∈ L)
  have hT : T.card = 4 := four_points hL
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  let f : ℝ → ℝ² := AffineMap.lineMap a b
  have hf : Function.Injective f := AffineMap.lineMap_injective ℝ hab
  let U := T.preimage f hf.injOn
  have himage : U.image f = T := by
    rw [Finset.image_preimage]
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hp).2
  have hU : U.card = 4 := by
    rw [← Finset.card_image_of_injective U hf, himage, hT]
  let t := U.orderEmbOfFin hU
  let q : Fin 4 → ℝ² := f ∘ t
  have hq : Finset.image q Finset.univ = T := by
    change Finset.image (f ∘ ⇑t) Finset.univ = T
    rw [← Finset.image_image, Finset.image_orderEmbOfFin_univ, himage]
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.image_insert, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton] at hq
  obtain ⟨hw₀, hw₁, hw₂, hw₃⟩ := cofactor_signs t.strictMono
  refine ⟨q, cofactorWeights t, hq.symm, hw₀, hw₁, hw₂, hw₃, ?_⟩
  simpa only [q, Function.comp_def, f, AffineMap.lineMap_apply_module'] using
    cofactor_moments a (b - a) t

end OMA.R_Erdos101_erdos_101_R38

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R38.H1 := by
  open OMA.R_Erdos101_erdos_101_R38 in
  unfold H1
  constructor
  · intro q₀ q₁ q₂ q₃ h01 h02 h03 h12 h13 h23
    constructor
    · intro hc
      let q : Fin 4 → ℝ² := ![q₀, q₁, q₂, q₃]
      have hq : Function.Injective q := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first
        | rfl
        | simp_all [q, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      have hmem (i : Fin 4) : q i ∈ ({q₀, q₁, q₂, q₃} : Set ℝ²) := by
        fin_cases i <;> simp [q]
      obtain ⟨p, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
      choose t ht using fun i : Fin 4 => hp (q i) (hmem i)
      have hparam : q = fun i => t i • v + p := funext ht
      have hti : Function.Injective t := by
        intro i j hij
        apply hq
        simp only [hparam, hij]
      have hm : QuadraticMoments q (cofactorWeights t) := by
        rw [hparam]
        exact cofactor_moments p v t
      refine ⟨cofactorWeights t 0, cofactorWeights t 1, cofactorWeights t 2, cofactorWeights t 3,
        cofactor_ne_zero hti 0, cofactor_ne_zero hti 1, cofactor_ne_zero hti 2,
        cofactor_ne_zero hti 3, ?_⟩
      simpa [Fin.sum_univ_four, q] using (quadraticMoments_iff _ _).mp hm
    · rintro ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, _, _, h⟩
      have hm : QuadraticMoments ![q₀, q₁, q₂, q₃] ![w₀, w₁, w₂, w₃] := by
        apply (quadraticMoments_iff _ _).mpr
        simpa [Fin.sum_univ_four] using h
      have hc := collinear_of_moments hm (by simpa using h01) (by simpa using h23)
        (by simpa using hw₀) (by simpa using hw₁)
      simpa using hc
  · intro S B hB
    choose q w hw using fun (L : AffineSubspace ℝ ℝ²) (hL : L ∈ B) =>
      four_point_line_weights (hB L hL)
    let Q (L : AffineSubspace ℝ ℝ²) : Fin 4 → ℝ² := if h : L ∈ B then q L h else 0
    let W (L : AffineSubspace ℝ ℝ²) : Fin 4 → ℝ := if h : L ∈ B then w L h else 0
    refine ⟨fun L => Q L 0, fun L => Q L 1, fun L => Q L 2, fun L => Q L 3,
      fun L => W L 0, fun L => W L 1, fun L => W L 2, fun L => W L 3, ?_⟩
    intro L hL
    simp only [Q, W, dif_pos hL]
    obtain ⟨he, hw₀, hw₁, hw₂, hw₃, hm⟩ := hw L hL
    refine ⟨he, hw₀, hw₁, hw₂, hw₃, ?_⟩
    simpa only [Fin.sum_univ_four] using (quadraticMoments_iff _ _).mp hm
