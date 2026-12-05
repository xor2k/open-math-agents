import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1
open EuclideanGeometry MvPolynomial
open scoped BigOperators

lemma erdos101_h3_rows (d : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d)
    (p : (Fin (d + 2) × Fin (d + 2)) → ℝ²)
    (hp : ∀ i, eval (fun j => p i j) F = 0) :
    ¬ LinearIndependent ℝ (fun i (j : Fin (d + 2) × Fin (d + 2)) =>
      (p i 0) ^ j.1.val * (p i 1) ^ j.2.val) := by
  classical
  let I := Fin (d + 2) × Fin (d + 2)
  have hdegree (m : ↥F.support) : m.val 0 + m.val 1 ≤ d := by
    have hsum : m.val.sum (fun _ n => n) = m.val 0 + m.val 1 := by
      calc
        m.val.sum (fun _ n => n) = ∑ j : Fin 2, m.val j := by
          change (∑ j ∈ m.val.support, m.val j) = ∑ j : Fin 2, m.val j
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          by_contra hn
          exact hj (Finsupp.mem_support_iff.mpr hn)
        _ = _ := Fin.sum_univ_two _
    rw [← hsum]
    exact (MvPolynomial.le_totalDegree m.property).trans hd
  let index (m : ↥F.support) : I :=
    (⟨m.val 0, by have h := hdegree m; omega⟩,
      ⟨m.val 1, by have h := hdegree m; omega⟩)
  have hindex : Function.Injective index := by
    intro a b hab
    have h0 : a.val 0 = b.val 0 := congrArg (fun j : I => j.1.val) hab
    have h1 : a.val 1 = b.val 1 := congrArg (fun j : I => j.2.val) hab
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    fin_cases j
    · exact h0
    · exact h1
  let L : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ m : ↥F.support, F.coeff m.val * v (index m)
      map_add' := by
        intro v w
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        change (∑ m : ↥F.support, F.coeff m.val * (a * v (index m))) =
          a * (∑ m : ↥F.support, F.coeff m.val * v (index m))
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring }
  have hL (v : I → ℝ) :
      L v = ∑ m : ↥F.support, F.coeff m.val * v (index m) := rfl
  have heval (q : ℝ²) :
      L (fun j : I => (q 0) ^ j.1.val * (q 1) ^ j.2.val) =
        eval (fun j => q j) F := by
    rw [hL]
    calc
      _ = ∑ m ∈ F.support, F.coeff m * ((q 0) ^ m 0 * (q 1) ^ m 1) :=
        Finset.sum_coe_sort F.support
          (fun m => F.coeff m * ((q 0) ^ m 0 * (q 1) ^ m 1))
      _ = _ := by rw [MvPolynomial.eval_eq']; simp only [Fin.prod_univ_two]
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hF
  let a : ↥F.support := ⟨m, hm⟩
  let v : I → ℝ := fun j => if j = index a then 1 else 0
  have hv : L v ≠ 0 := by
    have hvalue : L v = F.coeff a.val := by
      rw [hL]
      calc
        _ = F.coeff a.val * v (index a) := by
          apply Fintype.sum_eq_single a
          intro b hb
          have hne : index b ≠ index a := fun h => hb (hindex h)
          simp [v, hne]
        _ = _ := by simp [v]
    rw [hvalue]
    exact MvPolynomial.mem_support_iff.mp a.property
  let row : I → I → ℝ := fun i j => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val
  change ¬ LinearIndependent ℝ row
  intro hli
  have hspan : Submodule.span ℝ (Set.range row) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card ℝ).symm
  have hker : Submodule.span ℝ (Set.range row) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr ((heval (p i)).trans (hp i))
  have hmem : v ∈ Submodule.span ℝ (Set.range row) := by
    rw [hspan]
    exact Submodule.mem_top
  exact hv (LinearMap.mem_ker.mp (hker hmem))

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1.H3 := by
  classical
  unfold H3
  intro α A S d c hc F hF hd hcover
  let k := d + 2
  let I := Fin k × Fin k
  let B := A.filter (fun a => ∀ p ∈ S a, eval (fun j => p j) F = 0)
  let T : Finset (I → ↥A) :=
    Finset.univ.filter (fun t : I → ↥A =>
      ∀ p : I → ℝ², (∀ i, p i ∈ S (t i).val) →
        ¬ LinearIndependent ℝ (fun i (j : I) =>
          (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))
  change c ^ (k * k) * (A.card : ℝ) ^ (k * k) ≤ (T.card : ℝ)
  have hB (a : ↥B) : a.val ∈ A ∧ ∀ p ∈ S a.val, eval (fun j => p j) F = 0 :=
    Finset.mem_filter.mp a.property
  let e (t : I → ↥B) : ↥T := by
    refine ⟨fun i => ⟨(t i).val, (hB (t i)).1⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro p hp
    apply erdos101_h3_rows d F hF hd p
    intro i
    exact (hB (t i)).2 (p i) (hp i)
  have he : Function.Injective e := by
    intro t u htu
    funext i
    apply Subtype.ext
    exact congrArg (fun w : ↥T => (w.val i).val) htu
  have hI : Fintype.card I = k * k := by
    simp [I]
  have hcard : B.card ^ (k * k) ≤ T.card := by
    simpa only [Fintype.card_fun, Fintype.card_coe, hI] using
      Fintype.card_le_of_injective e he
  have hcovered : c * (A.card : ℝ) ≤ (B.card : ℝ) := hcover
  calc
    c ^ (k * k) * (A.card : ℝ) ^ (k * k) =
        (c * (A.card : ℝ)) ^ (k * k) := (mul_pow _ _ _).symm
    _ ≤ (B.card : ℝ) ^ (k * k) :=
      pow_le_pow_left₀ (mul_nonneg hc.le (Nat.cast_nonneg _)) hcovered _
    _ ≤ (T.card : ℝ) := by exact_mod_cast hcard
