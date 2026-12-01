import OMAStatements.S_mo_221017
import Mathlib

/-!
# Proof of finite-support minimizers of linear moment-constrained optimization

For a compact metric Borel space `X`, continuous objective `f : X → ℝ`, and
continuous constraints `g : Fin k → X → ℝ`, let `Φ x = (fun i => g i x, f x)` map `X`
into `E = (Fin k → ℝ) × ℝ`. A linear-algebraic pivot step reduces any convex
combination of points in `Set.range Φ` to one of size `Module.finrank ℝ E + 1 = k + 2`,
showing that `K = convexHull ℝ (Set.range Φ)` is the continuous image of
`stdSimplex ℝ (Fin (k + 2)) ×ˢ Set.univ` and hence compact. By Hahn–Banach
separation, every probability-measure expectation lies in `K`. Minimizing the
objective coordinate on the closed feasible slice of `K` yields an optimal
`(k + 2)`-point convex combination, and one further pivot on `(Fin k → ℝ)` reduces
the support to `k + 1` points without worsening feasibility or objective value.
-/

namespace OMA.Proof_mo_221017

open scoped BigOperators
open MeasureTheory

private lemma drop_zero {X V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (C : X → V) (c : X → ℝ) (z : Fin (m + 1) → X) (w : Fin (m + 1) → ℝ)
    (j₀ : Fin (m + 1)) (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (hj₀ : w j₀ = 0) :
    ∃ (z' : Fin m → X) (w' : Fin m → ℝ),
      (∀ j, 0 ≤ w' j) ∧
      ∑ j, w' j = 1 ∧
      ∑ j, w' j • C (z' j) = ∑ j, w j • C (z j) ∧
      ∑ j, w' j * c (z' j) = ∑ j, w j * c (z j) := by
  refine ⟨fun j => z (j₀.succAbove j), fun j => w (j₀.succAbove j),
    fun j => hw_nn (j₀.succAbove j), ?_, ?_, ?_⟩
  · have hs := Fin.sum_univ_succAbove w j₀
    rw [hj₀, zero_add] at hs
    exact hs.symm.trans hw_sum
  · have hs := Fin.sum_univ_succAbove (fun j => w j • C (z j)) j₀
    rw [hj₀, zero_smul, zero_add] at hs
    exact hs.symm
  · have hs := Fin.sum_univ_succAbove (fun j => w j * c (z j)) j₀
    rw [hj₀, zero_mul, zero_add] at hs
    exact hs.symm

private lemma pivot_step {X V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (hm : Module.finrank ℝ V < m)
    (C : X → V) (c : X → ℝ)
    (z : Fin (m + 1) → X) (w : Fin (m + 1) → ℝ)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) :
    ∃ (z' : Fin m → X) (w' : Fin m → ℝ),
      (∀ j, 0 ≤ w' j) ∧
      ∑ j, w' j = 1 ∧
      ∑ j, w' j • C (z' j) = ∑ j, w j • C (z j) ∧
      ∑ j, w' j * c (z' j) ≤ ∑ j, w j * c (z j) := by
  by_cases hzero : ∃ j₀ : Fin (m + 1), w j₀ = 0
  · rcases hzero with ⟨j₀, hj₀⟩
    rcases drop_zero C c z w j₀ hw_nn hw_sum hj₀ with ⟨z', w', h1, h2, h3, h4⟩
    exact ⟨z', w', h1, h2, h3, le_of_eq h4⟩
  · push Not at hzero
    have hw_pos : ∀ j, 0 < w j := fun j => lt_of_le_of_ne (hw_nn j) (Ne.symm (hzero j))
    let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ × V :=
      { toFun := fun α => (∑ j, α j, ∑ j, α j • C (z j))
        map_add' := fun α β => by
          ext <;> simp [Finset.sum_add_distrib, add_smul]
        map_smul' := fun r α => by
          ext <;> simp [Finset.mul_sum, Finset.smul_sum, smul_smul] }
    have hfin : Module.finrank ℝ (ℝ × V) < Module.finrank ℝ (Fin (m + 1) → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin]
      omega
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L
      have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (ℝ × V) :=
        Submodule.finrank_le (LinearMap.range L)
      rw [Module.finrank_pi, Fintype.card_fin] at h1
      rw [Module.finrank_prod, Module.finrank_self] at h2
      omega
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    rcases (Submodule.ne_bot_iff _).mp hker_ne with ⟨α₀, hα₀_mem, hα₀_ne⟩
    let α : Fin (m + 1) → ℝ := if ∑ j, α₀ j * c (z j) ≤ 0 then α₀ else -α₀
    have hα_ne : α ≠ 0 := by
      dsimp only [α]
      split_ifs <;> simp [hα₀_ne]
    have hLα₀ : L α₀ = 0 := LinearMap.mem_ker.mp hα₀_mem
    have hα_sum : ∑ j, α j = 0 := by
      have h0 : ∑ j, α₀ j = 0 := congrArg Prod.fst hLα₀
      dsimp only [α]
      split_ifs
      · exact h0
      · simp [Finset.sum_neg_distrib, h0]
    have hα_C : ∑ j, α j • C (z j) = 0 := by
      have h0 : ∑ j, α₀ j • C (z j) = 0 := congrArg Prod.snd hLα₀
      dsimp only [α]
      split_ifs
      · exact h0
      · simp [Finset.sum_neg_distrib, h0]
    have hα_c : ∑ j, α j * c (z j) ≤ 0 := by
      dsimp only [α]
      split_ifs with hle
      · exact hle
      · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        linarith
    let Sneg : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => α j < 0)
    have hSneg : Sneg.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ α j := by
        intro j _
        by_contra hlt
        have hj : j ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩
        rw [hmt] at hj
        simp at hj
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hα_sum
      apply hα_ne
      ext j
      exact hall0 j (Finset.mem_univ j)
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image Sneg (fun j => w j / (-α j)) hSneg
    have hj₀_neg : α j₀ < 0 := (Finset.mem_filter.mp hj₀_mem).2
    let t : ℝ := w j₀ / (-α j₀)
    have ht_pos : 0 < t := div_pos (hw_pos j₀) (neg_pos.mpr hj₀_neg)
    let w₁ : Fin (m + 1) → ℝ := fun j => w j + t * α j
    have hw₁_nn : ∀ j, 0 ≤ w₁ j := by
      intro j
      dsimp only [w₁]
      by_cases hj : α j < 0
      · have hj_mem : j ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hmin := hj₀_min j hj_mem
        change t ≤ w j / (-α j) at hmin
        have hneg_pos : 0 < -α j := neg_pos.mpr hj
        have hmul : t * (-α j) ≤ w j := (le_div_iff₀ hneg_pos).mp hmin
        linarith
      · have hnn : 0 ≤ α j := not_lt.mp hj
        have hta : 0 ≤ t * α j := mul_nonneg ht_pos.le hnn
        linarith [hw_pos j]
    have hw₁_j₀ : w₁ j₀ = 0 := by
      dsimp only [w₁, t]
      have hne : α j₀ ≠ 0 := hj₀_neg.ne
      field_simp [hne]
      ring
    have hw₁_sum : ∑ j, w₁ j = 1 := by
      dsimp only [w₁]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hα_sum, mul_zero, add_zero, hw_sum]
    have hw₁_C : ∑ j, w₁ j • C (z j) = ∑ j, w j • C (z j) := by
      dsimp only [w₁]
      simp_rw [add_smul, Finset.sum_add_distrib]
      have hzero_term : ∑ j, (t * α j) • C (z j) = 0 := by
        simp_rw [mul_smul, ← Finset.smul_sum, hα_C, smul_zero]
      rw [hzero_term, add_zero]
    have hw₁_c : ∑ j, w₁ j * c (z j) ≤ ∑ j, w j * c (z j) := by
      dsimp only [w₁]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      nlinarith
    rcases drop_zero C c z w₁ j₀ hw₁_nn hw₁_sum hw₁_j₀ with ⟨z', w', h1, h2, h3, h4⟩
    exact ⟨z', w', h1, h2, h3.trans hw₁_C, (le_of_eq h4).trans hw₁_c⟩

private lemma sum_pad_eq {A : Type*} [AddCommMonoid A] {m M : ℕ} (hm : m ≤ M)
    (F : Fin m → A) (G : Fin M → A)
    (hmatch : ∀ i : Fin m, G ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = F i)
    (hzero : ∀ j : Fin M, ¬ (j : ℕ) < m → G j = 0) :
    ∑ j : Fin M, G j = ∑ i : Fin m, F i := by
  let ι : Fin m → Fin M := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  have hinj : Function.Injective ι := fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)
  have hsub : Finset.univ.image ι ⊆ (Finset.univ : Finset (Fin M)) := Finset.subset_univ _
  have hsum1 : ∑ j ∈ Finset.univ.image ι, G j = ∑ j : Fin M, G j := by
    refine Finset.sum_subset hsub fun j _ hj => ?_
    apply hzero j
    intro hjlt
    apply hj
    exact Finset.mem_image.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hsum1, Finset.sum_image (fun i₁ _ i₂ _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => hmatch i

private lemma reduce_to_finrank_succ {X V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (x₀ : X) (C : X → V) (c : X → ℝ)
    {m : ℕ} (z : Fin m → X) (w : Fin m → ℝ)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) :
    ∃ (z' : Fin (Module.finrank ℝ V + 1) → X) (w' : Fin (Module.finrank ℝ V + 1) → ℝ),
      (∀ j, 0 ≤ w' j) ∧
      ∑ j, w' j = 1 ∧
      ∑ j, w' j • C (z' j) = ∑ j, w j • C (z j) ∧
      ∑ j, w' j * c (z' j) ≤ ∑ j, w j * c (z j) := by
  induction m with
  | zero =>
    exfalso
    simp at hw_sum
  | succ m ih =>
    by_cases hm : m + 1 ≤ Module.finrank ℝ V + 1
    · let z' : Fin (Module.finrank ℝ V + 1) → X := fun j =>
        if h : (j : ℕ) < m + 1 then z ⟨j.val, h⟩ else x₀
      let w' : Fin (Module.finrank ℝ V + 1) → ℝ := fun j =>
        if h : (j : ℕ) < m + 1 then w ⟨j.val, h⟩ else 0
      refine ⟨z', w', ?_, ?_, ?_, ?_⟩
      · intro j
        dsimp only [w']
        split_ifs
        · exact hw_nn _
        · exact le_rfl
      · rw [sum_pad_eq hm w w' (fun i => dif_pos i.isLt) (fun j hj => dif_neg hj), hw_sum]
      · refine sum_pad_eq hm (fun i => w i • C (z i)) (fun j => w' j • C (z' j)) ?_ ?_
        · intro i
          dsimp only [w', z']
          simp [i.isLt]
        · intro j hj
          dsimp only [w']
          simp [hj]
      · refine le_of_eq (sum_pad_eq hm (fun i => w i * c (z i)) (fun j => w' j * c (z' j)) ?_ ?_)
        · intro i
          dsimp only [w', z']
          simp [i.isLt]
        · intro j hj
          dsimp only [w']
          simp [hj]
    · have hm_gt : Module.finrank ℝ V < m := by omega
      obtain ⟨z₁, w₁, h1, h2, h3, h4⟩ := pivot_step hm_gt C c z w hw_nn hw_sum
      obtain ⟨z', w', h1', h2', h3', h4'⟩ := ih z₁ w₁ h1 h2
      exact ⟨z', w', h1', h2', h3'.trans h3, h4'.trans h4⟩

private lemma isCompact_convexHull_range {X : Type} [TopologicalSpace X] [CompactSpace X]
    (x₀ : X) (k : ℕ) (Φ : X → (Fin k → ℝ) × ℝ) (hΦ : Continuous Φ) :
    let E := (Fin k → ℝ) × ℝ
    let Ψ : (Fin (k + 2) → ℝ) × (Fin (k + 2) → X) → E := fun p => ∑ j, p.1 j • Φ (p.2 j)
    convexHull ℝ (Set.range Φ) = Ψ '' (stdSimplex ℝ (Fin (k + 2)) ×ˢ Set.univ) ∧
      IsCompact (convexHull ℝ (Set.range Φ)) := by
  intro E Ψ
  have hfin : Module.finrank ℝ E + 1 = k + 2 := by
    dsimp only [E]
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self]
  let e : Fin (Module.finrank ℝ E + 1) ≃ Fin (k + 2) := finCongr hfin
  have himg : convexHull ℝ (Set.range Φ) = Ψ '' (stdSimplex ℝ (Fin (k + 2)) ×ˢ Set.univ) := by
    ext p
    constructor
    · intro hp
      rw [mem_convexHull_iff_exists_fintype] at hp
      rcases hp with ⟨ι, hfinι, w, y, hw_nn, hw_sum, hy_range, hy_sum⟩
      let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      let z₀ : Fin (Fintype.card ι) → X := fun i => Classical.choose (hy_range (eι i))
      have hz₀ : ∀ i, Φ (z₀ i) = y (eι i) := fun i => Classical.choose_spec (hy_range (eι i))
      let w₀ : Fin (Fintype.card ι) → ℝ := fun i => w (eι i)
      have hw₀_nn : ∀ i, 0 ≤ w₀ i := fun i => hw_nn (eι i)
      have hw₀_sum : ∑ i, w₀ i = 1 := by
        simpa [w₀] using (Fintype.sum_equiv eι w₀ w fun _ => rfl).trans hw_sum
      have hy₀_sum : ∑ i, w₀ i • Φ (z₀ i) = p := by
        have hs : ∑ i, w₀ i • Φ (z₀ i) = ∑ i, w (eι i) • y (eι i) :=
          Finset.sum_congr rfl fun i _ => by rw [hz₀ i]
        rw [hs]
        exact (Fintype.sum_equiv eι (fun i => w (eι i) • y (eι i)) (fun i => w i • y i)
          fun _ => rfl).trans hy_sum
      obtain ⟨z₁, w₁, h1, h2, h3, _⟩ :=
        reduce_to_finrank_succ x₀ Φ (fun _ => 0) z₀ w₀ hw₀_nn hw₀_sum
      let w₂ : Fin (k + 2) → ℝ := fun j => w₁ (e.symm j)
      let z₂ : Fin (k + 2) → X := fun j => z₁ (e.symm j)
      refine ⟨(w₂, z₂), ⟨⟨fun j => h1 (e.symm j), ?_⟩, trivial⟩, ?_⟩
      · exact (Equiv.sum_comp e.symm w₁).trans h2
      · change ∑ j, w₂ j • Φ (z₂ j) = p
        exact (Equiv.sum_comp e.symm (fun i => w₁ i • Φ (z₁ i))).trans (h3.trans hy₀_sum)
    · rintro ⟨⟨w, z⟩, ⟨⟨hw_nn, hw_sum⟩, _⟩, rfl⟩
      rw [mem_convexHull_iff_exists_fintype]
      exact ⟨Fin (k + 2), inferInstance, w, fun j => Φ (z j), hw_nn, hw_sum,
        fun j => ⟨z j, rfl⟩, rfl⟩
  refine ⟨himg, ?_⟩
  rw [himg]
  have hC : Continuous Ψ :=
    continuous_finsetSum _ fun j _ =>
      (continuous_apply j |>.comp continuous_fst).smul (hΦ.comp (continuous_apply j |>.comp continuous_snd))
  exact ((isCompact_stdSimplex ℝ (Fin (k + 2))).prod isCompact_univ).image hC

private lemma moment_mem_convexHull {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (k : ℕ) (f : X → ℝ) (g : Fin k → X → ℝ)
    (hf : Continuous f) (hg : ∀ i : Fin k, Continuous (g i))
    (hK_compact : IsCompact (convexHull ℝ (Set.range (fun x => (fun i => g i x, f x)))))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ((fun i => ∫ x, g i x ∂μ, ∫ x, f x ∂μ) : (Fin k → ℝ) × ℝ) ∈
      convexHull ℝ (Set.range (fun x => (fun i => g i x, f x))) := by
  let Φ : X → (Fin k → ℝ) × ℝ := fun x => (fun i => g i x, f x)
  let K := convexHull ℝ (Set.range Φ)
  let mμ : (Fin k → ℝ) × ℝ := (fun i => ∫ x, g i x ∂μ, ∫ x, f x ∂μ)
  by_contra hm_nmem
  obtain ⟨ℓ, u, hlt, hgt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ (Set.range Φ)) hK_compact.isClosed hm_nmem
  have hdecomp : ∀ p : (Fin k → ℝ) × ℝ,
      p = (∑ i : Fin k, p.1 i • ((Pi.single i (1 : ℝ), (0 : ℝ)) : (Fin k → ℝ) × ℝ)) +
        p.2 • (((0 : Fin k → ℝ), (1 : ℝ)) : (Fin k → ℝ) × ℝ) := by
    intro p
    ext j
    · simp only [Prod.fst_add, Finset.sum_apply, Prod.fst_sum, Pi.add_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · simp [Prod.snd_sum]
  let a : Fin k → ℝ := fun i => ℓ (Pi.single i (1 : ℝ), 0)
  let b : ℝ := ℓ (0, 1)
  have hℓ_formula : ∀ p : (Fin k → ℝ) × ℝ, ℓ p = (∑ i : Fin k, p.1 i * a i) + p.2 * b := by
    intro p
    conv_lhs => rw [hdecomp p]
    rw [map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hint_g : ∀ i : Fin k, Integrable (g i) μ := fun i =>
    (hg i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (g i))
  have hint_f : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hint_ℓΦ : Integrable (fun x => ℓ (Φ x)) μ := by
    have hΦ_cont : Continuous Φ := (continuous_pi hg).prodMk hf
    exact (ℓ.continuous.comp hΦ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ i : Fin k, Integrable (fun x => g i x * a i) μ := fun i =>
    (hint_g i).mul_const (a i)
  have hint_sum : Integrable (fun x => ∑ i : Fin k, g i x * a i) μ :=
    (continuous_finsetSum _ fun i _ => (hg i).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_fb : Integrable (fun x => f x * b) μ := hint_f.mul_const b
  have hℓ_int : ∫ x, ℓ (Φ x) ∂μ = ℓ mμ := by
    have hfun : (fun x => ℓ (Φ x)) = fun x => (∑ i : Fin k, g i x * a i) + f x * b := by
      ext x
      exact hℓ_formula (Φ x)
    rw [hfun, integral_add hint_sum hint_fb, integral_finsetSum _ fun i _ => hint_term i]
    have hconst_g : ∑ i : Fin k, ∫ x, g i x * a i ∂μ = ∑ i : Fin k, (∫ x, g i x ∂μ) * a i := by
      refine Finset.sum_congr rfl fun i _ => integral_mul_const (a i) (g i)
    rw [hconst_g, integral_mul_const b f]
    exact (hℓ_formula mμ).symm
  have hle_pt : (fun _ : X => u) ≤ fun x => ℓ (Φ x) := fun x =>
    (hgt (Φ x) (subset_convexHull ℝ (Set.range Φ) ⟨x, rfl⟩)).le
  have hmono := integral_mono (integrable_const u) hint_ℓΦ hle_pt
  rw [integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
    ENNReal.toReal_one, one_smul, hℓ_int] at hmono
  linarith

end OMA.Proof_mo_221017

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_221017.main := by
  intro X _ _ _ _ k f g hf hg ⟨μ₀, hμ₀_prob, hμ₀_g⟩
  have hnonempty : Nonempty X := by
    by_contra hempty
    have hem : IsEmpty X := not_nonempty_iff.mp hempty
    have h0 : μ₀ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hem]
    have h1 : μ₀ Set.univ = 1 := @IsProbabilityMeasure.measure_univ _ _ μ₀ hμ₀_prob
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨x₀⟩ := hnonempty
  let Φ : X → (Fin k → ℝ) × ℝ := fun x => (fun i => g i x, f x)
  have hΦ : Continuous Φ := (continuous_pi hg).prodMk hf
  obtain ⟨hK_img, hK_compact⟩ :=
    OMA.Proof_mo_221017.isCompact_convexHull_range x₀ k Φ hΦ
  let K := convexHull ℝ (Set.range Φ)
  let H : Set ((Fin k → ℝ) × ℝ) := {p | ∀ i : Fin k, p.1 i ≤ 0}
  have hH_closed : IsClosed H := by
    have : H = ⋂ i : Fin k, {p : (Fin k → ℝ) × ℝ | p.1 i ≤ 0} := by
      ext p; simp [H]
    rw [this]
    refine isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const
  let F := K ∩ H
  have hF_compact : IsCompact F := hK_compact.inter_right hH_closed
  have hm₀_mem : ((fun i => ∫ x, g i x ∂μ₀, ∫ x, f x ∂μ₀) : (Fin k → ℝ) × ℝ) ∈ F := by
    refine ⟨?_, hμ₀_g⟩
    exact @OMA.Proof_mo_221017.moment_mem_convexHull X _ _ _ _ k f g hf hg hK_compact μ₀ hμ₀_prob
  have hF_nonempty : F.Nonempty := ⟨_, hm₀_mem⟩
  obtain ⟨pstar, hpstar_mem, hpstar_min⟩ :=
    hF_compact.exists_isMinOn hF_nonempty continuous_snd.continuousOn
  have hpstar_K : pstar ∈ K := hpstar_mem.1
  have hpstar_H : ∀ i : Fin k, pstar.1 i ≤ 0 := hpstar_mem.2
  dsimp only [K] at hpstar_K
  rw [hK_img] at hpstar_K
  rcases hpstar_K with ⟨⟨w, z⟩, ⟨⟨hw_nn, hw_sum⟩, _⟩, hpstar_eq⟩
  have hfin_k : Module.finrank ℝ (Fin k → ℝ) < k + 1 := by
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨z', w', hw'_nn, hw'_sum, hC_eq, hc_le⟩ :=
    OMA.Proof_mo_221017.pivot_step hfin_k (fun x => fun i => g i x) f z w hw_nn hw_sum
  refine ⟨z', w', hw'_nn, hw'_sum, ?_, ?_⟩
  · intro i
    have hgi : (∑ j, w' j • (fun r => g r (z' j))) i = (∑ j, w j • (fun r => g r (z j))) i :=
      congrArg (fun v => v i) hC_eq
    have hp1 : (∑ j, w j • (fun r => g r (z j))) i = pstar.1 i := by
      have := congrArg (fun p : (Fin k → ℝ) × ℝ => p.1 i) hpstar_eq
      simpa [Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hgi' : ∑ j, w' j * g i (z' j) = ∑ j, w j * g i (z j) := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hgi
    have hp1' : ∑ j, w j * g i (z j) = pstar.1 i := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp1
    rw [hgi', hp1']
    exact hpstar_H i
  · intro μ ⟨hμ_prob, hμ_g⟩
    have hm_mem : ((fun i => ∫ x, g i x ∂μ, ∫ x, f x ∂μ) : (Fin k → ℝ) × ℝ) ∈ F := by
      refine ⟨?_, hμ_g⟩
      exact @OMA.Proof_mo_221017.moment_mem_convexHull X _ _ _ _ k f g hf hg hK_compact μ hμ_prob
    have hmin_le : pstar.2 ≤ ∫ x, f x ∂μ := hpstar_min hm_mem
    have hp2 : ∑ j, w j * f (z j) = pstar.2 := by
      have := congrArg Prod.snd hpstar_eq
      simpa [Prod.snd_sum, smul_eq_mul] using this
    exact hc_le.trans (hp2 ▸ hmin_le)
