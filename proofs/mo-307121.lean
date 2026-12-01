import OMAStatements.S_mo_307121

/-!
The arrangement argument in Agarwal, Flato, and Halperin, *Polygon decomposition for
efficient construction of Minkowski sums*, §2, starts by taking the union of the
pairwise sums. Each corner of this union lies at a crossing of two of the lines
that bound the defining half-planes.
-/

open OMA.S_mo_307121 Set
open scoped Pointwise

private theorem continuous_lineValue (a b : ℝ) : Continuous (lineValue a b) := by
  unfold lineValue
  fun_prop

private theorem frontier_union_halfPlanes {ι κ : Type*} [Finite ι] [Finite κ]
    (a b c : ι × κ → ℝ) :
    frontier (⋃ i : ι, ⋂ k : κ, halfPlane (a (i, k)) (b (i, k)) (c (i, k))) ⊆
      ⋃ t : ι × κ, {x | lineValue (a t) (b t) x = c t} := by
  let pieces : ι → Set Plane :=
    fun i => ⋂ k : κ, halfPlane (a (i, k)) (b (i, k)) (c (i, k))
  change frontier (⋃ i, pieces i) ⊆ _
  have hclosed : IsClosed (⋃ i, pieces i) :=
    isClosed_iUnion_of_finite fun i => isClosed_iInter fun k =>
      isClosed_le (continuous_lineValue _ _) continuous_const
  intro x hx
  rw [hclosed.frontier_eq] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
  by_contra hline
  apply hx.2
  let U : Set Plane := ⋂ k : κ, {y | lineValue (a (i, k)) (b (i, k)) y < c (i, k)}
  refine mem_interior.mpr ⟨U, ?_, ?_, ?_⟩
  · intro y hy
    refine mem_iUnion.mpr ⟨i, mem_iInter.mpr fun k => ?_⟩
    exact (show lineValue (a (i, k)) (b (i, k)) y < c (i, k) from mem_iInter.mp hy k).le
  · exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_lineValue _ _) continuous_const
  · refine mem_iInter.mpr fun k => ?_
    change lineValue (a (i, k)) (b (i, k)) x < c (i, k)
    exact lt_of_le_of_ne (mem_iInter.mp hi k) fun he => hline (mem_iUnion.mpr ⟨(i, k), he⟩)

private theorem lineValue_eq_of_det_zero {a b d e : ℝ} (hn : d ≠ 0 ∨ e ≠ 0)
    (hdet : a * e - d * b = 0) {x y : Plane}
    (h : lineValue d e y = lineValue d e x) : lineValue a b y = lineValue a b x := by
  unfold lineValue at h ⊢
  rcases hn with hd | he
  · apply mul_left_cancel₀ hd
    linear_combination a * h - (y.2 - x.2) * hdet
  · apply mul_left_cancel₀ he
    linear_combination b * h + (y.1 - x.1) * hdet

private theorem corners_le {ι : Type*} [Fintype ι] (S : Set Plane) (a b c : ι → ℝ)
    (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hfront : frontier S ⊆ ⋃ i, {x | lineValue (a i) (b i) x = c i}) :
    (corners S).Finite ∧ (corners S).ncard ≤ (Fintype.card ι) ^ 2 := by
  let L : ι → Set Plane := fun i => {x | lineValue (a i) (b i) x = c i}
  let crossings : ι × ι → Set Plane := fun (i, j) =>
    {x | a i * b j - a j * b i ≠ 0 ∧ x ∈ L i ∧ x ∈ L j}
  change frontier S ⊆ ⋃ i, L i at hfront
  have hsub : corners S ⊆ ⋃ p, crossings p := by
    rintro x ⟨hx, hcorner⟩
    by_contra hcross
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hfront hx)
    -- This neighborhood avoids every line that does not contain x.
    let U : Set Plane := ⋂ j : {j // x ∉ L j}, (L j.val)ᶜ
    have hU : IsOpen U := isOpen_iInter_of_finite fun j =>
      (isClosed_eq (continuous_lineValue (a j.val) (b j.val)) continuous_const).isOpen_compl
    have hxU : x ∈ U := mem_iInter.mpr fun j => j.property
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    apply hcorner
    refine ⟨a i, b i, hn i, r, hr, ?_⟩
    intro y hy hyr
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hfront hy)
    have hxj : x ∈ L j := by
      by_contra hxj
      have hyU : y ∈ U := hball hyr
      exact (mem_iInter.mp hyU ⟨j, hxj⟩) hj
    have hdet : a i * b j - a j * b i = 0 := by
      by_contra hdet
      exact hcross (mem_iUnion.mpr ⟨(i, j), hdet, hi, hxj⟩)
    exact lineValue_eq_of_det_zero (hn j) hdet (Eq.trans hj (Eq.symm hxj))
  have hpair : ∀ p : ι × ι, (crossings p).Subsingleton := by
    rintro ⟨i, j⟩ x ⟨hdet, hxi, hxj⟩ y ⟨-, hyi, hyj⟩
    have hi : lineValue (a i) (b i) x = lineValue (a i) (b i) y := Eq.trans hxi (Eq.symm hyi)
    have hj : lineValue (a j) (b j) x = lineValue (a j) (b j) y := Eq.trans hxj (Eq.symm hyj)
    unfold lineValue at hi hj
    apply Prod.ext
    · apply mul_left_cancel₀ hdet
      linear_combination b j * hi - b i * hj
    · apply mul_left_cancel₀ hdet
      linear_combination a i * hj - a j * hi
  have hfinite : (⋃ p, crossings p).Finite := finite_iUnion fun p => (hpair p).finite
  refine ⟨hfinite.subset hsub, ?_⟩
  calc
    (corners S).ncard ≤ (⋃ p, crossings p).ncard := ncard_le_ncard hsub hfinite
    _ ≤ ∑ p, (crossings p).ncard := ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _p : ι × ι, 1 := Finset.sum_le_sum fun p _ =>
      (ncard_le_one (hpair p).finite).mpr fun _ hx _ hy => hpair p hx hy
    _ = (Fintype.card ι) ^ 2 := by simp [pow_two, Fintype.card_prod]

theorem OMA.solution : type_of% @OMA.S_mo_307121.main := by
  intro m n P Q a b c hn hpieces
  have hS : (⋃ i, P i) + (⋃ j, Q j) =
      ⋃ p : Fin m × Fin n, ⋂ k : Fin 9, halfPlane (a (p, k)) (b (p, k)) (c (p, k)) := by
    rw [iUnion_add, iUnion_prod']
    simp only [add_iUnion, hpieces]
  have hfront : frontier ((⋃ i, P i) + (⋃ j, Q j)) ⊆
      ⋃ i, {x | lineValue (a i) (b i) x = c i} := by
    rw [hS]
    exact frontier_union_halfPlanes a b c
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (m * n) 9, Nat.mul_assoc] using
    corners_le ((⋃ i, P i) + (⋃ j, Q j)) a b c hn hfront
