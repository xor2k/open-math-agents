import OMAStatements.S_mo_302657

namespace OMA.S_mo_302657.Sol

open Matrix

private lemma positive_admitsChart {m n : ℕ} (Z : Lifts m n) (hZ : Positive Z) :
    AdmitsChart Z := by
  rcases hZ with ⟨hmn, hpos⟩
  let j (i : Fin n) (k : Fin m) : Fin n :=
    if h : k.1 < i.1 then ⟨k.1, lt_trans h i.2⟩
    else ⟨n - m + k.1, by omega⟩
  have hj_strict (i : Fin n) : StrictMono (j i) := by
    intro k₁ k₂ hk
    dsimp [j]
    split_ifs with h₁ h₂ h₂
    · exact hk
    · change k₁.1 < n - m + k₂.1
      omega
    · omega
    · change n - m + k₁.1 < n - m + k₂.1
      omega
  let a (i : Fin n) : Fin (m + 1) := ⟨min i.1 m, by omega⟩
  have hj_lt_iff (i r : Fin n) (hr : r ∉ Set.range (j i)) (k : Fin m) :
      (k.1 < (a i).1 → j i k < r) ∧ ((a i).1 ≤ k.1 → r < j i k) := by
    dsimp [a, j]
    constructor
    · intro hk
      have hki : k.1 < i.1 := lt_of_lt_of_le hk (min_le_left _ _)
      rw [dif_pos hki]
      by_contra hle
      have hri : r.1 ≤ k.1 := not_lt.mp hle
      apply hr
      have hri' : r.1 < i.1 := lt_of_le_of_lt hri hki
      refine ⟨⟨r.1, lt_of_le_of_lt hri k.2⟩, Fin.ext ?_⟩
      simp [j, hri']
    · intro hk
      have hki : ¬ k.1 < i.1 := by omega
      rw [dif_neg hki]
      by_contra hle
      have hir : n - m + k.1 ≤ r.1 := not_lt.mp hle
      have hnm : n - m ≤ r.1 := by omega
      apply hr
      have hri' : ¬ (r.1 - (n - m) < i.1) := by omega
      refine ⟨⟨r.1 - (n - m), by omega⟩, Fin.ext ?_⟩
      simp [j, hri']
      omega
  have hi_not_mem (i : Fin n) : i ∉ Set.range (j i) := by
    rintro ⟨k, hk⟩
    dsimp [j] at hk
    split_ifs at hk with h
    · have : k.1 = i.1 := congrArg Fin.val hk
      omega
    · have : n - m + k.1 = i.1 := congrArg Fin.val hk
      omega
  let rows (i : Fin n) (v : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (a i).insertNth (α := fun _ => Fin (m + 1) → ℝ) v (fun k => Z (j i k))
  let f_i (i : Fin n) : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ((rows i 0).updateRow (a i) v).det
      map_add' := fun u v => Matrix.det_updateRow_add (rows i 0) (a i) u v
      map_smul' := fun c u => Matrix.det_updateRow_smul (rows i 0) (a i) c u }
  have hf_eq (i : Fin n) (v : Fin (m + 1) → ℝ) :
      f_i i v = (rows i v).det := by
    dsimp [f_i]
    congr 1
    ext t l
    by_cases ht : t = a i
    · subst t
      rw [Matrix.updateRow_self]
      simp [rows]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht
      rw [Matrix.updateRow_ne ht]
      simp [rows]
  have hf_pos (i r : Fin n) (hr : r ∉ Set.range (j i)) : 0 < f_i i (Z r) := by
    rw [hf_eq]
    have hstrict : StrictMono ((a i).insertNth r (j i)) := by
      rw [Fin.strictMono_insertNth_iff]
      exact ⟨hj_strict i, fun k hlt => (hj_lt_iff i r hr k).1 hlt,
        fun k hle => (hj_lt_iff i r hr k).2 hle⟩
    let e : Fin (m + 1) ↪o Fin n := OrderEmbedding.ofStrictMono _ hstrict
    have heq : rows i (Z r) = Z.submatrix e id := by
      ext t l
      by_cases ht : t = a i
      · subst t
        simp [rows, e]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht
        simp [rows, e]
    rw [heq]
    exact hpos e
  have hf_nonneg (i r : Fin n) : 0 ≤ f_i i (Z r) := by
    by_cases hr : r ∈ Set.range (j i)
    · rcases hr with ⟨k, rfl⟩
      rw [hf_eq]
      have hzero : (rows i (Z (j i k))).det = 0 := by
        apply Matrix.det_zero_of_row_eq (Fin.ne_succAbove (a i) k)
        simp [rows]
      exact le_of_eq hzero.symm
    · exact le_of_lt (hf_pos i r hr)
  refine ⟨∑ i : Fin n, f_i i, fun r => ?_⟩
  rw [LinearMap.sum_apply]
  exact lt_of_lt_of_le (hf_pos r r (hi_not_mem r))
    (Finset.single_le_sum (fun i _ => hf_nonneg i r) (Finset.mem_univ r))

private lemma cyclic_convexProjective {m n : ℕ} (Z : Lifts m n) (hZ : Cyclic Z) :
    ConvexProjective Z := by
  rcases hZ with ⟨hvert, order, scale, hscale, hpos⟩
  refine ⟨hvert, ?_⟩
  obtain ⟨f, hf⟩ := positive_admitsChart (fun i => scale i • Z (order i)) hpos
  refine ⟨f, fun j => ?_⟩
  have hj := hf (order.symm j)
  rw [map_smul, smul_eq_mul, Equiv.apply_symm_apply] at hj
  exact pos_of_mul_pos_right hj (le_of_lt (hscale (order.symm j)))

private def pyramid : Lifts 3 5 :=
  ![ ![1, 0, 0, 0],
     ![1, 1, 0, 0],
     ![1, 0, 1, 0],
     ![1, 1, 1, 0],
     ![1, 0, 0, 1] ]

private lemma pyramid_vertexLifts : VertexLifts pyramid := by
  intro i c hc hci hsum
  have h0 := congr_fun hsum 0
  have h1 := congr_fun hsum 1
  have h2 := congr_fun hsum 2
  have h3 := congr_fun hsum 3
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five] at h0 h1 h2 h3
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  fin_cases i <;>
    simp [pyramid, Fin.isValue] at hci h0 h1 h2 h3 <;>
    linarith

private lemma pyramid_admitsChart : AdmitsChart pyramid := by
  refine ⟨LinearMap.proj 0, fun i => ?_⟩
  fin_cases i <;> simp [pyramid]

private lemma pyramid_nondegenerate :
    ∃ e : Fin 4 ↪o Fin 5, (pyramid.submatrix e id).det ≠ 0 := by
  let e := Fin.succAboveOrderEmb (3 : Fin 5)
  let A := pyramid.submatrix e id
  have hA : A.IsLowerTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  have hdiag (i : Fin 4) : A i i = 1 := by
    fin_cases i <;> rfl
  refine ⟨e, ?_⟩
  change A.det ≠ 0
  rw [Matrix.det_of_isLowerTriangular A hA]
  simp [hdiag]

private lemma pyramid_not_cyclic : ¬ Cyclic pyramid := by
  rintro ⟨_, order, scale, _, _, hpos⟩
  let e : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb (order.symm 4)
  let W : Lifts 3 5 := fun i => scale i • pyramid (order i)
  have hlt : 0 < (W.submatrix e id).det := hpos e
  have hcol (k : Fin 4) : (W.submatrix e id) k 3 = 0 := by
    have hne : order (e k) ≠ 4 := by
      intro heq
      exact Fin.succAbove_ne (order.symm 4) k (order.eq_symm_apply.mpr heq)
    have hp : pyramid (order (e k)) 3 = 0 := by
      generalize order (e k) = i at hne ⊢
      fin_cases i <;> simp_all [pyramid]
    change scale (e k) * pyramid (order (e k)) 3 = 0
    rw [hp, mul_zero]
  rw [Matrix.det_eq_zero_of_column_eq_zero 3 hcol] at hlt
  exact (lt_irrefl 0) hlt

end OMA.S_mo_302657.Sol

theorem OMA.solution : type_of% @OMA.S_mo_302657.main :=
  ⟨OMA.S_mo_302657.Sol.positive_admitsChart,
   OMA.S_mo_302657.Sol.cyclic_convexProjective,
   ⟨OMA.S_mo_302657.Sol.pyramid,
    ⟨OMA.S_mo_302657.Sol.pyramid_vertexLifts, OMA.S_mo_302657.Sol.pyramid_admitsChart⟩,
    OMA.S_mo_302657.Sol.pyramid_nondegenerate,
    OMA.S_mo_302657.Sol.pyramid_not_cyclic⟩⟩
