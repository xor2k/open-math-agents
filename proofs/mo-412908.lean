import OMAStatements.S_mo_412908
import Mathlib

open Matrix MeasureTheory Set OMA.S_mo_412908

private theorem odd_not_allInvertible {n : ℕ} (hn : Odd n)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ¬ AllInvertible A B := by
  intro h
  -- The coefficient path joins (-1, 0) to (1, 0) through (0, 1).
  let f (t : ℝ) := (t • A + (1 - |t|) • B).det
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hleft : f (-1) = -A.det := by
    simp [f, Matrix.det_neg, hn.neg_one_pow]
  have hright : f 1 = A.det := by simp [f]
  have hz : (0 : ℝ) ∈ uIcc (f (-1)) (f 1) := by
    rw [hleft, hright]
    rcases le_total 0 A.det with ha | ha
    · exact mem_uIcc_of_le (by linarith) ha
    · exact mem_uIcc_of_ge ha (by linarith)
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hf.continuousOn hz
  apply h t (1 - |t|) _ ht
  intro he
  have ht0 : t = 0 := congrArg Prod.fst he
  have ht1 : 1 - |t| = 0 := congrArg Prod.snd he
  simp [ht0] at ht1

private theorem even_allInvertible {n : ℕ} (hn : Even n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, AllInvertible A B := by
  obtain ⟨m, hm⟩ := hn
  have hn' : 2 * m = n := by omega
  let e : Fin n ≃ Fin 2 × Fin m := (finCongr hn'.symm).trans finProdFinEquiv.symm
  -- Each pair of blocks gives determinant a² + b².
  let I : Fin m → Matrix (Fin 2) (Fin 2) ℝ := fun _ => !![1, 0; 0, 1]
  let J : Fin m → Matrix (Fin 2) (Fin 2) ℝ := fun _ => !![0, -1; 1, 0]
  refine ⟨(blockDiagonal I).submatrix e e, (blockDiagonal J).submatrix e e, ?_⟩
  intro a b hab
  change ((a • blockDiagonal I + b • blockDiagonal J).submatrix e e).det ≠ 0
  rw [det_submatrix_equiv_self, ← blockDiagonal_smul, ← blockDiagonal_smul,
    ← blockDiagonal_add, det_blockDiagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hab' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hab (Prod.ext h.1 h.2)
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab' with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  simpa [det_fin_two, I, J, pow_two] using hpos.ne'

private theorem open_allInvertible (n : ℕ) :
    IsOpen {p : Fin 2 → Fin n → Fin n → ℝ |
      AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))} := by
  -- Homogeneity lets us test singularity on a compact sphere of coefficients.
  let K := Metric.sphere (0 : ℝ × ℝ) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (q : (Fin 2 → Fin n → Fin n → ℝ) × K) :=
    ((q.2 : ℝ × ℝ).1 • Matrix.of (q.1 0) + (q.2 : ℝ × ℝ).2 • Matrix.of (q.1 1)).det
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hc : IsClosed (Prod.fst '' {q | f q = 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq hf continuous_const)
  convert hc.isOpen_compl using 1
  ext p
  change AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1)) ↔
    p ∉ Prod.fst '' {q | f q = 0}
  constructor
  · intro h hp
    obtain ⟨⟨_, ⟨⟨a, b⟩, huv⟩⟩, hz, rfl⟩ := hp
    have hab : (a, b) ≠ (0, 0) := by
      intro he
      change (a, b) ∈ Metric.sphere (0 : ℝ × ℝ) 1 at huv
      simp [he] at huv
    exact h a b hab hz
  · intro h a b hab hz
    let u : ℝ × ℝ := (a, b)
    have hu : u ≠ 0 := hab
    let c : ℝ := ‖u‖⁻¹
    have hK : c • u ∈ K := by
      have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      change c • u ∈ Metric.sphere (0 : ℝ × ℝ) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    apply h
    refine ⟨(p, ⟨c • u, hK⟩), ?_, rfl⟩
    change ((c * a) • Matrix.of (p 0) + (c * b) • Matrix.of (p 1)).det = 0
    rw [mul_smul, mul_smul, ← smul_add, det_smul, hz, mul_zero]

private theorem not_allInvertible_of_signs {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : 0 < A.det) (hB : B.det < 0) : ¬ AllInvertible A B := by
  let f (t : ℝ) := ((1 - t) • A + t • B).det
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hz : (0 : ℝ) ∈ Icc (f 1) (f 0) := by
    exact ⟨by simpa [f] using hB.le, by simpa [f] using hA.le⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf.continuousOn hz
  intro h
  apply h (1 - t) t _ ht
  intro he
  have ht0 : t = 0 := congrArg Prod.snd he
  have ht1 : 1 - t = 0 := congrArg Prod.fst he
  linarith

private theorem volume_pos_of_open {n : ℕ} {s : Set (Fin 2 → Fin n → Fin n → ℝ)}
    (hs : IsOpen s) (hne : s.Nonempty) : 0 < volume s := by
  have : (volume : Measure (Fin n → Fin n → ℝ)).IsOpenPosMeasure := inferInstance
  exact hs.measure_pos volume hne

private theorem positive_volume_singular (n : ℕ) (hn : 1 ≤ n) :
    0 < volume {p : Fin 2 → Fin n → Fin n → ℝ |
      ¬ AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))} := by
  -- Opposite determinant signs define an open set of pairs with a singular combination.
  let s : Set (Fin 2 → Fin n → Fin n → ℝ) :=
    {p | 0 < (Matrix.of (p 0)).det ∧ (Matrix.of (p 1)).det < 0}
  have hd (i : Fin 2) :
      Continuous (fun p : Fin 2 → Fin n → Fin n → ℝ => (Matrix.of (p i)).det) := by
    fun_prop
  have hs : IsOpen s :=
    (isOpen_lt continuous_const (hd 0)).inter (isOpen_lt (hd 1) continuous_const)
  have hne : s.Nonempty := by
    cases n with
    | zero => omega
    | succ k =>
      let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := 1
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        diagonal (fun i => if i = 0 then -1 else 1)
      refine ⟨![A, B], ?_⟩
      change 0 < A.det ∧ B.det < 0
      constructor
      · simp [A]
      · simp [B]
  exact (volume_pos_of_open hs hne).trans_le
    (measure_mono fun _ hp => not_allInvertible_of_signs hp.1 hp.2)

theorem OMA.solution : type_of% @OMA.S_mo_412908.main := by
  refine ⟨fun n => ⟨?_, even_allInvertible⟩, ?_, positive_volume_singular⟩
  · rintro ⟨A, B, h⟩
    by_contra he
    exact odd_not_allInvertible (Nat.not_even_iff_odd.mp he) A B h
  · intro n hn
    obtain ⟨A, B, h⟩ := even_allInvertible hn
    exact volume_pos_of_open (open_allInvertible n) ⟨![A, B], h⟩
