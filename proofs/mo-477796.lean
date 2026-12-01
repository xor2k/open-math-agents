import OMAStatements.S_mo_477796

open scoped BigOperators Matrix
open OMA.S_mo_477796

namespace SpinTrace

variable {c : Fin 7 → SpinMatrix}

/- Moving one generator past a word contributes one minus sign for each different
generator. Counting equal generators twice gives the same parity. -/
private lemma word_comm
    (ha : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (i : Fin 7) (l : List (Fin 7)) :
    word c l * c i = (-1 : ℂ) ^ (l.length + l.count i) • (c i * word c l) := by
  induction l with
  | nil => simp [word]
  | cons j l ih =>
    rw [word, mul_assoc, ih, Matrix.mul_smul, ← mul_assoc]
    by_cases h : j = i
    · subst j
      have he : (i :: l).length + (i :: l).count i = l.length + l.count i + 2 := by
        simp
        omega
      simp only [he, pow_add, show (-1 : ℂ)^2 = 1 by norm_num, mul_one, mul_assoc]
    · have he : (j :: l).length + (j :: l).count i = l.length + l.count i + 1 := by
        simp [h]
        omega
      rw [he, pow_succ, ha j i h, neg_mul, mul_assoc]
      simp

private lemma word_adjoint
    (hh : ∀ i, (c i)ᴴ = -(c i))
    (ha : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (l : List (Fin 7)) (hl : l.Nodup) :
    (word c l)ᴴ = (-1 : ℂ) ^ ((l.length + 1).choose 2) • word c l := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hc : l.count i = 0 := List.count_eq_zero.mpr hi
    have he : ((i :: l).length + 1).choose 2 =
        (l.length + 1).choose 2 + l.length + 1 := by
      simp only [List.length_cons, Nat.choose_succ_succ' (l.length + 1) 1, Nat.choose_one_right]
      change l.length + 1 + (l.length + 1).choose 2 = _
      omega
    rw [word, Matrix.conjTranspose_mul, hh, ih hl, mul_neg, Matrix.smul_mul,
      word_comm ha, hc, add_zero, smul_smul]
    simp only [he, pow_add, pow_one, mul_neg, mul_one, neg_smul]

private lemma word_unit
    (hs : ∀ i, c i * c i = -1)
    (hh : ∀ i, (c i)ᴴ = -(c i))
    (l : List (Fin 7)) : (word c l)ᴴ * word c l = 1 := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    rw [word, Matrix.conjTranspose_mul, hh, mul_assoc, ← mul_assoc (-(c i)), neg_mul,
      hs, neg_neg, one_mul, ih]

private lemma spin_adjoint
    (hh : ∀ i, (c i)ᴴ = -(c i))
    (ha : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (s : EvenSets) : (spinWord c s)ᴴ = spinWord c s := by
  have hb : s.val.card ≤ 7 := by simpa using s.val.card_le_univ
  obtain ⟨k, he⟩ := s.property
  change s.val.card = k + k at he
  have hk : s.val.card = 0 ∨ s.val.card = 2 ∨ s.val.card = 4 ∨ s.val.card = 6 := by
    omega
  rw [spinWord, Matrix.conjTranspose_smul, word_adjoint hh ha _ (Finset.sort_nodup _ _),
    Finset.length_sort, smul_smul]
  congr 1
  rcases hk with hk | hk | hk | hk <;> rw [hk] <;>
    norm_num [phase, Complex.star_def, Complex.conj_I, Nat.choose]

private lemma spin_unit
    (hs : ∀ i, c i * c i = -1)
    (hh : ∀ i, (c i)ᴴ = -(c i))
    (s : EvenSets) : (spinWord c s)ᴴ * spinWord c s = 1 := by
  simp only [spinWord, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    word_unit hs hh, smul_smul]
  have hphase (n : ℕ) : phase n * star (phase n) = 1 := by
    unfold phase
    split <;> simp [Complex.I_mul_I]
  rw [hphase, one_smul]

private lemma spin_comm
    (ha : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (i : Fin 7) (s : EvenSets) :
    spinWord c s * c i = (if i ∈ s.val then (-1 : ℂ) else 1) • (c i * spinWord c s) := by
  rw [spinWord, Matrix.smul_mul, word_comm ha, Matrix.mul_smul, smul_comm (phase s.val.card)]
  congr 1
  rw [Finset.length_sort, pow_add, s.property.neg_one_pow, one_mul]
  by_cases hi : i ∈ s.val
  · rw [List.count_eq_one_of_mem (Finset.sort_nodup _ _) ((Finset.mem_sort (· ≤ ·)).mpr hi), if_pos hi, pow_one]
  · have hc : (s.val.sort (· ≤ ·)).count i = 0 := by
      exact List.count_eq_zero.mpr (fun h => hi ((Finset.mem_sort (· ≤ ·)).mp h))
    rw [hc, if_neg hi, pow_zero]

/- Trace invariance under unitary conjugation, adapted from `trace_conj`
in mo-334087.lean. -/
private lemma trace_conj (U : unitary SpinMatrix) (M : SpinMatrix) :
    (Unitary.conjStarAlgAut ℂ SpinMatrix U M).trace = M.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/- A generator indexed by the symmetric difference changes the sign of the
product under conjugation, so cyclicity forces its trace to vanish. -/
private lemma spin_orthogonal
    (hs : ∀ i, c i * c i = -1)
    (hh : ∀ i, (c i)ᴴ = -(c i))
    (ha : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (s t : EvenSets) :
    Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0 := by
  by_cases hst : s = t
  · subst t
    simp [spin_unit hs hh]
  · obtain ⟨i, hi⟩ : ∃ i : Fin 7, ¬ (i ∈ s.val ↔ i ∈ t.val) := by
      by_contra! h
      exact hst (Subtype.ext (Finset.ext h))
    rw [if_neg hst, spin_adjoint hh ha]
    let M := spinWord c s * spinWord c t
    have hanti : M * c i = -(c i * M) := by
      dsimp only [M]
      rw [mul_assoc, spin_comm ha i t, Matrix.mul_smul, ← mul_assoc, spin_comm ha i s,
        Matrix.smul_mul, smul_smul, mul_assoc]
      by_cases his : i ∈ s.val <;> by_cases hit : i ∈ t.val <;> simp [his, hit] at hi ⊢
    let U : unitary SpinMatrix := ⟨c i, Unitary.mem_iff.mpr (by
      change (c i)ᴴ * c i = 1 ∧ c i * (c i)ᴴ = 1
      rw [hh, neg_mul, mul_neg, hs, neg_neg]
      exact ⟨rfl, rfl⟩)⟩
    apply CharZero.eq_neg_self_iff.mp
    calc
      M.trace = (Unitary.conjStarAlgAut ℂ SpinMatrix U M).trace := (trace_conj U M).symm
      _ = -M.trace := by
        rw [Unitary.conjStarAlgAut_apply]
        change (c i * M * (c i)ᴴ).trace = _
        rw [hh, mul_neg, ← neg_mul, ← hanti, mul_assoc, hs, mul_neg, mul_one, Matrix.trace_neg]

private lemma coordinate_sum
    (ho : ∀ s t : EvenSets,
      Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0)
    (a : EvenSets → ℂ) :
    spinCoord c (∑ t, a t • spinWord c t) = a := by
  funext s
  simp only [spinCoord, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    ho, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [Ne.symm hts]
  · simp

/- The even degrees contribute 1, 21, 35, and 7 subsets. -/
private lemma evenSets_card : Fintype.card EvenSets = 64 := by
  decide

private lemma spin_spans
    (ho : ∀ s t : EvenSets,
      Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0)
    (A : SpinMatrix) : ∃ a : EvenSets → ℂ, A = ∑ s, a s • spinWord c s := by
  have hli : LinearIndependent ℂ (spinWord c) := Fintype.linearIndependent_iff.mpr (by
    intro a ha s
    have h := congrFun (coordinate_sum ho a) s
    rw [ha] at h
    simpa [spinCoord] using h.symm)
  have hc : Fintype.card EvenSets = Module.finrank ℂ SpinMatrix := by
    rw [evenSets_card, Module.finrank_matrix]
    simp
  let b := basisOfLinearIndependentOfCardEqFinrank' (spinWord c) hli hc
  have hb : ⇑b = spinWord c := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ⟨b.repr A, ?_⟩
  simpa only [hb] using (b.sum_repr A).symm

private lemma coordinate_real
    (hadj : ∀ s : EvenSets, (spinWord c s)ᴴ = spinWord c s)
    (A : SpinMatrix) (hA : Aᴴ = A) (s : EvenSets) : (spinCoord c A s).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have ht : star (Matrix.trace (spinWord c s * A)) = Matrix.trace (spinWord c s * A) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hadj, Matrix.trace_mul_comm]
  simp only [spinCoord, hadj, map_div₀, Complex.conj_ofNat, ← Complex.star_def, ht]

private lemma coordinate_empty (A : SpinMatrix) :
    spinCoord c A emptySet = Matrix.trace A / 8 := by
  simp [spinCoord, spinWord, emptySet, phase, word]

end SpinTrace

theorem OMA.solution : type_of% @OMA.S_mo_477796.main := by
  intro c hs hh ha
  have hadj := SpinTrace.spin_adjoint hh ha
  have ho := SpinTrace.spin_orthogonal hs hh ha
  have hcoeff := SpinTrace.coordinate_sum ho
  have hexpand (A : SpinMatrix) : A = ∑ s, spinCoord c A s • spinWord c s := by
    obtain ⟨a, hA⟩ := SpinTrace.spin_spans ho A
    have he : spinCoord c A = a := hA ▸ hcoeff a
    rwa [he]
  refine ⟨hadj, ho, hexpand, ?_, SpinTrace.coordinate_real hadj, SpinTrace.coordinate_empty⟩
  intro A a
  constructor
  · intro h
    exact (h ▸ hcoeff a).symm
  · rintro rfl
    exact hexpand A
