import OMAStatements.S_arxiv_2303_02037

open scoped BigOperators
open MvPolynomial

namespace OMA.S_arxiv_2303_02037

variable {k : Type} [CommRing k] {n : ℕ}

private abbrev Poly (k : Type) [CommRing k] (n : ℕ) := MvPolynomial (Fin n) k

private noncomputable def factor : Option (Fin n) → Poly k n
  | none => 1
  | some i => X i

/-- At each successive level, polynomials are sums of lower-level polynomials times
either a variable or one. -/
private def Bounded : ℕ → Poly k n → Prop
  | 0, p => ∃ a : k, p = C a
  | d + 1, p => ∃ q : Option (Fin n) → Poly k n,
      (∀ x, Bounded d (q x)) ∧ p = ∑ x, q x * factor x

private lemma bounded_const (d : ℕ) (a : k) : Bounded d (C a : Poly k n) := by
  induction d generalizing a with
  | zero => exact ⟨a, rfl⟩
  | succ d ih =>
      refine ⟨fun x => x.elim (C a) (fun _ => 0), ?_, ?_⟩
      · intro x
        cases x with
        | none => exact ih a
        | some i => simpa using ih (0 : k)
      · simp [Fintype.sum_option, factor]

private lemma bounded_mul_factor {d : ℕ} {p : Poly k n} (hp : Bounded d p)
    (x : Option (Fin n)) : Bounded (d + 1) (p * factor x) := by
  refine ⟨fun y => if y = x then p else 0, ?_, ?_⟩
  · intro y
    by_cases h : y = x <;> simp only [h, if_true, if_false]
    · exact hp
    · simpa using (bounded_const (n := n) d (0 : k))
  · simp [ite_mul]

private lemma bounded_mono {d e : ℕ} {p : Poly k n} (hle : d ≤ e)
    (hp : Bounded d p) : Bounded e p := by
  induction e, hle using Nat.le_induction with
  | base => exact hp
  | succ e _ ih => simpa [factor] using bounded_mul_factor ih none

private lemma bounded_add {d : ℕ} {p q : Poly k n} (hp : Bounded d p)
    (hq : Bounded d q) : Bounded d (p + q) := by
  induction d generalizing p q with
  | zero =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, (map_add C a b).symm⟩
  | succ d ih =>
      obtain ⟨u, hu, rfl⟩ := hp
      obtain ⟨v, hv, rfl⟩ := hq
      refine ⟨fun x => u x + v x, fun x => ih (hu x) (hv x), ?_⟩
      simp only [add_mul, Finset.sum_add_distrib]

private lemma bounded_neg {d : ℕ} {p : Poly k n} (hp : Bounded d p) :
    Bounded d (-p) := by
  induction d generalizing p with
  | zero =>
      obtain ⟨a, rfl⟩ := hp
      exact ⟨-a, (map_neg C a).symm⟩
  | succ d ih =>
      obtain ⟨u, hu, rfl⟩ := hp
      refine ⟨fun x => -u x, fun x => ih (hu x), ?_⟩
      simp only [neg_mul, Finset.sum_neg_distrib]

private lemma exists_bound (p : Poly k n) : ∃ d, Bounded d p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, bounded_const 0 a⟩
  | add p q hp hq =>
      obtain ⟨d, hd⟩ := hp
      obtain ⟨e, he⟩ := hq
      exact ⟨max d e, bounded_add (bounded_mono (le_max_left d e) hd)
        (bounded_mono (le_max_right d e) he)⟩
  | mul_X p i hp =>
      obtain ⟨d, hd⟩ := hp
      exact ⟨d + 1, bounded_mul_factor hd (some i)⟩

private lemma affine_of_bounded {p : Poly k n} (hp : Bounded 1 p) :
    ∃ (a : k) (b : Fin n → k), p = C a + ∑ l, C (b l) * X l := by
  classical
  obtain ⟨q, hq, rfl⟩ := hp
  choose c hc using hq
  refine ⟨c none, fun l => c (some l), ?_⟩
  simp [Fintype.sum_option, factor, hc]

private lemma bounded_factor (x : Option (Fin n)) : Bounded 1 (factor x : Poly k n) := by
  simpa using bounded_mul_factor (p := (1 : Poly k n))
    (by simpa using (bounded_const (n := n) 0 (1 : k))) x

-- adapted from `bounded_matrix` in proofs/mo-261481.lean
private lemma lower_degree (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Poly k n)) (hM : ∀ i j, Bounded (d + 2) (M i j)) :
    ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) (Poly k n)),
      (∀ i j, Bounded (d + 1) (N i j)) ∧ N.det = M.det := by
  classical
  choose q hq hEq using hM
  let A : Matrix ι (Option (Fin n) × ι) (Poly k n) := fun i x => q i x.2 x.1
  let B : Matrix (Option (Fin n) × ι) ι (Poly k n) :=
    fun x j => if x.2 = j then factor x.1 else 0
  have hMul : A * B = M := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, hEq i j]
    simp [A, B, mul_ite]
  let e := Fintype.equivFin ((Option (Fin n) × ι) ⊕ ι)
  refine ⟨_, Matrix.reindex e e (Matrix.fromBlocks 1 B (-A) 0), ?_, ?_⟩
  · intro i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases e.symm i with i | i <;> rcases e.symm j with j | j
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split
      · simpa using (bounded_const (n := n) (d + 1) (1 : k))
      · simpa using (bounded_const (n := n) (d + 1) (0 : k))
    · rw [Matrix.fromBlocks_apply₁₂]
      change Bounded (d + 1) (if i.2 = j then factor i.1 else 0 : Poly k n)
      split
      · exact bounded_mono (Nat.succ_le_succ (Nat.zero_le d)) (bounded_factor i.1)
      · simpa using (bounded_const (n := n) (d + 1) (0 : k))
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
      exact bounded_neg (hq i j.2 j.1)
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      simpa using (bounded_const (n := n) (d + 1) (0 : k))
  · rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_one₁₁,
      Matrix.neg_mul, zero_sub, neg_neg, hMul]

private lemma affine_determinant (d : ℕ) (m : ℕ) (M : Matrix (Fin m) (Fin m) (Poly k n))
    (hM : ∀ i j, Bounded (d + 1) (M i j)) :
    ∃ (s : ℕ) (N : Matrix (Fin s) (Fin s) (Poly k n)),
      (∀ i j, Bounded 1 (N i j)) ∧ N.det = M.det := by
  induction d generalizing m with
  | zero => exact ⟨m, M, hM, rfl⟩
  | succ d ih =>
      obtain ⟨r, L, hL, hdet⟩ := lower_degree d (Fin m) M hM
      obtain ⟨s, N, hN, hdet'⟩ := ih r L hL
      exact ⟨s, N, hN, hdet'.trans hdet⟩

end OMA.S_arxiv_2303_02037

open OMA.S_arxiv_2303_02037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02037.main := by
  intro k _ n P
  obtain ⟨d, hd⟩ := exists_bound P
  let M : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin n) k) := fun _ _ => P
  obtain ⟨m, N, hN, hdet⟩ := affine_determinant d 1 M
    (fun _ _ => bounded_mono (Nat.le_succ d) hd)
  exact ⟨m, N, fun i j => affine_of_bounded (hN i j), hdet.trans (Matrix.det_fin_one M)⟩
