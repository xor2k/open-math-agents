import OMAStatements.S_mo_265240
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open OMA.S_mo_265240

namespace OMA.MO265240

variable {V R : Type} [DecidableEq V] [CommRing R]

private lemma sign_succ (i : Nat) :
    altSign (R := R) (i + 1) = -altSign (R := R) i := by
  unfold altSign
  split_ifs <;> first | omega | ring

private lemma face_length (i : Nat) (σ : List V) (hi : i < σ.length) :
    (removeAt i σ).length = σ.length - 1 := by
  induction σ generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [removeAt]
    | succ i =>
      simp only [removeAt, List.length_cons] at hi ⊢
      rw [ih i (by omega)]
      omega

private lemma face_swap (i j : Nat) (σ : List V) (h : i ≤ j) :
    removeAt i (removeAt (j + 1) σ) = removeAt j (removeAt i σ) := by
  induction σ generalizing i j with
  | nil => simp [removeAt]
  | cons x xs ih =>
    cases i with
    | zero => simp [removeAt]
    | succ i =>
      cases j with
      | zero => omega
      | succ j => simp only [removeAt, ih i j (by omega)]

private lemma eval_append (P Q : SimpChain V R) (τ : List V) :
    chainEval (P ++ Q) τ = chainEval P τ + chainEval Q τ := by
  induction P with
  | nil => simp [chainEval]
  | cons p l ih =>
    obtain ⟨c, σ⟩ := p
    simp only [List.cons_append, chainEval, ih, add_assoc]

private lemma bdry_append (P Q : SimpChain V R) :
    chainBdry (P ++ Q) = chainBdry P ++ chainBdry Q := by
  induction P with
  | nil => simp [chainBdry]
  | cons p l ih =>
    obtain ⟨c, σ⟩ := p
    simp only [List.cons_append, chainBdry, ih, List.append_assoc]

private lemma eval_sub (P Q : SimpChain V R) (τ : List V) :
    chainEval (chainSub P Q) τ = chainEval P τ - chainEval Q τ := by
  rw [chainSub, eval_append, sub_eq_add_neg]
  congr 1
  unfold chainNeg
  induction Q with
  | nil => simp [chainEval]
  | cons p l ih =>
    obtain ⟨c, σ⟩ := p
    simp only [List.map_cons, chainEval, ih]
    split_ifs <;> ring

private lemma eval_scale (r : R) (P : SimpChain V R) (τ : List V) :
    chainEval (chainScale r P) τ = r * chainEval P τ := by
  unfold chainScale
  induction P with
  | nil => simp [chainEval]
  | cons p l ih =>
    obtain ⟨c, σ⟩ := p
    simp only [List.map_cons, chainEval, ih]
    split_ifs <;> ring

private lemma bdry_scale (r : R) (P : SimpChain V R) :
    chainBdry (chainScale r P) = chainScale r (chainBdry P) := by
  have hs (c : R) (σ : List V) :
      simplexBdry (r * c) σ = chainScale r (simplexBdry c σ) := by
    unfold simplexBdry chainScale
    split
    · rfl
    · generalize σ.length = k
      induction k with
      | zero => rfl
      | succ k ih => simp only [simplexBdryAux, List.map_cons, ih, mul_assoc]
  induction P with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, σ⟩ := p
    change simplexBdry (r * c) σ ++ chainBdry (chainScale r l) = _
    rw [hs, ih, chainBdry]
    simp only [chainScale, List.map_append]

private lemma eval_faces (c : R) (σ : List V) (k : Nat) (τ : List V) :
    chainEval (simplexBdryAux c σ k) τ =
      ∑ i ∈ Finset.range k, if removeAt i σ = τ then c * altSign i else 0 := by
  induction k with
  | zero => simp [simplexBdryAux, chainEval]
  | succ k ih => rw [simplexBdryAux, chainEval, ih, Finset.sum_range_succ, add_comm]

private lemma eval_bdry_faces (c : R) (σ : List V) (k : Nat) (τ : List V) :
    chainEval (chainBdry (simplexBdryAux c σ k)) τ =
      ∑ i ∈ Finset.range k, chainEval (simplexBdry (c * altSign i) (removeAt i σ)) τ := by
  induction k with
  | zero => simp [simplexBdryAux, chainBdry, chainEval]
  | succ k ih =>
    rw [simplexBdryAux, chainBdry, eval_append, ih, Finset.sum_range_succ, add_comm]

private lemma cancel_faces (F : Nat → Nat → R)
    (h : ∀ i j, i ≤ j → F i j + F (j + 1) i = 0) (n : Nat) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range n, F i j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have step (i : Nat) :
        ∑ j ∈ Finset.range (n + 1), F i j =
        (∑ j ∈ Finset.range n, F i j) + F i n := Finset.sum_range_succ _ _
    conv_lhs =>
      lhs
      arg 2
      ext i
      rw [step]
    rw [Finset.sum_add_distrib, ih, zero_add, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i hi => h i n (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private lemma simplex_sq (c : R) (σ τ : List V) :
    chainEval (chainBdry (simplexBdry c σ)) τ = 0 := by
  unfold simplexBdry
  split
  · simp [chainBdry, chainEval]
  · rw [eval_bdry_faces]
    by_cases h : σ.length ≤ 2
    · refine Finset.sum_eq_zero fun i hi => ?_
      have hl := face_length i σ (Finset.mem_range.mp hi)
      rw [simplexBdry, if_pos (by omega), chainEval]
    let F (i j : Nat) : R :=
      if removeAt j (removeAt i σ) = τ then c * altSign i * altSign j else 0
    have hc (i j : Nat) (hij : i ≤ j) : F i j + F (j + 1) i = 0 := by
      unfold F
      rw [face_swap i j σ hij, sign_succ]
      split <;> ring
    have hz := cancel_faces F hc (σ.length - 1)
    rw [show σ.length - 1 + 1 = σ.length by omega] at hz
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro i hi
    have hl := face_length i σ (Finset.mem_range.mp hi)
    rw [simplexBdry, if_neg (by omega), hl, eval_faces]

private lemma eval_fin (P : SimpChain V R) (τ : List V) :
    chainEval P τ = ∑ i : Fin P.length, if P[i].2 = τ then P[i].1 else 0 := by
  induction P with
  | nil => simp [chainEval]
  | cons p l ih =>
    obtain ⟨c, σ⟩ := p
    rw [chainEval, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) =>
      if ((c, σ) :: l)[i.val].2 = τ then ((c, σ) :: l)[i.val].1 else 0)).symm

private lemma cone_faces (w : V) (c : R) (σ : List V) (k : Nat) (τ : List V) :
    chainEval (simplexBdryAux c (w :: σ) (k + 1)) τ =
      (if σ = τ then c else 0) - chainEval (stellarSubdivAux w c σ k) τ := by
  induction k with
  | zero => simp [simplexBdryAux, stellarSubdivAux, chainEval, removeAt, altSign]
  | succ k ih =>
    rw [simplexBdryAux, chainEval, ih, stellarSubdivAux, chainEval, removeAt, sign_succ]
    split_ifs <;> ring

private lemma stellar (L : List (V × R × List V)) (hL : ∀ t ∈ L, 1 ≤ t.2.2.length) :
    ChainEq (chainSub (L.map (fun t => t.2)) (chainStellarSubdiv L))
            (chainBdry (chainStellarCone L)) := by
  intro τ
  rw [eval_sub]
  induction L with
  | nil => simp [chainStellarSubdiv, chainStellarCone, chainBdry, chainEval]
  | cons t l ih =>
    obtain ⟨w, c, σ⟩ := t
    have hσ : 1 ≤ σ.length := hL (w, c, σ) (by simp)
    specialize ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
    have hc : chainEval (simplexBdry c (w :: σ)) τ =
        (if σ = τ then c else 0) - chainEval (stellarSubdiv w c σ) τ := by
      rw [simplexBdry, List.length_cons, if_neg (by omega)]
      exact cone_faces w c σ σ.length τ
    simp only [List.map_cons, chainStellarSubdiv, chainStellarCone, chainBdry,
      chainEval, eval_append, hc, ← ih]
    ring

end OMA.MO265240

open OMA.MO265240

theorem OMA.solution : type_of% @OMA.S_mo_265240.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V R _ _ P τ
    rw [chainEval]
    induction P with
    | nil => simp [chainBdry, chainEval]
    | cons p l ih =>
      obtain ⟨c, σ⟩ := p
      rw [chainBdry, bdry_append, eval_append, simplex_sq, ih, add_zero]
  · intro V R _ _ K hpair τ
    obtain ⟨pair, hinv, hne, hface, hcoef⟩ := hpair
    rw [eval_fin, chainEval]
    refine Finset.sum_ninvolution pair ?_ (fun i _ => hne i)
      (fun i => Finset.mem_univ _) hinv
    intro i
    rw [hface i, hcoef i]
    split <;> simp
  · intro V R _ _ L hL
    exact stellar L hL
  · intro A n
    letI := A.instC n
    letI := A.instC (n + 1)
    refine ⟨?_, ?_, ?_⟩
    · intro P
      refine ⟨0, ?_⟩
      rw [sub_self, A.d_zero]
    · rintro P Q ⟨C, hC⟩
      refine ⟨-C, ?_⟩
      rw [A.d_neg, ← hC, neg_sub]
    · rintro P Q S ⟨C, hC⟩ ⟨D, hD⟩
      refine ⟨C + D, ?_⟩
      rw [A.d_add, ← hC, ← hD, sub_add_sub_cancel]
  · intro A B f g h n z hz he h0
    letI := A.instC n
    letI := B.instC (n + 1)
    refine ⟨h (n + 1) z, ?_⟩
    rw [he, hz, h0, add_zero]
  · intro V R _ _ r P Q C hp he
    constructor
    · intro τ
      rw [bdry_scale, eval_scale, hp τ, chainEval, mul_zero]
    · intro τ
      rw [eval_sub, eval_scale, eval_scale, bdry_scale, eval_scale, ← mul_sub,
        ← eval_sub, he τ]
  · intro m hm k h
    by_cases hk : k ≤ 0
    · have hle := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ m by omega)
      omega
    · have hle := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ m by omega)
      omega
