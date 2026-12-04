import OMAStatements.S_mo_307106

open OMA.S_mo_307106

namespace JarlskogProof

lemma im_swap (a b : ℂ) :
    (b * (starRingEnd ℂ) a).im = -(a * (starRingEnd ℂ) b).im := by
  simp [Complex.mul_im]; ring

lemma im_cycle (a b c : ℂ) (h : a + b + c = 0) :
    (b * (starRingEnd ℂ) c).im = (a * (starRingEnd ℂ) b).im := by
  have hc : c = -(a + b) := by linear_combination h
  rw [hc]
  simp [Complex.mul_im]; ring

lemma im_translate (z : Fin 3 → ℂ) (hz : ∑ r, z r = 0) (i j t : Fin 3) :
    (z (i + t) * (starRingEnd ℂ) (z (j + t))).im =
      (z i * (starRingEnd ℂ) (z j)).im := by
  have hz' : z 0 + z 1 + z 2 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hz
  have h12 := im_cycle (z 0) (z 1) (z 2) hz'
  have hz'' : z 1 + z 2 + z 0 = 0 := by
    simpa [add_comm, add_left_comm, add_assoc] using hz'
  have h20 := (im_cycle (z 1) (z 2) (z 0) hz'').trans h12
  have h10 := im_swap (z 0) (z 1)
  have h21 := (im_swap (z 1) (z 2)).trans (congrArg Neg.neg h12)
  have h02 := (im_swap (z 2) (z 0)).trans (congrArg Neg.neg h20)
  fin_cases i <;> fin_cases j <;> fin_cases t <;>
    simp [Fin.reduceAdd, h12, h20, h10, h21, h02] <;> ring

lemma row_pair (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) :
    J U i j k l =
      ((U i k * (starRingEnd ℂ) (U i l)) *
        (starRingEnd ℂ) (U j k * (starRingEnd ℂ) (U j l))).im := by
  unfold J
  apply congrArg Complex.im
  simp only [map_mul, starRingEnd_apply, star_star]
  ring

lemma col_pair (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) :
    J U i j k l =
      ((U i k * (starRingEnd ℂ) (U j k)) *
        (starRingEnd ℂ) (U i l * (starRingEnd ℂ) (U j l))).im := by
  unfold J
  apply congrArg Complex.im
  simp only [map_mul, starRingEnd_apply, star_star]
  ring

lemma row_swap (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) :
    J U j i k l = -J U i j k l := by
  simp only [row_pair]
  exact im_swap _ _

lemma col_swap (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) :
    J U i j l k = -J U i j k l := by
  simp only [col_pair]
  exact im_swap _ _

lemma row_translate (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (i j k l : Fin 3) (hkl : k ≠ l) (t : Fin 3) :
    J U (i + t) (j + t) k l = J U i j k l := by
  have hmat : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M l k) hmat
  have hz : ∑ r, U r k * (starRingEnd ℂ) (U r l) = 0 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Ne.symm hkl, mul_comm] using hentry
  simpa only [row_pair] using im_translate (fun r => U r k * (starRingEnd ℂ) (U r l)) hz i j t

lemma col_translate (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (i j k l : Fin 3) (hij : i ≠ j) (t : Fin 3) :
    J U i j (k + t) (l + t) = J U i j k l := by
  have hmat : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) hmat
  have hz : ∑ r, U i r * (starRingEnd ℂ) (U j r) = 0 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hij] using hentry
  simpa only [col_pair] using im_translate (fun r => U i r * (starRingEnd ℂ) (U j r)) hz k l t

lemma pair_orientation (i j : Fin 3) (hij : i ≠ j) :
    j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

lemma pair_normal (f : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, f j i = -f i j)
    (ht : ∀ i j t, f (i + t) (j + t) = f i j)
    (i j : Fin 3) (hij : i ≠ j) :
    f i j = if j = i + 1 then f 0 1 else -f 0 1 := by
  have hforward (a : Fin 3) : f a (a + 1) = f 0 1 := by
    simpa [add_comm] using ht 0 1 a
  by_cases h : j = i + 1
  · rw [if_pos h, h]
    exact hforward i
  · have h' := (pair_orientation i j hij).resolve_left h
    rw [if_neg h, hs j i, h', hforward]

end JarlskogProof

theorem OMA.solution : type_of% @OMA.S_mo_307106.main := by
  intro U hU i j k l hij hkl
  open JarlskogProof in
  refine ⟨row_swap U i j k l, col_swap U i j k l, ?_,
    row_translate U hU i j k l hkl, col_translate U hU i j k l hij⟩
  have hrow (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) :
      J U a b c d = if b = a + 1 then J U 0 1 c d else -J U 0 1 c d :=
    pair_normal (fun x y => J U x y c d) (fun x y => row_swap U x y c d)
      (fun x y t => row_translate U hU x y c d hcd t) a b hab
  have hcol (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) :
      J U a b c d = if d = c + 1 then J U a b 0 1 else -J U a b 0 1 :=
    pair_normal (J U a b) (col_swap U a b)
      (fun x y t => col_translate U hU a b x y hab t) c d hcd
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [hrow k l i j hkl hij, hrow i j k l hij hkl,
    hcol 0 1 i j h01 hij, hcol 0 1 k l h01 hkl]
  split_ifs <;> rfl
