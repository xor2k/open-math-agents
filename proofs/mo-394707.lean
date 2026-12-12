import OMAStatements.S_mo_394707
import Mathlib

open scoped BigOperators
open OMA.S_mo_394707

namespace OMA.Mo394707

private theorem sum_eq (m : Nat) (g : Fin m → Rat) :
    finSum m g = ∑ i, g i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

private theorem nat_sum_eq (m : Nat) (g : Fin m → Nat) :
    (finSumNat m g : Rat) = ∑ i, (g i : Rat) := by
  induction m with
  | zero => simp [finSumNat]
  | succ m ih =>
    rw [finSumNat, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

private theorem sum_mix {m : Nat} (a b : Fin m → Rat) (t : Rat) :
    (∑ j, (t * a j + (1 - t) * b j)) =
      t * (∑ j, a j) + (1 - t) * (∑ j, b j) := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private theorem pull_norm {D : BratteliDiagram} {n : Nat}
    (τ : TracialState D (n + 1)) :
    finSum (D.rank n) (fun j => (blockDim D n j : Rat) *
      pullbackWeight D n τ.weight j) = 1 := by
  unfold pullbackWeight
  simp only [sum_eq, Finset.mul_sum]
  have h := τ.normalized
  simp only [sum_eq, blockDim, nat_sum_eq, Nat.cast_mul, Finset.sum_mul] at h
  rw [Finset.sum_comm]
  convert h using 3
  ring

private theorem pull_mix {D : BratteliDiagram} {n : Nat}
    (a b : Fin (D.rank (n + 1)) → Rat) (t : Rat) (j : Fin (D.rank n)) :
    pullbackWeight D n (fun i => t * a i + (1 - t) * b i) j =
      t * pullbackWeight D n a j + (1 - t) * pullbackWeight D n b j := by
  simp only [pullbackWeight, sum_eq]
  rw [← sum_mix]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def mix {D : BratteliDiagram} (a b : AFTracialState D) (t : Rat)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : AFTracialState D where
  level n := {
    weight := fun j => t * (a.level n).weight j + (1 - t) * (b.level n).weight j
    nonneg := fun j => add_nonneg (mul_nonneg ht ((a.level n).nonneg j))
      (mul_nonneg (sub_nonneg.mpr ht') ((b.level n).nonneg j))
    normalized := by
      have ha := (a.level n).normalized
      have hb := (b.level n).normalized
      rw [sum_eq] at ha hb
      rw [sum_eq]
      calc
        _ = ∑ j, (t * ((blockDim D n j : Rat) * (a.level n).weight j) +
              (1 - t) * ((blockDim D n j : Rat) * (b.level n).weight j)) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [sum_mix, ha, hb]; ring }
  compat n j := by
    rw [pull_mix, a.compat, b.compat]

private theorem level_ext {D : BratteliDiagram} {a b : AFTracialState D}
    (h : ∀ n, a.level n = b.level n) : a = b := by
  cases a
  cases b
  congr
  exact funext h

private theorem weight_ext {D : BratteliDiagram} {n : Nat} {a b : TracialState D n}
    (h : ∀ j, a.weight j = b.weight j) : a = b := by
  cases a
  cases b
  congr
  exact funext h

private theorem f2 (f : Fin 2 → Rat) :
    finSum 2 f = f 0 + f 1 := by
  change (0 + f 0) + f 1 = _
  rw [zero_add]

private theorem f4 (f : Fin 4 → Rat) :
    finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  change (0 + f 0) + f 1 + f 2 + f 3 = _
  rw [zero_add]

private theorem uhf_dim (n : Nat) (j : Fin 1) :
    blockDim uhf2Diagram n j = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + 2 * blockDim uhf2Diagram n (0 : Fin 1) = _
    have hj : (0 : Fin 1) = j := Subsingleton.elim _ _
    rw [zero_add, hj, ih, pow_succ, Nat.mul_comm]

private theorem branch_dim (n : Nat) (j : Fin 2) :
    blockDim twoBranchDiagram n j = 2 ^ n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change 0 + (if j = (0 : Fin 2) then 2 else 0) *
        blockDim twoBranchDiagram n (0 : Fin 2) +
      (if j = (1 : Fin 2) then 2 else 0) *
        blockDim twoBranchDiagram n (1 : Fin 2) = _
    rw [ih, ih, pow_succ]
    fin_cases j <;> norm_num <;> omega

private theorem branch_pull (n : Nat) (w : Fin 2 → Rat) (j : Fin 2) :
    pullbackWeight twoBranchDiagram n w j = 2 * w j := by
  change finSum 2 (fun i : Fin 2 => ((if i = j then 2 else 0 : Nat) : Rat) * w i) = _
  rw [f2]
  fin_cases j <;> norm_num

private def q (n : Nat) : Rat := ((2 ^ n : Nat) : Rat)

private theorem q_pos (n : Nat) : 0 < q n := by
  unfold q
  positivity

private theorem q_step (n : Nat) : q (n + 1) = 2 * q n := by
  simp only [q, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem div_step (c : Rat) (n : Nat) : 2 * (c / q (n + 1)) = c / q n := by
  rw [q_step]
  have h := (q_pos n).ne'
  field_simp

private def uhf : AFTracialState uhf2Diagram where
  level n := {
    weight := fun _ => 1 / q n
    nonneg := fun _ => div_nonneg zero_le_one (q_pos n).le
    normalized := by
      change 0 + (blockDim uhf2Diagram n (0 : Fin 1) : Rat) * (1 / q n) = 1
      rw [uhf_dim]
      change 0 + q n * (1 / q n) = 1
      rw [zero_add, mul_one_div_cancel (q_pos n).ne'] }
  compat n j := by
    change 0 + 2 * (1 / q (n + 1)) = 1 / q n
    rw [zero_add, div_step]

private theorem uhf_unique (s : AFTracialState uhf2Diagram) : s = uhf := by
  apply level_ext
  intro n
  apply weight_ext
  intro j
  have hj : (0 : Fin 1) = j := Subsingleton.elim _ _
  have h := (s.level n).normalized
  change 0 + (blockDim uhf2Diagram n (0 : Fin 1) : Rat) *
    (s.level n).weight (0 : Fin 1) = 1 at h
  rw [zero_add, uhf_dim, hj] at h
  change q n * (s.level n).weight j = 1 at h
  change (s.level n).weight j = 1 / q n
  exact (eq_div_iff (q_pos n).ne').2 ((mul_comm _ _).trans h)

private def branchCoeff (p : Rat) (j : Fin 2) : Rat :=
  if j = 0 then p else 1 - p

private def branch (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    AFTracialState twoBranchDiagram where
  level n := {
    weight := fun j => branchCoeff p j / q n
    nonneg := by
      intro j
      apply div_nonneg _ (q_pos n).le
      unfold branchCoeff
      split_ifs
      · exact hp
      · exact sub_nonneg.mpr hp'
    normalized := by
      change finSum 2 (fun j : Fin 2 =>
        (blockDim twoBranchDiagram n j : Rat) * (branchCoeff p j / q n)) = 1
      simp only [f2, branch_dim]
      change q n * (branchCoeff p 0 / q n) + q n * (branchCoeff p 1 / q n) = 1
      norm_num [branchCoeff]
      have h := (q_pos n).ne'
      field_simp
      <;> ring }
  compat n j := by
    exact (branch_pull n (fun k => branchCoeff p k / q (n + 1)) j).trans
      (div_step (branchCoeff p j) n)

private theorem branch_unique (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : AFTracialState twoBranchDiagram) (h₀ : (s.level 0).weight (0 : Fin 2) = p) :
    s = branch p hp hp' := by
  apply level_ext
  intro n
  apply weight_ext
  change ∀ j : Fin 2, (s.level n).weight j = ((branch p hp hp').level n).weight j
  induction n with
  | zero =>
    have h := (s.level 0).normalized
    change finSum 2 (fun j : Fin 2 => (1 : Rat) * (s.level 0).weight j) = 1 at h
    rw [f2, one_mul, one_mul, h₀] at h
    intro j
    change (s.level 0).weight j = branchCoeff p j / q 0
    fin_cases j <;> norm_num [branchCoeff, q] at * <;> linarith
  | succ n ih =>
    intro j
    have ha := (branch_pull n (s.level (n + 1)).weight j).symm.trans (s.compat n j)
    have hb := (branch_pull n ((branch p hp hp').level (n + 1)).weight j).symm.trans
      ((branch p hp hp').compat n j)
    linarith [ih j]

private theorem vec_at_two (a b c d : Rat) : (![a, b, c, d] : Fin 4 → Rat) 2 = c := rfl

private theorem vec_at_three (a b c d : Rat) : (![a, b, c, d] : Fin 4 → Rat) 3 = d := rfl

private theorem pull_entries (B : Mat4) :
    pullbackMat B 0 0 = B 0 0 + B 2 2 ∧
    pullbackMat B 0 1 = B 0 1 + B 2 3 ∧
    pullbackMat B 1 0 = B 1 0 + B 3 2 ∧
    pullbackMat B 1 1 = B 1 1 + B 3 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pull_state (B : Mat4) (h : IsState4 B) : IsState2 (pullbackMat B) := by
  rcases h with ⟨hs, hp, ht⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold pullbackMat
    exact congrArg₂ (· + ·) (hs _ _) (hs _ _)
  · intro v
    have ha := hp ![v 0, v 1, 0, 0]
    have hb := hp ![0, 0, v 0, v 1]
    simp [f4, vec_at_two, vec_at_three, Matrix.cons_val] at ha hb
    obtain ⟨h00, h01, h10, h11⟩ := pull_entries B
    simp only [f2, h00, h01, h10, h11]
    nlinarith only [ha, hb]
  · simp only [tr4, f4] at ht
    obtain ⟨h00, _, _, h11⟩ := pull_entries B
    simp only [tr2, f2, h00, h11]
    calc
      _ = B 0 0 + B 1 1 + B 2 2 + B 3 3 := by ring
      _ = 1 := ht

private def bellVec : Fin 4 → Rat := ![1, 0, 0, 1]

private def bell : Mat4 := fun i j => (1 / 2 : Rat) * (bellVec i * bellVec j)

private def basis (k : Fin 2) : Mat2 :=
  fun i j => (if i = k then 1 else 0) * (if j = k then 1 else 0)

private theorem bell_pure : IsPureState4 bell := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    simp only [bell, mul_comm (bellVec i) (bellVec j)]
  · intro v
    simp [f4, bell, bellVec, vec_at_two, vec_at_three, Matrix.cons_val]
    nlinarith [sq_nonneg (v 0 + v 3)]
  · norm_num [tr4, f4, bell, bellVec, vec_at_two, vec_at_three, Matrix.cons_val]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mul4, f4, bell, bellVec, vec_at_two, vec_at_three, Matrix.cons_val]

private theorem basis_pure (k : Fin 2) : IsPureState2 (basis k) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    exact mul_comm _ _
  · intro v
    fin_cases k <;> simp [f2, basis] <;> exact mul_self_nonneg _
  · fin_cases k <;> norm_num [tr2, f2, basis]
  · funext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [mul2, f2, basis]

private theorem bell_mixed : ¬ IsPureState2 (pullbackMat bell) := by
  intro h
  have he := congrFun (congrFun h.2 (0 : Fin 2)) (0 : Fin 2)
  norm_num [mul2, f2, pullbackMat, bell, bellVec, vec_at_two, vec_at_three, Matrix.cons_val] at he

private theorem basis_distinct : basis 0 ≠ basis 1 := by
  intro h
  have he := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  norm_num [basis] at he

private theorem bell_midpoint (i j : Fin 2) :
    pullbackMat bell i j = (1 / 2 : Rat) * basis 0 i j + (1 / 2 : Rat) * basis 1 i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pullbackMat, bell, bellVec, basis, vec_at_two, vec_at_three, Matrix.cons_val]

end OMA.Mo394707

open OMA.Mo394707

theorem OMA.solution : type_of% @OMA.S_mo_394707.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨pull_state, ?_, ?_⟩⟩
  · intro D n τ
    refine ⟨?_, pull_norm τ⟩
    intro j
    rw [pullbackWeight, sum_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (τ.nonneg i)
  · intro D n a b t j
    exact pull_mix a b t j
  · intro D a b t ht ht'
    exact ⟨mix a b t ht ht', fun _ _ => rfl⟩
  · intro D X f hf
    let u : X → AFTracialState D := fun x => ⟨fun n => f n x, fun n j => hf n x j⟩
    refine ⟨u, fun _ _ => rfl, ?_⟩
    intro u' hu'
    funext x
    exact level_ext (hu' x)
  · intro n
    exact uhf_dim n (0 : Fin 1)
  · exact ⟨uhf, fun _ => rfl, uhf_unique⟩
  · intro p hp hp'
    exact ⟨branch p hp hp', fun _ => ⟨rfl, rfl⟩, branch_unique p hp hp'⟩
  · intro B₁ B₂ t i j
    unfold pullbackMat
    ring
  · exact ⟨bell, basis 0, basis 1, bell_pure, bell_mixed, basis_pure 0, basis_pure 1,
      basis_distinct, bell_midpoint⟩
