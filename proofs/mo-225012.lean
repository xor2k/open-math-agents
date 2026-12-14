import OMAStatements.S_mo_225012

namespace OMA.S_mo_225012.Helper

private def oppSlot : Face → Slot → Slot := ![
  ![0, 0, 0, 0, 0],
  ![0, 4, 0, 0, 1],
  ![1, 4, 4, 0, 1],
  ![2, 4, 4, 0, 1],
  ![3, 4, 4, 0, 1],
  ![4, 4, 4, 1, 1],
  ![3, 4, 0, 1, 2],
  ![3, 3, 4, 1, 2],
  ![3, 3, 3, 1, 2],
  ![3, 3, 2, 2, 2],
  ![2, 3, 3, 1, 1],
  ![2, 3, 2, 2, 2]]

private def opp (e : Edge) : Edge := (adj e, oppSlot e.1 e.2)

set_option maxHeartbeats 1000000 in
private lemma table : ∀ e : Edge, opp (opp e) = e ∧ adj (opp e) = e.1 ∧
    prev (opp e) = next e ∧ next (opp e) = prev e ∧
    prev e ≠ e.1 ∧ prev e ≠ adj e ∧ prev e ≠ next e ∧
    neighbors e.1 (e.2 + 3) ≠ e.1 ∧ neighbors e.1 (e.2 + 3) ≠ adj e ∧
    neighbors e.1 (e.2 + 3) ≠ next e := by decide +kernel

private def D (x y w : Vec ℤ) := dot x (cross y w)

private def A (z : Face → Vec ℤ) (e : Edge) : ℤ :=
  D (z e.1) (z (prev e)) (z (next e))

private def Basis (z : Face → Vec ℤ) : Prop :=
  ∀ e : Edge, D (z e.1) (z (adj e)) (z (next e)) = 1

set_option maxHeartbeats 1000000 in
private lemma plucker (x p q r s : Vec ℤ) :
    D x s p * D x q r + D x p r * D x q s = D x p q * D x r s := by
  unfold D dot cross
  ring

private lemma recurrence {z} (hz : Basis z) (i : Face) (j : Slot) :
    A z (i,j) + A z (i,j+2) * A z (i,j+3) = 1 := by
  have H := plucker (z i) (z (neighbors i (j+1))) (z (neighbors i (j+2)))
    (z (neighbors i (j+3))) (z (neighbors i (j+4)))
  have h1 := hz (i,j+1)
  have h2 := hz (i,j+2)
  have h3 := hz (i,j+3)
  have T : ∀ k : Slot, k - 1 = k + 4 ∧ k + 1 + 1 = k + 2 ∧
      k + 2 + 1 = k + 3 ∧ k + 3 + 1 = k + 4 ∧
      k + 2 - 1 = k + 1 ∧ k + 3 - 1 = k + 2 := by decide
  obtain ⟨t0,t1,t2,t3,t4,t5⟩ := T j
  simp only [A, adj, next, prev, t4, t5, t0, t1, t2, t3] at h1 h2 h3 ⊢
  rw [h1,h2,h3,mul_one,one_mul] at H
  exact H

private def L (z : Face → Vec ℤ) (h : Face → ℝ) (e : Edge) : ℝ :=
  h (prev e) + h (next e) - A z e * h (adj e) - A z (opp e) * h e.1

private lemma reverse (z h e) : L z h (opp e) = L z h e := by
  obtain ⟨h0,h1,h2,h3,_⟩ := table e
  unfold L
  rw [h0,h1,h2,h3]
  change _ - _ * h (adj e) = _
  ring

private lemma castD (x y w : Vec ℤ) :
    (D x y w : ℝ) = dot (realVec x) (cross (realVec y) (realVec w)) := by
  simp [D, realVec, dot, cross]

private lemma cramer (i j p n x : Vec ℝ) :
    dot i (cross j n) * dot p x + dot i (cross p j) * dot n x =
    dot i (cross p n) * dot j x + dot j (cross n p) * dot i x := by
  unfold dot cross
  ring

private def slack (z : Face → Vec ℤ) (h : Face → ℝ) (x : Vec ℝ) (i : Face) :=
  h i - dot (realVec (z i)) x

private lemma shift {z} (hz : Basis z) (h x e) : L z (slack z h x) e = L z h e := by
  obtain ⟨_,_,hp,hn,_⟩ := table e
  have hb : D (z e.1) (z (prev e)) (z (adj e)) = 1 := by
    simpa [adj, prev, next] using hz (e.1,e.2-1)
  have hc := cramer (realVec (z e.1)) (realVec (z (adj e)))
    (realVec (z (prev e))) (realVec (z (next e))) x
  rw [← castD, ← castD, ← castD, ← castD, hz e, hb, Int.cast_one, one_mul, one_mul] at hc
  unfold L slack A
  rw [hp,hn]
  rw [show (opp e).1 = adj e from rfl]
  linear_combination -hc

private def V (z : Face → Vec ℤ) (h : Face → ℝ) := vertex (fun i => realVec (z i)) h

private lemma planes {z} (hz : Basis z) (h e) :
    slack z h (V z h e) e.1 = 0 ∧ slack z h (V z h e) (adj e) = 0 ∧
    slack z h (V z h e) (next e) = 0 := by
  have he : dot (realVec (z e.1)) (cross (realVec (z (adj e))) (realVec (z (next e)))) = 1 := by
    rw [← castD, hz e, Int.cast_one]
  simp only [slack,V,vertex,dot,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] at he ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination -h e.1 * he
  · linear_combination -h (adj e) * he
  · linear_combination -h (next e) * he

private def Strict (z : Face → Vec ℤ) (h : Face → ℝ) :=
  ∀ (e : Edge) (i : Face), i ≠ e.1 → i ≠ adj e → i ≠ next e → 0 < slack z h (V z h e) i

private lemma pos {z h} (hz : Basis z) (hs : Strict z h) (e : Edge) : 0 < L z h e := by
  obtain ⟨_,_,_,_,h1,h2,h3,_⟩ := table e
  obtain ⟨a,b,c⟩ := planes hz h e
  rw [← shift hz h (V z h e) e]
  simpa only [L,a,b,c,mul_zero,sub_zero,add_zero] using hs e (prev e) h1 h2 h3

private lemma localData {z} (hz : Basis z) (h : Face → ℝ) (i : Face) (j : Slot) :
    let s := slack z h (V z h (i,j)) (neighbors i (j+3))
    L z h (i,j+2) = s - A z (i,j+2) * L z h (i,j+1) ∧
    L z h (i,j+3) = L z h (i,j+1) + L z h (i,j) - A z (i,j+3) * s ∧
    L z h (i,j+4) = s - A z (i,j+4) * L z h (i,j) := by
  have T : ∀ k : Slot, k - 1 = k + 4 ∧ k + 1 + 1 = k + 2 ∧
      k + 2 + 1 = k + 3 ∧ k + 3 + 1 = k + 4 ∧ k + 4 + 1 = k ∧
      k + 2 - 1 = k + 1 ∧ k + 3 - 1 = k + 2 ∧ k + 4 - 1 = k + 3 := by decide
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7⟩ := T j
  obtain ⟨a,b,c⟩ := planes hz h (i,j)
  simp only [adj,next] at a b c
  simp only [← shift hz h (V z h (i,j))]
  simp only [L, adj, prev, next, t0,t1,t2,t3,t4,t5,t6,t7,
    add_sub_cancel_right, a,b,c,mul_zero,sub_zero,add_zero,zero_add,and_self]

private lemma nonnegPair {z h} (hz : Basis z) (hs : Strict z h) (i : Face) (k : Slot) :
    0 ≤ A z (i,k) ∨ 0 ≤ A z (i,k+1) := by
  by_contra! hneg
  have H (j : Slot) :
      0 < L z h (i,j+2) + A z (i,j+2) * L z h (i,j+1) ∧
      0 < L z h (i,j+4) + A z (i,j+4) * L z h (i,j) := by
    obtain ⟨_,_,_,_,_,_,_,a,b,c⟩ := table (i,j)
    have Hs := hs (i,j) _ a b c
    obtain ⟨u,_,v⟩ := localData hz h i j
    rw [u,v,sub_add_cancel,sub_add_cancel]
    exact ⟨Hs,Hs⟩
  have P := (H (k-1)).1
  have Q := (H (k+1)).2
  rw [show k-1+2 = k+1 from (by decide : ∀ k : Slot, k-1+2=k+1) k,
    sub_add_cancel] at P
  rw [show k+1+4 = k from (by decide : ∀ k : Slot, k+1+4=k) k] at Q
  have ha : (A z (i,k) : ℝ) ≤ -1 := by exact_mod_cast (show A z (i,k) ≤ -1 by omega)
  have hb : (A z (i,k+1) : ℝ) ≤ -1 := by exact_mod_cast (show A z (i,k+1) ≤ -1 by omega)
  linarith only [P,Q,mul_le_mul_of_nonneg_right ha (pos hz hs (i,k+1)).le,
    mul_le_mul_of_nonneg_right hb (pos hz hs (i,k)).le]

private lemma splitL {z} (hz : Basis z) (h : Face → ℝ) (i : Face) (j : Slot) :
    L z h (i,j) = L z h (i,j+3) + A z (i,j+3) * L z h (i,j+2) -
      A z (i,j) * L z h (i,j+1) := by
  obtain ⟨p,q,_⟩ := localData hz h i j
  have r : (A z (i,j) : ℝ) + A z (i,j+2) * A z (i,j+3) = 1 := by
    exact_mod_cast recurrence hz i j
  rw [q,p]
  linear_combination L z h (i,j+1) * r

private lemma across {z h} (hz : Basis z) (hs : Strict z h) (i : Face) (j : Slot)
    (hj : A z (i,j) ≤ 0) : 0 < A z (i,j+2) ∧ 0 < A z (i,j+3) := by
  have r := recurrence hz i j
  have p := nonnegPair hz hs i (j+2)
  rw [(by decide : ∀ k : Slot, k+2+1=k+3) j] at p
  have hm : 0 < A z (i,j+2) * A z (i,j+3) := by omega
  rcases mul_pos_iff.mp hm with v | v
  · exact v
  · omega

private lemma rowSum {z h} (hz : Basis z) (hs : Strict z h) (i : Face) :
    ∑ j : Slot, A z (i,j) = 3 := by
  have ex : ∃ j : Slot, A z (i,j) ≤ 0 := by
    by_contra! H
    have r := recurrence hz i 0
    have s := mul_pos (H (0+2)) (H (0+3))
    have := H 0
    omega
  obtain ⟨j,hj⟩ := ex
  have zero : ∃ k : Slot, A z (i,k) = 0 := by
    by_contra! H
    obtain ⟨_,v⟩ := across hz hs i j hj
    have p := nonnegPair hz hs i j
    have q := nonnegPair hz hs i (j+4)
    rw [(by decide : ∀ k : Slot, k+4+1=k) j] at q
    have r := recurrence hz i (j+1)
    rw [(by decide : ∀ k : Slot, k+1+2=k+3) j,
      (by decide : ∀ k : Slot, k+1+3=k+4) j] at r
    have b := H j
    have c := H (j+1)
    have d := H (j+4)
    have := mul_pos v (show 0 < A z (i,j+4) by omega)
    omega
  obtain ⟨k,hk⟩ := zero
  obtain ⟨u,v⟩ := across hz hs i k hk.le
  have r := recurrence hz i k
  have m := mul_le_mul_of_nonneg_left (show 1 ≤ A z (i,k+3) by omega) u.le
  have n := mul_le_mul_of_nonneg_right (show 1 ≤ A z (i,k+2) by omega) v.le
  rw [mul_one] at m
  rw [one_mul] at n
  have s := recurrence hz i (k+1)
  rw [(by decide : ∀ j : Slot, j+1+2=j+3) k, (by decide : ∀ j : Slot, j+1+3=j+4) k,
    show A z (i,k+3) = 1 by omega, one_mul] at s
  rw [← Equiv.sum_comp (Equiv.addLeft k) (fun j => A z (i,j)), Fin.sum_univ_five]
  simp only [Equiv.coe_addLeft, add_zero]
  omega

private lemma positiveDegree {z h} (hz : Basis z) (hs : Strict z h) :
    ∃ e : Edge, 0 < L z (fun _ => 1) e := by
  have total : ∑ e : Edge, A z e = 36 := by
    rw [Fintype.sum_prod_type]
    simp [rowSum hz hs,Face]
  have rev : ∑ e : Edge, A z (opp e) = 36 := by
    let σ : Edge ≃ Edge := ⟨opp,opp,fun e => (table e).1,fun e => (table e).1⟩
    exact (Equiv.sum_comp σ (A z)).trans total
  by_contra! hn
  have he (e : Edge) : (2 : ℤ) ≤ A z e + A z (opp e) := by
    have f := hn e
    simp only [L, mul_one] at f
    exact_mod_cast (show (2 : ℝ) ≤ (A z e : ℝ) + A z (opp e) by linarith)
  have f := Finset.sum_le_sum (s := Finset.univ) (fun e _ => he e)
  rw [Finset.sum_add_distrib, total, rev] at f
  norm_num [Edge,Face,Slot] at f

private noncomputable def ratio (z : Face → Vec ℤ) (h : Face → ℝ) (e : Edge) :=
  L z (fun _ => 1) e / L z h e

private lemma extremal {z h} (hz : Basis z) (hs : Strict z h) (e : Edge)
    (hm : ∀ f, ratio z h f ≤ ratio z h e)
    (hl : ∀ f, ratio z h f = ratio z h e → L z h e ≤ L z h f) : 0 < A z e := by
  by_contra! ha
  obtain ⟨i,j⟩ := e
  have b : 0 < (A z (i,j+3) : ℝ) := by exact_mod_cast (across hz hs i j ha).2
  have a : (A z (i,j) : ℝ) ≤ 0 := by exact_mod_cast ha
  have shorter : L z h (i,j+3) < L z h (i,j) := by
    linarith only [splitL hz h i j, mul_pos b (pos hz hs (i,j+2)),
      mul_nonpos_of_nonpos_of_nonneg a (pos hz hs (i,j+1)).le]
  let g := fun k => ratio z h (i,j) * h k - 1
  have diff (f : Edge) :
      L z g f = ratio z h (i,j) * L z h f - L z (fun _ => 1) f := by
    unfold L g
    ring
  have nn (f : Edge) : 0 ≤ L z g f := by
    rw [diff,sub_nonneg]
    exact (div_le_iff₀ (pos hz hs f)).mp (hm f)
  have zero : L z g (i,j) = 0 := by
    rw [diff,ratio,div_mul_cancel₀ _ (pos hz hs (i,j)).ne',sub_self]
  have eq : L z g (i,j+3) = 0 := by
    linarith only [zero, splitL hz g i j, nn (i,j+3), mul_nonneg b.le (nn (i,j+2)),
      mul_nonpos_of_nonpos_of_nonneg a (nn (i,j+1))]
  apply shorter.not_ge
  apply hl
  rw [diff,sub_eq_zero] at eq
  exact (div_eq_iff (pos hz hs (i,j+3)).ne').mpr eq.symm

private lemma impossible {z h} (hz : Basis z) (hs : Strict z h) : False := by
  obtain ⟨f,hf⟩ := positiveDegree hz hs
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (ratio z h) ⟨f,Finset.mem_univ _⟩
  let s := Finset.univ.filter (fun e => ratio z h e = ratio z h m)
  have ms : m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  obtain ⟨e,he,hl⟩ := Finset.exists_min_image s (L z h) ⟨m,ms⟩
  have re := (Finset.mem_filter.mp he).2
  have maxe (k : Edge) : ratio z h k ≤ ratio z h e := by
    rw [re]
    exact hm k (Finset.mem_univ _)
  have mine (k : Edge) (hk : ratio z h k = ratio z h e) : L z h e ≤ L z h k :=
    hl k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.trans re⟩)
  have p := extremal hz hs e maxe mine
  have ro : ratio z h (opp e) = ratio z h e := by
    unfold ratio
    rw [reverse,reverse]
  have q : 0 < A z (opp e) := by
    apply extremal hz hs (opp e)
    · rw [ro]
      exact maxe
    · rw [ro,reverse]
      exact mine
  have hr : 0 < ratio z h e := lt_of_lt_of_le (div_pos hf (pos hz hs f)) (maxe f)
  have hd := (div_pos_iff_of_pos_right (pos hz hs e)).mp hr
  have hp : (1 : ℝ) ≤ A z e := by exact_mod_cast (show 1 ≤ A z e by omega)
  have hq : (1 : ℝ) ≤ A z (opp e) := by exact_mod_cast (show 1 ≤ A z (opp e) by omega)
  simp only [L,mul_one] at hd
  linarith

end OMA.S_mo_225012.Helper

open OMA.S_mo_225012.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_225012.main := by
  rintro ⟨z,h,hz,hs,_⟩
  exact impossible (z := z) (h := h) hz (fun e i a b c => sub_pos.mpr (hs e i a b c))
