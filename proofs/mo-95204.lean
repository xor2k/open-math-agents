import OMAStatements.S_mo_95204
import Mathlib

open OMA.S_mo_95204 Finset
open scoped BigOperators

namespace ChowProof

variable {d n : ℕ} (S : ProjectiveChowSystem d)

local instance : AddCommGroup (TotalCycle S) :=
  inferInstanceAs (AddCommGroup (∀ k : Fin (d + 1), S.A k.val))

private def additive {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G → H) (hf : ∀ x y, f (x + y) = f x + f y) : G →+ H where
  toFun := f
  map_add' := hf
  map_zero' := by have h := hf 0 0; simpa using (add_left_cancel (a := f 0) (by simpa using h.symm) : f 0 = 0)

private def step (k : ℕ) : S.A (k + 1) →+ S.A k :=
  additive (S.c1 k) (S.c1_add k)

private def degree : S.A 0 →+ ℤ :=
  additive S.deg S.deg_add

private def shift : Module.End ℤ (TotalCycle S) :=
  AddMonoidHom.toIntLinearMap (additive (hMap S) (by
    intro x y
    funext k
    change hMap S (x+y) k = hMap S x k + hMap S y k
    by_cases hk : k.val + 1 < d + 1
    · simp only [hMap, dif_pos hk]
      exact S.c1_add k.val (x ⟨k.val+1,hk⟩) (y ⟨k.val+1,hk⟩)
    · exact by simp [hMap, hk]))

private theorem shift_apply (x : TotalCycle S) : shift S x = hMap S x := rfl

private theorem powers (j : ℕ) (x : TotalCycle S) :
    (shift S ^ j) x = hPow S j x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, shift_apply, hPow]

private theorem vanish (j : ℕ) (x : TotalCycle S) (k : Fin (d+1))
    (hk : d < k.val + j) : hPow S j x k = 0 := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    rw [hPow, hMap]
    split
    · rename_i h
      rw [ih ⟨k.val+1,h⟩ (by dsimp; omega)]
      exact (step S k.val).map_zero
    · rfl

private theorem nilpotent (j : ℕ) (hj : d < j) : shift S ^ j = 0 := by
  apply LinearMap.ext
  intro x
  funext k
  rw [powers]
  exact vanish S j x k (by omega)

private theorem offDegree (j : ℕ) (k : Fin (d+1)) (hk : k.val + j ≠ d) :
    hPow S j (fundTotal S) k = 0 := by
  induction j generalizing k with
  | zero => simp [hPow, fundTotal, show k.val ≠ d by simpa using hk]
  | succ j ih =>
    rw [hPow, hMap]
    split
    · rename_i h
      rw [ih ⟨k.val+1,h⟩ (by dsimp; omega)]
      exact (step S k.val).map_zero
    · rfl

private theorem transport_step {A : ℕ → Type} (f : ∀ k, A (k+1) → A k)
    {a b k : ℕ} (u : a+1 = b) (v : a = k) (w : b = k+1) (x : A b) :
    f k (w ▸ x) = v ▸ f a (u.symm ▸ x) := by
  subst k
  subst b
  rfl

private theorem diagonal (j : ℕ) (hj : j ≤ d) (k : Fin (d+1)) (e : d-j = k.val) :
    hPow S j (fundTotal S) k = e ▸ S.iterC1Fund j hj := by
  induction j generalizing k with
  | zero =>
    rw [hPow, fundTotal, dif_pos (show k.val = d by omega), S.iterC1Fund_zero]
  | succ j ih =>
    have hk : k.val + 1 < d + 1 := by omega
    rw [hPow, hMap, dif_pos hk,
      ih (by omega) ⟨k.val+1,hk⟩ (by dsimp; omega), S.iterC1Fund_succ]
    exact transport_step S.c1 (by omega) _ _ _

private theorem positive :
    0 < S.deg (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩) := by
  rw [diagonal S d le_rfl _ (Nat.sub_self d)]
  exact S.deg_pos

private theorem natScale_eq {G : Type} [AddCommGroup G] (m : ℕ) (x : G) :
    natScale m x = m • x := by
  induction m with
  | zero => simp [natScale]
  | succ m ih => rw [natScale, succ_nsmul, ih]

private theorem intScale_eq {G : Type} [AddCommGroup G] (m : ℤ) (x : G) :
    intScale m x = m • x := by
  cases m <;> simp [intScale, natScale_eq]

private theorem torsion (j : Fin (d+1)) (m : ℤ)
    (hz : m • hPow S j.val (fundTotal S) = (0 : TotalCycle S)) : m = 0 := by
  have he : d - j.val + j.val = d := by omega
  let k : Fin (d+1) := ⟨0,Nat.zero_lt_succ d⟩
  have h := congrArg (fun x : TotalCycle S =>
    degree S ((shift S ^ (d-j.val)) x k)) hz
  change degree S (((shift S ^ (d-j.val)) (m • hPow S j.val (fundTotal S))) k) =
    degree S (((shift S ^ (d-j.val)) 0) k) at h
  rw [map_zsmul, map_zero] at h
  change degree S (m • (((shift S ^ (d-j.val)) (hPow S j.val (fundTotal S))) k)) =
    degree S 0 at h
  rw [map_zsmul, map_zero, ← powers, ← Module.End.mul_apply, ← pow_add, he, powers] at h
  change m • S.deg (hPow S d (fundTotal S) k) = (0 : ℤ) at h
  rw [zsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (positive S))

private def coeff (P : TruncPoly d) (j : ℕ) : ℤ :=
  if hj : j < d+1 then P ⟨j,hj⟩ else 0

private theorem sum_total (m : ℕ) (f : ℕ → TotalCycle S) :
    sumTotal S m f = (∑ j ∈ range m, f j : TotalCycle S) := by
  induction m with
  | zero => simp [sumTotal]; rfl
  | succ m ih => rw [sumTotal, sum_range_succ, ih]; rfl

private theorem eval_sum (P : TruncPoly d) (x : TotalCycle S) :
    evalOp S P x = (∑ j ∈ range (d+1), coeff P j • hPow S j x : TotalCycle S) := by
  rw [evalOp, sum_total]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [dif_pos h, coeff, dif_pos h]
  funext k
  exact intScale_eq _ _

private theorem inject_fund (P Q : TruncPoly d)
    (h : evalOp S P (fundTotal S) = evalOp S Q (fundTotal S)) : P = Q := by
  funext j
  have single (R : TruncPoly d) (k : Fin (d+1)) (hk : k.val + j.val = d) :
      evalOp S R (fundTotal S) k = R j • hPow S j.val (fundTotal S) k := by
    rw [eval_sum]
    let atK : TotalCycle S →+ S.A k.val := additive (fun x => x k) (fun _ _ => rfl)
    change atK (∑ j ∈ range (d+1), coeff R j • hPow S j (fundTotal S)) = _
    rw [map_sum]
    rw [sum_eq_single_of_mem j.val (mem_range.mpr j.isLt)]
    · simp [coeff, j.isLt, atK, additive]; rfl
    · intro b _ hb
      change coeff R b • hPow S b (fundTotal S) k = 0
      rw [offDegree S b k (by omega), smul_zero]
  have hz : (P j - Q j) • hPow S j.val (fundTotal S) = (0 : TotalCycle S) := by
    funext k
    change (P j - Q j) • hPow S j.val (fundTotal S) k = 0
    by_cases hk : k.val + j.val = d
    · rw [sub_smul, sub_eq_zero, ← single P k hk, ← single Q k hk, h]
    · rw [offDegree S j.val k hk, smul_zero]
  exact sub_eq_zero.mp (torsion S j _ hz)

private noncomputable def asPoly (P : TruncPoly d) : Polynomial ℤ :=
  ∑ j ∈ range (d+1), Polynomial.monomial j (coeff P j)

private theorem asPoly_coeff (P : TruncPoly d) (k : ℕ) :
    (asPoly P).coeff k = coeff P k := by
  rw [asPoly, Polynomial.finsetSum_coeff]
  by_cases hk : k < d+1
  · rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
    · simp
    · intro b _ hb
      simp [Polynomial.coeff_monomial, hb]
  · rw [coeff, dif_neg hk]
    exact sum_eq_zero fun b hb => by
      have hb' := mem_range.mp hb
      simp [Polynomial.coeff_monomial, show b ≠ k by omega]

private theorem sum_int (m : ℕ) (f : ℕ → ℤ) :
    sumInt m f = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp [sumInt]
  | succ m ih => rw [sumInt, sum_range_succ, ih]

private theorem mul_coeff (P Q : TruncPoly d) (k : ℕ) (hk : k < d+1) :
    coeff (tpMul P Q) k = (asPoly P * asPoly Q).coeff k := by
  rw [coeff, dif_pos hk, tpMul, sum_int, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  simp only [asPoly_coeff]
  have hi' := mem_range.mp hi
  simp [coeff, show i < d+1 by omega, show k-i < d+1 by omega]

private theorem aeval_sum (p : Polynomial ℤ) :
    Polynomial.aeval (shift S) p =
      ∑ j ∈ range (d+1), (p.coeff j : Module.End ℤ (TotalCycle S)) * shift S ^ j := by
  let m := max (d+1) (p.natDegree+1)
  have hm : p.natDegree < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ hm]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]
  symm
  apply sum_subset (range_mono (le_max_left _ _))
  intro j _ hj
  rw [nilpotent S j (by simp only [mem_range] at hj; omega), mul_zero]

private theorem aeval_congr (p q : Polynomial ℤ)
    (h : ∀ j < d+1, p.coeff j = q.coeff j) :
    Polynomial.aeval (shift S) p = Polynomial.aeval (shift S) q := by
  rw [aeval_sum, aeval_sum]
  exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

private theorem eval_poly (P : TruncPoly d) (x : TotalCycle S) :
    evalOp S P x = Polynomial.aeval (shift S) (asPoly P) x := by
  rw [eval_sum, aeval_sum, LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [Module.End.mul_apply, Module.End.intCast_apply, powers, asPoly_coeff]

private theorem eval_one (x : TotalCycle S) : evalOp S tpOne x = x := by
  rw [eval_poly, aeval_congr S (asPoly tpOne) 1, map_one]
  · rfl
  · intro j hj
    rw [asPoly_coeff, coeff, dif_pos hj]
    simp [tpOne, Polynomial.coeff_one]

private theorem eval_t (x : TotalCycle S) : evalOp S tpT x = hMap S x := by
  rw [eval_poly, aeval_congr S (asPoly tpT) Polynomial.X, Polynomial.aeval_X, shift_apply]
  intro j hj
  rw [asPoly_coeff, coeff, dif_pos hj]
  simp [tpT, Polynomial.coeff_X, eq_comm]

private theorem eval_add (P Q : TruncPoly d) (x : TotalCycle S) :
    evalOp S (tpAdd P Q) x = totalAdd S (evalOp S P x) (evalOp S Q x) := by
  rw [eval_poly, eval_poly S P, eval_poly S Q,
    aeval_congr S (asPoly (tpAdd P Q)) (asPoly P + asPoly Q), map_add]
  · rfl
  · intro j hj
    simp [asPoly_coeff, coeff, hj, tpAdd]

private theorem eval_mul (P Q : TruncPoly d) (x : TotalCycle S) :
    evalOp S (tpMul P Q) x = evalOp S P (evalOp S Q x) := by
  rw [eval_poly, eval_poly S Q, eval_poly S P,
    aeval_congr S (asPoly (tpMul P Q)) (asPoly P * asPoly Q), map_mul, Module.End.mul_apply]
  intro j hj
  rw [asPoly_coeff, mul_coeff P Q j hj]

section Push

variable {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n} {hdn : d ≤ n}
  (F : ProperPushforward hdn S T)

private def pushDegree (k : ℕ) : S.A k →+ T.A k :=
  additive (F.push k) (F.push_add k)

private def push : TotalCycle S →+ TotalCycle T :=
  additive (pushTotal F) (by
    intro x y
    funext k
    change pushTotal F (x+y) k = pushTotal F x k + pushTotal F y k
    by_cases hk : k.val < d+1
    · simp only [pushTotal, dif_pos hk]
      exact F.push_add k.val _ _
    · simp [pushTotal, hk])

private theorem push_shift (x : TotalCycle S) :
    pushTotal F (hMap S x) = hMap T (pushTotal F x) := by
  funext k
  by_cases hk : k.val + 1 < d+1
  · have hs : k.val < d+1 := by omega
    have ht : k.val + 1 < n+1 := by omega
    simp only [pushTotal, hMap, dif_pos hs, dif_pos ht, dif_pos hk, Fin.val_mk]
    exact F.push_c1 k.val _
  · have hz : pushTotal F (hMap S x) k = 0 := by
      by_cases hs : k.val < d+1
      · simp only [pushTotal, dif_pos hs, hMap, Fin.val_mk, dif_neg hk]
        exact (pushDegree F k.val).map_zero
      · simp [pushTotal, hs]
    rw [hz, hMap]
    split
    · simp only [pushTotal, Fin.val_mk, dif_neg hk]
      exact ((step T k.val).map_zero).symm
    · rfl

private theorem push_power (j : ℕ) (x : TotalCycle S) :
    pushTotal F (hPow S j x) = hPow T j (pushTotal F x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [hPow, hPow, push_shift, ih]

private theorem pad_coeff (hdn : d ≤ n) (P : TruncPoly d) (j : ℕ) :
    coeff (padPoly (n:=n) P) j = coeff P j := by
  by_cases hj : j < n+1
  · simp [coeff, hj, padPoly]
  · have hdj : ¬ j < d+1 := by omega
    simp [coeff, hj, hdj]

private theorem push_eval (P : TruncPoly d) (x : TotalCycle S) :
    pushTotal F (evalOp S P x) = evalOp T (padPoly P) (pushTotal F x) := by
  rw [eval_sum, eval_sum]
  change push F (∑ j ∈ range (d+1), coeff P j • hPow S j x) = _
  rw [map_sum]
  calc
    _ = ∑ j ∈ range (d+1), coeff P j • hPow T j (pushTotal F x) := by
      apply sum_congr rfl
      intro j _
      rw [map_zsmul]
      exact congrArg (fun y : TotalCycle T => coeff P j • y) (push_power F j x)
    _ = _ := by
      simp only [pad_coeff (hdn:=hdn)]
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      simp [coeff, show ¬ j < d+1 from hj ∘ mem_range.mpr]

end Push

private def lineSystem (d : ℕ) : ProjectiveChowSystem d where
  A := fun _ => ℤ
  instA := fun _ => inferInstance
  fund := 1
  c1 := fun _ x => x
  c1_add := by intros; rfl
  deg := id
  deg_add := by intros; rfl
  iterC1Fund := fun _ _ => 1
  iterC1Fund_zero := rfl
  iterC1Fund_succ := by intros; simp only [eq_rec_constant]
  deg_pos := by simp only [eq_rec_constant, id]; decide

private def quadGroup : ℕ → Type
  | 1 => ℤ × ℤ
  | _ => ℤ

local instance (k : ℕ) : AddCommGroup (quadGroup k) := by
  rcases k with _ | _ | k
  · exact inferInstanceAs (AddCommGroup ℤ)
  · exact inferInstanceAs (AddCommGroup (ℤ × ℤ))
  · exact inferInstanceAs (AddCommGroup ℤ)

private def quadStep : (k : ℕ) → quadGroup (k+1) → quadGroup k
  | 0, x => x.1 + x.2
  | 1, x => (x,x)
  | _+2, x => x

private def quadClass : (k : ℕ) → quadGroup k
  | 0 => (2 : ℤ)
  | 1 => (1,1)
  | _+2 => (1 : ℤ)

private def quadric : ProjectiveChowSystem 2 where
  A := quadGroup
  instA := fun _ => inferInstance
  fund := (1 : ℤ)
  c1 := quadStep
  c1_add := by
    intro k
    rcases k with _ | _ | k
    · intro x y
      change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2)
      abel
    · intros
      rfl
    · intros
      rfl
  deg := id
  deg_add := by intros; rfl
  iterC1Fund := fun j _ => quadClass (2-j)
  iterC1Fund_zero := rfl
  iterC1Fund_succ := by
    intro j hj
    change j+1 ≤ 2 at hj
    have hj' : j ≤ 1 := by omega
    interval_cases j <;> rfl
  deg_pos := by
    change (0 : ℤ) < 2
    decide

private theorem faithful (P Q : TruncPoly d)
    (h : ∀ x, evalOp S P x = evalOp S Q x) : P = Q :=
  inject_fund S P Q (h (fundTotal S))

private theorem nonzero_power : hPow S d (fundTotal S) ≠ totalZero S := by
  intro h
  have hh := positive S
  rw [h] at hh
  change 0 < degree S 0 at hh
  rw [map_zero] at hh
  exact (lt_irrefl 0) hh

end ChowProof

open ChowProof in
theorem OMA.solution : type_of% @OMA.S_mo_95204.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d S
    refine ⟨?_, nonzero_power S, eval_one S, eval_t S, eval_add S, eval_mul S,
      faithful S, inject_fund S, ?_⟩
    · intro x
      funext k
      exact vanish S (d+1) x k (by omega)
    · intro j m h
      apply torsion S j m
      funext k
      exact (intScale_eq m _).symm.trans (congrFun h k)
  · intro d n hdn S T F
    exact ⟨push_eval F, by rw [F.push_deg]; exact positive S⟩
  · refine ⟨quadric, ?_, ?_, faithful quadric⟩
    · rw [diagonal quadric 2 le_rfl _ (Nat.sub_self 2)]
      rfl
    · refine ⟨(1,-1), ?_, ?_⟩
      · change ((1,-1) : ℤ × ℤ) ≠ 0
        decide
      · rfl
  · intro d
    refine ⟨lineSystem d, ?_, faithful (lineSystem d)⟩
    rw [diagonal (lineSystem d) d le_rfl _ (Nat.sub_self d)]
    simp [lineSystem, eq_rec_constant]
