import OMAStatements.S_mo_11662
import Mathlib

namespace OMA.S_mo_11662.SolutionHelpers

open scoped BigOperators

private def additive {V : Type*} [AddCommGroup V] (f : V → V)
    (hf : ∀ x y, f (x + y) = f x + f y) : V →+ V where
  toFun := f
  map_add' := hf
  map_zero' := by
    have h : f 0 + 0 = f 0 + f 0 := by simpa using hf 0 0
    exact (add_left_cancel h).symm

section Weyl

variable {K V : Type} [Field K] [AddCommGroup V] {n : ℕ}
variable (M : RightWeylModule K n V)

private lemma smul_zero (c : K) : M.smul c 0 = 0 :=
  (additive (M.smul c) (M.smul_add c)).map_zero

private lemma zero_smul (u : V) : M.smul 0 u = 0 := by
  have h : M.smul 0 u + 0 = M.smul 0 u + M.smul 0 u := by
    simpa using M.add_smul 0 0 u
  exact (add_left_cancel h).symm

private lemma smul_sub (c : K) (u w : V) :
    M.smul c (u - w) = M.smul c u - M.smul c w :=
  (additive (M.smul c) (M.smul_add c)).map_sub u w

private lemma sub_smul (c d : K) (u : V) :
    M.smul (c - d) u = M.smul c u - M.smul d u := by
  have h : M.smul (c - d) u + M.smul d u = M.smul c u := by
    rw [← M.add_smul, sub_add_cancel]
  exact eq_sub_of_add_eq h

private lemma x_zero (i : Fin n) : M.actX i 0 = 0 :=
  (additive (M.actX i) (M.actX_add i)).map_zero

private lemma d_zero (i : Fin n) : M.actD i 0 = 0 :=
  (additive (M.actD i) (M.actD_add i)).map_zero

private lemma x_sub (i : Fin n) (u w : V) :
    M.actX i (u - w) = M.actX i u - M.actX i w :=
  (additive (M.actX i) (M.actX_add i)).map_sub u w

private lemma pow_zero (i : Fin n) (k : ℕ) : actXPow M i k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [actXPow, ih, x_zero]

private lemma pow_sub (i : Fin n) (k : ℕ) (u w : V) :
    actXPow M i k (u - w) = actXPow M i k u - actXPow M i k w := by
  induction k with
  | zero => rfl
  | succ k ih => simp [actXPow, ih, x_sub]

private lemma pow_smul (i : Fin n) (k : ℕ) (c : K) (u : V) :
    actXPow M i k (M.smul c u) = M.smul c (actXPow M i k u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [actXPow, ih, M.actX_smul]

private lemma x_pow (i j : Fin n) (k : ℕ) (u : V) :
    M.actX i (actXPow M j k u) = actXPow M j k (M.actX i u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [actXPow]
    rw [M.actX_comm j i, ih]

private lemma monomialAux_zero (m : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) :
    actMonomialAux M m k hk 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [actMonomialAux, ih, pow_zero]

private lemma monomial_zero (m : Fin n → ℕ) : actMonomial M m 0 = 0 :=
  monomialAux_zero M m n (le_refl n)

private lemma monomialAux_congr {m q : Fin n → ℕ} (k : ℕ) (hk : k ≤ n) (u : V)
    (h : ∀ j : Fin n, j.val < k → m j = q j) :
    actMonomialAux M m k hk u = actMonomialAux M q k hk u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [actMonomialAux]
    rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    rw [ih (Nat.le_of_succ_le hk) (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private lemma x_monomialAux (i : Fin n) (m : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) (u : V) :
    M.actX i (actMonomialAux M m k hk u) = actMonomialAux M m k hk (M.actX i u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [actMonomialAux, x_pow, ih]

private lemma x_monomialAux_dec (i : Fin n) (m : Fin n → ℕ) (hi : m i ≠ 0)
    (k : ℕ) (hk : k ≤ n) (hik : i.val < k) (u : V) :
    M.actX i (actMonomialAux M (fun j => if j = i then m i - 1 else m j) k hk u) =
      actMonomialAux M m k hk u := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [actMonomialAux]
    by_cases hki : (⟨k, hk⟩ : Fin n) = i
    · have hval : k = i.val := congrArg Fin.val hki
      have hp : actMonomialAux M (fun j => if j = i then m i - 1 else m j) k
          (Nat.le_of_succ_le hk) u = actMonomialAux M m k (Nat.le_of_succ_le hk) u := by
        apply monomialAux_congr
        intro j hj
        have hji : j ≠ i := by
          intro h
          have := congrArg Fin.val h
          omega
        simp [hji]
      rw [hp, hki, if_pos rfl]
      change actXPow M i (m i - 1 + 1) _ = actXPow M i (m i) _
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    · have hv : k ≠ i.val := fun h => hki (Fin.ext h)
      rw [if_neg hki, x_pow, ih (Nat.le_of_succ_le hk) (by omega)]

private lemma x_deriv (m : Fin n → ℕ) (i : Fin n) (u : V) :
    M.actX i (actDerivMonomial M m i u) = M.smul (m i : K) (actMonomial M m u) := by
  by_cases hi : m i = 0
  · simp [actDerivMonomial, hi, x_zero, zero_smul]
  · simp only [actDerivMonomial, if_neg hi, M.actX_smul, actMonomial]
    rw [x_monomialAux_dec M i m hi n (le_refl n) i.isLt u]

private lemma deriv_zero (m : Fin n → ℕ) (i : Fin n) :
    actDerivMonomial M m i 0 = 0 := by
  simp [actDerivMonomial, monomial_zero, smul_zero]

private lemma deriv_x (m : Fin n → ℕ) (i : Fin n) (u : V) :
    actDerivMonomial M m i (M.actX i u) = M.smul (m i : K) (actMonomial M m u) := by
  rw [← x_deriv M m i u]
  unfold actDerivMonomial
  split_ifs
  · rw [x_zero]
  · rw [M.actX_smul]
    exact congrArg (M.smul (m i : K))
      (x_monomialAux M i (fun j => if j = i then m i - 1 else m j) n (le_refl n) u).symm

private def euler (i : Fin n) (u : V) : V := M.actD i (M.actX i u)

private lemma euler_x (i j : Fin n) (u : V) :
    euler M i (M.actX j u) = M.actX j (euler M i u) - (if j = i then M.actX j u else 0) := by
  have h := M.weyl_comm j i (M.actX i u)
  have he : M.actX j (M.actD i (M.actX i u)) - M.actD i (M.actX j (M.actX i u)) =
      if j = i then M.actX j u else 0 := by
    by_cases hji : j = i
    · subst j
      simpa using h
    · simpa [hji] using h
  unfold euler
  rw [M.actX_comm j i]
  apply eq_sub_of_add_eq
  rw [add_comm]
  exact (sub_eq_iff_eq_add.mp he).symm

private lemma euler_pow_ne {i j : Fin n} (h : j ≠ i) (k : ℕ) (u : V) :
    euler M i (actXPow M j k u) = actXPow M j k (euler M i u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [actXPow, euler_x, h, ih]

private lemma euler_pow (i : Fin n) (k : ℕ) (u : V) :
    euler M i (actXPow M i k u) =
      actXPow M i k (euler M i u) - M.smul (k : K) (actXPow M i k u) := by
  induction k with
  | zero => simp [actXPow, zero_smul]
  | succ k ih =>
    simp only [actXPow, euler_x, ih, x_sub, M.actX_smul,
      Nat.cast_succ, M.add_smul, M.one_smul]
    abel

private lemma euler_aux (i : Fin n) (m : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) (u : V) :
    euler M i (actMonomialAux M m k hk u) = actMonomialAux M m k hk (euler M i u) -
      (if i.val < k then M.smul (m i : K) (actMonomialAux M m k hk u) else 0) := by
  induction k with
  | zero => simp [actMonomialAux]
  | succ k ih =>
    simp only [actMonomialAux]
    by_cases hki : (⟨k, hk⟩ : Fin n) = i
    · have hv : k = i.val := congrArg Fin.val hki
      have hlt : i.val < k + 1 := by omega
      have hn : ¬ i.val < k := by omega
      rw [hki, if_pos hlt, euler_pow, ih, if_neg hn, sub_zero]
    · have hv : k ≠ i.val := fun h => hki (Fin.ext h)
      have hlt : i.val < k + 1 ↔ i.val < k := by omega
      rw [euler_pow_ne M hki, ih]
      simp only [hlt]
      split_ifs <;> simp [pow_sub, pow_smul]

private lemma euler_monomial (m : Fin n → ℕ) (i : Fin n) (u : V) :
    M.actD i (M.actX i (actMonomial M m u)) =
      actMonomial M m (M.actD i (M.actX i u)) -
        M.smul (m i : K) (actMonomial M m u) := by
  simpa only [euler, actMonomial, if_pos i.isLt] using euler_aux M i m n (le_refl n) u

private lemma graph_s (m : Fin n → ℕ) (u : V) (j r : ℕ) :
    graphActS M m (graphSingle u j) r =
      graphSingle (actMonomial M m u) (j + 1) r + M.smul (j : K) (graphSingle u j r) := by
  cases r with
  | zero =>
    by_cases h : 0 = j
    · subst j
      simp [graphActS, graphActDt, graphSingle, zero_smul]
    · simp [graphActS, graphActDt, graphSingle, h, smul_zero]
  | succ r =>
    by_cases h : r = j <;> by_cases h' : r + 1 = j
    all_goals simp [graphActS, graphActDt, graphActT, graphSingle,
      h, h', monomial_zero, smul_zero]

private lemma graph_dx (m : Fin n → ℕ) (i : Fin n) (u : V) (j r : ℕ) :
    graphActD M m i (graphActX M i (graphSingle u j)) r =
      graphSingle (euler M i u) j r -
        M.smul (m i : K) (graphSingle (actMonomial M m u) (j + 1) r) := by
  cases r with
  | zero =>
    have hs : ¬ 0 = j + 1 := by omega
    simp only [graphActD, graphActX, graphSingle, if_neg hs, smul_zero, sub_zero]
    split_ifs <;> simp [x_zero, d_zero, euler]
  | succ r =>
    by_cases h : r = j <;> by_cases h' : r + 1 = j <;>
      simp [graphActD, graphActX, graphSingle, h, h', smul_zero, x_zero, d_zero,
        euler, deriv_zero, deriv_x]

private lemma graph_n (i : Fin n) (u : V) (j r : ℕ) (ν : K) :
    graphSingle (euler M i u - M.smul ν u) j r =
      graphSingle (euler M i u) j r - M.smul ν (graphSingle u j r) := by
  by_cases h : r = j <;> simp [graphSingle, h, smul_zero]

private lemma graph_identity (m : Fin n → ℕ) (i : Fin n) (u : V) (j : ℕ) (ν : K) :
    graphActD M m i (graphActX M i (graphSingle u j)) =
      fun r => graphSingle (euler M i u - M.smul ν u) j r +
        graphSmul M ν (graphSingle u j) r -
        graphSmul M (m i : K) (fun r' =>
          graphActS M m (graphSingle u j) r' - graphSmul M (j : K) (graphSingle u j) r') r := by
  funext r
  simp only [graphSmul, graph_dx, graph_n, graph_s, sub_add_cancel, add_sub_cancel_right]

private lemma graph_special (m : Fin n → ℕ) (i : Fin n) (u : V) (j : ℕ) (ν α : K)
    (hν : ν = (m i : K) * (α - (j : K))) :
    graphActD M m i (graphActX M i (graphSingle u j)) =
      fun r => graphSingle (euler M i u - M.smul ν u) j r -
        graphSmul M (m i : K) (fun r' =>
          graphActS M m (graphSingle u j) r' - graphSmul M α (graphSingle u j) r') r := by
  funext r
  simp only [graphSmul, graph_dx, graph_n, graph_s]
  simp only [hν, M.mul_smul, sub_smul, smul_sub, M.smul_add]
  abel

end Weyl

section Nilpotence

variable {W : Type*}

private lemma iter_comm (T F : W → W) (h : ∀ u, T (F u) = F (T u)) (p : ℕ) (u : W) :
    iterEnd T p (F u) = F (iterEnd T p u) := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [iterEnd, ih, h]

private lemma iter_add (T : W → W) (a b : ℕ) (u : W) :
    iterEnd T (a + b) u = iterEnd T a (iterEnd T b u) := by
  induction a with
  | zero => simp [iterEnd]
  | succ a ih => simp [Nat.succ_add, iterEnd, ih]

private lemma fold_comm {n : ℕ} (I : Finset (Fin n)) (F : Fin n → W → W)
    (T : W → W) (h : ∀ i u, T (F i u) = F i (T u))
    (k : ℕ) (hk : k ≤ n) (u : W) :
    T (applyProdAux I F k hk u) = applyProdAux I F k hk (T u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [applyProdAux]
    split_ifs <;> simp [h, ih]

private lemma fold_zero [Zero W] {n : ℕ} (I : Finset (Fin n)) (F : Fin n → W → W)
    (h : ∀ i, F i 0 = 0) (k : ℕ) (hk : k ≤ n) :
    applyProdAux I F k hk 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [applyProdAux]
    split_ifs <;> simp [ih, h]

private lemma single_step {K : Type} [Field K] [AddCommGroup W]
    (smul : K → W → W) (hz : ∀ c, smul c 0 = 0)
    (hmul : ∀ c d u, smul (c * d) u = smul c (smul d u))
    (hone : ∀ u, smul 1 u = u)
    (S N : W → W) (m : K) (hm : m ≠ 0) (p : ℕ) (u : W)
    (hS : ∀ c x, S (smul c x) = smul c (S x))
    (hN : ∀ c x, N (smul c x) = smul c (N x))
    (hSN : ∀ x, S (N x) = N (S x))
    (hrel : N u - smul m (S u) = 0) (hp : iterEnd N p u = 0) :
    iterEnd S p u = 0 := by
  have he : N u = smul m (S u) := sub_eq_zero.mp hrel
  have hpowers (r : ℕ) : iterEnd N r u = smul (m ^ r) (iterEnd S r u) := by
    induction r with
    | zero => simp [iterEnd, hone]
    | succ r ih =>
      calc
        iterEnd N (r + 1) u = N (iterEnd N r u) := rfl
        _ = smul (m ^ r) (iterEnd S r (N u)) := by
          rw [ih, hN, iter_comm S N hSN]
        _ = smul (m ^ (r + 1)) (iterEnd S (r + 1) u) := by
          rw [he, iter_comm S (smul m) (hS m), iter_comm S S (fun _ => rfl), pow_succ, hmul]
          rfl
  have hzero : smul (m ^ p) (iterEnd S p u) = 0 := (hpowers p).symm.trans hp
  have h := congrArg (smul (m ^ p)⁻¹) hzero
  rwa [← hmul, inv_mul_cancel₀ (pow_ne_zero p hm), hone, hz] at h

private lemma nilpotence {K : Type} [Field K] [AddCommGroup W]
    (smul : K → W → W) (ha : ∀ c u w, smul c (u + w) = smul c u + smul c w)
    (hmul : ∀ c d u, smul (c * d) u = smul c (smul d u))
    (hone : ∀ u, smul 1 u = u)
    {n : ℕ} (I : Finset (Fin n)) (m : Fin n → K) (p : Fin n → ℕ)
    (S : W → W) (N : Fin n → W → W)
    (hSa : ∀ u w, S (u + w) = S u + S w)
    (hS : ∀ c u, S (smul c u) = smul c (S u))
    (hNa : ∀ i u w, N i (u + w) = N i u + N i w)
    (hN : ∀ i c u, N i (smul c u) = smul c (N i u))
    (hSN : ∀ i u, S (N i u) = N i (S u))
    (hNN : ∀ i j u, N i (N j u) = N j (N i u))
    (hm : ∀ i ∈ I, m i ≠ 0) (v : W)
    (hp : ∀ i ∈ I, iterEnd (N i) (p i) v = 0)
    (hprod : applyProd I (fun i u => N i u - smul (m i) (S u)) v = 0) :
    iterEnd S (∑ i ∈ I, p i) v = 0 := by
  let F : Fin n → W → W := fun i u => N i u - smul (m i) (S u)
  have hz (c : K) : smul c 0 = 0 := (additive (smul c) (ha c)).map_zero
  have hS0 : S 0 = 0 := (additive S hSa).map_zero
  have hN0 (i : Fin n) : N i 0 = 0 := (additive (N i) (hNa i)).map_zero
  have hSsub (u w : W) : S (u - w) = S u - S w := (additive S hSa).map_sub u w
  have hNsub (i : Fin n) (u w : W) : N i (u - w) = N i u - N i w :=
    (additive (N i) (hNa i)).map_sub u w
  have hF0 (i : Fin n) : F i 0 = 0 := by simp [F, hN0, hS0, hz]
  have hSF (i : Fin n) (u : W) : S (F i u) = F i (S u) := by
    dsimp [F]
    rw [hSsub, hSN, hS]
  have hNF (i j : Fin n) (u : W) : N i (F j u) = F j (N i u) := by
    dsimp [F]
    rw [hNsub, hNN, hN, hSN]
  have hSz (r : ℕ) : iterEnd S r 0 = 0 := by
    induction r with
    | zero => rfl
    | succ r ih => simp [iterEnd, ih, hS0]
  let J (k : ℕ) := I.filter (fun i => i.val < k)
  have haux (k : ℕ) (hk : k ≤ n) (w : W)
      (hw : ∀ i ∈ I, iterEnd (N i) (p i) w = 0)
      (hFw : applyProdAux I F k hk w = 0) :
      iterEnd S (∑ i ∈ J k, p i) w = 0 := by
    induction k generalizing w with
    | zero => simpa [J, iterEnd, applyProdAux] using hFw
    | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hJ (j : Fin n) (hj : j ≠ i) : j ∈ J (k + 1) ↔ j ∈ J k := by
        have hne : j.val ≠ k := fun he => hj (Fin.ext he)
        simp only [J, Finset.mem_filter]
        have hlt : j.val < k + 1 ↔ j.val < k := by omega
        rw [hlt]
      have hni : i ∉ J k := by simp [J, i]
      by_cases hi : i ∈ I
      · have hset : J (k + 1) = insert i (J k) := by
          ext j
          by_cases hj : j = i
          · subst j
            simp [J, i, hi]
          · simp [hj, hJ j hj]
        let u := applyProdAux I F k hk' w
        have hi' : (⟨k, hk⟩ : Fin n) ∈ I := hi
        have hu : N i u - smul (m i) (S u) = 0 := by
          simpa only [applyProdAux, if_pos hi'] using hFw
        have hNu : iterEnd (N i) (p i) u = 0 := by
          dsimp [u]
          rw [iter_comm (N i) _ (fold_comm I F (N i) (hNF i) k hk'), hw i hi]
          exact fold_zero I F hF0 k hk'
        have hSu := single_step smul hz hmul hone S (N i) (m i) (hm i hi) (p i) u
          hS (hN i) (hSN i) hu hNu
        rw [hset, Finset.sum_insert hni, Nat.add_comm, iter_add]
        apply ih hk' (iterEnd S (p i) w)
        · intro j hj
          rw [iter_comm (N j) _ (fun x => (iter_comm S (N j) (hSN j) (p i) x).symm), hw j hj]
          exact hSz (p i)
        · rw [← iter_comm S _ (fold_comm I F S hSF k hk')]
          exact hSu
      · have hset : J (k + 1) = J k := by
          ext j
          by_cases hj : j = i
          · subst j
            simp [J, hi]
          · exact hJ j hj
        rw [hset]
        apply ih hk' w hw
        have hi' : (⟨k, hk⟩ : Fin n) ∉ I := hi
        simpa only [applyProdAux, if_neg hi'] using hFw
  have hfull : J n = I := by
    ext i
    simp [J]
  simpa only [hfull] using haux n (le_refl n) v hp hprod

end Nilpotence

end OMA.S_mo_11662.SolutionHelpers

open OMA.S_mo_11662 OMA.S_mo_11662.SolutionHelpers
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_11662.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n V _ M m i u
    exact ⟨x_deriv M m i u, euler_monomial M m i u⟩
  · intro K _ n V _ M m i u j ν α
    exact ⟨graph_identity M m i u j ν, graph_special M m i u j ν α⟩
  · intro n m α ν j h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change ν i - (m i : ℚ) ≤ (m i : ℚ) * (α - 1 - (j : ℚ))
      calc
        _ ≤ (m i : ℚ) * (α - (j : ℚ)) - (m i : ℚ) := sub_le_sub_right (h i) _
        _ = _ := by ring
    · intro hj i
      rw [Nat.cast_sub hj]
      simpa only [Nat.cast_one, show α - 1 - ((j : ℚ) - 1) = α - (j : ℚ) by ring] using h i
    · intro i
      rw [Nat.cast_succ, show α + 1 - ((j : ℚ) + 1) = α - (j : ℚ) by ring]
      exact h i
    · intro i
      change ν i - (m i : ℚ) ≤ (m i : ℚ) * (α - ((j + 1 : ℕ) : ℚ))
      rw [Nat.cast_succ]
      calc
        _ ≤ (m i : ℚ) * (α - (j : ℚ)) - (m i : ℚ) := sub_le_sub_right (h i) _
        _ = _ := by ring
    · intro i he hm
      have hpos : (0 : ℚ) < (m i : ℚ) := Nat.cast_pos.mpr hm
      refine ⟨α - 1 / (m i : ℚ), sub_lt_self _ (one_div_pos.mpr hpos), ?_⟩
      apply le_of_eq
      calc
        ν i - 1 = (m i : ℚ) * (α - (j : ℚ)) - (m i : ℚ) * (1 / (m i : ℚ)) := by
          rw [he, mul_one_div_cancel hpos.ne']
        _ = (m i : ℚ) * (α - 1 / (m i : ℚ) - (j : ℚ)) := by ring
  · intro K _ W _ smul ha _ hmul hone n I m p S N v hSa hS hNa hN hSN hNN hm hp hprod
    exact nilpotence smul ha hmul hone I m p S N hSa hS hNa hN hSN hNN hm v hp hprod
