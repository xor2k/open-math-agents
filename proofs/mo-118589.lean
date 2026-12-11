import OMAStatements.S_mo_118589

namespace OMA.S_mo_118589.Sol

open OMA.S_mo_118589

private lemma symTrace_eq_sum (n d : ℕ) (x : Fin n → ℂ) :
    symTrace n x d = ∑ e ∈ Finset.Nat.antidiagonalTuple n d, ∏ i, x i ^ e i := by
  unfold symTrace
  rw [Finset.sum_eq_multiset_sum]
  rfl

private lemma symTrace_zero_zero (x : Fin 0 → ℂ) : symTrace 0 x 0 = 1 := by
  simp [symTrace, List.Nat.antidiagonalTuple_zero_zero]

private lemma symTrace_zero_succ (x : Fin 0 → ℂ) (d : ℕ) : symTrace 0 x (d + 1) = 0 := by
  simp [symTrace, List.Nat.antidiagonalTuple_zero_succ]

private lemma symTrace_zero_right (n : ℕ) (x : Fin n → ℂ) : symTrace n x 0 = 1 := by
  simp [symTrace, List.Nat.antidiagonalTuple_zero_right]

private lemma star_symTrace (n : ℕ) (x : Fin n → ℂ) (d : ℕ) :
    star (symTrace n x d) = symTrace n (fun i => star (x i)) d := by
  simp only [symTrace_eq_sum, star_sum, star_prod, star_pow]

private lemma symTrace_succ_succ (n d : ℕ) (x : Fin (n + 1) → ℂ) :
    symTrace (n + 1) x (d + 1) =
      symTrace n (fun i => x i.succ) (d + 1) + x 0 * symTrace (n + 1) x d := by
  simp only [symTrace_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Nat.antidiagonalTuple (n + 1) (d + 1))
    (fun e => e 0 = 0)]
  congr 1
  · refine Finset.sum_nbij' (fun e i => e i.succ) (fun e' => Fin.cons 0 e') ?_ ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at he
      rw [Finset.Nat.mem_antidiagonalTuple]
      have hsum := he.1
      rw [Fin.sum_univ_succ, he.2, zero_add] at hsum
      exact hsum
    · intro e' he'
      rw [Finset.Nat.mem_antidiagonalTuple] at he'
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, rfl⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
      simpa using he'
    · intro e he
      rw [Finset.mem_filter] at he
      ext i
      refine Fin.cases ?_ ?_ i
      · exact he.2.symm
      · intro j; rfl
    · intro e' _
      ext i
      rfl
    · intro e he
      rw [Finset.mem_filter] at he
      rw [Fin.prod_univ_succ, he.2, pow_zero, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun e => Function.update e 0 (e 0 - 1))
      (fun e' => Function.update e' 0 (e' 0 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at he
      rw [Finset.Nat.mem_antidiagonalTuple]
      have hpos : 0 < e 0 := Nat.pos_of_ne_zero he.2
      have hsum := he.1
      rw [Fin.sum_univ_succ] at hsum ⊢
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      omega
    · intro e' he'
      rw [Finset.Nat.mem_antidiagonalTuple] at he'
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, by simp⟩
      rw [Fin.sum_univ_succ] at he' ⊢
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      omega
    · intro e he
      rw [Finset.mem_filter] at he
      have hpos : 0 < e 0 := Nat.pos_of_ne_zero he.2
      ext i
      refine Fin.cases ?_ ?_ i
      · simp; omega
      · intro j; simp [Function.update_of_ne (Fin.succ_ne_zero _)]
    · intro e' _
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp [Function.update_of_ne (Fin.succ_ne_zero _)]
    · intro e he
      rw [Finset.mem_filter] at he
      have hpos : 0 < e 0 := Nat.pos_of_ne_zero he.2
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]

private lemma norm_symTrace_le (n d : ℕ) (x : Fin n → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ i, ‖x i‖ ≤ M) :
    ‖symTrace n x d‖ ≤ ((d : ℝ) + 1) ^ n * M ^ d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [symTrace_zero_zero]
    | succ d =>
      rw [symTrace_zero_succ, norm_zero]
      positivity
  | succ n ih =>
    induction d with
    | zero => simp [symTrace_zero_right]
    | succ d ihd =>
      rw [symTrace_succ_succ]
      have h1 : ‖symTrace n (fun i => x i.succ) (d + 1)‖ ≤
          (((d + 1 : ℕ) : ℝ) + 1) ^ n * M ^ (d + 1) :=
        ih (d + 1) (fun i => x i.succ) (fun i => hx i.succ)
      have h2 : ‖x 0 * symTrace (n + 1) x d‖ ≤
          M * (((d : ℝ) + 1) ^ (n + 1) * M ^ d) := by
        rw [norm_mul]
        exact mul_le_mul (hx 0) ihd (norm_nonneg _) hM
      calc
        ‖symTrace n (fun i => x i.succ) (d + 1) + x 0 * symTrace (n + 1) x d‖
            ≤ ‖symTrace n (fun i => x i.succ) (d + 1)‖ + ‖x 0 * symTrace (n + 1) x d‖ :=
          norm_add_le _ _
        _ ≤ (((d + 1 : ℕ) : ℝ) + 1) ^ n * M ^ (d + 1) +
            M * (((d : ℝ) + 1) ^ (n + 1) * M ^ d) := add_le_add h1 h2
        _ = (((d : ℝ) + 2) ^ n + ((d : ℝ) + 1) ^ (n + 1)) * M ^ (d + 1) := by
          push_cast; ring
        _ ≤ ((d : ℝ) + 2) ^ (n + 1) * M ^ (d + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM _)
          have hd : (d : ℝ) + 1 ≤ (d : ℝ) + 2 := by linarith
          have hp : ((d : ℝ) + 1) ^ n ≤ ((d : ℝ) + 2) ^ n :=
            pow_le_pow_left₀ (by positivity) hd n
          calc
            ((d : ℝ) + 2) ^ n + ((d : ℝ) + 1) ^ (n + 1)
                = ((d : ℝ) + 2) ^ n + ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ n := by ring
            _ ≤ ((d : ℝ) + 2) ^ n + ((d : ℝ) + 1) * ((d : ℝ) + 2) ^ n := by
              gcongr
            _ = ((d : ℝ) + 2) ^ (n + 1) := by ring
        _ = (((d + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * M ^ (d + 1) := by push_cast; ring

private lemma summable_succ_pow_mul_geometric (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun d : ℕ => ((d : ℝ) + 1) ^ k * r ^ d) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) (fun d hd => ?_)
    have hd0 : d ≠ 0 := by simpa using hd
    simp [zero_pow hd0]
  · have hs : Summable (fun d : ℕ => (d : ℝ) ^ k * r ^ d) :=
      summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_of_nonneg hr0] using hr1)
    have hs1 : Summable (fun d : ℕ => ((d + 1 : ℕ) : ℝ) ^ k * r ^ (d + 1)) :=
      (summable_nat_add_iff 1).mpr hs
    have hs2 := hs1.mul_left r⁻¹
    refine hs2.congr (fun d => ?_)
    push_cast
    rw [pow_succ' r d]
    field_simp [hrpos.ne'] <;> ring

private lemma summable_symTrace_mul (n m : ℕ) (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ)
    (ht : ∀ i j, ‖t * x i * y j‖ < 1) :
    Summable (fun d => symTrace n x d * symTrace m y d * t ^ d) := by
  cases n with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) (fun d hd => ?_)
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · simp at hd
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [symTrace_zero_succ]
  | succ n =>
    cases m with
    | zero =>
      refine summable_of_ne_finset_zero (s := {0}) (fun d hd => ?_)
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hd
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp [symTrace_zero_succ]
    | succ m =>
      obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
      obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => ‖y j‖) Finset.univ_nonempty
      set Mx := ‖x i0‖
      set My := ‖y j0‖
      set r := ‖t‖ * Mx * My
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := by
        simpa [r, Mx, My, norm_mul, mul_assoc] using ht i0 j0
      refine (summable_succ_pow_mul_geometric (n + 1 + (m + 1)) hr0 hr1).of_norm_bounded (fun d => ?_)
      have hnx : ‖symTrace (n + 1) x d‖ ≤ ((d : ℝ) + 1) ^ (n + 1) * Mx ^ d :=
        norm_symTrace_le (n + 1) d x Mx (norm_nonneg _) (fun i => hi0 i (Finset.mem_univ i))
      have hmy : ‖symTrace (m + 1) y d‖ ≤ ((d : ℝ) + 1) ^ (m + 1) * My ^ d :=
        norm_symTrace_le (m + 1) d y My (norm_nonneg _) (fun j => hj0 j (Finset.mem_univ j))
      calc
        ‖symTrace (n + 1) x d * symTrace (m + 1) y d * t ^ d‖
            = ‖symTrace (n + 1) x d‖ * ‖symTrace (m + 1) y d‖ * ‖t‖ ^ d := by
          simp [norm_pow]
        _ ≤ (((d : ℝ) + 1) ^ (n + 1) * Mx ^ d) * (((d : ℝ) + 1) ^ (m + 1) * My ^ d) * ‖t‖ ^ d := by
          gcongr
        _ = ((d : ℝ) + 1) ^ (n + 1 + (m + 1)) * r ^ d := by
          rw [pow_add, mul_pow, mul_pow]
          ring

private lemma hasSum_at_zero {f : ℕ → ℂ} (h0 : f 0 = 1)
    (hs : ∀ d : ℕ, f (d + 1) = 0) : HasSum f 1 := by
  rw [← h0]
  refine hasSum_single (f := f) 0 (fun d hd => ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  exact hs k

private lemma hasSum_symTrace_mul :
    ∀ (k n m : ℕ), n + m = k → ∀ (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ),
      (∀ i j, ‖t * x i * y j‖ < 1) →
      HasSum (fun d => symTrace n x d * symTrace m y d * t ^ d) (evaluation n m x y t) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n m hnm x y t ht
    cases n with
    | zero =>
      rw [evaluation]
      apply hasSum_at_zero
      · simp [symTrace_zero_zero, symTrace_zero_right]
      · intro d
        simp [symTrace_zero_succ]
    | succ n =>
      cases m with
      | zero =>
        rw [evaluation]
        apply hasSum_at_zero
        · simp [symTrace_zero_zero, symTrace_zero_right]
        · intro d
          simp [symTrace_zero_succ]
      | succ m =>
        let x' : Fin n → ℂ := fun i => x i.succ
        let y' : Fin m → ℂ := fun j => y j.succ
        have H1 : HasSum (fun d => symTrace n x' d * symTrace (m + 1) y d * t ^ d)
            (evaluation n (m + 1) x' y t) :=
          ih (n + (m + 1)) (by omega) n (m + 1) rfl x' y t (fun i j => ht i.succ j)
        have H2 : HasSum (fun d => symTrace (n + 1) x d * symTrace m y' d * t ^ d)
            (evaluation (n + 1) m x y' t) :=
          ih ((n + 1) + m) (by omega) (n + 1) m rfl x y' t (fun i j => ht i j.succ)
        have H3 : HasSum (fun d => symTrace n x' d * symTrace m y' d * t ^ d)
            (evaluation n m x' y' t) :=
          ih (n + m) (by omega) n m rfl x' y' t (fun i j => ht i.succ j.succ)
        let f : ℕ → ℂ := fun d => symTrace (n + 1) x d * symTrace (m + 1) y d * t ^ d
        have HS : Summable f := summable_symTrace_mul (n + 1) (m + 1) x y t ht
        set S := ∑' d, f d
        have HF : HasSum f S := HS.hasSum
        let c : ℂ := t * x 0 * y 0
        let g : ℕ → ℂ := fun d => match d with | 0 => 0 | d + 1 => c * f d
        have HG : HasSum g (c * S) := by
          have hc : HasSum (fun d => g (d + 1)) (c * S) := HF.mul_left c
          have h0 : (∑ i ∈ Finset.range 1, g i) = 0 := by simp [g]
          apply (hasSum_nat_add_iff' 1).mp
          rwa [h0, sub_zero]
        have Hsub : HasSum (fun d => f d - g d) (S - c * S) := HF.sub HG
        have Hrhs : HasSum (fun d =>
            symTrace n x' d * symTrace (m + 1) y d * t ^ d +
            symTrace (n + 1) x d * symTrace m y' d * t ^ d -
            symTrace n x' d * symTrace m y' d * t ^ d)
            (evaluation n (m + 1) x' y t + evaluation (n + 1) m x y' t -
              evaluation n m x' y' t) :=
          (H1.add H2).sub H3
        have Hsub_eq : HasSum (fun d => f d - g d)
            (evaluation n (m + 1) x' y t + evaluation (n + 1) m x y' t -
              evaluation n m x' y' t) := by
          refine Hrhs.congr_fun (fun d => ?_)
          cases d with
          | zero =>
            simp [f, g, symTrace_zero_right]
          | succ d =>
            dsimp only [f, g, c, x', y']
            simp only [symTrace_succ_succ n d x, symTrace_succ_succ m d y, pow_succ t d]
            ring
        have heq : S - c * S =
            evaluation n (m + 1) x' y t + evaluation (n + 1) m x y' t -
              evaluation n m x' y' t :=
          Hsub.unique Hsub_eq
        have hne : 1 - c ≠ 0 := by
          intro hzero
          have hc1 : c = 1 := sub_eq_zero.mp hzero |>.symm
          have hlt := ht 0 0
          change ‖c‖ < 1 at hlt
          rw [hc1, norm_one] at hlt
          exact lt_irrefl 1 hlt
        have hS : S = evaluation (n + 1) (m + 1) x y t := by
          rw [evaluation]
          apply eq_div_of_mul_eq hne
          calc
            S * (1 - c) = S - c * S := by ring
            _ = evaluation n (m + 1) x' y t + evaluation (n + 1) m x y' t -
                  evaluation n m x' y' t := heq
        rwa [← hS]

end OMA.S_mo_118589.Sol

theorem OMA.solution : type_of% @OMA.S_mo_118589.main := by
  intro n _ α t ht
  have h := OMA.S_mo_118589.Sol.hasSum_symTrace_mul (n + n) n n rfl
    (OMA.S_mo_118589.wedgeEigenvalues n α)
    (fun j => star (OMA.S_mo_118589.wedgeEigenvalues n α j)) t ht
  refine h.congr_fun (fun d => ?_)
  simp [OMA.S_mo_118589.rectangularTrace, OMA.S_mo_118589.Sol.star_symTrace]
