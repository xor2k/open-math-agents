import OMAStatements.S_oeis_a261061
import Mathlib

namespace OMA.P_oeis_a261061

open Finset Filter Topology

def sg (b : Bool) : ℤ := if b then 1 else -1

noncomputable def q (i : ℕ) : ℤ := (Nat.nth Nat.Prime (i + 1) : ℤ)

noncomputable def S (L : ℕ) : ℤ := ∑ i ∈ range L, q i

lemma nth13 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by norm_num : Nat.Prime 13)
lemma nth17 : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (by norm_num : Nat.Prime 17)
lemma nth19 : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (by norm_num : Nat.Prime 19)

lemma nth_succ_le_two_mul (i : ℕ) : Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime i)
    (Nat.prime_nth_prime i).ne_zero
  have hc := Nat.nth_count hp
  rw [← hc] at h1
  have hlt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.1 h1
  calc Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt
    _ ≤ _ := by rw [hc]; exact h2

lemma q_succ_le (i : ℕ) : q (i + 1) ≤ 2 * q i := by
  unfold q; exact_mod_cast nth_succ_le_two_mul (i + 1)

lemma q_odd (i : ℕ) : Odd (q i) := by
  unfold q
  have hp := Nat.prime_nth_prime (i + 1)
  have h3 : 3 ≤ Nat.nth Nat.Prime (i + 1) := by
    have := Nat.add_two_le_nth_prime (i + 1); omega
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · exact_mod_cast h

lemma q_ge (i : ℕ) : (i : ℤ) + 3 ≤ q i := by
  unfold q; have := Nat.add_two_le_nth_prime (i + 1); push_cast; omega

lemma q_mono {i j : ℕ} (h : i ≤ j) : q i ≤ q j := by
  unfold q
  exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

lemma inv (L : ℕ) (hL : 6 ≤ L) : q L ≤ S L - 19 := by
  induction L, hL using Nat.le_induction with
  | base =>
    norm_num [S, q, Finset.sum_range_succ, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      nth13, nth17, nth19]
  | succ L hL ih =>
    have := q_succ_le L
    simp only [S, Finset.sum_range_succ] at ih ⊢
    linarith

def v6 : Fin 6 → ℤ := ![3, 5, 7, 11, 13, 17]

lemma base_dec : ∀ u : Fin 37, ∃ c : Fin 6 → Bool,
    ∑ i, sg (c i) * v6 i = 2 * (u : ℤ) - 36 := by
  decide +kernel

lemma q_v6 (i : Fin 6) : q i = v6 i := by
  fin_cases i <;> simp [q, v6, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      nth13, nth17]

lemma S6 : S 6 = 56 := by
  norm_num [S, q, Finset.sum_range_succ, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      nth13, nth17]

lemma cover (L : ℕ) (hL : 6 ≤ L) : ∀ t : ℤ, Even (t - L) → |t| ≤ S L - 19 →
    ∃ c : Fin L → Bool, ∑ i, sg (c i) * q i = t := by
  induction L, hL using Nat.le_induction with
  | base =>
    intro t ht hb
    rw [S6] at hb
    obtain ⟨r, hr⟩ := ht
    have h1 := abs_le.1 hb
    obtain ⟨c, hc⟩ := base_dec ⟨(r + 21).toNat, by omega⟩
    refine ⟨c, ?_⟩
    simp only [q_v6]
    rw [hc]; simp only [Fin.val_mk]; push_cast at hr; omega
  | succ L hL ih =>
    intro t ht hb
    have hinv := inv L hL
    have hS : S (L + 1) = S L + q L := by simp [S, Finset.sum_range_succ]
    rw [hS] at hb
    have h1 := abs_le.1 hb
    have hodd := q_odd L
    by_cases h0 : 0 ≤ t
    · obtain ⟨c, hc⟩ := ih (t - q L) (by
        obtain ⟨r, hr⟩ := ht; obtain ⟨s, hs⟩ := hodd
        exact ⟨r - s, by push_cast at hr; omega⟩) (by rw [abs_le]; constructor <;> linarith)
      refine ⟨Fin.snoc c true, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, sg]
      simp only [sg] at hc
      rw [hc]; norm_num
    · obtain ⟨c, hc⟩ := ih (t + q L) (by
        obtain ⟨r, hr⟩ := ht; obtain ⟨s, hs⟩ := hodd
        exact ⟨r + s + 1, by push_cast at hr; omega⟩) (by rw [abs_le]; constructor <;> linarith)
      refine ⟨Fin.snoc c false, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, sg]
      simp only [sg] at hc
      rw [hc]; norm_num; try ring

end OMA.P_oeis_a261061

namespace OMA.P_oeis_a261061

open Finset Filter Topology

lemma second_moment (K : ℕ) : ∀ (w : Fin K → ℤ) (x : ℤ),
    ∑ d : Fin K → Bool, (x + ∑ j, sg (d j) * w j) ^ 2 = 2 ^ K * (x ^ 2 + ∑ j, w j ^ 2) := by
  induction K with
  | zero => intro w x; simp
  | succ K ih =>
    intro w x
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool]
    have h1 := ih (fun j => w j.succ) (x + sg true * w 0)
    have h2 := ih (fun j => w j.succ) (x + sg false * w 0)
    simp only [← add_assoc]
    rw [h1, h2]
    simp only [sg, if_true, Bool.false_eq_true, if_false]
    ring

lemma odd_sum_even {ι : Type*} (s : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ s, Odd (f i)) :
    Even (∑ i ∈ s, f i - s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 := hf a (Finset.mem_insert_self a s)
    obtain ⟨r, hr⟩ := h1; obtain ⟨u, hu⟩ := h2
    exact ⟨r + u, by push_cast; omega⟩

lemma sg_mul_odd (b : Bool) {w : ℤ} (h : Odd w) : Odd (sg b * w) := by
  cases b <;> simp [sg, h]

/-- Markov / Chebyshev: few d have large |x + D|. -/
lemma markov (K : ℕ) (w : Fin K → ℤ) (x W : ℤ) (hW : 0 ≤ W) :
    ((univ.filter (fun d : Fin K → Bool => W < |x + ∑ j, sg (d j) * w j|)).card : ℤ) * (W + 1) ^ 2
      ≤ 2 ^ K * (x ^ 2 + ∑ j, w j ^ 2) := by
  rw [← second_moment]
  calc _ = ∑ d ∈ univ.filter (fun d : Fin K → Bool => W < |x + ∑ j, sg (d j) * w j|),
        (W + 1) ^ 2 := by simp
    _ ≤ ∑ d ∈ univ.filter (fun d : Fin K → Bool => W < |x + ∑ j, sg (d j) * w j|),
        (x + ∑ j, sg (d j) * w j) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [← sq_abs (x + _)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)

end OMA.P_oeis_a261061

namespace OMA.P_oeis_a261061

open Finset Filter Topology

noncomputable def D (L K : ℕ) (d : Fin K → Bool) : ℤ := ∑ j : Fin K, sg (d j) * q (L + j)

lemma count_lower (L K : ℕ) (hL : 6 ≤ L) (hpar : Odd (L + K))
    (hsq : 2 * (9 + ∑ j : Fin K, q (L + j) ^ 2) ≤ (S L - 18) ^ 2) :
    2 ^ K ≤ 2 * ((univ : Finset (Fin (L + K) → Bool)).filter
      (fun c => (2 : ℤ) + ∑ i : Fin (L + K), sg (c i) * q i = -1)).card := by
  classical
  set W := S L - 19 with hWdef
  have hinv := inv L hL
  have hq3 := q_ge L
  have hW0 : 0 ≤ W := by linarith
  set G := (univ : Finset (Fin K → Bool)).filter (fun d => |3 + D L K d| ≤ W) with hG
  set Gc := (univ : Finset (Fin K → Bool)).filter (fun d => ¬ |3 + D L K d| ≤ W) with hGc
  have htot : G.card + Gc.card = 2 ^ K := by
    rw [hG, hGc, card_filter_add_card_filter_not]; simp
  have hmk := markov K (fun j => q (L + j)) 3 W hW0
  have hGc' : Gc = (univ : Finset (Fin K → Bool)).filter
      (fun d => W < |3 + ∑ j : Fin K, sg (d j) * q (L + (j : ℕ))|) := by
    rw [hGc]; apply filter_congr; intro d _; rw [not_le]; rfl
  rw [← hGc'] at hmk
  have hcGc : 2 * (Gc.card : ℤ) ≤ 2 ^ K := by
    have hpos : (0 : ℤ) < (W + 1) ^ 2 := by positivity
    have : 2 * (Gc.card : ℤ) * (W + 1) ^ 2 ≤ 2 ^ K * (W + 1) ^ 2 := by
      have e : W + 1 = S L - 18 := by rw [hWdef]; ring
      rw [e] at hmk ⊢
      have : (2 : ℤ) ^ K * (3 ^ 2 + ∑ j : Fin K, q (L + j) ^ 2) * 2 ≤ 2 ^ K * (S L - 18) ^ 2 := by
        have h2K : (0 : ℤ) ≤ 2 ^ K := by positivity
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_right this hpos
  -- the injection
  have hex : ∀ d ∈ G, ∃ c : Fin L → Bool, ∑ i, sg (c i) * q i = -3 - D L K d := by
    intro d hd
    simp only [hG, mem_filter, mem_univ, true_and] at hd
    apply cover L hL
    · have he := odd_sum_even (univ : Finset (Fin K)) (fun j => sg (d j) * q (L + j))
        (fun j _ => sg_mul_odd _ (q_odd _))
      simp only [card_univ, Fintype.card_fin] at he
      obtain ⟨r, hr⟩ := he
      obtain ⟨u, hu⟩ := hpar
      refine ⟨-r - 2 - u, ?_⟩
      unfold D
      push_cast at hu
      omega
    · rw [← hWdef]
      have : -3 - D L K d = -(3 + D L K d) := by ring
      rw [this, abs_neg]; exact hd
  let f : (Fin K → Bool) → (Fin (L + K) → Bool) := fun d =>
    if h : d ∈ G then Fin.append (Classical.choose (hex d h)) d else Fin.append (fun _ => true) d
  have hfinj : Set.InjOn f G := by
    intro d1 h1 d2 h2 heq
    have := congrArg (fun c : Fin (L + K) → Bool => fun j : Fin K => c (Fin.natAdd L j)) heq
    simp only [f, dif_pos (show d1 ∈ G from h1), dif_pos (show d2 ∈ G from h2),
      Fin.append_right] at this
    exact this
  have hmaps : ∀ d ∈ G, f d ∈ (univ : Finset (Fin (L + K) → Bool)).filter
      (fun c => (2 : ℤ) + ∑ i : Fin (L + K), sg (c i) * q i = -1) := by
    intro d hd
    simp only [mem_filter, mem_univ, true_and, f, dif_pos hd]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
    rw [Classical.choose_spec (hex d hd)]
    unfold D; push_cast; ring
  have hcard := Finset.card_le_card_of_injOn f hmaps hfinj
  have : (2 : ℤ) ^ K ≤ 2 * (G.card : ℤ) := by
    have : (G.card : ℤ) + Gc.card = 2 ^ K := by exact_mod_cast htot
    linarith
  have h2 : (2 : ℤ) * G.card ≤ 2 * ((univ : Finset (Fin (L + K) → Bool)).filter
      (fun c => (2 : ℤ) + ∑ i : Fin (L + K), sg (c i) * q i = -1)).card := by
    exact_mod_cast Nat.mul_le_mul_left 2 hcard
  exact_mod_cast this.trans h2

end OMA.P_oeis_a261061

namespace OMA.P_oeis_a261061

open Finset Filter Topology Real

lemma pi_big (k : ℕ) : ∀ᶠ N : ℕ in atTop, (k : ℝ) * (N : ℝ) ^ 2 ≤ (Nat.primeCounting N : ℝ) ^ 3 := by
  set c : ℝ := Real.log 2 / 2 with hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by positivity
  have e1 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 3 ≤ c ^ 3 / (k + 1) * x := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).def (c := c ^ 3 / (k + 1)) (by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    simp only [Real.norm_eq_abs, id] at hx
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at hx
    exact hx
  have e2 : ∀ᶠ x : ℝ in atTop, Real.log (x + 1) ≤ Real.log 2 / 2 * x := by
    have h := Real.isLittleO_log_id_atTop.def (c := Real.log 2 / 4) (by positivity)
    have h' := (tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually h
    filter_upwards [h', eventually_ge_atTop 1] with x hx hx1
    simp only [Real.norm_eq_abs, id] at hx
    have : Real.log (x + 1) ≤ |Real.log (x + 1)| := le_abs_self _
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + 1)] at hx
    nlinarith
  have e1' := tendsto_natCast_atTop_atTop.eventually e1
  have e2' := tendsto_natCast_atTop_atTop.eventually e2
  filter_upwards [e1', e2', eventually_ge_atTop 2] with N h1 h2 hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hℓ : 0 < Real.log N := Real.log_pos hN1
  have hpi := Chebyshev.pi_ge N
  rw [div_le_iff₀ hℓ] at hpi
  set P : ℝ := (Nat.primeCounting N : ℝ)
  have hP0 : 0 ≤ P := by positivity
  have hcN : c * N ≤ P * Real.log N := by rw [hc]; linarith
  have hcube : (c * N) ^ 3 ≤ (P * Real.log N) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hcN 3
  have hk : (k : ℝ) * Real.log N ^ 3 ≤ c ^ 3 * N := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have : (k : ℝ) * Real.log N ^ 3 ≤ k * (c ^ 3 / (k + 1) * N) :=
      mul_le_mul_of_nonneg_left h1 hk0
    have h3 : (k : ℝ) * (c ^ 3 / (k + 1) * N) ≤ c ^ 3 * N := by
      rw [← mul_assoc, ← mul_div_assoc, mul_comm (k : ℝ) (c ^ 3), mul_div_assoc]
      have : (k : ℝ) / (k + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hN0 : (0 : ℝ) ≤ N := by positivity
      have : c ^ 3 * ((k : ℝ) / (k + 1)) ≤ c ^ 3 := by
        calc _ ≤ c ^ 3 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := mul_one _
      nlinarith
    linarith
  have hℓ3 : 0 < Real.log N ^ 3 := by positivity
  have key : (k : ℝ) * (N : ℝ) ^ 2 * Real.log N ^ 3 ≤ P ^ 3 * Real.log N ^ 3 := by
    have hN0 : (0 : ℝ) ≤ N := by positivity
    calc (k : ℝ) * (N : ℝ) ^ 2 * Real.log N ^ 3 = (k * Real.log N ^ 3) * N ^ 2 := by ring
      _ ≤ (c ^ 3 * N) * N ^ 2 := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (c * N) ^ 3 := by ring
      _ ≤ (P * Real.log N) ^ 3 := hcube
      _ = P ^ 3 * Real.log N ^ 3 := by ring
  exact le_of_mul_le_mul_right key hℓ3

lemma prime_bound (k : ℕ) : ∀ᶠ j : ℕ in atTop, k * (Nat.nth Nat.Prime j) ^ 2 ≤ (j + 1) ^ 3 := by
  have ht : Tendsto (fun j => Nat.nth Nat.Prime j) atTop atTop :=
    tendsto_atTop_mono (fun j => by have := Nat.add_two_le_nth_prime j; simp only [id]; omega) tendsto_id
  filter_upwards [ht.eventually (pi_big k)] with j hj
  have hpc : Nat.primeCounting (Nat.nth Nat.Prime j) = j + 1 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_nth_succ_of_infinite
      Nat.infinite_setOfPred_prime]
  rw [hpc] at hj
  exact_mod_cast hj

end OMA.P_oeis_a261061

namespace OMA.P_oeis_a261061

open Finset Filter Topology

lemma S_ge (L : ℕ) : (L : ℤ) ^ 2 ≤ 2 * S L := by
  induction L with
  | zero => simp [S]
  | succ L ih =>
    have := q_ge L
    simp only [S, Finset.sum_range_succ] at ih ⊢
    push_cast; nlinarith

lemma sumsq_le (L K : ℕ) (hK : 1 ≤ K) :
    ∑ j : Fin K, q (L + j) ^ 2 ≤ K * q (L + K - 1) ^ 2 := by
  calc ∑ j : Fin K, q (L + j) ^ 2 ≤ ∑ _j : Fin K, q (L + K - 1) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h1 := q_mono (show L + (j : ℕ) ≤ L + K - 1 by omega)
        have h0 : 0 ≤ q (L + j) := by have := q_ge (L + j); linarith
        exact pow_le_pow_left₀ h0 h1 2
    _ = _ := by simp

lemma arith (k n L K P T Q : ℤ) (hk : 1 ≤ k) (hn0 : 100 * k ≤ n) (hL9 : 9 ≤ L)
    (hSL : L ^ 2 ≤ 2 * T) (hs : Q ≤ K * P ^ 2) (hKn : K ≤ 2 * n) (hP0 : 0 ≤ P)
    (hP' : 16384 * k ^ 4 * P ^ 2 ≤ (2 * n) ^ 3) (hnL : n ≤ 2 * k * L) :
    2 * (9 + Q) ≤ (T - 18) ^ 2 := by
  have hn : 0 ≤ n := by linarith
  have hA : L ^ 2 ≤ 4 * (T - 18) := by nlinarith
  have hA2 : L ^ 4 ≤ 16 * (T - 18) ^ 2 := by
    have : (L ^ 2) ^ 2 ≤ (4 * (T - 18)) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
    nlinarith
  have hB : n ^ 4 ≤ 16 * k ^ 4 * L ^ 4 := by
    have : n ^ 4 ≤ (2 * k * L) ^ 4 := pow_le_pow_left₀ hn hnL 4
    nlinarith
  have hC : 2 * (9 + Q) ≤ 18 + 4 * n * P ^ 2 := by
    have : K * P ^ 2 ≤ 2 * n * P ^ 2 := mul_le_mul_of_nonneg_right hKn (by positivity)
    linarith
  have hk4 : 0 < k ^ 4 := by positivity
  have hD : 256 * k ^ 4 * (18 + 4 * n * P ^ 2) ≤ n ^ 4 := by
    have h1 : n * (16384 * k ^ 4 * P ^ 2) ≤ n * (2 * n) ^ 3 :=
      mul_le_mul_of_nonneg_left hP' hn
    have h2 : (100 * k) ^ 4 ≤ n ^ 4 := pow_le_pow_left₀ (by positivity) hn0 4
    have h3 : k ^ 4 ≤ (100 * k) ^ 4 / 10000 := by
      rw [mul_pow]; norm_num
      omega
    nlinarith
  have hE : 256 * k ^ 4 * (2 * (9 + Q)) ≤ 256 * k ^ 4 * (T - 18) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hC (show (0 : ℤ) ≤ 256 * k ^ 4 by positivity)
    nlinarith
  exact le_of_mul_le_mul_left hE (by positivity)

lemma a_ge (n L K : ℕ) (h : 2 * n - 1 = L + K) (hL : 6 ≤ L) (hpar : Odd (L + K))
    (hsq : 2 * (9 + ∑ j : Fin K, q (L + j) ^ 2) ≤ (S L - 18) ^ 2) :
    2 ^ K ≤ 2 * OMA.S_oeis_a261061.a n := by
  unfold OMA.S_oeis_a261061.a
  generalize 2 * n - 1 = m at h
  subst h
  exact count_lower L K hL hpar hsq

lemma lower_nat (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, 4 ^ n ≤ OMA.S_oeis_a261061.a n * 4 ^ (n / k) := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (prime_bound (16384 * k ^ 4))
  refine eventually_atTop.2 ⟨N0 + 100 * k + 1, fun n hn => ?_⟩
  set L := n / (2 * k) + 7 with hLdef
  have hdiv1 : 50 ≤ n / (2 * k) := by
    rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hdiv2 : 2 * (n / (2 * k)) ≤ n / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.div_mul_le_self n (2 * k)
    nlinarith
  have hdiv3 : n / k ≤ n := Nat.div_le_self n k
  have hdiv4 : n < 2 * k * L := by
    have := Nat.lt_div_mul_add (a := n) (b := 2 * k) (by omega)
    rw [hLdef]; nlinarith
  set K := 2 * n - 1 - L with hKdef
  have hm : 2 * n - 1 = L + K := by omega
  have hK1 : 1 ≤ K := by omega
  have hpar : Odd (L + K) := ⟨n - 1, by omega⟩
  have hP := hN0 (2 * n - 1) (by omega)
  have h2n : 2 * n - 1 + 1 = 2 * n := by omega
  rw [h2n] at hP
  have hsq : 2 * (9 + ∑ j : Fin K, q (L + j) ^ 2) ≤ (S L - 18) ^ 2 := by
    have hs := sumsq_le L K hK1
    have hidx : L + K - 1 = 2 * n - 2 := by omega
    rw [hidx] at hs
    have hqP : q (2 * n - 2) = (Nat.nth Nat.Prime (2 * n - 1) : ℤ) := by
      unfold q; congr 2; omega
    rw [hqP] at hs
    have hL9 : 9 ≤ L := by omega
    have hKn : K ≤ 2 * n := by omega
    have hn0 : 100 * k ≤ n := by omega
    exact arith k n L K _ (S L) _ (by exact_mod_cast hk) (by exact_mod_cast hn0)
      (by exact_mod_cast hL9) (S_ge L) hs (by exact_mod_cast hKn) (by positivity)
      (by exact_mod_cast hP) (by exact_mod_cast hdiv4.le)
  have hmain := a_ge n L K hm (by omega) hpar hsq
  have hexp : 2 * n = K + (L + 1) := by omega
  calc 4 ^ n = 2 ^ K * 2 ^ (L + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, hexp]
    _ ≤ 2 * OMA.S_oeis_a261061.a n * 2 ^ (L + 1) := Nat.mul_le_mul_right _ hmain
    _ = OMA.S_oeis_a261061.a n * 2 ^ (L + 2) := by ring
    _ ≤ OMA.S_oeis_a261061.a n * 2 ^ (2 * (n / k)) := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by norm_num)
        rw [hLdef]; omega
    _ = _ := by rw [pow_mul]; norm_num

lemma upper_nat (n : ℕ) : OMA.S_oeis_a261061.a n ≤ 4 ^ n := by
  unfold OMA.S_oeis_a261061.a
  calc _ ≤ (univ : Finset (Fin (2 * n - 1) → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ (2 * n - 1) := by simp
    _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 ^ n := by rw [pow_mul]; norm_num

end OMA.P_oeis_a261061

namespace OMA.P_oeis_a261061

open Finset Filter Topology

lemma lower_pow (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, 4 ^ (n - n / k) ≤ OMA.S_oeis_a261061.a n := by
  filter_upwards [lower_nat k hk] with n hn
  have h : 4 ^ (n - n / k) * 4 ^ (n / k) = 4 ^ n := by
    rw [← pow_add]; congr 1; have := Nat.div_le_self n k; omega
  rw [← h] at hn
  exact Nat.le_of_mul_le_mul_right hn (by positivity)

lemma final : Filter.Tendsto (fun n : ℕ => ((OMA.S_oeis_a261061.a n : ℝ)) ^ (1 / (n : ℝ)))
    Filter.atTop (nhds 4) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hlim : Tendsto (fun k : ℕ => (4 : ℝ) ^ (1 - 1 / (k : ℝ))) atTop (nhds 4) := by
      have h1 : Tendsto (fun k : ℕ => 1 - 1 / (k : ℝ)) atTop (nhds 1) := by
        have := (tendsto_one_div_atTop_nhds_zero_nat).const_sub (1 : ℝ)
        simpa using this
      have := tendsto_const_nhds (x := (4 : ℝ)).rpow h1 (Or.inl (by norm_num))
      simpa using this
    obtain ⟨k, hk1, hkb⟩ := ((eventually_ge_atTop 1).and (hlim.eventually (lt_mem_nhds hb))).exists
    filter_upwards [lower_pow k hk1, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have ha : ((4 : ℝ) ^ (n - n / k)) ≤ (OMA.S_oeis_a261061.a n : ℝ) := by exact_mod_cast hn
    have h1 : ((4 : ℝ) ^ (n - n / k)) ^ (1 / (n : ℝ)) ≤ (OMA.S_oeis_a261061.a n : ℝ) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) ha (by positivity)
    have h2 : ((4 : ℝ) ^ (n - n / k)) ^ (1 / (n : ℝ)) = (4 : ℝ) ^ (((n - n / k : ℕ) : ℝ) / n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h3 : (1 - 1 / (k : ℝ)) ≤ ((n - n / k : ℕ) : ℝ) / n := by
      have hd : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
      have hle : n / k ≤ n := Nat.div_le_self n k
      rw [Nat.cast_sub hle, le_div_iff₀ hn0]
      have : (n : ℝ) / k = n * (1 / k) := by ring
      nlinarith
    have h4 : (4 : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ (4 : ℝ) ^ (((n - n / k : ℕ) : ℝ) / n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    linarith
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have ha : (OMA.S_oeis_a261061.a n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast upper_nat n
    have h1 : (OMA.S_oeis_a261061.a n : ℝ) ^ (1 / (n : ℝ)) ≤ ((4 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) ha (by positivity)
    have h2 : ((4 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 4 := by
      rw [one_div]; exact Real.pow_rpow_inv_natCast (by norm_num) (by omega)
    linarith

end OMA.P_oeis_a261061

theorem OMA.solution : type_of% @OMA.S_oeis_a261061.main := OMA.P_oeis_a261061.final
