import OMAStatements.S_mo_456826
import Mathlib

/-!
Proof of mo-456826 (solution): E[N]/n tends to c/2. Early stopping is excluded by a union
bound, the distinct count is concentrated by a second moment bound on a grid, and a bounded
quantity converging in probability converges in mean.
-/

namespace OMA.P_mo_456826

open OMA.S_mo_456826 Filter Topology Finset

/-- The root of `1 - exp(-c) = c/2` in `(1, 2)`. -/
lemma exists_root : ∃ c : ℝ, 1 < c ∧ c < 2 ∧ 1 - Real.exp (-c) = c / 2 := by
  let g : ℝ → ℝ := fun x => 1 - Real.exp (-x) - x / 2
  have hcont : ContinuousOn g (Set.Icc 1 2) := by fun_prop
  have h1 : 0 < g 1 := by
    have : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have := Real.exp_one_gt_d9
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    show 0 < 1 - Real.exp (-1) - 1 / 2
    linarith
  have h2 : g 2 < 0 := by
    have := Real.exp_pos (-2)
    show 1 - Real.exp (-2) - 2 / 2 < 0
    linarith
  obtain ⟨c, ⟨hc1, hc2⟩, hgc⟩ :=
    intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨h2, h1⟩
  refine ⟨c, hc1, hc2, ?_⟩
  have : 1 - Real.exp (-c) - c / 2 = 0 := hgc
  linarith

lemma distinctCount_le {n : ℕ} (w : Fin (2 * n) → Fin n) (t : ℕ) : distinctCount w t ≤ n := by
  unfold distinctCount
  simpa using Finset.card_le_univ
    ((Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).image w)

lemma finalN_le {n : ℕ} (w : Fin (2 * n) → Fin n) : finalN w ≤ n := distinctCount_le w _

lemma filter_succ {n t : ℕ} (h : t < 2 * n) :
    (Finset.univ.filter (fun i : Fin (2 * n) => i.val < t + 1)) =
      insert ⟨t, h⟩ (Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

lemma dc_succ_le {n : ℕ} (w : Fin (2 * n) → Fin n) {t : ℕ} (h : t < 2 * n) :
    distinctCount w (t + 1) ≤ distinctCount w t + 1 := by
  unfold distinctCount
  rw [filter_succ h, Finset.image_insert]
  exact Finset.card_insert_le _ _

lemma dc_le_succ {n : ℕ} (w : Fin (2 * n) → Fin n) (t : ℕ) :
    distinctCount w t ≤ distinctCount w (t + 1) := by
  unfold distinctCount
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma dc_one {n : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n) → Fin n) : distinctCount w 1 = 1 := by
  unfold distinctCount
  have : (Finset.univ.filter (fun i : Fin (2 * n) => i.val < 1)) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [this, Finset.image_singleton, Finset.card_singleton]

/-- The stopping set is hit by time `2n` (discrete intermediate value argument). -/
lemma exists_stop {n : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n) → Fin n) :
    ∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ t = 2 * distinctCount w t := by
  have key : ∀ k, 1 ≤ k → k ≤ 2 * n → 2 * distinctCount w k ≤ k →
      ∃ t, 1 ≤ t ∧ t ≤ k ∧ t = 2 * distinctCount w t := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h1 h2 h3
      by_cases hk : k + 1 = 2 * distinctCount w (k + 1)
      · exact ⟨k + 1, h1, le_rfl, hk⟩
      · have hk0 : 1 ≤ k := by
          rcases Nat.lt_or_ge k 1 with h | h
          · have : k = 0 := by omega
            subst this
            simp only [zero_add, dc_one hn w] at h3
            omega
          · exact h
        have a := dc_succ_le w (show k < 2 * n by omega)
        have b := dc_le_succ w k
        obtain ⟨t, ht1, ht2, ht3⟩ := ih hk0 (by omega) (by omega)
        exact ⟨t, ht1, by omega, ht3⟩
  exact key (2 * n) (by omega) le_rfl (by have := distinctCount_le w (2 * n); omega)

lemma stopTime_spec {n : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n) → Fin n) :
    1 ≤ stopTime w ∧ stopTime w ≤ 2 * n ∧ stopTime w = 2 * finalN w := by
  obtain ⟨t, h1, h2, h3⟩ := exists_stop hn w
  have hmem : t ∈ {t : ℕ | 1 ≤ t ∧ t = 2 * distinctCount w t} := ⟨h1, h3⟩
  have hne : ({t : ℕ | 1 ≤ t ∧ t = 2 * distinctCount w t}).Nonempty := ⟨t, hmem⟩
  have hs := Nat.sInf_mem hne
  have hle := Nat.sInf_le hmem
  exact ⟨hs.1, by unfold stopTime; omega, hs.2⟩

lemma prod_range_ite (a b m : ℕ) : ∀ N, m ≤ N →
    ∏ j ∈ Finset.range N, (if j < m then a else b) = a ^ m * b ^ (N - m) := by
  intro N
  induction N with
  | zero => intro h; simp [show m = 0 by omega]
  | succ N ih =>
    intro h
    rw [Finset.prod_range_succ]
    rcases Nat.lt_or_ge N m with hlt | hge
    · have : m = N + 1 := by omega
      subst this
      have e : ∏ j ∈ Finset.range N, (if j < N + 1 then a else b) = a ^ N := by
        rw [Finset.prod_congr rfl (fun j hj => if_pos (by simp at hj; omega))]; simp
      rw [e, if_pos hlt]; simp [pow_succ]
    · rw [ih hge, if_neg (by omega), show N + 1 - m = (N - m) + 1 by omega, pow_succ]; ring

lemma count_in {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (hm : m ≤ 2 * n) :
    (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∀ i : Fin (2 * n), i.val < m → w i ∈ S)).card = S.card ^ m * n ^ (2 * n - m) := by
  have e : (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∀ i : Fin (2 * n), i.val < m → w i ∈ S)) =
      Fintype.piFinset (fun i : Fin (2 * n) => if i.val < m then S else Finset.univ) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' (fun i => ?_)
    split_ifs with h <;> simp [h]
  rw [e, Fintype.card_piFinset]
  have e2 : ∀ i : Fin (2 * n), ((if i.val < m then S else Finset.univ) : Finset (Fin n)).card =
      if i.val < m then S.card else n := by
    intro i; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun i _ => e2 i)]
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < m then S.card else n) (2 * n)]
  exact prod_range_ite _ _ m (2 * n) hm

lemma dc_add {n : ℕ} (w : Fin (2 * n) → Fin n) (g : ℕ) : ∀ d, g + d ≤ 2 * n →
    distinctCount w g ≤ distinctCount w (g + d) ∧
      distinctCount w (g + d) ≤ distinctCount w g + d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (by omega)
    have a := dc_succ_le w (show g + d < 2 * n by omega)
    have b := dc_le_succ w (g + d)
    rw [← add_assoc]
    constructor <;> omega

lemma lip (a b : ℝ) (hab : a ≤ b) :
    Real.exp (-b) ≤ Real.exp (-a) ∧ (0 ≤ a → Real.exp (-a) - Real.exp (-b) ≤ b - a) := by
  constructor
  · exact Real.exp_le_exp.2 (by linarith)
  · intro h0
    have e : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      have := Real.add_one_le_exp (-(b - a)); linarith
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := Real.exp_pos (-a)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le,
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hab)]

/-- indicator: the first `t` draws of `w` all lie in `S` -/
noncomputable def ind {n : ℕ} (S : Finset (Fin n)) (t : ℕ) (w : Fin (2 * n) → Fin n) : ℝ :=
  if ∀ i : Fin (2 * n), i.val < t → w i ∈ S then 1 else 0

/-- the number of types not seen in the first `t` draws -/
noncomputable def Uc {n : ℕ} (t : ℕ) (w : Fin (2 * n) → Fin n) : ℝ :=
  ∑ j : Fin n, ind (Finset.univ.erase j) t w

lemma sum_ind {n : ℕ} (S : Finset (Fin n)) (t : ℕ) (ht : t ≤ 2 * n) :
    ∑ w : Fin (2 * n) → Fin n, ind S t w = (S.card : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) := by
  unfold ind
  rw [Finset.sum_boole, count_in S t ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

lemma ind_mul {n : ℕ} (S T : Finset (Fin n)) (t : ℕ) (w : Fin (2 * n) → Fin n) :
    ind S t w * ind T t w = ind (S ∩ T) t w := by
  unfold ind
  by_cases h1 : ∀ i : Fin (2 * n), i.val < t → w i ∈ S
  · by_cases h2 : ∀ i : Fin (2 * n), i.val < t → w i ∈ T
    · rw [if_pos h1, if_pos h2, if_pos (fun i hi => Finset.mem_inter.2 ⟨h1 i hi, h2 i hi⟩)]
      norm_num
    · rw [if_pos h1, if_neg h2,
        if_neg (fun (h : ∀ i : Fin (2 * n), i.val < t → w i ∈ S ∩ T) =>
          h2 (fun i hi => (Finset.mem_inter.1 (h i hi)).2))]
      norm_num
  · rw [if_neg h1, if_neg (fun (h : ∀ i : Fin (2 * n), i.val < t → w i ∈ S ∩ T) =>
      h1 (fun i hi => (Finset.mem_inter.1 (h i hi)).1))]
    exact zero_mul _

lemma unseen_eq {n : ℕ} (w : Fin (2 * n) → Fin n) (t : ℕ) :
    (n : ℝ) - distinctCount w t = Uc t w := by
  unfold Uc ind
  rw [Finset.sum_boole]
  have e : (Finset.univ.filter (fun j : Fin n =>
      ∀ i : Fin (2 * n), i.val < t → w i ∈ Finset.univ.erase j)) =
      ((Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).image w)ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_compl,
      Finset.mem_image, not_exists, not_and, Finset.mem_erase, ne_eq]
  rw [e]
  have h := Finset.card_add_card_compl
    ((Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).image w)
  rw [Fintype.card_fin] at h
  have h' : (distinctCount w t : ℝ) +
      ((((Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).image w)ᶜ.card : ℕ) : ℝ) = n := by
    exact_mod_cast h
  linarith

lemma card_E {n : ℕ} (j : Fin n) : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

lemma card_EE {n : ℕ} (j k : Fin n) (h : j ≠ k) :
    (Finset.univ.erase j ∩ Finset.univ.erase k : Finset (Fin n)).card ≤ n - 2 := by
  have hs : (Finset.univ.erase j ∩ Finset.univ.erase k : Finset (Fin n)) ⊆
      (Finset.univ.erase j).erase k := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ k⟩), card_E]
  omega

lemma mom1 {n : ℕ} (t : ℕ) (ht : t ≤ 2 * n) :
    ∑ w : Fin (2 * n) → Fin n, Uc t w
      = n * (((n - 1 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t)) := by
  unfold Uc
  rw [Finset.sum_comm]
  have e : ∀ j : Fin n, ∑ w : Fin (2 * n) → Fin n, ind (Finset.univ.erase j) t w =
      ((n - 1 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) := fun j => by
    rw [sum_ind _ t ht, card_E]
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

lemma mom2 {n : ℕ} (t : ℕ) (ht : t ≤ 2 * n) :
    ∑ w : Fin (2 * n) → Fin n, (Uc t w) ^ 2
      ≤ (n : ℝ) ^ 2 * (((n - 2 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t))
        + n * (((n - 1 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t)) := by
  have e : ∀ w : Fin (2 * n) → Fin n, (Uc t w) ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, ind (Finset.univ.erase j ∩ Finset.univ.erase k) t w := by
    intro w
    unfold Uc
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ind_mul _ _ t w))
  rw [Finset.sum_congr rfl (fun w _ => e w), Finset.sum_comm]
  have e2 : ∀ j : Fin n, ∑ w : Fin (2 * n) → Fin n,
      ∑ k : Fin n, ind (Finset.univ.erase j ∩ Finset.univ.erase k) t w
      ≤ n * (((n - 2 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t))
        + ((n - 1 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) := by
    intro j
    rw [Finset.sum_comm]
    have e3 : ∀ k : Fin n,
        ∑ w : Fin (2 * n) → Fin n, ind (Finset.univ.erase j ∩ Finset.univ.erase k) t w
        ≤ ((n - 2 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t)
          + (if k = j then ((n - 1 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) else 0) := by
      intro k
      rw [sum_ind _ t ht]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, Finset.inter_self, card_E]
        have : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) := by positivity
        linarith
      · rw [if_neg hkj, add_zero]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_EE j k (Ne.symm hkj)) t
    refine (Finset.sum_le_sum (fun k _ => e3 k)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp
  refine (Finset.sum_le_sum (fun j _ => e2 j)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma pow_split (x : ℝ) (n t : ℕ) (hn : 0 < n) (ht : t ≤ 2 * n) :
    x ^ t * (n : ℝ) ^ (2 * n - t) = (n : ℝ) ^ (2 * n) * (x / n) ^ t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : (n : ℝ) ^ (2 * n) = (n : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) := by
    rw [← pow_add]; congr 1; omega
  rw [e, div_pow]; field_simp

lemma pow_diff (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (t : ℕ) :
    a ^ t - b ^ t ≤ t * (a - b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : b ^ t ≤ a ^ t := pow_le_pow_left₀ hb hab t
    have h2 : b ^ t ≤ 1 := pow_le_one₀ hb (hab.trans ha)
    rw [pow_succ, pow_succ]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hab)]

lemma exp_gap (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have h := Real.exp_pos (-x)
  have hE : Real.exp (-x) * (1 + x) ≤ 1 := by
    have h1 := Real.add_one_le_exp x
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left (by linarith) h.le
      _ = 1 := by rw [← Real.exp_add]; simp
  have e : (1 - x + x ^ 2) * (1 + x) = 1 + x ^ 3 := by ring
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have h2 : Real.exp (-x) * (1 + x) ≤ (1 - x + x ^ 2) * (1 + x) := by linarith
  exact le_of_mul_le_mul_right h2 (by linarith)

lemma q_p1 (n t : ℕ) (hn : 1 ≤ n) (ht : t ≤ 2 * n) :
    (1 - 1 / (n : ℝ)) ^ t ≤ Real.exp (-((t : ℝ) / n)) ∧
      Real.exp (-((t : ℝ) / n)) - (1 - 1 / (n : ℝ)) ^ t ≤ 2 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : (0 : ℝ) ≤ 1 / n := by positivity
  have hx1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact_mod_cast hn
  have e : Real.exp (-((t : ℝ) / n)) = Real.exp (-(1 / (n : ℝ))) ^ t := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hb : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
  have ha : Real.exp (-(1 / (n : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hgap := exp_gap (1 / (n : ℝ)) hx0
  have hd := pow_diff (Real.exp (-(1 / (n : ℝ)))) (1 - 1 / (n : ℝ)) (by linarith) hb ha t
  rw [e]
  refine ⟨pow_le_pow_left₀ (by linarith) hb t, hd.trans ?_⟩
  have h1 : Real.exp (-(1 / (n : ℝ))) - (1 - 1 / (n : ℝ)) ≤ (1 / (n : ℝ)) ^ 2 := by linarith
  have ht' : (t : ℝ) ≤ 2 * n := by exact_mod_cast ht
  calc (t : ℝ) * (Real.exp (-(1 / (n : ℝ))) - (1 - 1 / (n : ℝ)))
      ≤ (2 * n) * (1 / (n : ℝ)) ^ 2 := mul_le_mul ht' h1 (by linarith) (by positivity)
    _ = 2 / n := by field_simp

lemma real_core (n t : ℕ) (hn : 2 ≤ n) (ht : t ≤ 2 * n) :
    (n : ℝ) ^ 2 * ((((n - 2 : ℕ) : ℝ) / n) ^ t) + n * ((((n - 1 : ℕ) : ℝ) / n) ^ t)
      - 2 * (n * Real.exp (-((t : ℝ) / n))) * (n * ((((n - 1 : ℕ) : ℝ) / n) ^ t))
      + (n * Real.exp (-((t : ℝ) / n))) ^ 2 ≤ 5 * n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have c1 : (((n - 1 : ℕ) : ℝ)) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : (((n - 2 : ℕ) : ℝ)) = n - 2 := by rw [Nat.cast_sub hn]; simp
  have r1e : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / n := by rw [c1]; field_simp
  have r2e : ((n - 2 : ℕ) : ℝ) / n = 1 - 2 / n := by rw [c2]; field_simp
  rw [r1e, r2e]
  have hx0 : (0 : ℝ) ≤ 1 / n := by positivity
  have hx1 : (1 : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
  have h2n : (2 : ℝ) / n = 2 * (1 / n) := by ring
  have r2nn : (0 : ℝ) ≤ 1 - 2 / n := by rw [h2n]; linarith
  have r21 : (1 : ℝ) - 2 / n ≤ (1 - 1 / n) ^ 2 := by
    rw [h2n]; nlinarith [sq_nonneg (1 / (n : ℝ))]
  obtain ⟨d0, d1⟩ := q_p1 n t (by omega) ht
  generalize Real.exp (-((t : ℝ) / n)) = q at d0 d1 ⊢
  have p2le : (1 - 2 / (n : ℝ)) ^ t ≤ ((1 - 1 / (n : ℝ)) ^ t) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ r2nn r21 t
  have p1nn : 0 ≤ (1 - 1 / (n : ℝ)) ^ t := pow_nonneg (by linarith) t
  have p1le : (1 - 1 / (n : ℝ)) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  generalize (1 - 1 / (n : ℝ)) ^ t = p1 at d0 d1 p2le p1nn p1le ⊢
  generalize (1 - 2 / (n : ℝ)) ^ t = p2 at p2le ⊢
  have hnd : n * (q - p1) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left d1 hnpos.le
    have e : (n : ℝ) * (2 / n) = 2 := by field_simp
    linarith
  have hnd0 : 0 ≤ n * (q - p1) := mul_nonneg hnpos.le (by linarith)
  have hsq : (n * (q - p1)) ^ 2 ≤ 4 := by nlinarith
  have hA : (n : ℝ) ^ 2 * p2 ≤ (n : ℝ) ^ 2 * p1 ^ 2 :=
    mul_le_mul_of_nonneg_left p2le (by positivity)
  have hB : n * p1 ≤ n := by nlinarith
  nlinarith [hA, hB, hsq]

lemma cheb (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (ht : t ≤ 2 * n) (a : ℝ) (ha : 0 < a) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        a < |(distinctCount w t : ℝ) - n * (1 - Real.exp (-((t : ℝ) / n)))|)).card : ℝ) * a ^ 2
      ≤ 5 * n * (n : ℝ) ^ (2 * n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : (0 : ℝ) < (n : ℝ) ^ (2 * n) := pow_pos hnpos _
  have hcard : (Fintype.card (Fin (2 * n) → Fin n) : ℝ) = (n : ℝ) ^ (2 * n) := by simp
  have m1 := mom1 (n := n) t ht
  have m2 := mom2 (n := n) t ht
  rw [pow_split _ n t (by omega) ht] at m1
  rw [pow_split (((n - 2 : ℕ) : ℝ)) n t (by omega) ht,
    pow_split (((n - 1 : ℕ) : ℝ)) n t (by omega) ht] at m2
  have rc := mul_le_mul_of_nonneg_left (real_core n t hn ht) hM.le
  generalize Real.exp (-((t : ℝ) / n)) = q at rc ⊢
  have hU : ∀ w : Fin (2 * n) → Fin n,
      (distinctCount w t : ℝ) - n * (1 - q) = -(Uc t w - n * q) := by
    intro w; have := unseen_eq w t; linarith
  have step1 : ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        a < |(distinctCount w t : ℝ) - n * (1 - q)|)).card : ℝ) * a ^ 2
      ≤ ∑ w : Fin (2 * n) → Fin n, (Uc t w - n * q) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum (fun w hw => ?_)).trans
      (Finset.sum_le_univ_sum_of_nonneg (fun w => sq_nonneg _))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [hU w, abs_neg] at hw
    rw [← sq_abs (Uc t w - n * q)]
    exact pow_le_pow_left₀ ha.le hw.le 2
  have step2 : ∑ w : Fin (2 * n) → Fin n, (Uc t w - n * q) ^ 2 =
      ∑ w : Fin (2 * n) → Fin n, (Uc t w) ^ 2
        - 2 * (n * q) * ∑ w : Fin (2 * n) → Fin n, Uc t w + (n * q) ^ 2 * (n : ℝ) ^ (2 * n) := by
    have e : ∀ w : Fin (2 * n) → Fin n, (Uc t w - n * q) ^ 2 =
        (Uc t w) ^ 2 - 2 * (n * q) * Uc t w + (n * q) ^ 2 := fun w => by ring
    rw [Finset.sum_congr rfl (fun w _ => e w), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    ring
  rw [m1] at step2
  nlinarith [step1, step2, m2, rc]

/-- Uniform concentration of the distinct count around `n (1 - exp(-t/n))`: second moment of the
number of unseen types (pairwise negative correlation), Chebyshev at the multiples of a step
`s` of order `ε n`, and monotonicity with unit increments in between. -/
lemma concentration (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ∃ t : ℕ, t ≤ 2 * n ∧
            ε * n < |(distinctCount w t : ℝ) - n * (1 - Real.exp (-((t : ℝ) / n)))|)).card : ℝ)
        / (n : ℝ) ^ (2 * n))
      atTop (𝓝 0) := by
  obtain ⟨K0, hK0⟩ := exists_nat_ge (4 / ε)
  have hKpos : 0 < K0 + 1 := by omega
  have hK : 4 / ε ≤ ((K0 + 1 : ℕ) : ℝ) := by push_cast; linarith
  generalize K0 + 1 = K at hKpos hK
  have hεK : 4 ≤ ε * K := by rw [div_le_iff₀ hε] at hK; linarith
  have hlim : Tendsto (fun n : ℕ => (40 * K / ε ^ 2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max 2 K)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnK : K ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hM : (0 : ℝ) < (n : ℝ) ^ (2 * n) := pow_pos hnpos _
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast hnK
    have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s = n / K + 1 := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact Nat.succ_pos _
    have hs1 : n < K * s := by rw [hs]; exact Nat.lt_mul_div_succ n hKpos
    have hsr : (s : ℝ) ≤ ε / 2 * n := by
      have h1 : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / K := Nat.cast_div_le
      have h2 : (n : ℝ) / K ≤ ε / 4 * n := by
        rw [div_le_iff₀ hKr]
        nlinarith
      have h3 : (1 : ℝ) ≤ ε / 4 * n := by nlinarith
      rw [hs]; push_cast; linarith
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ε / 2 * n := ⟨_, rfl⟩
    have hapos : 0 < a := by rw [ha]; positivity
    let B : ℕ → Finset (Fin (2 * n) → Fin n) := fun k =>
      Finset.univ.filter (fun w => s * k ≤ 2 * n ∧
        a < |(distinctCount w (s * k) : ℝ) -
          n * (1 - Real.exp (-(((s * k : ℕ) : ℝ) / n)))|)
    have hBk : ∀ k, ((B k).card : ℝ) * a ^ 2 ≤ 5 * n * (n : ℝ) ^ (2 * n) := by
      intro k
      by_cases h : s * k ≤ 2 * n
      · refine le_trans ?_ (cheb n hn2 (s * k) h a hapos)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card (fun w hw => by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact hw.2)
      · have h0 : (B k).card = 0 :=
          Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 (fun w _ hw => h hw.1))
        rw [h0, Nat.cast_zero, zero_mul]
        positivity
    have hsub : (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ∃ t : ℕ, t ≤ 2 * n ∧
            ε * n < |(distinctCount w t : ℝ) - n * (1 - Real.exp (-((t : ℝ) / n)))|)) ⊆
        (Finset.range (2 * K)).biUnion B := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨t, ht, hbad⟩ := hw
      simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hdm := Nat.div_add_mod t s
      have hmod : t % s < s := Nat.mod_lt _ hs0
      have hk : t / s < 2 * K := by
        rw [Nat.div_lt_iff_lt_mul hs0]
        calc t ≤ 2 * n := ht
          _ < 2 * (K * s) := by omega
          _ = 2 * K * s := by ring
      refine ⟨t / s, hk, le_trans (Nat.le.intro hdm) ht, ?_⟩
      generalize s * (t / s) = g at hdm ⊢
      obtain ⟨d1, d2⟩ := dc_add w g (t % s) (by rw [hdm]; exact ht)
      rw [hdm] at d1 d2
      have hgr : (g : ℝ) + ((t % s : ℕ) : ℝ) = t := by exact_mod_cast hdm
      have hdr : ((t % s : ℕ) : ℝ) ≤ s := by exact_mod_cast hmod.le
      have hr0 : (0 : ℝ) ≤ ((t % s : ℕ) : ℝ) := Nat.cast_nonneg _
      have hL := lip ((g : ℝ) / n) ((t : ℝ) / n)
        (div_le_div_of_nonneg_right (by linarith) hnpos.le)
      have hL2 : n * (Real.exp (-((g : ℝ) / n)) - Real.exp (-((t : ℝ) / n))) ≤ (t : ℝ) - g := by
        have h := mul_le_mul_of_nonneg_left (hL.2 (by positivity)) hnpos.le
        have e : (n : ℝ) * ((t : ℝ) / n - (g : ℝ) / n) = t - g := by field_simp
        linarith
      have hL1 : 0 ≤ n * (Real.exp (-((g : ℝ) / n)) - Real.exp (-((t : ℝ) / n))) :=
        mul_nonneg hnpos.le (sub_nonneg.2 hL.1)
      have d1r : (distinctCount w g : ℝ) ≤ distinctCount w t := by exact_mod_cast d1
      have d2r : (distinctCount w t : ℝ) ≤ distinctCount w g + ((t % s : ℕ) : ℝ) := by
        exact_mod_cast d2
      by_contra hcon
      rw [not_lt] at hcon
      have habs := abs_le.1 hcon
      have hfin : |(distinctCount w t : ℝ) - n * (1 - Real.exp (-((t : ℝ) / n)))| ≤ ε * n := by
        rw [abs_le]
        constructor <;> nlinarith [habs.1, habs.2]
      linarith
    have hcard : ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ∃ t : ℕ, t ≤ 2 * n ∧
            ε * n < |(distinctCount w t : ℝ) - n * (1 - Real.exp (-((t : ℝ) / n)))|)).card : ℝ)
        ≤ ∑ k ∈ Finset.range (2 * K), ((B k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    generalize ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ∃ t : ℕ, t ≤ 2 * n ∧
            ε * n < |(distinctCount w t : ℝ) - n * (1 - Real.exp (-((t : ℝ) / n)))|)).card : ℝ)
      = c at hcard ⊢
    have h1 : c * a ^ 2 ≤ ((2 * K : ℕ) : ℝ) * (5 * n * (n : ℝ) ^ (2 * n)) := by
      calc c * a ^ 2 ≤ (∑ k ∈ Finset.range (2 * K), ((B k).card : ℝ)) * a ^ 2 :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ∑ k ∈ Finset.range (2 * K), ((B k).card : ℝ) * a ^ 2 := Finset.sum_mul _ _ _
        _ ≤ ∑ k ∈ Finset.range (2 * K), (5 * n * (n : ℝ) ^ (2 * n)) :=
            Finset.sum_le_sum (fun k _ => hBk k)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [div_le_div_iff₀ hM hnpos]
    have e : (40 * K / ε ^ 2 : ℝ) * (n : ℝ) ^ (2 * n) * (ε ^ 2 * n / 4) =
        ((2 * K : ℕ) : ℝ) * (5 * n * (n : ℝ) ^ (2 * n)) := by
      push_cast; field_simp; ring
    have e2 : c * n * (ε ^ 2 * n / 4) = c * a ^ 2 := by rw [ha]; ring
    have h3 : c * n * (ε ^ 2 * n / 4) ≤
        (40 * K / ε ^ 2 : ℝ) * (n : ℝ) ^ (2 * n) * (ε ^ 2 * n / 4) := by
      rw [e, e2]; exact h1
    exact le_of_mul_le_mul_right h3 (by positivity)

/-- Counting bound for early stopping (proved): stopping at time `2k` with `k ≤ n/128` forces
the first `2k` draws into a set of `k` types. -/
lemma early_card (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          (stopTime w : ℝ) < 1 / 64 * n)).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (n / 128), ((n.choose k : ℝ) * (k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * n - 2 * k)) := by
  have hsub : (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          (stopTime w : ℝ) < 1 / 64 * n)) ⊆
      (Finset.Icc 1 (n / 128)).biUnion (fun k =>
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion (fun S =>
          Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
            ∀ i : Fin (2 * n), i.val < 2 * k → w i ∈ S))) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨h1, -, hτ⟩ := stopTime_spec hn w
    have hlt : 128 * finalN w < n := by
      have : (stopTime w : ℝ) < 1 / 64 * n := hw
      rw [hτ] at this
      push_cast at this
      have : ((128 * finalN w : ℕ) : ℝ) < n := by push_cast; linarith
      exact_mod_cast this
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.subset_univ]
    refine ⟨finalN w, ⟨by omega, by omega⟩,
      (Finset.univ.filter (fun i : Fin (2 * n) => i.val < 2 * finalN w)).image w, ?_,
      fun i hi => ?_⟩
    · show distinctCount w (2 * finalN w) = finalN w
      rw [← hτ]; rfl
    · exact Finset.mem_image_of_mem w (by simp [hi])
  calc ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          (stopTime w : ℝ) < 1 / 64 * n)).card : ℝ)
      ≤ (((Finset.Icc 1 (n / 128)).biUnion (fun k =>
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion (fun S =>
          Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
            ∀ i : Fin (2 * n), i.val < 2 * k → w i ∈ S)))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ k ∈ Finset.Icc 1 (n / 128), ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
            ∀ i : Fin (2 * n), i.val < 2 * k → w i ∈ S)).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le).trans
          (Finset.sum_le_sum (fun k _ => Finset.card_biUnion_le))
    _ = ∑ k ∈ Finset.Icc 1 (n / 128),
          ((n.choose k : ℝ) * (k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * n - 2 * k)) := by
        push_cast
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk2 : 2 * k ≤ 2 * n := by
          simp only [Finset.mem_Icc] at hk; have := Nat.div_le_self n 128; omega
        rw [Finset.sum_congr rfl (fun S hS => by
          rw [count_in S (2 * k) hk2, (Finset.mem_powersetCard.1 hS).2])]
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

lemma k_geom (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) * (1 / 40 : ℝ) ^ (k - 1) ≤ 2 * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 1 with h | h
    · have : k = 0 := by omega
      subst this; norm_num
    · have ih := ih h
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, pow_succ]
      push_cast
      have h0 : (0 : ℝ) ≤ (1 / 40 : ℝ) ^ (k - 1) := by positivity
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith

lemma term_bound (n k : ℕ) (hk : 1 ≤ k) (hkn : 128 * k ≤ n) :
    (n.choose k : ℝ) * (k : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) ≤ 6 / n * (1 / 2 : ℝ) ^ k := by
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hc := Nat.choose_le_pow_div (α := ℝ) k n
  have hf := Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
  have he : Real.exp (k : ℝ) ≤ 3 ^ k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  -- step 1: term ≤ (3k/n)^k
  have s1 : (n.choose k : ℝ) * (k : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) ≤ (3 * k / n) ^ k := by
    have a : (n.choose k : ℝ) * (k : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) ≤
        ((n : ℝ) ^ k / k.factorial) * (k : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have b : ((n : ℝ) ^ k / k.factorial) * (k : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) =
        ((k : ℝ) ^ k / k.factorial) * ((k : ℝ) / n) ^ k := by
      rw [div_pow, show 2 * k = k + k by ring, pow_add, pow_add]
      field_simp
    rw [b] at a
    refine a.trans ?_
    rw [mul_div_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_right (hf.trans he) (by positivity)
  -- step 2
  have hq : 3 * (k : ℝ) / n ≤ 1 / 40 := by
    rw [div_le_iff₀ hn]
    have : (128 * k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hq0 : 0 ≤ 3 * (k : ℝ) / n := by positivity
  have s2 : (3 * (k : ℝ) / n) ^ k ≤ (3 * (k : ℝ) / n) * (1 / 40 : ℝ) ^ (k - 1) := by
    have e : (3 * (k : ℝ) / n) ^ k = (3 * (k : ℝ) / n) * (3 * (k : ℝ) / n) ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq _) hq0
  have s3 := k_geom k hk
  have s4 : (3 * (k : ℝ) / n) * (1 / 40 : ℝ) ^ (k - 1) =
      3 / n * ((k : ℝ) * (1 / 40 : ℝ) ^ (k - 1)) := by ring
  rw [s4] at s2
  have s5 : 3 / n * ((k : ℝ) * (1 / 40 : ℝ) ^ (k - 1)) ≤ 3 / n * (2 * (1 / 2 : ℝ) ^ k) :=
    mul_le_mul_of_nonneg_left s3 (by positivity)
  have s6 : 3 / (n : ℝ) * (2 * (1 / 2 : ℝ) ^ k) = 6 / n * (1 / 2 : ℝ) ^ k := by ring
  linarith

/-- `Σ_{k=1}^{n/128} C(n,k) k^(2k) / n^(2k) ≤ 12 / n → 0` (proved): `C(n,k) ≤ n^k/k!`,
`k^k/k! ≤ e^k ≤ 3^k`, so the k-th term is at most `(3k/n)^k ≤ (6/n) 2^(-k)`. -/
lemma early_sum :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 (n / 128),
      ((n.choose k : ℝ) * (k : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k))) atTop (𝓝 0) := by
  have h12 : Tendsto (fun n : ℕ => (12 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 12
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
  · exact Eventually.of_forall (fun n => Finset.sum_nonneg (fun k _ => by positivity))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc ∑ k ∈ Finset.Icc 1 (n / 128),
          ((n.choose k : ℝ) * (k : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k))
        ≤ ∑ k ∈ Finset.Icc 1 (n / 128), (6 / n * (1 / 2 : ℝ) ^ k) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Icc] at hk
          exact term_bound n k hk.1 (by have := Nat.div_mul_le_self n 128; omega)
      _ ≤ ∑ k ∈ Finset.range (n / 128 + 1), (6 / n * (1 / 2 : ℝ) ^ k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
          · intro k _ _; positivity
      _ = 6 / n * ∑ k ∈ Finset.range (n / 128 + 1), (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ 6 / n * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = 12 / n := by ring

/-- No early stopping (proved from `early_card` and `early_sum`). -/
lemma noEarly :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          (stopTime w : ℝ) < δ * n)).card : ℝ) / (n : ℝ) ^ (2 * n))
      atTop (𝓝 0) := by
  refine ⟨1 / 64, by norm_num, by norm_num, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds early_sum
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity), Finset.sum_mul]
    refine (early_card n hn).trans (le_of_eq (Finset.sum_congr rfl (fun k hk => ?_)))
    have hk2 : 2 * k ≤ 2 * n := by
      simp only [Finset.mem_Icc] at hk; have := Nat.div_le_self n 128; omega
    have e : (n : ℝ) ^ (2 * n) = (n : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * n - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    field_simp

lemma exp_neg_strict (x y a b : ℝ) (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Real.exp (-(a * x + b * y)) < a * Real.exp (-x) + b * Real.exp (-y) := by
  have h := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
    (by intro h; exact hxy (by linarith)) ha hb hab
  simp only [smul_eq_mul] at h
  have e : -(a * x + b * y) = a * -x + b * -y := by ring
  rw [e]; exact h

/-- `c` is the only positive root. -/
lemma root_unique (c : ℝ) (hc0 : 0 < c) (hc : 1 - Real.exp (-c) = c / 2) (y : ℝ) (hy : 0 < y)
    (h : 1 - Real.exp (-y) = y / 2) : y = c := by
  rcases lt_trichotomy y c with hlt | heq | hgt
  · have k := exp_neg_strict 0 c (1 - y / c) (y / c) (by intro h; linarith)
      (by rw [sub_pos, div_lt_one hc0]; exact hlt) (by positivity) (by ring)
    have e : (1 - y / c) * 0 + y / c * c = y := by field_simp; ring
    rw [e, neg_zero, Real.exp_zero] at k
    have e2 : Real.exp (-c) = 1 - c / 2 := by linarith
    rw [e2] at k
    have e3 : (1 - y / c) * 1 + y / c * (1 - c / 2) = 1 - y / 2 := by field_simp; ring
    linarith
  · exact heq
  · have k := exp_neg_strict 0 y (1 - c / y) (c / y) (by intro h; linarith)
      (by rw [sub_pos, div_lt_one hy]; exact hgt) (by positivity) (by ring)
    have e : (1 - c / y) * 0 + c / y * y = c := by field_simp; ring
    rw [e, neg_zero, Real.exp_zero] at k
    have e2 : Real.exp (-y) = 1 - y / 2 := by linarith
    rw [e2] at k
    have e3 : (1 - c / y) * 1 + c / y * (1 - y / 2) = 1 - c / 2 := by field_simp; ring
    linarith

/-- Real analysis step (proved): on `[δ, 2]` away from `c`, `|x - 2 (1 - exp(-x))|` is bounded
below by a positive constant (compactness plus uniqueness of the positive root). -/
lemma analytic (c : ℝ) (hc0 : 0 < c) (hc : 1 - Real.exp (-c) = c / 2) (δ : ℝ) (hδ : 0 < δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, δ ≤ x → x ≤ 2 →
      |x - 2 * (1 - Real.exp (-x))| ≤ ε → |x - c| ≤ η := by
  let g : ℝ → ℝ := fun x => |x - 2 * (1 - Real.exp (-x))|
  let K : Set ℝ := Set.Icc δ 2 ∩ {x | η ≤ |x - c|}
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x h1 h2 _ => ?_⟩
    by_contra hcon
    have : x ∈ K := ⟨⟨h1, h2⟩, le_of_lt (not_le.1 hcon)⟩
    rw [he] at this; exact this
  · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (by fun_prop : Continuous g).continuousOn
    have hpos : 0 < g x0 := by
      apply abs_pos.2
      intro h0
      have hx0p : 0 < x0 := lt_of_lt_of_le hδ hx0.1.1
      have := root_unique c hc0 hc x0 hx0p (by linarith)
      have h2 := hx0.2
      simp only [Set.mem_ofPred_eq, this, sub_self, abs_zero] at h2
      linarith
    refine ⟨g x0 / 2, by linarith, fun x h1 h2 hx => ?_⟩
    by_contra hcon
    have hxK : x ∈ K := ⟨⟨h1, h2⟩, le_of_lt (not_le.1 hcon)⟩
    have := hmin hxK
    simp only [Set.mem_ofPred_eq] at this
    change g x ≤ g x0 / 2 at hx
    linarith

/-- Convergence in probability, from `concentration`, `noEarly` and `analytic`. -/
lemma inProb (c : ℝ) (hc0 : 0 < c) (hc : 1 - Real.exp (-c) = c / 2) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          η * n < |(finalN w : ℝ) - c / 2 * n|)).card : ℝ) / (n : ℝ) ^ (2 * n))
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ0, -, hB⟩ := noEarly
  obtain ⟨ε, hε, hC⟩ := analytic c hc0 hc δ hδ0 (2 * η) (by linarith)
  have hA := concentration (ε / 2) (by linarith)
  have hsum := hA.add hB
  rw [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          η * n < |(finalN w : ℝ) - c / 2 * n|)) ⊆
        (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ∃ t : ℕ, t ≤ 2 * n ∧
            ε / 2 * n < |(distinctCount w t : ℝ) - n * (1 - Real.exp (-((t : ℝ) / n)))|)) ∪
        (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          (stopTime w : ℝ) < δ * n)) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
      by_contra hcon
      push Not at hcon
      obtain ⟨hA', hB'⟩ := hcon
      obtain ⟨-, hτ2, hτ⟩ := stopTime_spec hn w
      have hD := hA' (stopTime w) hτ2
      have hfin : distinctCount w (stopTime w) = finalN w := rfl
      rw [hfin] at hD
      have hτr : (stopTime w : ℝ) = 2 * (finalN w : ℝ) := by exact_mod_cast hτ
      set x : ℝ := (stopTime w : ℝ) / n with hx
      have hxδ : δ ≤ x := by rw [hx, le_div_iff₀ hnpos]; linarith
      have hx2 : x ≤ 2 := by
        rw [hx, div_le_iff₀ hnpos]
        have : (stopTime w : ℝ) ≤ 2 * n := by exact_mod_cast hτ2
        linarith
      have hxe : |x - 2 * (1 - Real.exp (-x))| ≤ ε := by
        have e : x - 2 * (1 - Real.exp (-x)) =
            2 * ((finalN w : ℝ) - n * (1 - Real.exp (-x))) / n := by
          rw [hx, hτr]; field_simp
        rw [e, abs_div, abs_mul, abs_of_pos hnpos, div_le_iff₀ hnpos]
        norm_num
        linarith
      have hxc := hC x hxδ hx2 hxe
      have e2 : (finalN w : ℝ) - c / 2 * n = n / 2 * (x - c) := by
        rw [hx, hτr]; field_simp
      rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n / 2)] at hw
      nlinarith
    calc ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          η * n < |(finalN w : ℝ) - c / 2 * n|)).card : ℝ)
        ≤ (((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ∃ t : ℕ, t ≤ 2 * n ∧
            ε / 2 * n < |(distinctCount w t : ℝ) - n * (1 - Real.exp (-((t : ℝ) / n)))|)) ∪
        (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          (stopTime w : ℝ) < δ * n))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := by exact_mod_cast Finset.card_union_le _ _

/-- Bounded quantity converging in probability: the mean converges. -/
lemma main_of_inProb (c : ℝ) (hc0 : 0 < c) (hc2 : c < 2)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ε * n < |(finalN w : ℝ) - c / 2 * n|)).card : ℝ) / (n : ℝ) ^ (2 * n))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => expectedN n / n) atTop (𝓝 (c / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h (ε / 4) (by linarith)) (ε / 2) hε2
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hM : (0 : ℝ) < (n : ℝ) ^ (2 * n) := pow_pos hnpos _
  set bad := Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ε / 4 * n < |(finalN w : ℝ) - c / 2 * n|) with hbad
  have hfrac := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hfrac
  have hcard : (Fintype.card (Fin (2 * n) → Fin n) : ℝ) = (n : ℝ) ^ (2 * n) := by
    simp
  -- pointwise bound
  have hpt : ∀ w : Fin (2 * n) → Fin n,
      |(finalN w : ℝ) / n - c / 2| ≤ ε / 4 + (if w ∈ bad then 1 else 0) := by
    intro w
    have hf0 : (0 : ℝ) ≤ finalN w := by positivity
    have hfn : (finalN w : ℝ) ≤ n := by exact_mod_cast finalN_le w
    have e : (finalN w : ℝ) / n - c / 2 = ((finalN w : ℝ) - c / 2 * n) / n := by
      field_simp
    by_cases hw : w ∈ bad
    · rw [if_pos hw]
      have : |(finalN w : ℝ) / n - c / 2| ≤ 1 := by
        rw [abs_le]
        have h1 : (finalN w : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact hfn
        have h2 : 0 ≤ (finalN w : ℝ) / n := by positivity
        constructor <;> linarith
      linarith
    · rw [if_neg hw, add_zero, e, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
      have : ¬ (ε / 4 * n < |(finalN w : ℝ) - c / 2 * n|) := by
        intro hh; exact hw (by simp [hbad, hh])
      linarith [not_lt.1 this]
  have hsum : expectedN n / n - c / 2 =
      (∑ w : Fin (2 * n) → Fin n, ((finalN w : ℝ) / n - c / 2)) / (n : ℝ) ^ (2 * n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      ← Finset.sum_div, expectedN]
    field_simp
  rw [Real.dist_eq, hsum, abs_div, abs_of_pos hM, div_lt_iff₀ hM]
  calc |∑ w : Fin (2 * n) → Fin n, ((finalN w : ℝ) / n - c / 2)|
      ≤ ∑ w : Fin (2 * n) → Fin n, |(finalN w : ℝ) / n - c / 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Fin (2 * n) → Fin n, (ε / 4 + (if w ∈ bad then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun w _ => hpt w)
    _ = ε / 4 * (n : ℝ) ^ (2 * n) + (bad.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring
    _ < ε * (n : ℝ) ^ (2 * n) := by
        have : (bad.card : ℝ) < ε / 2 * (n : ℝ) ^ (2 * n) := by
          rwa [div_lt_iff₀ hM] at hfrac
        nlinarith

end OMA.P_mo_456826

theorem OMA.solution : type_of% @OMA.S_mo_456826.main := by
  obtain ⟨c, hc1, hc2, hc⟩ := OMA.P_mo_456826.exists_root
  exact ⟨c, by linarith, hc, OMA.P_mo_456826.main_of_inProb c (by linarith) hc2
    (fun ε hε => OMA.P_mo_456826.inProb c (by linarith) hc ε hε)⟩
