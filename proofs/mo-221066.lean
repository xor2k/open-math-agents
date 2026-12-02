import OMAStatements.S_mo_221066
import Mathlib

open OMA.S_mo_221066 Finset
open scoped Classical

noncomputable section

private lemma card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  simp [Fintype.card_finset_len]

private lemma hamming_nat {E : Type*} [Fintype E] (x y : Bits E) :
    ∃ k : ℕ, k ≤ Fintype.card E ∧ hamming x y = k := by
  refine ⟨(univ.filter fun i => x i ≠ y i).card, card_filter_le _ _, ?_⟩
  simpa only [hamming, ite_not] using (sum_boole (R := ℝ) (fun i => x i ≠ y i) univ)

private lemma distance_attained {n : ℕ} (x y : Graph n) :
    ∃ g : Equiv.Perm (Fin n), distance x y = hamming (fun i => x (relabel g i)) y := by
  obtain ⟨g, -, hg⟩ := exists_mem_eq_inf' univ_nonempty
    (fun g : Equiv.Perm (Fin n) => hamming (fun i => x (relabel g i)) y)
  exact ⟨g, hg⟩

private lemma distance_le_relabel {n : ℕ} (x y : Graph n) (g : Equiv.Perm (Fin n)) :
    distance x y ≤ hamming (fun i => x (relabel g i)) y :=
  inf'_le _ (mem_univ g)

private lemma distance_nonneg {n : ℕ} (x y : Graph n) : 0 ≤ distance x y := by
  obtain ⟨g, hg⟩ := distance_attained x y
  obtain ⟨k, -, hk⟩ := hamming_nat (fun i => x (relabel g i)) y
  rw [hg, hk]
  positivity

private lemma relabel_mul_apply {n : ℕ} (a b : Equiv.Perm (Fin n)) (i : Edge n) :
    relabel (a * b) i = relabel a (relabel b i) := by
  apply Subtype.ext
  change i.val.map (a * b).toEmbedding = (i.val.map b.toEmbedding).map a.toEmbedding
  rw [Finset.map_map]
  rfl

private lemma distance_le_selected {n : ℕ} {C : Graph n → Graph n}
    (hC : ∀ x, ∃ g : Equiv.Perm (Fin n), C x = fun i => x (relabel g i))
    (x y : Graph n) : distance x y ≤ hamming (C x) (C y) := by
  obtain ⟨a, ha⟩ := hC x
  obtain ⟨b, hb⟩ := hC y
  have h := distance_le_relabel x y (a * b⁻¹)
  refine h.trans_eq ?_
  rw [ha, hb, hamming, hamming]
  refine (Equiv.sum_comp (relabel b) _).symm.trans ?_
  apply sum_congr rfl
  intro i _
  rw [← relabel_mul_apply, inv_mul_cancel_right]

private lemma mem_orbitBall_iff {n r : ℕ} (x y : Graph n) :
    y ∈ orbitBall x r ↔ distance x y ≤ (r : ℝ) := by
  simp only [orbitBall, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨g, hg⟩
    exact (distance_le_relabel x y g).trans hg
  · intro h
    obtain ⟨g, hg⟩ := distance_attained x y
    exact ⟨g, hg ▸ h⟩

private lemma threshold_sum {n : ℕ} {C : Graph n → Graph n}
    (hC : ∀ x, ∃ g : Equiv.Perm (Fin n), C x = fun i => x (relabel g i))
    (x y : Graph n) :
    hamming (C x) (C y) - distance x y =
      ∑ r ∈ range (n.choose 2), if layer C r x y then (1 : ℝ) else 0 := by
  obtain ⟨g, hg⟩ := distance_attained x y
  obtain ⟨d, -, hd⟩ := hamming_nat (fun i => x (relabel g i)) y
  have hd' := hg.trans hd
  obtain ⟨c, hc, hcast⟩ := hamming_nat (C x) (C y)
  rw [card_edge] at hc
  have hdc : d ≤ c := by
    have h := distance_le_selected hC x y
    rw [hd', hcast] at h
    exact_mod_cast h
  have hfilter : ((range (n.choose 2)).filter fun r => layer C r x y) = Ico d c := by
    ext r
    simp only [mem_filter, mem_range, layer, mem_orbitBall_iff, hd', hcast,
      Nat.cast_le, Nat.cast_lt, mem_Ico]
    omega
  rw [sum_boole, hfilter, Nat.card_Ico, Nat.cast_sub hdc, hcast, hd']

private lemma weighted_threshold_sum {n : ℕ} {C : Graph n → Graph n}
    (hC : ∀ x, ∃ g : Equiv.Perm (Fin n), C x = fun i => x (relabel g i))
    (w : Graph n → Graph n → ℝ) :
    weighted w (fun x y => hamming (C x) (C y) - distance x y) =
      ∑ r ∈ range (n.choose 2), weighted w (fun x y => if layer C r x y then 1 else 0) := by
  simp only [weighted, threshold_sum hC, mul_sum]
  simp_rw [sum_comm (t := range (n.choose 2))]

private lemma mean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

private lemma mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [mean, nsmul_eq_mul, h]

private lemma mean_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    mean (fun a => f a * c) = mean f * c := by
  rw [mean, mean, ← sum_mul]
  ring

private lemma mean_const_mul {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  simpa only [mul_comm] using mean_mul_const f c

private lemma mean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a - g a) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

private lemma mean_sum {α β : Type*} [Fintype α] (s : Finset β) (f : β → α → ℝ) :
    mean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, mean (f i) := by
  simp only [mean, sum_comm (s := (univ : Finset α)) (t := s), sum_div]

private lemma mean_equiv {α : Type*} [Fintype α] (e : Equiv.Perm α) (f : α → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  rw [mean, mean, Equiv.sum_comp e f]

private lemma mean_prod_bits {E : Type*} [Fintype E] [DecidableEq E] (f : E → Bool → ℝ) :
    mean (fun x : Bits E => ∏ i, f i (x i)) =
      ∏ i, (f i true + f i false) / 2 := by
  have hcard : (Fintype.card (Bits E) : ℝ) = ∏ _ : E, (2 : ℝ) := by
    simp
  rw [mean, ← Fintype.prod_sum f, hcard, ← prod_div_distrib]
  simp only [Fintype.sum_bool]

private lemma exp_mean_le_mean_exp {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Real.exp (mean f) ≤ mean (fun a => Real.exp (f a)) := by
  let c : ℝ := Fintype.card α
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hw : (∑ _ : α, c⁻¹) = 1 := by simp [c, nsmul_eq_mul, show (Fintype.card α : ℝ) ≠ 0 from hc]
  have h := convexOn_exp.map_sum_le (t := (univ : Finset α)) (w := fun _ => c⁻¹) (p := f)
    (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at h
  simpa only [mul_comm c⁻¹, mean, div_eq_mul_inv, c] using h

private lemma expectation_exp_le {n : ℕ} (f : Graph n → Graph n → ℝ) :
    Real.exp (expectation f) ≤ expectation (fun x y => Real.exp (f x y)) :=
  (exp_mean_le_mean_exp (fun x => mean (f x))).trans
    (mean_mono fun x => exp_mean_le_mean_exp (f x))

private lemma expectation_sub {n : ℕ} (f g : Graph n → Graph n → ℝ) :
    expectation (fun x y => f x y - g x y) = expectation f - expectation g := by
  simp only [expectation, mean_sub]

private lemma expectation_const_mul {n : ℕ} (f : Graph n → Graph n → ℝ) (c : ℝ) :
    expectation (fun x y => c * f x y) = c * expectation f := by
  simp only [expectation, mean_const_mul]

private lemma expectation_const {n : ℕ} (c : ℝ) :
    expectation (fun (_ _ : Graph n) => c) = c := by
  simp only [expectation, mean_const]

private lemma sign_cosh (a : ℝ) :
    (Real.exp (a * sign true) + Real.exp (a * sign false)) / 2 = Real.cosh a := by
  simp [sign, Real.cosh_eq]

private lemma score_exp_bound {n : ℕ} (b : Edge n → ℝ) :
    mean (fun x : Graph n => Real.exp (∑ i, b i * sign (x i))) ≤
      Real.exp ((∑ i, (b i)^2) / 2) := by
  simp only [Real.exp_sum]
  rw [mean_prod_bits (fun i a => Real.exp (b i * sign a)), sum_div, Real.exp_sum]
  simp only [sign_cosh]
  exact prod_le_prod (fun _ _ => (Real.cosh_pos _).le)
    (fun _ _ => Real.cosh_le_exp_half_sq _)

private lemma mean_relabel {n : ℕ} (g : Equiv.Perm (Fin n)) (f : Graph n → ℝ) :
    mean (fun x : Graph n => f (fun i => x (relabel g i))) = mean f :=
  mean_equiv ((relabel g).symm.arrowCongr (Equiv.refl Bool)) f

private lemma mean_select_le {n : ℕ} {C : Graph n → Graph n}
    (hC : ∀ x, ∃ g : Equiv.Perm (Fin n), C x = fun i => x (relabel g i))
    (f : Graph n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    mean (fun x => f (C x)) ≤ (n.factorial : ℝ) * mean f := by
  calc
    _ ≤ mean (fun x : Graph n => ∑ g : Equiv.Perm (Fin n), f (fun i => x (relabel g i))) := by
      apply mean_mono
      intro x
      obtain ⟨g, hg⟩ := hC x
      rw [hg]
      exact single_le_sum (f := fun p => f (fun i => x (relabel p i)))
        (fun p _ => hf _) (mem_univ g)
    _ = _ := by
      rw [mean_sum]
      simp only [mean_relabel, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]

/-- The selected graph's exponential moment is at most the uniform moment times the number of relabelings. -/
private lemma bias_bound {n : ℕ} {C : Graph n → Graph n}
    (hC : ∀ x, ∃ g : Equiv.Perm (Fin n), C x = fun i => x (relabel g i)) :
    (∑ i, (bias C i)^2) / 2 ≤ Real.log (n.factorial : ℝ) := by
  let B : ℝ := ∑ i, (bias C i)^2
  let score (x : Graph n) : ℝ := ∑ i, bias C i * sign (x i)
  have hmean : mean (fun x => score (C x)) = B := by
    simp only [score, B, mean_sum, mean_const_mul, bias, pow_two]
  have h : Real.exp B ≤ Real.exp (Real.log (n.factorial : ℝ) + B / 2) := calc
    Real.exp B ≤ mean (fun x => Real.exp (score (C x))) := by
      rw [← hmean]
      exact exp_mean_le_mean_exp _
    _ ≤ (n.factorial : ℝ) * mean (fun x => Real.exp (score x)) :=
      mean_select_le hC _ (fun x => (Real.exp_pos _).le)
    _ ≤ (n.factorial : ℝ) * Real.exp (B / 2) :=
      mul_le_mul_of_nonneg_left (score_exp_bound _) (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity)]
  have := Real.exp_le_exp.mp h
  change B / 2 ≤ _
  linarith

private lemma hamming_sign {n : ℕ} (x y : Graph n) :
    hamming x y =
      (n.choose 2 : ℝ) / 2 - (∑ i, sign (x i) * sign (y i)) / 2 := by
  have hN : (n.choose 2 : ℝ) / 2 = ∑ _ : Edge n, (1 : ℝ) / 2 := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [hamming, sum_div, hN, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> norm_num [sign, hx, hy]

private lemma expectation_hamming_select {n : ℕ} (C : Graph n → Graph n) :
    expectation (fun x y => hamming (C x) (C y)) =
      (n.choose 2 : ℝ) / 2 - (∑ i, (bias C i)^2) / 2 := by
  simp only [hamming_sign, div_eq_mul_inv, expectation, mean_sub, mean_const,
    mean_mul_const, mean_sum, mean_const_mul, bias, pow_two]

private lemma centered_hamming_exp_bound {n : ℕ} (x : Graph n) (t : ℝ) :
    mean (fun y : Graph n => Real.exp (t * ((n.choose 2 : ℝ) / 2 - hamming x y))) ≤
      Real.exp ((n.choose 2 : ℝ) * t^2 / 8) := by
  let b (i : Edge n) : ℝ := (t / 2) * sign (x i)
  have heq (y : Graph n) : t * ((n.choose 2 : ℝ) / 2 - hamming x y) =
      ∑ i, b i * sign (y i) := by
    rw [hamming_sign]
    simp only [b, mul_assoc, ← mul_sum]
    ring
  simp only [heq]
  refine (score_exp_bound b).trans_eq ?_
  congr 1
  have hb (i : Edge n) : b i ^ 2 = t ^ 2 / 4 := by
    cases hx : x i <;> simp [b, sign, hx] <;> ring
  simp only [hb, sum_const, card_univ, card_edge, nsmul_eq_mul]
  ring

private lemma best_exp_bound (n : ℕ) (t : ℝ) :
    t * ((n.choose 2 : ℝ) / 2 - expectation (n:=n) distance) ≤
      Real.log (n.factorial : ℝ) + (n.choose 2 : ℝ) * t^2 / 8 := by
  let N : ℝ := n.choose 2
  let moment (x y : Graph n) := Real.exp (t * (N / 2 - hamming x y))
  have hs (x y : Graph n) :
      Real.exp (t * (N / 2 - distance x y)) ≤
        ∑ g : Equiv.Perm (Fin n), moment (fun i => x (relabel g i)) y := by
    obtain ⟨g, hg⟩ := distance_attained x y
    rw [hg]
    exact single_le_sum (f := fun p => moment (fun i => x (relabel p i)) y)
      (fun p _ => (Real.exp_pos _).le) (mem_univ g)
  have hm (x : Graph n) :
      mean (fun y => Real.exp (t * (N / 2 - distance x y))) ≤
        (n.factorial : ℝ) * Real.exp (N * t^2 / 8) := calc
    _ ≤ mean (fun y => ∑ g : Equiv.Perm (Fin n), moment (fun i => x (relabel g i)) y) :=
      mean_mono (hs x)
    _ ≤ ∑ _ : Equiv.Perm (Fin n), Real.exp (N * t^2 / 8) := by
      rw [mean_sum]
      exact sum_le_sum fun g _ => centered_hamming_exp_bound (fun i => x (relabel g i)) t
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]
  apply Real.exp_le_exp.mp
  calc
    _ = Real.exp (expectation (fun x y => t * (N / 2 - distance x y))) := by
      rw [expectation_const_mul, expectation_sub, expectation_const]
    _ ≤ expectation (fun x y => Real.exp (t * (N / 2 - distance x y))) := expectation_exp_le _
    _ ≤ (n.factorial : ℝ) * Real.exp (N * t^2 / 8) :=
      (mean_mono hm).trans_eq (mean_const _)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity)]

private lemma improvement_le_sqrt (n : ℕ) :
    (n.choose 2 : ℝ) / 2 - expectation (n:=n) distance ≤
      Real.sqrt ((n.choose 2 : ℝ) * Real.log (n.factorial : ℝ) / 2) := by
  let N : ℝ := n.choose 2
  let H := Real.log (n.factorial : ℝ)
  let D := N / 2 - expectation (n:=n) distance
  change D ≤ Real.sqrt (N * H / 2)
  by_cases hD : 0 < D
  · have hd0 : 0 ≤ expectation (n:=n) distance :=
      (expectation_const (n:=n) 0).symm.le.trans
        (mean_mono fun x => mean_mono fun y => distance_nonneg x y)
    have hN : 0 < N := by
      dsimp [D] at hD
      linarith
    have h := best_exp_bound n (4 * D / N)
    change (4 * D / N) * D ≤ H + N * (4 * D / N)^2 / 8 at h
    have h' : 4 * D^2 ≤ N * H + 2 * D^2 := calc
      _ = N * ((4 * D / N) * D) := by field_simp
      _ ≤ N * (H + N * (4 * D / N)^2 / 8) := mul_le_mul_of_nonneg_left h hN.le
      _ = _ := by field_simp; ring
    exact Real.le_sqrt_of_sq_le (by linarith)
  · exact (le_of_not_gt hD).trans (Real.sqrt_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_221066.main := by
  intro n C hC
  refine ⟨weighted_threshold_sum hC, ?_⟩
  dsimp only
  have hexact : expectedGap C =
      (n.choose 2 : ℝ) / 2 - expectation (n:=n) distance -
        (∑ i, (bias C i)^2) / 2 := by
    rw [expectedGap, expectation_hamming_select]
    ring
  have hnonnegative : 0 ≤ expectedGap C := by
    apply sub_nonneg.mpr
    exact mean_mono fun x => mean_mono fun y => distance_le_selected hC x y
  have hsquares : 0 ≤ ∑ i, (bias C i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb := bias_bound hC
  have hup := improvement_le_sqrt n
  exact ⟨hnonnegative, by linarith, by linarith, hexact⟩
