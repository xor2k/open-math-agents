import OMAStatements.S_mo_236657
import Mathlib

namespace P236

open Finset

theorem binom_inv (b : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∑ k ∈ range (b + 1), (b.choose k : ℝ) * p ^ k * (1 - p) ^ (b - k) / (k + 1)
      ≤ 1 / ((b + 1) * p) := by
  have key : ∀ k ∈ range (b + 1), (b.choose k : ℝ) * p ^ k * (1 - p) ^ (b - k) / (k + 1)
      = ((b + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ ((b + 1) - (k + 1)) / ((b + 1) * p) := by
    intro k hk
    have h := Nat.add_one_mul_choose_eq b k
    have h' : ((b + 1 : ℕ) : ℝ) * (b.choose k : ℝ) = ((b + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast h
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hb1 : (0 : ℝ) < b + 1 := by positivity
    rw [Nat.add_sub_add_right]
    field_simp
    push_cast at h'
    rw [pow_succ]
    linear_combination (p ^ k * (1 - p) ^ (b - k) * p) * h'
  rw [sum_congr rfl key, ← sum_div]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have hsum := add_pow p (1 - p) (b + 1)
  rw [show p + (1 - p) = 1 by ring, one_pow] at hsum
  rw [sum_range_succ' _ (b + 1)] at hsum
  have h0 : 0 ≤ p ^ 0 * (1 - p) ^ (b + 1 - 0) * ((b + 1).choose 0 : ℝ) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have : ∑ k ∈ range (b + 1), ((b + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (b + 1 - (k + 1))
      = ∑ k ∈ range (b + 1), p ^ (k + 1) * (1 - p) ^ (b + 1 - (k + 1)) * ((b + 1).choose (k + 1) : ℝ) := by
    apply sum_congr rfl; intro k _; ring
  rw [this]
  linarith

/-- Bernoulli product weight of a subset `R` of a ground set of size `m`. -/
noncomputable def wt (p : ℝ) (m : ℕ) (R : Finset α) : ℝ := p ^ R.card * (1 - p) ^ (m - R.card)

theorem marg {α : Type*} [DecidableEq α] (p : ℝ) (N : Finset α) (g : Finset α → ℝ) :
    ∀ D : Finset α, Disjoint N D →
      ∑ R ∈ (N ∪ D).powerset, wt p (N ∪ D).card R * g (R ∩ N)
        = ∑ A ∈ N.powerset, wt p N.card A * g A := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _
    simp only [union_empty]
    apply sum_congr rfl
    intro A hA
    rw [inter_eq_left.mpr (mem_powerset.mp hA)]
  | insert x D hx ih =>
    intro hND
    have hxN : x ∉ N := fun h => (disjoint_left.mp hND) h (mem_insert_self x D)
    have hND' : Disjoint N D := hND.mono_right (subset_insert x D)
    have hxW : x ∉ N ∪ D := by simp [hxN, hx]
    rw [show N ∪ insert x D = insert x (N ∪ D) by ext; simp]
    rw [sum_powerset_insert hxW, card_insert_of_notMem hxW]
    have h1 : ∀ R ∈ (N ∪ D).powerset, wt p ((N ∪ D).card + 1) R * g (R ∩ N)
        = (1 - p) * (wt p (N ∪ D).card R * g (R ∩ N)) := by
      intro R hR
      have hc : R.card ≤ (N ∪ D).card := card_le_card (mem_powerset.mp hR)
      unfold wt
      rw [show (N ∪ D).card + 1 - R.card = ((N ∪ D).card - R.card) + 1 by omega, pow_succ]
      ring
    have h2 : ∀ R ∈ (N ∪ D).powerset, wt p ((N ∪ D).card + 1) (insert x R) * g (insert x R ∩ N)
        = p * (wt p (N ∪ D).card R * g (R ∩ N)) := by
      intro R hR
      have hxR : x ∉ R := fun h => hxW (mem_powerset.mp hR h)
      have hc : R.card ≤ (N ∪ D).card := card_le_card (mem_powerset.mp hR)
      unfold wt
      rw [card_insert_of_notMem hxR, insert_inter_of_notMem hxN,
        show (N ∪ D).card + 1 - (R.card + 1) = (N ∪ D).card - R.card by omega, pow_succ]
      ring
    rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, ← mul_sum, ih hND']
    ring

theorem marg' {α : Type*} [DecidableEq α] (p : ℝ) (W N : Finset α) (hNW : N ⊆ W)
    (g : Finset α → ℝ) :
    ∑ R ∈ W.powerset, wt p W.card R * g (R ∩ N) = ∑ A ∈ N.powerset, wt p N.card A * g A := by
  have h := marg p N g (W \ N) disjoint_sdiff
  rwa [union_sdiff_of_subset hNW] at h

theorem wt_nonneg {α : Type*} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) (R : Finset α) :
    0 ≤ wt p m R := by
  unfold wt
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem wt_sum {α : Type*} [DecidableEq α] (p : ℝ) (W : Finset α) :
    ∑ R ∈ W.powerset, wt p W.card R = 1 := by
  have h := marg' p W ∅ (empty_subset W) (fun _ => 1)
  simpa [wt] using h

theorem wt_mem {α : Type*} [DecidableEq α] (p : ℝ) (W : Finset α) (w : α) (hw : w ∈ W) :
    ∑ R ∈ W.powerset, wt p W.card R * (if w ∈ R then 1 else 0) = p := by
  have h := marg' p W {w} (singleton_subset_iff.mpr hw) (fun A => if w ∈ A then 1 else 0)
  have h2 : ∀ R : Finset α, (if w ∈ R ∩ {w} then (1 : ℝ) else 0) = if w ∈ R then 1 else 0 := by
    intro R; simp
  simp only [h2] at h
  rw [h, show ({w} : Finset α) = insert w ∅ from rfl, sum_powerset_insert (notMem_empty w)]
  simp [wt]

theorem wt_card {α : Type*} [DecidableEq α] (p : ℝ) (W : Finset α) :
    ∑ R ∈ W.powerset, wt p W.card R * (R.card : ℝ) = p * W.card := by
  have : ∀ R ∈ W.powerset, wt p W.card R * (R.card : ℝ)
      = ∑ w ∈ W, wt p W.card R * (if w ∈ R then 1 else 0) := by
    intro R hR
    rw [← mul_sum]
    congr 1
    rw [sum_boole, Nat.cast_inj]
    congr 1
    ext w
    simp only [mem_filter]
    exact ⟨fun h => ⟨mem_powerset.mp hR h, h⟩, fun h => h.2⟩
  rw [sum_congr rfl this, sum_comm, sum_congr rfl (fun w hw => wt_mem p W w hw)]
  simp [mul_comm]

theorem wt_inv {α : Type*} [DecidableEq α] (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (W N : Finset α) (hNW : N ⊆ W) :
    ∑ R ∈ W.powerset, wt p W.card R * (1 / (1 + ((R ∩ N).card : ℝ)))
      ≤ 1 / ((N.card + 1) * p) := by
  rw [marg' p W N hNW (fun A => 1 / (1 + (A.card : ℝ)))]
  have h := sum_powerset_apply_card (fun k => p ^ k * (1 - p) ^ (N.card - k) * (1 / (1 + (k : ℝ))))
    (x := N)
  simp only [wt]
  have e : ∑ A ∈ N.powerset, p ^ A.card * (1 - p) ^ (N.card - A.card) * (1 / (1 + (A.card : ℝ)))
      = ∑ m ∈ range (N.card + 1), (N.card.choose m : ℝ) * p ^ m * (1 - p) ^ (N.card - m) / (m + 1) := by
    rw [h]
    apply sum_congr rfl
    intro m _
    rw [nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  exact binom_inv N.card p hp hp1

theorem exists_good {α β : Type*} [DecidableEq α] (W : Finset α) (V : Finset β)
    (Nb : β → Finset α) (hN : ∀ v ∈ V, Nb v ⊆ W) (c p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ R ⊆ W, c * R.card + ∑ v ∈ V, 1 / (1 + ((R ∩ Nb v).card : ℝ))
      ≤ c * (p * W.card) + ∑ v ∈ V, 1 / (((Nb v).card + 1) * p) := by
  set E := c * (p * W.card) + ∑ v ∈ V, 1 / (((Nb v).card + 1) * p)
  set Φ : Finset α → ℝ := fun R => c * R.card + ∑ v ∈ V, 1 / (1 + ((R ∩ Nb v).card : ℝ))
  have hexp : ∑ R ∈ W.powerset, wt p W.card R * Φ R ≤ E := by
    simp only [Φ, mul_add, sum_add_distrib, mul_sum]
    have h1 : ∑ R ∈ W.powerset, wt p W.card R * (c * (R.card : ℝ)) = c * (p * W.card) := by
      rw [← wt_card p W, mul_sum]
      apply sum_congr rfl; intro R _; ring
    rw [h1, sum_comm]
    simp only [E]
    gcongr with v hv
    exact wt_inv p hp hp1 W (Nb v) (hN v hv)
  by_contra hcon
  push Not at hcon
  have hlt : ∑ R ∈ W.powerset, wt p W.card R * E < ∑ R ∈ W.powerset, wt p W.card R * Φ R := by
    apply sum_lt_sum
    · intro R hR
      exact mul_le_mul_of_nonneg_left (hcon R (mem_powerset.mp hR)).le
        (wt_nonneg p hp.le hp1 _ R)
    · refine ⟨W, mem_powerset_self W, ?_⟩
      have : 0 < wt p W.card W := by
        unfold wt; simp; positivity
      exact mul_lt_mul_of_pos_left (hcon W subset_rfl) this
  rw [← sum_mul, wt_sum, one_mul] at hlt
  linarith

theorem phi_count {γ : Type*} (S : Finset γ) (δ : γ → ℕ) (B x : ℝ) (hx : 1 < x)
    (hΦ : ∑ v ∈ S, 1 / max 1 (δ v : ℝ) ≤ B) :
    ((S.filter (fun v => (δ v : ℝ) ≤ x)).card : ℝ) ≤ x * B := by
  classical
  have h1 : ((S.filter (fun v => (δ v : ℝ) ≤ x)).card : ℝ)
      ≤ ∑ v ∈ S.filter (fun v => (δ v : ℝ) ≤ x), x * (1 / max 1 (δ v : ℝ)) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    apply sum_le_sum
    intro v hv
    rw [mem_filter] at hv
    have hm : 0 < max 1 (δ v : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hle : max 1 (δ v : ℝ) ≤ x := max_le hx.le hv.2
    rw [Nat.cast_one, mul_one_div, le_div_iff₀ hm, one_mul]
    exact hle
  have h2 : ∑ v ∈ S.filter (fun v => (δ v : ℝ) ≤ x), x * (1 / max 1 (δ v : ℝ))
      ≤ ∑ v ∈ S, x * (1 / max 1 (δ v : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro v _ _
    have hm : 0 < max 1 (δ v : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have : 0 < x := by linarith
    positivity
  have h3 : ∑ v ∈ S, x * (1 / max 1 (δ v : ℝ)) = x * ∑ v ∈ S, 1 / max 1 (δ v : ℝ) := by
    rw [mul_sum]
  have h4 : x * ∑ v ∈ S, 1 / max 1 (δ v : ℝ) ≤ x * B :=
    mul_le_mul_of_nonneg_left hΦ (by linarith)
  linarith

theorem sum_union_le' {γ : Type*} [DecidableEq γ] (A B : Finset γ) (φ : γ → ℝ)
    (hφ : ∀ x, 0 ≤ φ x) : ∑ x ∈ A ∪ B, φ x ≤ ∑ x ∈ A, φ x + ∑ x ∈ B, φ x := by
  have h := sum_union_inter (s₁ := A) (s₂ := B) (f := φ)
  have h0 : 0 ≤ ∑ x ∈ A ∩ B, φ x := sum_nonneg (fun x _ => hφ x)
  linarith

theorem sum_biUnion_le' {ι γ : Type*} [DecidableEq ι] [DecidableEq γ] (s : Finset ι)
    (t : ι → Finset γ) (φ : γ → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    ∑ x ∈ s.biUnion t, φ x ≤ ∑ i ∈ s, ∑ x ∈ t i, φ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le' _ _ φ hφ).trans (by linarith)

theorem sum_le_of_cover {γ : Type*} [DecidableEq γ] (A B : Finset γ) (φ : γ → ℝ)
    (hφ : ∀ x, 0 ≤ φ x) (h : A ⊆ B) : ∑ x ∈ A, φ x ≤ ∑ x ∈ B, φ x :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hφ x)

theorem inv_max_le {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) : 1 / max 1 a ≤ 1 / b := by
  have h1 : b ≤ max 1 a := le_trans hab (le_max_right _ _)
  exact one_div_le_one_div_of_le (by linarith) h1

theorem inv_max_le_two {a k : ℝ} (hk : 0 ≤ k) (hka : k ≤ a) : 1 / max 1 a ≤ 2 / (1 + k) := by
  have hm : max 1 k ≤ max 1 a := max_le_max le_rfl hka
  have h1 : (1 + k) / 2 ≤ max 1 k := by
    rcases le_total k 1 with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith
  have hpos : 0 < (1 + k) / 2 := by linarith
  calc 1 / max 1 a ≤ 1 / ((1 + k) / 2) := one_div_le_one_div_of_le hpos (h1.trans hm)
    _ = 2 / (1 + k) := by field_simp

set_option maxHeartbeats 4000000 in
/-- The combinatorial core: an induced subgraph containing all vertices of degree at least
`θ` whose sum of reciprocal degrees is small. -/
theorem core {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) (hθ : 0 < θ) (J : ℕ)
    (hJ : ∀ w, ((G.neighborFinset w).filter (fun u => θ ≤ (G.degree u : ℝ))).card < 2 ^ (J + 1)) :
    ∃ U : Finset V, (∀ v, θ ≤ (G.degree v : ℝ) → v ∈ U) ∧
      ∑ v ∈ U, 1 / max 1 (((G.neighborFinset v) ∩ U).card : ℝ)
        ≤ 2 * ((J : ℝ) + 2) ^ 2 * (3 * Fintype.card V
            + (univ.filter (fun u => θ ≤ (G.degree u : ℝ))).card) / θ := by
  classical
  set F := univ.filter (fun u => θ ≤ (G.degree u : ℝ)) with hFdef
  set nb := G.neighborFinset with hnb
  have hfF : ∀ w, (nb w).filter (fun u => θ ≤ (G.degree u : ℝ)) = nb w ∩ F := by
    intro w; ext u; simp [F]
  set f : V → ℕ := fun w => (nb w ∩ F).card with hf
  have hJ' : ∀ w, f w < 2 ^ (J + 1) := by intro w; rw [hf]; simp only; rw [← hfF]; exact hJ w
  set K : ℝ := (J : ℝ) + 2 with hK
  have hK0 : 0 < K := by positivity
  set W : ℕ → Finset V := fun j => univ.filter (fun w => w ∉ F ∧ 2 ^ j ≤ f w ∧ f w < 2 ^ (j + 1))
    with hW
  set Fj : ℕ → Finset V := fun j => F.filter (fun v => θ ≤ K * ((nb v ∩ W j).card : ℝ)) with hFj
  set F0 := F.filter (fun v => θ ≤ K * ((nb v ∩ F).card : ℝ)) with hF0
  set p : ℕ → ℝ := fun j => min 1 (2 ^ (j + 1) * K / θ) with hp
  have hp0 : ∀ j, 0 < p j := fun j => lt_min one_pos (by positivity)
  have hp1 : ∀ j, p j ≤ 1 := fun j => min_le_left _ _
  have hR : ∀ j, ∃ R ⊆ W j, (1 / 2 ^ j : ℝ) * R.card
        + ∑ v ∈ Fj j, 1 / (1 + ((R ∩ (nb v ∩ W j)).card : ℝ))
      ≤ (1 / 2 ^ j : ℝ) * (p j * (W j).card)
        + ∑ v ∈ Fj j, 1 / ((((nb v ∩ W j).card : ℝ) + 1) * p j) :=
    fun j => exists_good (W j) (Fj j) (fun v => nb v ∩ W j) (fun v _ => inter_subset_right)
      _ _ (hp0 j) (hp1 j)
  choose R hRW hRb using hR
  set U := F ∪ (range (J + 1)).biUnion R with hU
  have hFU : F ⊆ U := subset_union_left
  set φ : V → ℝ := fun v => 1 / max 1 (((nb v) ∩ U).card : ℝ) with hφ
  have hφ0 : ∀ v, 0 ≤ φ v := by
    intro v
    have : 0 < max 1 (((nb v) ∩ U).card : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [φ]; positivity
  refine ⟨U, fun v hv => hFU (by simp [F, hv]), ?_⟩
  change ∑ v ∈ U, φ v ≤ _
  -- the parts of the sum
  have hsplit : ∑ v ∈ U, φ v = ∑ v ∈ U \ F, φ v + ∑ v ∈ F, φ v := (sum_sdiff hFU).symm
  -- non-forced part
  have hR1 : ∀ j, ∀ w ∈ R j, φ w ≤ 1 / 2 ^ j := by
    intro j w hw
    have hwW := hRW j hw
    simp only [W, mem_filter, mem_univ, true_and] at hwW
    apply inv_max_le (one_le_pow₀ (by norm_num))
    have h1 : (2 : ℝ) ^ j ≤ (f w : ℝ) := by exact_mod_cast hwW.2.1
    have h2 : f w ≤ ((nb w) ∩ U).card := card_le_card (inter_subset_inter_left hFU)
    calc (2 : ℝ) ^ j ≤ f w := h1
      _ ≤ _ := by exact_mod_cast h2
  have hNF : ∑ v ∈ U \ F, φ v ≤ ∑ j ∈ range (J + 1), ∑ w ∈ R j, φ w := by
    refine le_trans (sum_le_of_cover _ _ φ hφ0 ?_) (sum_biUnion_le' _ _ φ hφ0)
    intro x hx
    rw [mem_sdiff, hU, mem_union] at hx
    rcases hx.1 with h | h
    · exact absurd h hx.2
    · exact h
  -- cover of the forced vertices
  have hcover : F ⊆ F0 ∪ (range (J + 1)).biUnion Fj := by
    intro v hv
    by_contra hcon
    rw [mem_union, mem_biUnion] at hcon
    push Not at hcon
    have hvF := hv
    simp only [F, mem_filter, mem_univ, true_and] at hvF
    have hn0 : ¬ θ ≤ K * ((nb v ∩ F).card : ℝ) := by
      intro h; exact hcon.1 (by simp only [F0, mem_filter]; exact ⟨hv, h⟩)
    have hnj : ∀ j ∈ range (J + 1), ¬ θ ≤ K * ((nb v ∩ W j).card : ℝ) := by
      intro j hj h; exact hcon.2 j hj (by simp only [Fj, mem_filter]; exact ⟨hv, h⟩)
    have hsub : nb v ⊆ (nb v ∩ F) ∪ (range (J + 1)).biUnion (fun j => nb v ∩ W j) := by
      intro w hw
      by_cases hwF : w ∈ F
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwF⟩)
      · apply mem_union_right
        rw [mem_biUnion]
        have hvw : v ∈ nb w ∩ F := by
          rw [mem_inter]
          refine ⟨?_, hv⟩
          simp only [nb, SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw.symm
        have hf1 : 1 ≤ f w := by
          simp only [f]; exact card_pos.mpr ⟨v, hvw⟩
        have hfne : f w ≠ 0 := by omega
        have hl1 := Nat.pow_log_le_self 2 hfne
        have hl2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (f w)
        have hlJ : Nat.log 2 (f w) < J + 1 := by
          have := lt_of_le_of_lt hl1 (hJ' w)
          exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
        refine ⟨Nat.log 2 (f w), mem_range.mpr hlJ, mem_inter.mpr ⟨hw, ?_⟩⟩
        simp only [W, mem_filter, mem_univ, true_and]
        exact ⟨hwF, hl1, hl2⟩
    have hc1 : (nb v).card ≤ (nb v ∩ F).card + ∑ j ∈ range (J + 1), (nb v ∩ W j).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (by gcongr; exact card_biUnion_le))
    have hc2 : ((nb v).card : ℝ) ≤ (nb v ∩ F).card + ∑ j ∈ range (J + 1), ((nb v ∩ W j).card : ℝ) := by
      exact_mod_cast hc1
    have hc3 : ∑ j ∈ range (J + 1), K * ((nb v ∩ W j).card : ℝ) ≤ ∑ j ∈ range (J + 1), θ :=
      sum_le_sum (fun j hj => (not_le.mp (hnj j hj)).le)
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hc3
    have hdeg : (G.degree v : ℝ) = (nb v).card := by
      simp [nb, SimpleGraph.card_neighborFinset_eq_degree]
    have hn0' := not_le.mp hn0
    have : K * ((nb v).card : ℝ) < K * θ := by
      have := mul_le_mul_of_nonneg_left hc2 hK0.le
      rw [hK] at this hn0' hc3 ⊢
      push_cast at hc3
      nlinarith
    have := lt_of_mul_lt_mul_left this hK0.le
    linarith
  have hF0b : ∀ v ∈ F0, φ v ≤ K / θ := by
    intro v hv
    simp only [F0, mem_filter] at hv
    have hc : θ / K ≤ ((nb v ∩ F).card : ℝ) := by rw [div_le_iff₀ hK0]; linarith
    have hc2 : ((nb v ∩ F).card : ℝ) ≤ ((nb v ∩ U).card : ℝ) := by
      exact_mod_cast card_le_card (inter_subset_inter_left hFU)
    have hpos : 0 < θ / K := by positivity
    have ha : 0 < ((nb v ∩ U).card : ℝ) := by linarith
    calc φ v ≤ 1 / ((nb v ∩ U).card : ℝ) := one_div_le_one_div_of_le ha (le_max_right _ _)
      _ ≤ 1 / (θ / K) := one_div_le_one_div_of_le hpos (by linarith)
      _ = K / θ := by field_simp
  have hFjb : ∀ j ∈ range (J + 1), ∀ v ∈ Fj j,
      φ v ≤ 2 / (1 + ((R j ∩ (nb v ∩ W j)).card : ℝ)) := by
    intro j hj v hv
    apply inv_max_le_two (by positivity)
    have hsub : R j ∩ (nb v ∩ W j) ⊆ nb v ∩ U := by
      intro x hx
      rw [mem_inter] at hx ⊢
      refine ⟨(mem_inter.mp hx.2).1, ?_⟩
      rw [hU, mem_union, mem_biUnion]
      exact Or.inr ⟨j, hj, hx.1⟩
    exact_mod_cast card_le_card hsub
  -- double counting in class j
  have hdc : ∀ j, ∑ v ∈ Fj j, ((nb v ∩ W j).card : ℝ) ≤ (W j).card * 2 ^ (j + 1) := by
    intro j
    have e1 : ∀ v, ((nb v ∩ W j).card : ℝ) = ∑ w ∈ W j, if G.Adj v w then (1 : ℝ) else 0 := by
      intro v
      rw [sum_boole]
      congr 2
      ext w; simp [nb, and_comm]
    have e2 : ∀ w ∈ W j, (∑ v ∈ Fj j, if G.Adj v w then (1 : ℝ) else 0) ≤ 2 ^ (j + 1) := by
      intro w hw
      rw [sum_boole]
      have hwW := hw
      simp only [W, mem_filter, mem_univ, true_and] at hwW
      have hsub : (Fj j).filter (fun v => G.Adj v w) ⊆ nb w ∩ F := by
        intro x hx
        simp only [Fj, mem_filter] at hx
        rw [mem_inter]
        exact ⟨by simp [nb, hx.2.symm], hx.1.1⟩
      have h1 : ((Fj j).filter (fun v => G.Adj v w)).card ≤ f w := card_le_card hsub
      have h2 : ((Fj j).filter (fun v => G.Adj v w)).card < 2 ^ (j + 1) :=
        lt_of_le_of_lt h1 hwW.2.2
      have : (((Fj j).filter (fun v => G.Adj v w)).card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        exact_mod_cast h2.le
      exact this
    calc ∑ v ∈ Fj j, ((nb v ∩ W j).card : ℝ)
        = ∑ v ∈ Fj j, ∑ w ∈ W j, (if G.Adj v w then (1 : ℝ) else 0) :=
          sum_congr rfl (fun v _ => e1 v)
      _ = ∑ w ∈ W j, ∑ v ∈ Fj j, (if G.Adj v w then (1 : ℝ) else 0) := sum_comm
      _ ≤ ∑ w ∈ W j, (2 : ℝ) ^ (j + 1) := sum_le_sum e2
      _ = (W j).card * 2 ^ (j + 1) := by rw [sum_const, nsmul_eq_mul]
  have hWV : ∀ j, ((W j).card : ℝ) ≤ Fintype.card V := by
    intro j; exact_mod_cast card_le_univ _
  have hFjF : ∀ j, ((Fj j).card : ℝ) ≤ F.card := by
    intro j; exact_mod_cast card_le_card (filter_subset _ _)
  -- the right side of the class bound
  have hRHS : ∀ j, (1 / 2 ^ j : ℝ) * (p j * (W j).card)
        + ∑ v ∈ Fj j, 1 / ((((nb v ∩ W j).card : ℝ) + 1) * p j)
      ≤ K * (3 * Fintype.card V + F.card) / θ := by
    intro j
    set κ : ℝ := 2 ^ (j + 1) * K / θ with hκ
    have hκ0 : 0 < κ := by positivity
    have hpj := hp0 j
    have hpκ : p j ≤ κ := min_le_right _ _
    have ha : (1 / 2 ^ j : ℝ) * (p j * (W j).card) ≤ 2 * K * (W j).card / θ := by
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      have hW0 : (0 : ℝ) ≤ (W j).card := by positivity
      calc (1 / 2 ^ j : ℝ) * (p j * (W j).card) ≤ (1 / 2 ^ j : ℝ) * (κ * (W j).card) := by
            gcongr
        _ = 2 * K * (W j).card / θ := by
            rw [hκ]; field_simp; ring
    have hb : ∀ v ∈ Fj j, 1 / ((((nb v ∩ W j).card : ℝ) + 1) * p j) ≤ K / θ / p j := by
      intro v hv
      simp only [Fj, mem_filter] at hv
      have hbv : θ / K ≤ ((nb v ∩ W j).card : ℝ) := by rw [div_le_iff₀ hK0]; linarith
      have hq : 0 < θ / K * p j := by positivity
      calc 1 / ((((nb v ∩ W j).card : ℝ) + 1) * p j) ≤ 1 / (θ / K * p j) := by
            apply one_div_le_one_div_of_le hq
            have : θ / K ≤ ((nb v ∩ W j).card : ℝ) + 1 := by linarith
            exact mul_le_mul_of_nonneg_right this hpj.le
        _ = K / θ / p j := by field_simp
    have hsum : ∑ v ∈ Fj j, 1 / ((((nb v ∩ W j).card : ℝ) + 1) * p j)
        ≤ (Fj j).card * (K / θ / p j) := by
      have := sum_le_card_nsmul (Fj j) _ (K / θ / p j) hb
      rwa [nsmul_eq_mul] at this
    have hcount : ((Fj j).card : ℝ) * (θ / K) ≤ (W j).card * 2 ^ (j + 1) := by
      have h1 : ∀ v ∈ Fj j, θ / K ≤ ((nb v ∩ W j).card : ℝ) := by
        intro v hv
        simp only [Fj, mem_filter] at hv
        rw [div_le_iff₀ hK0]; linarith
      have := card_nsmul_le_sum (Fj j) (fun v => ((nb v ∩ W j).card : ℝ)) (θ / K) h1
      rw [nsmul_eq_mul] at this
      linarith [hdc j]
    have hc : ((Fj j).card : ℝ) * (K / θ / p j) ≤ (F.card + (W j).card) * K / θ := by
      have hF0' : (0 : ℝ) ≤ F.card := by positivity
      have hW0 : (0 : ℝ) ≤ (W j).card := by positivity
      rcases min_choice (1 : ℝ) κ with h | h
      · have h' : p j = 1 := h
        rw [h', div_one]
        have := hFjF j
        calc ((Fj j).card : ℝ) * (K / θ) ≤ F.card * (K / θ) := by gcongr
          _ ≤ (F.card + (W j).card) * K / θ := by
            rw [mul_div_assoc]; gcongr; linarith
      · have h' : p j = κ := h
        rw [h']
        have h2 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
        have e : ((Fj j).card : ℝ) * (K / θ / κ) = ((Fj j).card : ℝ) * (θ / K) / (2 ^ (j + 1))
            * (K / θ) := by
          rw [hκ]; field_simp
        rw [e]
        have h3 : ((Fj j).card : ℝ) * (θ / K) / (2 ^ (j + 1)) ≤ (W j).card := by
          rw [div_le_iff₀ h2]; exact hcount
        have hKθ : 0 < K / θ := by positivity
        calc ((Fj j).card : ℝ) * (θ / K) / (2 ^ (j + 1)) * (K / θ)
            ≤ (W j).card * (K / θ) := mul_le_mul_of_nonneg_right h3 hKθ.le
          _ ≤ (F.card + (W j).card) * (K / θ) := by gcongr; linarith
          _ = (F.card + (W j).card) * K / θ := by ring
    have := hWV j
    calc (1 / 2 ^ j : ℝ) * (p j * (W j).card)
          + ∑ v ∈ Fj j, 1 / ((((nb v ∩ W j).card : ℝ) + 1) * p j)
        ≤ 2 * K * (W j).card / θ + (F.card + (W j).card) * K / θ := by linarith
      _ ≤ K * (3 * Fintype.card V + F.card) / θ := by
        rw [← add_div, div_le_div_iff_of_pos_right hθ]
        nlinarith
  set M : ℝ := K * (3 * Fintype.card V + F.card) / θ with hM
  have hM0 : 0 ≤ M := by positivity
  have hclass : ∀ j ∈ range (J + 1), ∑ w ∈ R j, φ w + ∑ v ∈ Fj j, φ v ≤ 2 * M := by
    intro j hj
    have h1 : ∑ w ∈ R j, φ w ≤ (1 / 2 ^ j : ℝ) * (R j).card := by
      have := sum_le_card_nsmul (R j) φ (1 / 2 ^ j) (hR1 j)
      rw [nsmul_eq_mul] at this; linarith
    have h2 : ∑ v ∈ Fj j, φ v ≤ ∑ v ∈ Fj j, 2 / (1 + ((R j ∩ (nb v ∩ W j)).card : ℝ)) :=
      sum_le_sum (hFjb j hj)
    have h3 : ∑ v ∈ Fj j, 2 / (1 + ((R j ∩ (nb v ∩ W j)).card : ℝ))
        = 2 * ∑ v ∈ Fj j, 1 / (1 + ((R j ∩ (nb v ∩ W j)).card : ℝ)) := by
      rw [mul_sum]; apply sum_congr rfl; intro v _; ring
    have h4 : (0 : ℝ) ≤ (1 / 2 ^ j : ℝ) * (R j).card := by positivity
    have := hRb j
    have := hRHS j
    linarith
  have hF : ∑ v ∈ F, φ v ≤ ∑ v ∈ F0, φ v + ∑ j ∈ range (J + 1), ∑ v ∈ Fj j, φ v := by
    refine le_trans (sum_le_of_cover _ _ φ hφ0 hcover) ?_
    refine le_trans (sum_union_le' _ _ φ hφ0) ?_
    have := sum_biUnion_le' (range (J + 1)) Fj φ hφ0
    linarith
  have hF0s : ∑ v ∈ F0, φ v ≤ F.card * (K / θ) := by
    have := sum_le_card_nsmul F0 φ (K / θ) hF0b
    rw [nsmul_eq_mul] at this
    have hc : (F0.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card (filter_subset _ _)
    have : 0 ≤ K / θ := by positivity
    nlinarith
  have hsumc : ∑ j ∈ range (J + 1), ∑ w ∈ R j, φ w + ∑ j ∈ range (J + 1), ∑ v ∈ Fj j, φ v
      ≤ (J + 1) * (2 * M) := by
    rw [← sum_add_distrib]
    have := sum_le_card_nsmul (range (J + 1)) _ (2 * M) hclass
    rw [nsmul_eq_mul, card_range] at this
    push_cast at this
    linarith
  have hFM : F.card * (K / θ) ≤ M := by
    rw [hM, mul_div_assoc', div_le_div_iff_of_pos_right hθ]
    have : (0 : ℝ) ≤ Fintype.card V := by positivity
    nlinarith
  rw [hsplit]
  have hfinal : ∑ v ∈ U \ F, φ v + ∑ v ∈ F, φ v ≤ (2 * J + 3) * M := by nlinarith
  have hgoal : (2 * (J : ℝ) + 3) * M ≤ 2 * K ^ 2 * (3 * Fintype.card V + F.card) / θ := by
    rw [hM, hK]
    have h0 : 0 ≤ (3 * (Fintype.card V : ℝ) + F.card) / θ := by positivity
    have e1 : (2 * (J : ℝ) + 3) * ((J + 2) * (3 * Fintype.card V + F.card) / θ)
        = (2 * J + 3) * (J + 2) * ((3 * Fintype.card V + F.card) / θ) := by ring
    have e2 : 2 * ((J : ℝ) + 2) ^ 2 * (3 * Fintype.card V + F.card) / θ
        = 2 * (J + 2) ^ 2 * ((3 * Fintype.card V + F.card) / θ) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ h0
    nlinarith
  linarith

end P236

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_236657.main := by
  classical
  intro d hd
  refine ⟨2 * d + 10, ?_⟩
  intro C hC n hn t G hL hR hdeg hE
  have hdegv : ∀ v, ((G.neighborSet v).ncard : ℝ) = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
  have hcardV : Fintype.card (Fin (2 ^ n) ⊕ Fin (2 ^ n)) = 2 ^ (n + 1) := by
    simp [Fintype.card_sum, pow_succ]; ring
  have hsumdeg : (∑ v, (G.degree v : ℝ)) ≤ 2 ^ (n + 1) * (2 : ℝ) ^ t := by
    have := sum_le_card_nsmul (univ : Finset (Fin (2 ^ n) ⊕ Fin (2 ^ n))) (fun v => (G.degree v : ℝ))
      ((2 : ℝ) ^ t) (fun v _ => by rw [← hdegv]; exact hdeg v)
    rw [nsmul_eq_mul, card_univ, hcardV] at this
    push_cast at this
    exact this
  have hedge : (G.edgeSet.ncard : ℝ) * 2 = ∑ v, (G.degree v : ℝ) := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast (by rw [h]; ring : (∑ v, G.degree v) = G.edgeFinset.card * 2).symm
  have h2t : (0 : ℝ) < 2 ^ t := Real.rpow_pos_of_pos two_pos t
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h1 : n = 1 := by omega
    subst h1
    simp only [Nat.cast_one, Real.logb_one, mul_zero, sub_zero] at hE
    rw [Real.rpow_add two_pos, Real.rpow_one] at hE
    have : (2 : ℝ) ^ (1 + 1) = 4 := by norm_num
    rw [this] at hsumdeg
    linarith
  set L := Real.logb 2 (n : ℝ) with hLdef
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2r
  have h2L : (2 : ℝ) ^ L = n := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  set θ : ℝ := (2 : ℝ) ^ (t - d * L) with hθdef
  have hθ : 0 < θ := Real.rpow_pos_of_pos two_pos _
  set a : ℝ := (2 : ℝ) ^ (d * L) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by positivity)
  have hθa : θ * a = 2 ^ t := by
    rw [hθdef, ha, ← Real.rpow_add two_pos]; congr 1; ring
  have hJ : ∀ w, ((G.neighborFinset w).filter (fun u => θ ≤ (G.degree u : ℝ))).card
      < 2 ^ (n + 1 + 1) := by
    intro w
    have h1 := card_le_univ ((G.neighborFinset w).filter (fun u => θ ≤ (G.degree u : ℝ)))
    rw [hcardV] at h1
    have : 2 ^ (n + 1) < 2 ^ (n + 1 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨U, hU1, hU2⟩ := P236.core G θ hθ (n + 1) hJ
  set Fs := univ.filter (fun u => θ ≤ (G.degree u : ℝ)) with hFs
  have hFcard : (Fs.card : ℝ) * θ ≤ 2 ^ (n + 1) * (2 : ℝ) ^ t := by
    have h1 := card_nsmul_le_sum Fs (fun v => (G.degree v : ℝ)) θ
      (fun v hv => by simp only [Fs, mem_filter] at hv; exact hv.2)
    rw [nsmul_eq_mul] at h1
    have h2 : ∑ v ∈ Fs, (G.degree v : ℝ) ≤ ∑ v, (G.degree v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by positivity)
    linarith
  have hFa : (Fs.card : ℝ) ≤ 2 ^ (n + 1) * a := by
    have : (Fs.card : ℝ) * θ ≤ 2 ^ (n + 1) * a * θ := by
      calc (Fs.card : ℝ) * θ ≤ 2 ^ (n + 1) * (2 : ℝ) ^ t := hFcard
        _ = 2 ^ (n + 1) * a * θ := by rw [← hθa]; ring
    exact le_of_mul_le_mul_right this hθ
  refine ⟨(⊤ : G.Subgraph).induce (U : Set _), ?_, ?_⟩
  · intro v hv
    have := hU1 v (by rw [← hdegv]; exact hv)
    simpa using this
  · intro s hs
    set x : ℝ := (2 : ℝ) ^ (t - s) with hx
    have hx1 : 1 < x := Real.one_lt_rpow (by norm_num) (by linarith)
    have hset : {v | v ∈ ((⊤ : G.Subgraph).induce (U : Set _)).verts ∧
        (Set.ncard {w | ((⊤ : G.Subgraph).induce (U : Set _)).Adj v w} : ℝ) ≤ x}
        = ↑(U.filter (fun v => (((G.neighborFinset v) ∩ U).card : ℝ) ≤ x)) := by
      ext v
      simp only [Set.mem_ofPred_eq, coe_filter, SimpleGraph.Subgraph.induce_verts,
        mem_coe]
      constructor
      · rintro ⟨hv, h⟩
        refine ⟨hv, ?_⟩
        have e : {w | ((⊤ : G.Subgraph).induce (U : Set _)).Adj v w}
            = ↑((G.neighborFinset v) ∩ U) := by
          ext w; simp [hv, and_comm]
        rw [e, Set.ncard_coe_finset] at h
        exact h
      · rintro ⟨hv, h⟩
        refine ⟨hv, ?_⟩
        have e : {w | ((⊤ : G.Subgraph).induce (U : Set _)).Adj v w}
            = ↑((G.neighborFinset v) ∩ U) := by
          ext w; simp [hv, and_comm]
        rw [e, Set.ncard_coe_finset]
        exact h
    rw [hset, Set.ncard_coe_finset]
    have hc := P236.phi_count U (fun v => ((G.neighborFinset v) ∩ U).card) _ x hx1 hU2
    refine le_trans hc ?_
    have hms : (0 : ℝ) < 2 ^ (-s) := Real.rpow_pos_of_pos two_pos _
    have hxs : x = 2 ^ t * 2 ^ (-s) := by
      rw [hx, ← Real.rpow_add two_pos]; congr 1
    have hrhs : (2 : ℝ) ^ ((n : ℝ) - s + (2 * d + 10) * L)
        = 2 ^ n * 2 ^ (-s) * (a * a) * (n : ℝ) ^ 10 := by
      have e : (n : ℝ) - s + (2 * d + 10) * L = n + (-s) + d * L + d * L + L * (10 : ℕ) := by
        push_cast; ring
      rw [e, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
        Real.rpow_add two_pos, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), h2L, Real.rpow_natCast, ha]
      ring
    rw [hrhs]
    have hcv : ((Fintype.card (Fin (2 ^ n) ⊕ Fin (2 ^ n)) : ℕ) : ℝ) = 2 * 2 ^ n := by
      rw [hcardV]; push_cast; ring
    rw [hcv]
    have hpoly : 16 * ((n : ℝ) + 3) ^ 2 ≤ (n : ℝ) ^ 10 := by
      have h8 : (2 : ℝ) ^ 8 ≤ (n : ℝ) ^ 8 := by
        exact pow_le_pow_left₀ (by norm_num) hn2r 8
      have : ((n : ℝ) + 3) ^ 2 ≤ 7 * (n : ℝ) ^ 2 := by nlinarith
      have hn2' : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      calc 16 * ((n : ℝ) + 3) ^ 2 ≤ 16 * (7 * (n : ℝ) ^ 2) := by linarith
        _ ≤ (2 : ℝ) ^ 8 * (n : ℝ) ^ 2 := by nlinarith
        _ ≤ (n : ℝ) ^ 8 * (n : ℝ) ^ 2 := by gcongr
        _ = (n : ℝ) ^ 10 := by ring
    have hpn : (0 : ℝ) < 2 ^ n := by positivity
    have hFa' : (Fs.card : ℝ) ≤ 2 * 2 ^ n * a := by
      have := hFa; rw [pow_succ] at this; linarith
    have hq : x * (2 * (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * (3 * (2 * 2 ^ n) + Fs.card) / θ)
        = 2 ^ (-s) * a * (2 * ((n : ℝ) + 3) ^ 2 * (3 * (2 * 2 ^ n) + Fs.card)) := by
      rw [hxs, ← hθa]; push_cast; field_simp; ring
    rw [hq]
    have hsa : 0 < (2 : ℝ) ^ (-s) * a := by positivity
    have hinner : 2 * ((n : ℝ) + 3) ^ 2 * (3 * (2 * 2 ^ n) + Fs.card)
        ≤ 2 ^ n * a * (n : ℝ) ^ 10 := by
      have h3 : 3 * (2 * (2 : ℝ) ^ n) + Fs.card ≤ 8 * 2 ^ n * a := by nlinarith
      have hn3 : (0 : ℝ) ≤ 2 * ((n : ℝ) + 3) ^ 2 := by positivity
      calc 2 * ((n : ℝ) + 3) ^ 2 * (3 * (2 * 2 ^ n) + Fs.card)
          ≤ 2 * ((n : ℝ) + 3) ^ 2 * (8 * 2 ^ n * a) := mul_le_mul_of_nonneg_left h3 hn3
        _ = (16 * ((n : ℝ) + 3) ^ 2) * (2 ^ n * a) := by ring
        _ ≤ (n : ℝ) ^ 10 * (2 ^ n * a) := by
          apply mul_le_mul_of_nonneg_right hpoly; positivity
        _ = 2 ^ n * a * (n : ℝ) ^ 10 := by ring
    calc 2 ^ (-s) * a * (2 * ((n : ℝ) + 3) ^ 2 * (3 * (2 * 2 ^ n) + Fs.card))
        ≤ 2 ^ (-s) * a * (2 ^ n * a * (n : ℝ) ^ 10) := mul_le_mul_of_nonneg_left hinner hsa.le
      _ = 2 ^ n * 2 ^ (-s) * (a * a) * (n : ℝ) ^ 10 := by ring
