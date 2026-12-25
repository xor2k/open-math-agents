import OMAReductions.R_mo_196319_R1_H4_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_196319_R1_H4_R1_H1

open Finset Metric
open scoped RealInnerProductSpace

private abbrev E9 := OMA.S_mo_196319.Space 9

private lemma continuous_sup_sq (F : Finset E9) (hF : F.Nonempty) :
    Continuous (fun p : E9 => F.sup' hF (fun x => ‖x - p‖ ^ 2)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF not_nonempty_empty
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · have heq : (fun p : E9 => (insert a s).sup' (insert_nonempty a s) (fun x => ‖x - p‖ ^ 2)) =
          fun p : E9 => max (‖a - p‖ ^ 2) (s.sup' hs (fun x => ‖x - p‖ ^ 2)) := by
        funext p
        exact Finset.sup'_insert hs (f := fun x => ‖x - p‖ ^ 2)
      rw [heq]
      exact ((continuous_const.sub continuous_id).norm.pow 2).max (ih hs)
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs_empty
      have heq : (fun p : E9 => (insert a (∅ : Finset E9)).sup' hF
          (fun x => ‖x - p‖ ^ 2)) = fun p : E9 => ‖a - p‖ ^ 2 := by
        funext p
        simp
      rw [heq]
      exact (continuous_const.sub continuous_id).norm.pow 2

/-- Minimal-support Carathéodory representation in `ℝ⁹`: any convex combination of a finite
nonempty set `A` can be written as a convex combination of a subset `B ⊆ A` with `B.card ≤ 10`. -/
private lemma caratheodory_E9 {A : Finset E9} {p : E9}
    (hrep : ∃ w : E9 → ℝ, (∀ x ∈ A, 0 ≤ w x) ∧ (∑ x ∈ A, w x = 1) ∧ (∑ x ∈ A, w x • x = p)) :
    ∃ B : Finset E9, B ⊆ A ∧ B.card ≤ 10 ∧
      ∃ w : E9 → ℝ, (∀ x ∈ B, 0 ≤ w x) ∧ (∑ x ∈ B, w x = 1) ∧ (∑ x ∈ B, w x • x = p) := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ B : Finset E9, B ⊆ A ∧ B.card = m ∧
      ∃ w : E9 → ℝ, (∀ x ∈ B, 0 ≤ w x) ∧ (∑ x ∈ B, w x = 1) ∧ (∑ x ∈ B, w x • x = p)
  have hex : ∃ m, P m := ⟨A.card, A, Subset.rfl, rfl, hrep⟩
  let m := Nat.find hex
  obtain ⟨B, hBA, hBcard, w, hw_nn, hw_sum, hw_pt⟩ := Nat.find_spec hex
  refine ⟨B, hBA, ?_, w, hw_nn, hw_sum, hw_pt⟩
  by_contra hm
  have hB11 : 11 ≤ B.card := by omega
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  -- Every weight on B must be strictly positive, else we can erase a zero-weight vertex.
  have hw_pos : ∀ x ∈ B, 0 < w x := by
    intro x hx
    rcases lt_or_eq_of_le (hw_nn x hx) with hlt | heq0
    · exact hlt
    · exfalso
      have hcard' : (B.erase x).card < m := by
        dsimp only [m]
        rw [← hBcard]
        exact Finset.card_erase_lt_of_mem hx
      have hP' : P (B.erase x).card := by
        refine ⟨B.erase x, (Finset.erase_subset x B).trans hBA, rfl, w,
          fun y hy => hw_nn y (Finset.mem_of_mem_erase hy), ?_, ?_⟩
        · have := Finset.add_sum_erase B w hx
          linarith
        · have := Finset.add_sum_erase B (fun y => w y • y) hx
          rw [← heq0, zero_smul, zero_add] at this
          exact this.trans hw_pt
      exact Nat.find_min hex hcard' hP'
  -- Pick x₀ ∈ B; the vectors {x - x₀ : x ∈ B.erase x₀} have card ≥ 10 > 9 = finrank ℝ E9,
  -- hence are linearly dependent.
  obtain ⟨x₀, hx₀⟩ := hBne
  let S : Finset E9 := B.erase x₀
  have hS_card : 10 ≤ S.card := by
    have := Finset.card_erase_add_one hx₀
    dsimp only [S]
    omega
  let v : S → E9 := fun x => x.1 - x₀
  have hnot_li : ¬ LinearIndependent ℝ v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have hfr : Module.finrank ℝ E9 = 9 := by simp [E9, OMA.S_mo_196319.Space]
    rw [Fintype.card_coe, hfr] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨g, hg_sum, i₀, hi₀⟩ := hnot_li
  -- Extend g to c : E9 → ℝ supported on B with ∑_{x ∈ B} c x = 0 and ∑_{x ∈ B} c x • x = 0.
  let c : E9 → ℝ := fun x =>
    if hx : x ∈ S then g ⟨x, hx⟩
    else if x = x₀ then -(∑ y : S, g y)
    else 0
  have hc_sum : ∑ x ∈ B, c x = 0 := by
    rw [← Finset.add_sum_erase B c hx₀]
    have hx0_not : x₀ ∉ S := Finset.notMem_erase x₀ B
    have hc0 : c x₀ = -(∑ y : S, g y) := by simp [c, hx0_not]
    have hcs : ∑ x ∈ S, c x = ∑ y : S, g y := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [c, y.2]
    change c x₀ + ∑ x ∈ S, c x = 0
    rw [hc0, hcs]
    ring
  have hc_pt : ∑ x ∈ B, c x • x = 0 := by
    rw [← Finset.add_sum_erase B (fun x => c x • x) hx₀]
    have hx0_not : x₀ ∉ S := Finset.notMem_erase x₀ B
    have hc0 : c x₀ = -(∑ y : S, g y) := by simp [c, hx0_not]
    have hcs : ∑ x ∈ S, c x • x = ∑ y : S, g y • y.1 := by
      rw [← Finset.sum_coe_sort S (fun x => c x • x)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [c, y.2]
    change c x₀ • x₀ + ∑ x ∈ S, c x • x = 0
    rw [hc0, hcs, neg_smul, Finset.sum_smul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
    have heq : (∑ y : S, (g y • y.1 - g y • x₀)) = ∑ y : S, g y • v y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [v, smul_sub]
    rw [heq, hg_sum]
  -- Some x ∈ B has c x > 0 (since c i₀ ≠ 0 and ∑_{x ∈ B} c x = 0).
  have hc_pos_exists : ∃ x ∈ B, 0 < c x := by
    by_contra! hall
    have hzero : ∀ x ∈ B, c x = 0 := by
      intro x hx
      have hle0 : ∑ y ∈ B, (-c y) = 0 := by
        rw [Finset.sum_neg_distrib, hc_sum, neg_zero]
      have hneg : -c x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y hy => neg_nonneg.mpr (hall y hy)).mp hle0 x hx
      linarith
    have hi0_mem : i₀.1 ∈ B := Finset.mem_of_mem_erase i₀.2
    have hci0 : c i₀.1 = g i₀ := by simp [c, i₀.2]
    exact hi₀ (hci0 ▸ hzero i₀.1 hi0_mem)
  let Bpos := B.filter (fun x => 0 < c x)
  have hBpos_ne : Bpos.Nonempty := by
    obtain ⟨x, hx, hcx⟩ := hc_pos_exists
    exact ⟨x, mem_filter.mpr ⟨hx, hcx⟩⟩
  obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
    Finset.exists_min_image Bpos (fun x => w x / c x) hBpos_ne
  have hx_min_B : x_min ∈ B := (mem_filter.mp hx_min_mem).1
  have hcx_min : 0 < c x_min := (mem_filter.mp hx_min_mem).2
  let t : ℝ := w x_min / c x_min
  have ht_pos : 0 < t := div_pos (hw_pos x_min hx_min_B) hcx_min
  let w' : E9 → ℝ := fun x => w x - t * c x
  have hw'_nn : ∀ x ∈ B, 0 ≤ w' x := by
    intro x hx
    dsimp only [w']
    by_cases hcx : 0 < c x
    · have hle := hx_min_le x (mem_filter.mpr ⟨hx, hcx⟩)
      have hmul := (le_div_iff₀ hcx).mp hle
      linarith
    · have hcx' : c x ≤ 0 := not_lt.mp hcx
      have h1 : t * c x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hcx'
      linarith [hw_nn x hx]
  have hw'_zero : w' x_min = 0 := by
    dsimp only [w', t]
    rw [div_mul_cancel₀ _ (ne_of_gt hcx_min), sub_self]
  have hw'_sum : ∑ x ∈ B, w' x = 1 := by
    simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hc_sum, mul_zero, sub_zero]
  have hw'_pt : ∑ x ∈ B, w' x • x = p := by
    have hterm : ∀ x ∈ B, w' x • x = w x • x - t • (c x • x) := by
      intro x _
      dsimp only [w']
      rw [sub_smul, mul_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hw_pt, hc_pt, smul_zero, sub_zero]
  have hcard' : (B.erase x_min).card < m := by
    dsimp only [m]
    rw [← hBcard]
    exact Finset.card_erase_lt_of_mem hx_min_B
  have hP' : P (B.erase x_min).card := by
    refine ⟨B.erase x_min, (Finset.erase_subset x_min B).trans hBA, rfl, w',
      fun y hy => hw'_nn y (Finset.mem_of_mem_erase hy), ?_, ?_⟩
    · have := Finset.add_sum_erase B w' hx_min_B
      linarith
    · have := Finset.add_sum_erase B (fun y => w' y • y) hx_min_B
      rw [hw'_zero, zero_smul, zero_add] at this
      exact this.symm ▸ hw'_pt
  exact Nat.find_min hex hcard' hP'

theorem main : OMA.R_mo_196319_R1_H4_R1.H1 := by
  classical
  intro F hF hdiam
  let f : E9 → ℝ := fun p => F.sup' hF (fun x => ‖x - p‖ ^ 2)
  have hf_cont : Continuous f := continuous_sup_sq F hF
  have ⟨x₀, hx₀⟩ := hF
  have hf_x0 : f x₀ ≤ 1 := by
    refine Finset.sup'_le hF _ fun y hy => ?_
    have hd : ‖y - x₀‖ ≤ 1 := by simpa [dist_eq_norm] using hdiam y hy x₀ hx₀
    nlinarith [norm_nonneg (y - x₀)]
  have hK_comp : IsCompact (closedBall x₀ 2) := isCompact_closedBall x₀ 2
  have hx0_K : x₀ ∈ closedBall x₀ 2 := mem_closedBall_self (by norm_num)
  obtain ⟨p, hpK, hp_min_K⟩ := hK_comp.exists_isMinOn ⟨x₀, hx0_K⟩ hf_cont.continuousOn
  have hp_min : ∀ q : E9, f p ≤ f q := by
    intro q
    by_cases hqK : q ∈ closedBall x₀ 2
    · exact hp_min_K hqK
    · have hq_gt : 2 < ‖q - x₀‖ := by
        have : ¬ dist q x₀ ≤ 2 := hqK
        rw [dist_eq_norm] at this
        linarith
      have hfp_le1 : f p ≤ 1 := le_trans (hp_min_K hx0_K) hf_x0
      have hfq_ge : ‖x₀ - q‖ ^ 2 ≤ f q := Finset.le_sup' (fun x => ‖x - q‖ ^ 2) hx₀
      have hsym : ‖x₀ - q‖ = ‖q - x₀‖ := norm_sub_rev x₀ q
      rw [hsym] at hfq_ge
      nlinarith
  -- Active set A of points in F attaining f p.
  let A : Finset E9 := F.filter (fun x => ‖x - p‖ ^ 2 = f p)
  have hA_ne : A.Nonempty := by
    obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hF (fun x => ‖x - p‖ ^ 2)
    exact ⟨x, mem_filter.mpr ⟨hx, hxeq.symm⟩⟩
  -- Compact convex hull of A as the continuous image of stdSimplex ℝ A.
  let eval : (A → ℝ) → E9 := fun w => ∑ x : A, w x • x.1
  have heval_cont : Continuous eval :=
    continuous_finsetSum _ fun x _ => (continuous_apply x).smul continuous_const
  let C : Set E9 := eval '' stdSimplex ℝ A
  have hC_comp : IsCompact C := (isCompact_stdSimplex ℝ A).image heval_cont
  have hC_conv : Convex ℝ C := (convex_stdSimplex ℝ A).linear_image
    { toFun := eval
      map_add' := fun w1 w2 => by
        simp only [eval, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [eval, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hA_sub_C : ∀ x ∈ A, x ∈ C := by
    intro x hx
    refine ⟨fun y => if y = ⟨x, hx⟩ then 1 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro y; dsimp only; split_ifs <;> norm_num
    · simp
    · simp [eval]
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hC_ne : C.Nonempty := ⟨a₀, hA_sub_C a₀ ha₀⟩
  -- Show p ∈ C by minimizing ‖q - p‖² on C.
  have hp_mem_C : p ∈ C := by
    obtain ⟨q₀, hq₀C, hq₀_min⟩ := hC_comp.exists_isMinOn hC_ne
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
    by_contra hpC
    have hq₀_ne : q₀ ≠ p := fun h => hpC (h ▸ hq₀C)
    let u : E9 := q₀ - p
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hq₀_ne
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    -- For every x ∈ A, ‖u‖² ≤ ⟪u, x - p⟫.
    have hproj : ∀ x ∈ A, ‖u‖ ^ 2 ≤ ⟪u, x - p⟫ := by
      intro x hx
      have hxC : x ∈ C := hA_sub_C x hx
      have hge0 : 0 ≤ ⟪u, x - q₀⟫ := by
        by_contra! hlt
        let d : E9 := x - q₀
        let t : ℝ := min 1 (-⟪u, d⟫ / (‖d‖ ^ 2 + 1))
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by positivity))
        have ht_le1 : t ≤ 1 := min_le_left _ _
        have hqt : (1 - t) • q₀ + t • x ∈ C := hC_conv hq₀C hxC (by linarith) ht_pos.le (by ring)
        have hmin := hq₀_min hqt
        have hdiff : ((1 - t) • q₀ + t • x) - p = u + t • d := by
          dsimp only [u, d]
          rw [sub_smul, one_smul, smul_sub]
          abel
        change ‖u‖ ^ 2 ≤ ‖((1 - t) • q₀ + t • x) - p‖ ^ 2 at hmin
        rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
          inner_smul_right, mul_pow] at hmin
        have ht_bound : t * (‖d‖ ^ 2 + 1) ≤ -⟪u, d⟫ := by
          have ht2 : t ≤ -⟪u, d⟫ / (‖d‖ ^ 2 + 1) := min_le_right _ _
          exact (le_div_iff₀ (by positivity)).mp ht2
        have hstrict : 2 * (t * ⟪u, d⟫) + t ^ 2 * ‖d‖ ^ 2 < 0 := by
          have h1 : t * ‖d‖ ^ 2 < -⟪u, d⟫ := by nlinarith
          nlinarith
        linarith
      have hsplit : x - p = u + (x - q₀) := by simp [u]
      rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
      linarith
    -- Pick ε > 0 small enough that moving p to p + ε • u strictly lowers f.
    let B_rem : Finset E9 := F.filter (fun y => ‖y - p‖ ^ 2 ≠ f p)
    have hrem_lt : ∀ y ∈ B_rem, ‖y - p‖ ^ 2 < f p := by
      intro y hy
      have hyF : y ∈ F := (mem_filter.mp hy).1
      have hyne : ‖y - p‖ ^ 2 ≠ f p := (mem_filter.mp hy).2
      exact lt_of_le_of_ne (Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hyF) hyne
    let gap : ℝ :=
      if hB : B_rem.Nonempty then (B_rem.inf' hB (fun y => f p - ‖y - p‖ ^ 2)) else 1
    have hgap_pos : 0 < gap := by
      dsimp only [gap]
      split_ifs with hB
      · rw [Finset.lt_inf'_iff]
        intro y hy
        linarith [hrem_lt y hy]
      · norm_num
    have hfp_nn : 0 ≤ f p := le_trans (sq_nonneg _) (Finset.le_sup' (fun x => ‖x - p‖ ^ 2) hx₀)
    let M : ℝ := 2 * (Real.sqrt (f p) + 1) * ‖u‖ + ‖u‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := min 1 (gap / (2 * M))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hgap_pos (by positivity))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_gap : ε * M < gap := by
      have hle : ε ≤ gap / (2 * M) := min_le_right _ _
      have hmul := (le_div_iff₀ (by positivity)).mp hle
      linarith
    have hstrict : f (p + ε • u) < f p := by
      dsimp only [f]
      rw [Finset.sup'_lt_iff]
      intro y hyF
      have hsub : y - (p + ε • u) = (y - p) - ε • u := by abel
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hε_pos.le,
        inner_smul_right, mul_pow]
      by_cases hyA : ‖y - p‖ ^ 2 = f p
      · have hproj_y : ‖u‖ ^ 2 ≤ ⟪u, y - p⟫ := hproj y (mem_filter.mpr ⟨hyF, hyA⟩)
        rw [real_inner_comm] at hproj_y
        dsimp only [f] at hyA
        have hεu : 0 < ε * ‖u‖ ^ 2 := mul_pos hε_pos hu_pos
        have hε_sq : ε ^ 2 ≤ ε := by nlinarith
        have h1 : ε * ‖u‖ ^ 2 ≤ ε * ⟪y - p, u⟫ := mul_le_mul_of_nonneg_left hproj_y hε_pos.le
        have h2 : ε ^ 2 * ‖u‖ ^ 2 ≤ ε * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hε_sq hu_pos.le
        linarith
      · have hyB : y ∈ B_rem := mem_filter.mpr ⟨hyF, hyA⟩
        have hgap_le : gap ≤ f p - ‖y - p‖ ^ 2 := by
          dsimp only [gap]
          rw [dif_pos ⟨y, hyB⟩]
          exact Finset.inf'_le (fun z => f p - ‖z - p‖ ^ 2) hyB
        have hynorm_sq : ‖y - p‖ ^ 2 ≤ f p := Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hyF
        have hynorm : ‖y - p‖ ≤ Real.sqrt (f p) := by
          have := Real.sqrt_le_sqrt hynorm_sq
          rwa [Real.sqrt_sq (norm_nonneg _)] at this
        have hcs : -⟪y - p, u⟫ ≤ ‖y - p‖ * ‖u‖ := by
          have h := abs_real_inner_le_norm (y - p) u
          linarith [neg_le_abs ⟪y - p, u⟫]
        have h2 : -2 * (ε * ⟪y - p, u⟫) + ε ^ 2 * ‖u‖ ^ 2 ≤ ε * M := by
          have hε_sq : ε ^ 2 ≤ ε := by nlinarith
          have h1 : 2 * ‖y - p‖ * ‖u‖ ≤ 2 * (Real.sqrt (f p) + 1) * ‖u‖ := by
            nlinarith [norm_nonneg u]
          have h3 : -2 * (ε * ⟪y - p, u⟫) ≤ ε * (2 * ‖y - p‖ * ‖u‖) := by nlinarith
          have h4 : ε ^ 2 * ‖u‖ ^ 2 ≤ ε * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
          dsimp only [M]
          nlinarith
        linarith
    exact not_lt_of_ge (hp_min (p + ε • u)) hstrict
  -- Extract a Carathéodory subset B ⊆ A with B.card ≤ 10 representing p.
  obtain ⟨w0, ⟨hw0_nn, hw0_sum⟩, hw0_pt⟩ := hp_mem_C
  have hrep : ∃ w : E9 → ℝ, (∀ x ∈ A, 0 ≤ w x) ∧ (∑ x ∈ A, w x = 1) ∧ (∑ x ∈ A, w x • x = p) := by
    refine ⟨fun x => if hx : x ∈ A then w0 ⟨x, hx⟩ else 0, ?_, ?_, ?_⟩
    · intro x hx; simp [hx, hw0_nn ⟨x, hx⟩]
    · rw [← Finset.sum_coe_sort A]
      simpa using hw0_sum
    · rw [← Finset.sum_coe_sort A (fun x => (if hx : x ∈ A then w0 ⟨x, hx⟩ else 0) • x)]
      simpa [eval] using hw0_pt
  obtain ⟨B, hBA, hB_le10, w, hw_nn, hw_sum, hw_pt⟩ := caratheodory_E9 hrep
  have hB_sub_F : B ⊆ F := hBA.trans (Finset.filter_subset _ F)
  -- Jung's algebraic identity: 2 * f p ≤ 1 - ∑ x ∈ B, w x ^ 2.
  have hshift_zero : ∑ x ∈ B, w x • (x - p) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_pt, hw_sum, one_smul,
      sub_self]
  have hnorm_zero : ‖∑ x ∈ B, w x • (x - p)‖ ^ 2 = 0 := by
    rw [hshift_zero, norm_zero, sq, mul_zero]
  have hexpand :
      2 * ‖∑ x ∈ B, w x • (x - p)‖ ^ 2 =
        2 * f p - ∑ x ∈ B, ∑ y ∈ B, w x * w y * ‖x - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hinner : ∀ x ∈ B, ∀ y ∈ B, 2 * ⟪x - p, y - p⟫ = 2 * f p - ‖x - y‖ ^ 2 := by
      intro x hx y hy
      have hxA : ‖x - p‖ ^ 2 = f p := (mem_filter.mp (hBA hx)).2
      have hyA : ‖y - p‖ ^ 2 = f p := (mem_filter.mp (hBA hy)).2
      have hsq := norm_sub_sq_real (x - p) (y - p)
      have hsub : (x - p) - (y - p) = x - y := by abel
      rw [hsub, hxA, hyA] at hsq
      linarith
    have h1 : 2 * ∑ x ∈ B, ⟪w x • (x - p), ∑ y ∈ B, w y • (y - p)⟫ =
        ∑ x ∈ B, ∑ y ∈ B, w x * w y * (2 * f p - ‖x - y‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      calc
        2 * (w x * (w y * ⟪x - p, y - p⟫)) = w x * w y * (2 * ⟪x - p, y - p⟫) := by ring
        _ = w x * w y * (2 * f p - ‖x - y‖ ^ 2) := by rw [hinner x hx y hy]
    rw [h1]
    have h2 : ∑ x ∈ B, ∑ y ∈ B, w x * w y * (2 * f p - ‖x - y‖ ^ 2) =
        (∑ x ∈ B, ∑ y ∈ B, w x * w y * (2 * f p)) -
          (∑ x ∈ B, ∑ y ∈ B, w x * w y * ‖x - y‖ ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h2]
    congr 1
    have h3 : ∑ x ∈ B, ∑ y ∈ B, w x * w y * (2 * f p) =
        (∑ x ∈ B, w x) * (∑ y ∈ B, w y) * (2 * f p) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h3, hw_sum, one_mul, one_mul]
  have hsum_dist_le : ∑ x ∈ B, ∑ y ∈ B, w x * w y * ‖x - y‖ ^ 2 ≤ 1 - ∑ x ∈ B, w x ^ 2 := by
    have hstep : ∀ x ∈ B, ∑ y ∈ B, w x * w y * ‖x - y‖ ^ 2 ≤
        ∑ y ∈ B, (if y = x then 0 else w x * w y) := by
      intro x hx
      refine Finset.sum_le_sum fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx
        simp
      · rw [if_neg hyx]
        have hd : ‖x - y‖ ≤ 1 := by
          simpa [dist_eq_norm] using hdiam x (hB_sub_F hx) y (hB_sub_F hy)
        have hsq : ‖x - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - y)]
        have hww : 0 ≤ w x * w y := mul_nonneg (hw_nn x hx) (hw_nn y hy)
        nlinarith
    have hsum1 : ∑ x ∈ B, ∑ y ∈ B, w x * w y * ‖x - y‖ ^ 2 ≤
        ∑ x ∈ B, ∑ y ∈ B, (if y = x then 0 else w x * w y) :=
      Finset.sum_le_sum hstep
    have hsum2 : ∑ x ∈ B, ∑ y ∈ B, (if y = x then 0 else w x * w y) = 1 - ∑ x ∈ B, w x ^ 2 := by
      have hrow : ∀ x ∈ B, ∑ y ∈ B, (if y = x then 0 else w x * w y) = w x * 1 - w x ^ 2 := by
        intro x hx
        have hsplit : ∑ y ∈ B, w x * w y =
            (∑ y ∈ B, (if y = x then 0 else w x * w y)) + w x ^ 2 := by
          rw [← Finset.add_sum_erase B (fun y => w x * w y) hx,
            ← Finset.add_sum_erase B (fun y => if y = x then 0 else w x * w y) hx]
          simp only [ite_true, zero_add]
          have hcongr : ∑ y ∈ B.erase x, (if y = x then 0 else w x * w y) =
              ∑ y ∈ B.erase x, w x * w y := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [if_neg (mem_erase.mp hy).1]
          rw [hcongr, sq, add_comm]
        rw [← Finset.mul_sum, hw_sum] at hsplit
        linarith
      rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib]
      simp [hw_sum]
    linarith
  have hcs : (1 : ℝ) ≤ (B.card : ℝ) * ∑ x ∈ B, w x ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := B) (f := w)
    rw [hw_sum, one_pow] at h
    exact h
  have hB_card_real : (B.card : ℝ) ≤ 10 := by exact_mod_cast hB_le10
  have hsum_sq_ge : (1 : ℝ) / 10 ≤ ∑ x ∈ B, w x ^ 2 := by
    have hnn : 0 ≤ ∑ x ∈ B, w x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg (w x)
    nlinarith
  have hfp_le : f p ≤ 9 / 20 := by
    linarith
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    exact le_trans (Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hx) hfp_le
  · intro x hx y hy hdist
    have hx_le : ‖x - p‖ ^ 2 ≤ 9 / 20 :=
      le_trans (Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hx) hfp_le
    have hy_le : ‖y - p‖ ^ 2 ≤ 9 / 20 :=
      le_trans (Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hy) hfp_le
    have hsq := norm_sub_sq_real (x - p) (y - p)
    have hsub : (x - p) - (y - p) = x - y := by abel
    have hxy : ‖x - y‖ = 1 := by simpa [dist_eq_norm] using hdist
    rw [hsub, hxy] at hsq
    linarith

end OMA.P_mo_196319_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1.H1 := OMA.P_mo_196319_R1_H4_R1_H1.main
