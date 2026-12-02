import OMAStatements.S_mo_284437
import Mathlib

namespace OMA.Aux284437
open OMA.S_mo_284437 Filter Topology

noncomputable def lg (x : ℝ) : ℝ := 1 + Real.log (1 + x)

noncomputable def Fd (p q : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then (min (p:ℝ) q + lg x) / (max (p:ℝ) q + lg x) else 0

lemma lg_ge {x : ℝ} (hx : 0 < x) : 1 ≤ lg x := by
  unfold lg
  have : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  linarith

lemma lg_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : lg x ≤ lg y := by
  unfold lg
  have := Real.log_le_log (by linarith) (by linarith : 1 + x ≤ 1 + y)
  linarith

lemma hmono {a b L L' : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hL : 0 < L) (hLL : L ≤ L') :
    (a + L) / (b + L) ≤ (a + L') / (b + L') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hLL)]

lemma hmono2 {p q L L' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hL : 0 < L) (hLL : L ≤ L') :
    (min p q + L) / (max p q + L) ≤ (min p q + L') / (max p q + L') :=
  hmono (le_min hp hq) (min_le_max) hL hLL

lemma tri0 {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    min u v / max u v * (min v w / max v w) ≤ min u w / max u w := by
  simp only [min_def, max_def]
  split_ifs <;> first
    | (exfalso; linarith)
    | (rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
       nlinarith [mul_pos hu hv, mul_pos hv hw, mul_pos hu hw, mul_pos (mul_pos hu hv) hw])
    | (rw [div_le_div_iff₀ (by positivity) (by positivity)]
       nlinarith [mul_pos hu hv, mul_pos hv hw, mul_pos hu hw, mul_pos (mul_pos hu hv) hw])

lemma tri1 {p q r L : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hL : 0 < L) :
    (min p q + L) / (max p q + L) * ((min q r + L) / (max q r + L)) ≤
      (min p r + L) / (max p r + L) := by
  have := tri0 (u := p + L) (v := q + L) (w := r + L) (by linarith) (by linarith) (by linarith)
  simpa [min_add_add_right, max_add_add_right] using this

lemma Fd_nonneg (p q : ℕ) (x : ℝ) : 0 ≤ Fd p q x := by
  unfold Fd
  split_ifs with h
  · have := lg_ge h
    have h1 : (0:ℝ) ≤ min (p:ℝ) q := le_min (by positivity) (by positivity)
    have h2 : min (p:ℝ) q ≤ max (p:ℝ) q := min_le_max
    positivity
  · exact le_rfl

lemma Fd_zero (p q : ℕ) : Fd p q 0 = 0 := by simp [Fd]

lemma Fd_self (p : ℕ) {x : ℝ} (hx : 0 < x) : Fd p p x = 1 := by
  have := lg_ge hx
  unfold Fd
  rw [if_pos hx, min_self, max_self, div_self]
  have : (0:ℝ) ≤ p := by positivity
  linarith

lemma Fd_comm (p q : ℕ) : Fd p q = Fd q p := by
  funext x; simp [Fd, min_comm, max_comm]

lemma Fd_mono (p q : ℕ) : Monotone (Fd p q) := by
  intro x y hxy
  unfold Fd
  by_cases hx : 0 < x
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    rw [if_pos hx, if_pos hy]
    exact hmono2 (by positivity) (by positivity) (by linarith [lg_ge hx]) (lg_mono hx hxy)
  · rw [if_neg hx]
    have := Fd_nonneg p q y
    unfold Fd at this; exact this

lemma Fd_cont (p q : ℕ) (x : ℝ) : ContinuousWithinAt (Fd p q) (Set.Iio x) x := by
  by_cases hx : 0 < x
  · have hc : ContinuousAt (fun y : ℝ => (min (p:ℝ) q + (1 + Real.log (1 + y))) /
        (max (p:ℝ) q + (1 + Real.log (1 + y)))) x := by
      have h1 : ContinuousAt (fun y : ℝ => 1 + Real.log (1 + y)) x :=
        continuousAt_const.add (Real.continuousAt_log (by linarith) |>.comp
          (continuousAt_const.add continuousAt_id))
      have h1' : 1 ≤ 1 + Real.log (1 + x) := by
        have := lg_ge hx; unfold lg at this; exact this
      apply ContinuousAt.div (continuousAt_const.add h1) (continuousAt_const.add h1)
      have h2 : (0:ℝ) ≤ max (p:ℝ) q := le_max_of_le_left (by positivity)
      intro h0
      simp only [Pi.add_apply] at h0
      linarith
    have hev : (fun y : ℝ => (min (p:ℝ) q + (1 + Real.log (1 + y))) /
        (max (p:ℝ) q + (1 + Real.log (1 + y)))) =ᶠ[𝓝 x] Fd p q := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [Fd, lg, Set.mem_Ioi.1 hy]
    exact (hc.congr hev).continuousWithinAt
  · apply (continuousWithinAt_const (b := (0:ℝ))).congr
    · intro y hy
      have : ¬ 0 < y := by have := Set.mem_Iio.1 hy; intro h; exact hx (by linarith)
      simp [Fd, this]
    · simp [Fd, hx]

lemma Fd_bot (p q : ℕ) : Tendsto (Fd p q) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot 0] with y hy
  simp [Fd, not_lt.2 hy]

lemma Fd_top (p q : ℕ) : Tendsto (Fd p q) atTop (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ => max (p:ℝ) q + lg y) atTop atTop := by
    apply tendsto_atTop_add_const_left
    unfold lg
    apply tendsto_atTop_add_const_left
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h2 : Tendsto (fun y : ℝ => (max (p:ℝ) q - min (p:ℝ) q) / (max (p:ℝ) q + lg y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h2
  rw [sub_zero] at h3
  apply h3.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  have := lg_ge hy
  have h2 : (0:ℝ) ≤ max (p:ℝ) q := le_max_of_le_left (by positivity)
  have h4 : max (p:ℝ) q + lg y ≠ 0 := by linarith
  simp only [Fd, if_pos hy]
  field_simp
  ring

lemma Fd_iff (p q : ℕ) : (∀ x : ℝ, 0 < x → Fd p q x = 1) ↔ p = q := by
  constructor
  · intro h
    by_contra hne
    have hne' : (p:ℝ) ≠ q := by exact_mod_cast hne
    have hlt : min (p:ℝ) q < max (p:ℝ) q := min_lt_max.2 hne'
    have := h 1 one_pos
    have hl := lg_ge (one_pos : (0:ℝ) < 1)
    have h2 : (0:ℝ) ≤ min (p:ℝ) q := le_min (by positivity) (by positivity)
    unfold Fd at this
    rw [if_pos one_pos, div_eq_one_iff_eq (by linarith)] at this
    linarith
  · rintro rfl x hx; exact Fd_self p hx

lemma Fd_tri (p q r : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Fd p q x * Fd q r y ≤ Fd p r (x + y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Fd_zero, Fd_nonneg]
  rcases hy.eq_or_lt with rfl | hy
  · simp [Fd_zero, Fd_nonneg]
  have hxy : 0 < x + y := by linarith
  have hL := lg_ge hxy
  have e1 : Fd p q x ≤ (min (p:ℝ) q + lg (x+y)) / (max (p:ℝ) q + lg (x+y)) := by
    unfold Fd; rw [if_pos hx]
    exact hmono2 (by positivity) (by positivity) (by linarith [lg_ge hx]) (lg_mono hx (by linarith))
  have e2 : Fd q r y ≤ (min (q:ℝ) r + lg (x+y)) / (max (q:ℝ) r + lg (x+y)) := by
    unfold Fd; rw [if_pos hy]
    exact hmono2 (by positivity) (by positivity) (by linarith [lg_ge hy]) (lg_mono hy (by linarith))
  have e3 := tri1 (p := (p:ℝ)) (q := q) (r := r) (L := lg (x+y)) (by positivity) (by positivity)
    (by positivity) (by linarith)
  have e4 : Fd p r (x+y) = (min (p:ℝ) r + lg (x+y)) / (max (p:ℝ) r + lg (x+y)) := by
    simp [Fd, hxy]
  rw [e4]
  exact (mul_le_mul e1 e2 (Fd_nonneg _ _ _) (by
    have := Fd_nonneg p q x; linarith)).trans e3

lemma Fd_gap {p q : ℕ} {ε lam : ℝ} (hε : 0 < ε) (h : 1 - lam < Fd p q ε) :
    max (p:ℝ) q - min (p:ℝ) q < lam * (max (p:ℝ) q + lg ε) := by
  have hl := lg_ge hε
  have h2 : (0:ℝ) ≤ max (p:ℝ) q := le_max_of_le_left (by positivity)
  unfold Fd at h
  rw [if_pos hε, lt_div_iff₀ (by linarith)] at h
  nlinarith

lemma Fd_contr (p q : ℕ) {x : ℝ} (hx : 0 < x) :
    Fd p q x ≤ Fd (p+1) (q+1) (1/2 * x) := by
  have hx2 : 0 < 1/2 * x := by positivity
  have hL := lg_ge hx
  have hL' := lg_ge hx2
  have hdiff : lg x - lg (1/2 * x) ≤ 1 := by
    unfold lg
    have h1 : Real.log (1 + x) ≤ Real.log (2 * (1 + 1/2 * x)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  have hab : min (p:ℝ) q ≤ max (p:ℝ) q := min_le_max
  have h0 : (0:ℝ) ≤ min (p:ℝ) q := le_min (by positivity) (by positivity)
  unfold Fd
  rw [if_pos hx, if_pos hx2]
  push_cast
  rw [min_add_add_right, max_add_add_right, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hdiff)]

lemma Fd_complete : IsComplete Fd := by
  intro u hu
  obtain ⟨M1, hM1⟩ := hu 1 one_pos (1/2) (by norm_num)
  have hl1 := lg_ge (one_pos : (0:ℝ) < 1)
  have hB : ∀ m ≥ M1, (u m : ℝ) < 2 * (u M1 : ℝ) + lg 1 := by
    intro m hm
    have := Fd_gap one_pos (hM1 M1 le_rfl m hm)
    have h0 : (0:ℝ) ≤ u M1 := by positivity
    have h0' : (0:ℝ) ≤ u m := by positivity
    rcases le_total (u M1 : ℝ) (u m) with h | h
    · rw [max_eq_right h, min_eq_left h] at this; linarith
    · linarith
  set B : ℝ := 2 * (u M1 : ℝ) + lg 1 with hBdef
  have hBpos : 0 < B := by
    have h0 : (0:ℝ) ≤ u M1 := by positivity
    linarith
  obtain ⟨M2, hM2⟩ := hu 1 one_pos (1 / (2 * (B + lg 1))) (by positivity)
  have hconst : ∀ n ≥ max M1 M2, u n = u (max M1 M2) := by
    intro n hn
    have hn1 : n ≥ M1 := le_trans (le_max_left _ _) hn
    have hn2 : n ≥ M2 := le_trans (le_max_right _ _) hn
    have hm1 : max M1 M2 ≥ M1 := le_max_left _ _
    have hm2 : max M1 M2 ≥ M2 := le_max_right _ _
    have := Fd_gap one_pos (hM2 n hn2 _ hm2)
    have b1 := hB n hn1
    have b2 := hB _ hm1
    have hmax : max (u n : ℝ) (u (max M1 M2)) ≤ B := max_le b1.le b2.le
    by_contra hne
    have hne' : (u n : ℝ) ≠ u (max M1 M2) := by exact_mod_cast hne
    have h1 : (1:ℝ) ≤ max (u n : ℝ) (u (max M1 M2)) - min (u n : ℝ) (u (max M1 M2)) := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : u n + 1 ≤ u (max M1 M2) := h
        have : (u n : ℝ) + 1 ≤ u (max M1 M2) := by exact_mod_cast this
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]; linarith
      · have : u (max M1 M2) + 1 ≤ u n := h
        have : (u (max M1 M2) : ℝ) + 1 ≤ u n := by exact_mod_cast this
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]; linarith
    have h3 : 1 / (2 * (B + lg 1)) * (max (u n : ℝ) (u (max M1 M2)) + lg 1) ≤
        1 / (2 * (B + lg 1)) * (B + lg 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 1 / (2 * (B + lg 1)) * (B + lg 1) = 1/2 := by
      field_simp
    linarith
  refine ⟨u (max M1 M2), fun ε hε lam hlam => ⟨max M1 M2, fun n hn => ?_⟩⟩
  rw [hconst n hn, Fd_self _ hε]
  linarith

end OMA.Aux284437

open OMA.S_mo_284437 OMA.Aux284437 in
theorem OMA.solution : type_of% @OMA.S_mo_284437.main := by
  refine ⟨ℕ, fun a b : ℝ => a * b, Fd, Nat.succ, ?_, ?_, ?_, Fd_complete, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩
      exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩
    · intro a _ b _; exact mul_comm _ _
    · rintro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ c ⟨hc0, hc1⟩ d ⟨hd0, hd1⟩ hac hbd
      exact mul_le_mul hac hbd hb0 hc0
    · intro a _ b _ c _; show a * (b * c) = a * b * c; ring
    · intro a _; exact mul_one _
  · exact (continuous_fst.mul continuous_snd).continuousOn
  · refine ⟨fun p q => ⟨Fd_mono p q, Fd_cont p q, Fd_bot p q, Fd_top p q⟩, Fd_zero, Fd_iff, Fd_comm, ?_⟩
    intro p q r x y hx hy
    exact Fd_tri p q r x y hx hy
  · exact ⟨1/2, by norm_num, by norm_num, fun p q x hx => Fd_contr p q hx⟩
  · intro p; exact Nat.succ_ne_self p
