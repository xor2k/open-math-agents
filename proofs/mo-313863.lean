import OMAStatements.S_mo_313863
import Mathlib

namespace OMA.P_mo_313863

open Filter Finset
open scoped BigOperators Topology
open OMA.S_mo_313863

/-- binomial weight -/
noncomputable def w (N : ℕ) (q : ℝ) (s : ℕ) : ℝ :=
  (Nat.choose N s : ℝ) * q ^ s * (1 - q) ^ (N - s)

lemma w_nonneg (N : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (s : ℕ) : 0 ≤ w N q s := by
  unfold w
  have : 0 ≤ 1 - q := by linarith
  positivity

/-- generating function of the binomial weights -/
lemma sum_w_pow (N : ℕ) (q x : ℝ) :
    ∑ s ∈ range (N + 1), w N q s * x ^ s = (q * x + (1 - q)) ^ N := by
  rw [add_pow]
  refine sum_congr rfl fun s _ => ?_
  unfold w
  rw [mul_pow]
  ring

lemma sum_w (N : ℕ) (q : ℝ) : ∑ s ∈ range (N + 1), w N q s = 1 := by
  have h := sum_w_pow N q 1
  simpa using h

/-- mean of the binomial weights -/
lemma sum_w_mul (N : ℕ) (q : ℝ) :
    ∑ s ∈ range (N + 1), w N q s * (s : ℝ) = N * q := by
  cases N with
  | zero => simp [w]
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have h : ∀ t ∈ range (n + 1), w (n + 1) q (t + 1) * ((t + 1 : ℕ) : ℝ)
        = ((n : ℝ) + 1) * q * w n q t := by
      intro t _
      unfold w
      have hc : ((n + 1).choose (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ)
          = ((n : ℝ) + 1) * (n.choose t : ℝ) := by
        have := Nat.add_one_mul_choose_eq n t
        have h2 : (((n + 1) * n.choose t : ℕ) : ℝ)
            = (((n + 1).choose (t + 1) * (t + 1) : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at h2
        push_cast
        linarith
      have he : n + 1 - (t + 1) = n - t := by omega
      rw [he, pow_succ]
      calc ((n + 1).choose (t + 1) : ℝ) * (q ^ t * q) * (1 - q) ^ (n - t) * ((t + 1 : ℕ) : ℝ)
          = (((n + 1).choose (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ)) * (q ^ t * q) * (1 - q) ^ (n - t) := by
            ring
        _ = ((n : ℝ) + 1) * q * ((n.choose t : ℝ) * q ^ t * (1 - q) ^ (n - t)) := by
            rw [hc]; ring
    rw [sum_congr rfl h, ← mul_sum, sum_w]
    push_cast
    ring

lemma hit_zero (N : ℕ) (p : ℝ) (r : ℕ) : hit N p 0 r = 1 - (1 - p) ^ r := rfl

lemma hit_succ (N : ℕ) (p : ℝ) (k r : ℕ) :
    hit N p (k + 1) r = ∑ s ∈ range (N + 1), w N (1 - (1 - p) ^ r) s * hit N p k s := rfl

lemma q_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (r : ℕ) :
    0 ≤ 1 - (1 - p) ^ r ∧ 1 - (1 - p) ^ r ≤ 1 := by
  have a : 0 ≤ 1 - p := by linarith
  have b : (1 - p) ^ r ≤ 1 := pow_le_one₀ a (by linarith)
  have c : 0 ≤ (1 - p) ^ r := pow_nonneg a r
  constructor <;> linarith

lemma q_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (r : ℕ) :
    1 - (1 - p) ^ r ≤ r * p := by
  have := one_add_mul_le_pow (a := -p) (by linarith) r
  have e : (1 : ℝ) + -p = 1 - p := by ring
  rw [e] at this
  linarith

lemma hit_nonneg (N : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∀ k r, 0 ≤ hit N p k r := by
  intro k
  induction k with
  | zero => intro r; rw [hit_zero]; exact (q_mem h0 h1 r).1
  | succ k ih =>
    intro r
    rw [hit_succ]
    exact sum_nonneg fun s _ =>
      mul_nonneg (w_nonneg N (q_mem h0 h1 r).1 (q_mem h0 h1 r).2 s) (ih s)

lemma hit_le_one (N : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∀ k r, hit N p k r ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro r; rw [hit_zero]; exact (q_mem h0 h1 r).2
  | succ k ih =>
    intro r
    rw [hit_succ]
    calc ∑ s ∈ range (N + 1), w N (1 - (1 - p) ^ r) s * hit N p k s
        ≤ ∑ s ∈ range (N + 1), w N (1 - (1 - p) ^ r) s := by
          refine sum_le_sum fun s _ => ?_
          have := w_nonneg N (q_mem h0 h1 r).1 (q_mem h0 h1 r).2 s
          nlinarith [ih s]
      _ = 1 := sum_w N _

/-- first moment bound -/
lemma hit_le (N : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∀ k r, hit N p k r ≤ r * ((N : ℝ) ^ k * p ^ (k + 1)) := by
  intro k
  induction k with
  | zero => intro r; rw [hit_zero]; simpa using q_le h0 h1 r
  | succ k ih =>
    intro r
    rw [hit_succ]
    have hc : 0 ≤ (N : ℝ) ^ k * p ^ (k + 1) := by positivity
    calc ∑ s ∈ range (N + 1), w N (1 - (1 - p) ^ r) s * hit N p k s
        ≤ ∑ s ∈ range (N + 1), w N (1 - (1 - p) ^ r) s * (s : ℝ) * ((N : ℝ) ^ k * p ^ (k + 1)) := by
          refine sum_le_sum fun s _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih s)
            (w_nonneg N (q_mem h0 h1 r).1 (q_mem h0 h1 r).2 s)
      _ = N * (1 - (1 - p) ^ r) * ((N : ℝ) ^ k * p ^ (k + 1)) := by
          rw [← sum_mul, sum_w_mul]
      _ ≤ N * (r * p) * ((N : ℝ) ^ k * p ^ (k + 1)) := by
          have := q_le h0 h1 r
          have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hN) hc
      _ = r * ((N : ℝ) ^ (k + 1) * p ^ (k + 1 + 1)) := by ring

lemma exp_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  have h2 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-t) := Real.exp_pos _
  have h5 : Real.exp (-t) * (1 + t) ≤ Real.exp (-t) * Real.exp t :=
    mul_le_mul_of_nonneg_left h2 h4.le
  rw [h3] at h5
  nlinarith

lemma exp_half' {t a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (h : a ≤ t) :
    a / 2 ≤ 1 - Real.exp (-t) := by
  have := exp_half h0 h1
  have h2 : Real.exp (-t) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- the key step: the generating function at exp (-l) is small -/
lemma key (N r : ℕ) {p l m u l' : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hml : m ≤ l) (hu : u = N * p / 4)
    (hl' : l' ≤ u * m) (hum : u ≤ N * m / 4) :
    ((1 - (1 - p) ^ r) * Real.exp (-l) + (1 - (1 - (1 - p) ^ r))) ^ N
      ≤ Real.exp (-u) + Real.exp (-(l' * r)) := by
  set q := 1 - (1 - p) ^ r with hq
  obtain ⟨hq0, hq1⟩ := q_mem h0 h1 r
  have hx : m / 2 ≤ 1 - Real.exp (-l) := exp_half' hm0 hm1 hml
  have hxpos : 0 < Real.exp (-l) := Real.exp_pos _
  have hx1 : Real.exp (-l) ≤ 1 := by
    have : Real.exp (-l) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using this
  have hpr : (1 - p) ^ r ≤ Real.exp (-(p * r)) := by
    have h2 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h3 : (1 - p) ^ r ≤ Real.exp (-p) ^ r := pow_le_pow_left₀ (by linarith) h2 r
    rw [← Real.exp_nat_mul] at h3
    have e : (r : ℝ) * -p = -(p * r) := by ring
    rw [e] at h3
    exact h3
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbase0 : 0 ≤ q * Real.exp (-l) + (1 - q) := by
    have := mul_nonneg hq0 hxpos.le
    linarith
  -- a = min (p r) 1
  have main : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a ≤ p * r →
      (q * Real.exp (-l) + (1 - q)) ^ N ≤ Real.exp (-(N * a * m / 4)) := by
    intro a ha0 ha1 har
    have hqa : a / 2 ≤ q := by
      have := exp_half' ha0 ha1 har
      rw [hq]; linarith
    have hb : q * Real.exp (-l) + (1 - q) ≤ Real.exp (-(a * m / 4)) := by
      have h5 : 1 - a * m / 4 ≤ Real.exp (-(a * m / 4)) := by
        linarith [Real.add_one_le_exp (-(a * m / 4))]
      have h6 : (a / 2) * (m / 2) ≤ q * (1 - Real.exp (-l)) :=
        mul_le_mul hqa hx (by linarith) hq0
      nlinarith
    have h7 := pow_le_pow_left₀ hbase0 hb N
    rw [← Real.exp_nat_mul] at h7
    have e : (N : ℝ) * -(a * m / 4) = -(N * a * m / 4) := by ring
    rw [e] at h7
    exact h7
  have hpu : 0 < Real.exp (-u) := Real.exp_pos _
  have hpl : 0 < Real.exp (-(l' * r)) := Real.exp_pos _
  rcases le_total (p * r) 1 with hc | hc
  · have h := main (p * r) (by positivity) hc le_rfl
    have h2 : Real.exp (-(N * (p * r) * m / 4)) ≤ Real.exp (-(l' * r)) := by
      apply Real.exp_le_exp.mpr
      have : l' * r ≤ u * m * r := mul_le_mul_of_nonneg_right hl' hr
      have e : N * (p * r) * m / 4 = u * m * r := by rw [hu]; ring
      linarith
    linarith
  · have h := main 1 (by norm_num) le_rfl hc
    have h2 : Real.exp (-(N * 1 * m / 4)) ≤ Real.exp (-u) := by
      apply Real.exp_le_exp.mpr
      linarith
    linarith

/-- the miss probability bound -/
lemma miss_le (N : ℕ) {p u : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hu : u = N * p / 4) (hu1 : 1 ≤ u) :
    ∀ k r, 1 - hit N p k r ≤ k * Real.exp (-u) + Real.exp (-(min (u ^ k * p) u * r)) := by
  intro k
  induction k with
  | zero =>
    intro r
    rw [hit_zero]
    have hmin : min (u ^ 0 * p) u = p := by
      rw [pow_zero, one_mul]; exact min_eq_left (by linarith)
    rw [hmin]
    have h2 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h3 : (1 - p) ^ r ≤ Real.exp (-p) ^ r := pow_le_pow_left₀ (by linarith) h2 r
    rw [← Real.exp_nat_mul] at h3
    have e : (r : ℝ) * -p = -(p * r) := by ring
    rw [e] at h3
    simp only [Nat.cast_zero, zero_mul, zero_add]
    linarith
  | succ k ih =>
    intro r
    set q := 1 - (1 - p) ^ r with hq
    obtain ⟨hq0, hq1⟩ := q_mem h0 h1 r
    set l := min (u ^ k * p) u with hl
    have hl0 : 0 ≤ l := le_min (by positivity) (by linarith)
    have hstep : 1 - hit N p (k + 1) r
        ≤ k * Real.exp (-u) + (q * Real.exp (-l) + (1 - q)) ^ N := by
      rw [hit_succ, ← sum_w_pow]
      have e1 : (1 : ℝ) - ∑ s ∈ range (N + 1), w N q s * hit N p k s
          = ∑ s ∈ range (N + 1), w N q s * (1 - hit N p k s) := by
        have e0 : ∑ s ∈ range (N + 1), w N q s * (1 - hit N p k s)
            = ∑ s ∈ range (N + 1), w N q s - ∑ s ∈ range (N + 1), w N q s * hit N p k s := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun s _ => by ring
        rw [e0, sum_w]
      have e2 : (k : ℝ) * Real.exp (-u) + ∑ s ∈ range (N + 1), w N q s * Real.exp (-l) ^ s
          = ∑ s ∈ range (N + 1), w N q s * (k * Real.exp (-u) + Real.exp (-l) ^ s) := by
        have e0 : ∑ s ∈ range (N + 1), w N q s * (k * Real.exp (-u) + Real.exp (-l) ^ s)
            = ∑ s ∈ range (N + 1), w N q s * (k * Real.exp (-u))
              + ∑ s ∈ range (N + 1), w N q s * Real.exp (-l) ^ s := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun s _ => by ring
        rw [e0, ← sum_mul, sum_w, one_mul]
      rw [e1, e2]
      refine sum_le_sum fun s _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (w_nonneg N hq0 hq1 s)
      have := ih s
      rw [← Real.exp_nat_mul]
      have e : (s : ℝ) * -l = -(l * s) := by ring
      rw [e]
      exact this
    have huk : 1 ≤ u ^ k := one_le_pow₀ hu1
    have hu0 : 0 ≤ u := by linarith
    have hN4 : u ≤ N / 4 := by
      rw [hu]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have hkey : (q * Real.exp (-l) + (1 - q)) ^ N
        ≤ Real.exp (-u) + Real.exp (-(min (u ^ (k + 1) * p) u * r)) := by
      rcases le_total (u ^ k * p) 1 with hc | hc
      · -- m = u^k p
        have hlm : l = u ^ k * p := min_eq_left (by linarith)
        refine key N r (m := u ^ k * p) h0 h1 (by positivity) hc hlm.ge hu ?_ ?_
        · calc min (u ^ (k + 1) * p) u ≤ u ^ (k + 1) * p := min_le_left _ _
            _ = u * (u ^ k * p) := by ring
        · have e : (N : ℝ) * (u ^ k * p) / 4 = u * u ^ k := by rw [hu]; ring
          rw [e]
          nlinarith
      · -- m = 1
        have hlm : 1 ≤ l := le_min hc hu1
        refine key N r (m := 1) h0 h1 (by norm_num) le_rfl hlm hu ?_ ?_
        · rw [mul_one]; exact min_le_right _ _
        · linarith
    push_cast
    linarith

/-- arithmetic of the threshold -/
lemma p0_pow (d N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) ^ (-((d : ℝ) / ((d : ℝ) + 1)))) ^ (d + 1) * (N : ℝ) ^ d = 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast, ← Real.rpow_add hN0]
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  have e : -((d : ℝ) / ((d : ℝ) + 1)) * ((d + 1 : ℕ) : ℝ) + (d : ℝ) = 0 := by
    push_cast
    field_simp
    ring
  rw [e, Real.rpow_zero]

lemma p0_ge (d N : ℕ) (hN : 1 ≤ N) :
    1 ≤ (N : ℝ) * (N : ℝ) ^ (-((d : ℝ) / ((d : ℝ) + 1))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1 : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-((d : ℝ) / ((d : ℝ) + 1))) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hd]; linarith
    linarith
  rw [Real.rpow_neg_one] at h1
  have h2 : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
  have := mul_le_mul_of_nonneg_left h1 hN0.le
  linarith

end OMA.P_mo_313863

open Filter Finset OMA.S_mo_313863 OMA.P_mo_313863 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_313863.main := by
  intro d p hp
  intro p₀
  have hp₀ : ∀ N : ℕ, 1 ≤ N → 0 < p₀ N := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    exact Real.rpow_pos_of_pos hN0 _
  -- N^d p^(d+1) = (p / p₀)^(d+1)
  have hratio : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ d * p N ^ (d + 1) = (p N / p₀ N) ^ (d + 1) := by
    intro N hN
    have h := p0_pow d N hN
    have hpos := hp₀ N hN
    have hne : p₀ N ^ (d + 1) ≠ 0 := (pow_pos hpos _).ne'
    rw [div_pow, eq_div_iff hne]
    have h' : p₀ N ^ (d + 1) * (N : ℝ) ^ d = 1 := h
    calc (N : ℝ) ^ d * p N ^ (d + 1) * p₀ N ^ (d + 1)
        = p N ^ (d + 1) * (p₀ N ^ (d + 1) * (N : ℝ) ^ d) := by ring
      _ = p N ^ (d + 1) := by rw [h', mul_one]
  constructor
  · intro h
    have h2 : Tendsto (fun N => (p N / p₀ N) ^ (d + 1)) atTop (𝓝 0) := by
      have := h.pow (d + 1)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · exact Eventually.of_forall fun N => hit_nonneg N (hp N).1 (hp N).2 d 1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have := hit_le N (hp N).1 (hp N).2 d 1
      rw [← hratio N hN]
      simpa using this
  · intro h
    have hbound : Tendsto (fun N => 1 - ((d : ℝ) + 1) * Real.exp (-(p N / p₀ N / 4)))
        atTop (𝓝 1) := by
      have h3 : Tendsto (fun N => p N / p₀ N / 4) atTop atTop :=
        h.atTop_div_const (by norm_num)
      have h4 : Tendsto (fun N => Real.exp (-(p N / p₀ N / 4))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp h3
      have h5 := (h4.const_mul ((d : ℝ) + 1)).const_sub 1
      simpa using h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, h.eventually_ge_atTop 4] with N hN h4
      obtain ⟨h0, h1⟩ := hp N
      set ρ := p N / p₀ N with hρ
      have hpos := hp₀ N hN
      have hpe : p N = ρ * p₀ N := by rw [hρ]; field_simp
      have hNp : ρ ≤ N * p N := by
        have h6 : 1 ≤ (N : ℝ) * p₀ N := p0_ge d N hN
        have h7 : (N : ℝ) * p N = ρ * (N * p₀ N) := by rw [hpe]; ring
        rw [h7]
        nlinarith
      set u := (N : ℝ) * p N / 4 with hu
      have hu1 : 1 ≤ u := by rw [hu]; linarith
      have hρu : ρ / 4 ≤ u := by rw [hu]; linarith
      have hm := miss_le N h0 h1 hu hu1 d 1
      -- u^d p = ρ^(d+1) / 4^d ≥ ρ / 4
      have hud : ρ / 4 ≤ u ^ d * p N := by
        have e : u ^ d * p N = (N : ℝ) ^ d * p N ^ (d + 1) / 4 ^ d := by
          rw [hu, div_pow, pow_succ, mul_pow]; ring
        rw [e, hratio N hN, pow_succ]
        have h8 : (1 : ℝ) ≤ (ρ / 4) ^ d := one_le_pow₀ (by linarith)
        have e2 : ρ ^ d * ρ / 4 ^ d = (ρ / 4) ^ d * ρ := by
          have e3 := div_pow ρ 4 d
          rw [e3]; ring
        rw [e2]
        nlinarith
      have hmin : ρ / 4 ≤ min (u ^ d * p N) u := le_min hud hρu
      rw [Nat.cast_one, mul_one] at hm
      have he1 : Real.exp (-(min (u ^ d * p N) u)) ≤ Real.exp (-(ρ / 4)) := by
        apply Real.exp_le_exp.mpr
        linarith
      have he2 : Real.exp (-u) ≤ Real.exp (-(ρ / 4)) := by
        apply Real.exp_le_exp.mpr
        linarith
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have he3 : (d : ℝ) * Real.exp (-u) ≤ d * Real.exp (-(ρ / 4)) :=
        mul_le_mul_of_nonneg_left he2 hd0
      show 1 - ((d : ℝ) + 1) * Real.exp (-(ρ / 4)) ≤ hit N (p N) d 1
      linarith
    · exact Eventually.of_forall fun N => hit_le_one N (hp N).1 (hp N).2 d 1
