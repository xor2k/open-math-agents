import OMAStatements.S_mo_495085
import Mathlib

open Filter
open scoped Topology

namespace OMAH
open OMA.S_mo_495085

lemma mass_cons (x : ℝ) (v : List ℝ) : mass (x :: v) = x ^ 2 + mass v := by
  simp [mass]

lemma mass_nonneg (v : List ℝ) : 0 ≤ mass v := by
  induction v with
  | nil => simp [mass]
  | cons x v ih => rw [mass_cons]; positivity

lemma energy_lb (c : ℝ) (k : ℕ) (v : List ℝ) :
    -(2 + |c| * (k + v.length)) * mass v + (v.headD 0) ^ 2 ≤ energy c k v := by
  induction v generalizing k with
  | nil => simp [energy, mass]
  | cons x v ih =>
    have h := ih (k + 1)
    simp only [energy, mass_cons, List.headD_cons, List.length_cons]
    push_cast at h ⊢
    have hm := mass_nonneg v
    have hc : -(|c| * k) * x ^ 2 ≤ k * c * x ^ 2 := by
      have : -|c| ≤ c := neg_abs_le c
      have hk : (0 : ℝ) ≤ k * x ^ 2 := by positivity
      nlinarith
    have hx : 0 ≤ |c| * x ^ 2 := by positivity
    have hh : 0 ≤ |c| * (v.length) * x ^ 2 := by positivity
    nlinarith [sq_nonneg (x + v.headD 0)]

lemma nonempty (c : ℝ) (n : ℕ) : (RayleighValues c n).Nonempty := by
  refine ⟨_, List.replicate (n + 1) 1, by simp, ?_, rfl⟩
  simp [mass]; positivity

lemma bdd (c : ℝ) (n : ℕ) : BddBelow (RayleighValues c n) := by
  refine ⟨-(2 + |c| * (n + 1)), ?_⟩
  rintro q ⟨v, hl, hm, rfl⟩
  rw [le_div_iff₀ hm]
  have := energy_lb c 0 v
  rw [hl] at this
  push_cast at this
  nlinarith [sq_nonneg (v.headD 0)]

lemma smallest_le (c : ℝ) (n : ℕ) (v : List ℝ) (hl : v.length = n + 1) (hm : 0 < mass v) :
    smallest c n ≤ energy c 0 v / mass v :=
  csInf_le (bdd c n) ⟨v, hl, hm, rfl⟩

lemma energy_zeros (c : ℝ) (k m : ℕ) (v : List ℝ) :
    energy c k (List.replicate m 0 ++ v) = energy c (k + m) v := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, energy, ih]
    simp; ring_nf

lemma part1 (c : ℝ) (hc : c < 0) : Tendsto (smallest c) atTop atBot := by
  have h : ∀ n, smallest c n ≤ n * c := by
    intro n
    have := smallest_le c n (List.replicate n 0 ++ [1]) (by simp) (by simp [mass])
    rw [energy_zeros] at this
    simpa [energy, mass] using this
  refine tendsto_atBot_mono h ?_
  exact tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hc

def altL (s : ℝ) : ℕ → List ℝ
  | 0 => []
  | m + 1 => s :: altL (-s) m

lemma altL_len (s : ℝ) (m : ℕ) : (altL s m).length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [altL, ih]

lemma altL_mass (s : ℝ) (hs : s ^ 2 = 1) (m : ℕ) : mass (altL s m) = m := by
  induction m generalizing s with
  | zero => simp [altL, mass]
  | succ m ih =>
    rw [altL, mass_cons, ih (-s) (by rw [neg_sq]; exact hs), hs]; push_cast; ring

lemma altL_energy (s : ℝ) (hs : s ^ 2 = 1) (k m : ℕ) :
    energy 0 k (altL s (m + 1)) = -2 * m := by
  induction m generalizing s k with
  | zero => simp [altL, energy]
  | succ m ih =>
    rw [altL, energy, ih (-s) (by rw [neg_sq]; exact hs)]
    simp only [altL, List.headD_cons]
    push_cast
    nlinarith

lemma part2 : Tendsto (smallest 0) atTop (𝓝 (-2)) := by
  have lo : ∀ n, -2 ≤ smallest 0 n := by
    intro n
    refine le_csInf (nonempty 0 n) ?_
    rintro q ⟨v, hl, hm, rfl⟩
    rw [le_div_iff₀ hm]
    have := energy_lb 0 0 v
    simp at this
    nlinarith [sq_nonneg (v.headD 0)]
  have hi : ∀ n : ℕ, smallest 0 n ≤ -2 + 2 / ((n : ℝ) + 1) := by
    intro n
    have hm : mass (altL 1 (n + 1)) = n + 1 := by rw [altL_mass 1 (by norm_num)]; push_cast; ring
    have := smallest_le 0 n (altL 1 (n + 1)) (altL_len _ _) (by rw [hm]; positivity)
    rw [altL_energy 1 (by norm_num), hm] at this
    have hp : (0 : ℝ) < n + 1 := by positivity
    calc smallest 0 n ≤ -2 * n / (n + 1) := this
      _ = -2 + 2 / ((n : ℝ) + 1) := by field_simp; ring
  have ht : Tendsto (fun n : ℕ => -2 + 2 / ((n : ℝ) + 1)) atTop (𝓝 (-2)) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := this.const_add (-2)
    simp only [add_zero] at h2
    refine h2.congr fun n => ?_
    simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht lo hi

def lastD : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | _ :: y :: u => lastD (y :: u)

lemma lastD_sq (u : List ℝ) : lastD u ^ 2 ≤ mass u := by
  induction u with
  | nil => simp [lastD, mass]
  | cons x u ih =>
    cases u with
    | nil => simp [lastD, mass]
    | cons y u =>
      rw [lastD, mass_cons]; have := sq_nonneg x; linarith

lemma headD_sq (u : List ℝ) : u.headD 0 ^ 2 ≤ mass u := by
  cases u with
  | nil => simp [mass]
  | cons x u => rw [mass_cons, List.headD_cons]; have := mass_nonneg u; linarith

lemma mass_append (u w : List ℝ) : mass (u ++ w) = mass u + mass w := by
  simp [mass]

lemma energy_append (c : ℝ) (k : ℕ) (u w : List ℝ) :
    energy c k (u ++ w) = energy c k u + 2 * lastD u * w.headD 0 + energy c (k + u.length) w := by
  induction u generalizing k with
  | nil => simp [energy, lastD]
  | cons x u ih =>
    rw [List.cons_append, energy, energy, ih]
    cases u with
    | nil => simp [energy, lastD] <;> ring_nf
    | cons y u =>
      simp only [List.cons_append, List.headD_cons, lastD, List.length_cons]
      ring_nf

lemma tail_lb (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (w : List ℝ) :
    (k * c - 2) * mass w + w.headD 0 ^ 2 ≤ energy c k w := by
  induction w generalizing k with
  | nil => simp [energy, mass]
  | cons x w ih =>
    have h := ih (k + 1)
    simp only [energy, mass_cons, List.headD_cons]
    push_cast at h
    have hm := mass_nonneg w
    nlinarith [sq_nonneg (x + w.headD 0), mul_nonneg hc hm]

lemma anti (c : ℝ) : Antitone (smallest c) := by
  refine antitone_nat_of_succ_le fun n => ?_
  refine le_csInf (nonempty c n) ?_
  rintro q ⟨v, hl, hm, rfl⟩
  have := smallest_le c (n + 1) (v ++ [0]) (by simp [hl]) (by rw [mass_append]; have : mass [0] = 0 := (by simp [mass]); linarith)
  rw [energy_append, mass_append] at this
  simpa [energy, mass] using this

lemma le_zero (c : ℝ) (n : ℕ) : smallest c n ≤ 0 := by
  have := smallest_le c n ([1] ++ List.replicate n 0) (by simp; try ring) (by rw [mass_append]; simp [mass])
  have e : energy c 1 (List.replicate n 0) = 0 := by
    have := energy_zeros c 1 n []
    simpa [energy] using this
  rw [energy_append, mass_append] at this
  simp only [List.length_singleton, zero_add] at this
  rw [e] at this
  have h0 : (List.replicate n (0:ℝ)).headD 0 = 0 := by cases n <;> rfl
  rw [h0] at this
  simpa [energy, mass, lastD] using this

lemma key (c : ℝ) (hc : 0 < c) (n m : ℕ) (hn : 2 < (n + 1 : ℝ) * c) (hnm : n ≤ m) :
    smallest c n - ((n + 1 : ℝ) * c - 2)⁻¹ ≤ smallest c m := by
  set D := (n + 1 : ℝ) * c - 2 with hD
  have hDp : 0 < D := by linarith
  set l := smallest c n
  have hl0 := le_zero c n
  refine le_csInf (nonempty c m) ?_
  rintro q ⟨v, hlen, hm, rfl⟩
  rw [le_div_iff₀ hm]
  rw [← List.take_append_drop (n + 1) v] at hm ⊢
  set u := v.take (n + 1)
  set w := v.drop (n + 1)
  have hu : u.length = n + 1 := by simp [u, hlen]; omega
  rw [energy_append, mass_append] at *
  rw [hu]
  have hMu := mass_nonneg u
  have hMw := mass_nonneg w
  have hEu : l * mass u ≤ energy c 0 u := by
    rcases hMu.lt_or_eq with h | h
    · have := smallest_le c n u hu h
      rwa [le_div_iff₀ h] at this
    · rw [← h, mul_zero]
      have := energy_lb c 0 u
      rw [← h] at this
      nlinarith [sq_nonneg (u.headD 0)]
  have hEw := tail_lb c hc.le (0 + (n + 1)) w
  push_cast at hEw
  have ha := lastD_sq u
  have hh := headD_sq w
  have hDi : D * D⁻¹ = 1 := mul_inv_cancel₀ hDp.ne'
  have hDi0 : 0 < D⁻¹ := inv_pos.mpr hDp
  have cross : -(lastD u ^ 2 * D⁻¹ + D * w.headD 0 ^ 2) ≤ 2 * lastD u * w.headD 0 := by
    have := sq_nonneg (lastD u * D⁻¹ + w.headD 0)
    nlinarith [mul_nonneg hDi0.le (sq_nonneg (lastD u + D * w.headD 0))]
  have e1 : lastD u ^ 2 * D⁻¹ ≤ mass u * D⁻¹ := mul_le_mul_of_nonneg_right ha hDi0.le
  have e2 : D * w.headD 0 ^ 2 ≤ D * mass w := mul_le_mul_of_nonneg_left hh hDp.le
  have e3 : (l - D⁻¹) * mass w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hMw
  have hEw' : D * mass w + w.headD 0 ^ 2 ≤ energy c (0 + (n + 1)) w := by
    rw [hD]; push_cast; linarith
  nlinarith

lemma part3 (c : ℝ) (hc : 0 < c) : ∃ L : ℝ, Tendsto (smallest c) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 < (n + 1 : ℝ) * c →
        smallest c n - ((n + 1 : ℝ) * c - 2)⁻¹ ≤ L ∧ L ≤ smallest c n := by
  have lowAll : ∀ n : ℕ, 2 < (n + 1 : ℝ) * c → ∀ m, smallest c n - ((n + 1 : ℝ) * c - 2)⁻¹ ≤ smallest c m := by
    intro n hn m
    rcases le_total n m with h | h
    · exact key c hc n m hn h
    · have := anti c h
      have : 0 < ((n + 1 : ℝ) * c - 2)⁻¹ := inv_pos.mpr (by linarith)
      linarith
  obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / c)
  have hn0' : 2 < (n0 + 1 : ℝ) * c := by
    rw [div_lt_iff₀ hc] at hn0; nlinarith
  have hb : BddBelow (Set.range (smallest c)) := by
    refine ⟨smallest c n0 - ((n0 + 1 : ℝ) * c - 2)⁻¹, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact lowAll n0 hn0' m
  refine ⟨⨅ n, smallest c n, tendsto_atTop_ciInf (anti c) hb, fun n hn => ⟨?_, ciInf_le hb n⟩⟩
  exact le_ciInf (lowAll n hn)

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_495085.main :=
  ⟨OMAH.part1, OMAH.part2, OMAH.part3⟩
