import OMAReductions.R_mo_295430_R1
import Mathlib

-- Credit: @GusEllerm

namespace P_mo_295430_R1_H3

open OMA.S_mo_295430
open MeasureTheory Set

private lemma zero_mem_words (n : ℕ) (hn : 2 ≤ n) (z : ℂ) :
    ∀ k : ℕ, (0 : ℂ) ∈ words n z k
  | 0 => rfl
  | k + 1 => ⟨0, zero_mem_words n hn z k, 0, by omega, by simp⟩

private lemma zero_mem_integers (n : ℕ) (hn : 2 ≤ n) (z : ℂ) :
    (0 : ℂ) ∈ integers n z :=
  Set.mem_iUnion.mpr ⟨0, zero_mem_words n hn z 0⟩

private lemma words_finite (n : ℕ) (z : ℂ) :
    ∀ k : ℕ, (words n z k).Finite
  | 0 => Set.finite_singleton 0
  | k + 1 => by
      have hsub : words n z (k + 1) ⊆
          (fun p : ℂ × Fin n => z * p.1 + (p.2.val : ℂ)) '' (words n z k ×ˢ Set.univ) := by
        intro x hx
        rcases hx with ⟨y, hy, d, hd, rfl⟩
        exact ⟨(y, ⟨d, hd⟩), ⟨hy, trivial⟩, rfl⟩
      exact (((words_finite n z k).prod Set.finite_univ).image _).subset hsub

private lemma integers_countable (n : ℕ) (z : ℂ) :
    (integers n z).Countable :=
  Set.countable_iUnion (fun k => (words_finite n z k).countable)

private lemma mem_integers_decomp {n : ℕ} (hn : 2 ≤ n) {z w : ℂ}
    (hw : w ∈ integers n z) :
    ∃ y ∈ integers n z, ∃ d : ℕ, d < n ∧ w = z * y + d := by
  rcases Set.mem_iUnion.mp hw with ⟨k, hk⟩
  cases k with
  | zero =>
      have hw0 : w = 0 := hk
      exact ⟨0, zero_mem_integers n hn z, 0, by omega, by simp [hw0]⟩
  | succ k =>
      rcases hk with ⟨y, hy, d, hd, rfl⟩
      exact ⟨y, Set.mem_iUnion.mpr ⟨k, hy⟩, d, hd, rfl⟩

private lemma mul_add_mem_integers {n : ℕ} {z y : ℂ}
    (hy : y ∈ integers n z) {d : ℕ} (hd : d < n) :
    z * y + d ∈ integers n z := by
  rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
  exact Set.mem_iUnion.mpr ⟨k + 1, ⟨y, hk, d, hd, rfl⟩⟩

private lemma volume_translate_tile (a : ℂ) (S : Set ℂ) :
    volume ((fun t => a + t) '' S) = volume S := by
  have heq : (fun t => a + t) '' S = (fun t => (-a) + t) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
    · intro hx
      exact ⟨-a + x, hx, by ring⟩
  rw [heq]
  exact measure_preimage_add volume (-a) S

private lemma neg_period_mem {n : ℕ} {z v : ℂ}
    (hc : Covers n z)
    (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hv : ∀ w ∈ integers n z, w + v ∈ integers n z) :
    ∀ w ∈ integers n z, w + (-v) ∈ integers n z := by
  intro a ha
  by_contra hnot
  have hsub : (fun t => a + t) '' tile n z ⊆
      ⋃ b ∈ integers n z,
        ((fun t => a + t) '' tile n z) ∩ ((fun t => (b + v) + t) '' tile n z) := by
    intro x hx
    obtain ⟨b, hb, hxt⟩ := hc (x - v)
    refine Set.mem_biUnion hb ⟨hx, ?_⟩
    refine ⟨x - v - b, hxt, ?_⟩
    ring
  have hnull : volume (⋃ b ∈ integers n z,
      ((fun t => a + t) '' tile n z) ∩ ((fun t => (b + v) + t) '' tile n z)) = 0 := by
    rw [measure_biUnion_null_iff (integers_countable n z)]
    intro b hb
    have hne : a ≠ b + v := by
      intro heq
      apply hnot
      have : a + -v = b := by linear_combination heq
      rwa [this]
    exact hdisj a ha (b + v) (hv b hb) hne
  have hzero : volume ((fun t => a + t) '' tile n z) = 0 :=
    measure_mono_null hsub hnull
  rw [volume_translate_tile] at hzero
  exact hvol.ne' hzero

private lemma finite_separated_inter_closedBall {S : Set ℂ} {δ R : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ ‖a - b‖) :
    (S ∩ Metric.closedBall (0 : ℂ) R).Finite := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hcov : Metric.closedBall (0 : ℂ) R ⊆
      ⋃ x ∈ Metric.closedBall (0 : ℂ) R, Metric.ball x (δ / 2) := by
    intro x hx
    exact Set.mem_biUnion hx (Metric.mem_ball_self (by linarith))
  obtain ⟨t, -, htfin, ht⟩ := hcomp.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hcov
  have hsub : S ∩ Metric.closedBall (0 : ℂ) R ⊆
      ⋃ x ∈ t, (S ∩ Metric.ball x (δ / 2)) := by
    intro y ⟨hyS, hyK⟩
    rcases Set.mem_iUnion₂.mp (ht hyK) with ⟨x, hxt, hyx⟩
    exact Set.mem_biUnion hxt ⟨hyS, hyx⟩
  refine (htfin.biUnion fun x _ => ?_).subset hsub
  refine Set.Subsingleton.finite ?_
  intro a ⟨haS, haB⟩ b ⟨hbS, hbB⟩
  by_contra hne
  have h1 : δ ≤ ‖a - b‖ := hsep a haS b hbS hne
  have h2 : dist a b < δ := by
    calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
      _ = dist a x + dist b x := by rw [dist_comm x b]
      _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp haB) (Metric.mem_ball.mp hbB)
      _ = δ := by ring
  rw [dist_eq_norm] at h2
  linarith

private noncomputable def coord (z v₀ w : ℂ) : ℝ × ℝ :=
  ((w / v₀).re - (w / v₀).im / z.im * z.re, (w / v₀).im / z.im)

private lemma coord_reconstruct {z v₀ : ℂ} (hz : z.im ≠ 0) (hv₀ : v₀ ≠ 0) (w : ℂ) :
    ((coord z v₀ w).1 : ℂ) * v₀ + ((coord z v₀ w).2 : ℂ) * (z * v₀) = w := by
  have h1 : ((coord z v₀ w).1 : ℂ) + ((coord z v₀ w).2 : ℂ) * z = w / v₀ := by
    apply Complex.ext
    · simp only [coord, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    · simp only [coord, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, zero_add]
      field_simp [hz]
  calc ((coord z v₀ w).1 : ℂ) * v₀ + ((coord z v₀ w).2 : ℂ) * (z * v₀)
      = (((coord z v₀ w).1 : ℂ) + ((coord z v₀ w).2 : ℂ) * z) * v₀ := by ring
    _ = (w / v₀) * v₀ := by rw [h1]
    _ = w := div_mul_cancel₀ w hv₀

private lemma coord_zero (z v₀ : ℂ) : coord z v₀ 0 = (0, 0) := by
  simp [coord]

private lemma coord_v₀ {z v₀ : ℂ} (hv₀ : v₀ ≠ 0) : coord z v₀ v₀ = (1, 0) := by
  simp [coord, div_self hv₀]

private lemma coord_zv₀ {z v₀ : ℂ} (hz : z.im ≠ 0) (hv₀ : v₀ ≠ 0) :
    coord z v₀ (z * v₀) = (0, 1) := by
  have hdiv : z * v₀ / v₀ = z := mul_div_cancel_right₀ z hv₀
  simp [coord, hdiv, div_self hz]

private lemma coord_add (z v₀ w₁ w₂ : ℂ) :
    coord z v₀ (w₁ + w₂) =
      ((coord z v₀ w₁).1 + (coord z v₀ w₂).1, (coord z v₀ w₁).2 + (coord z v₀ w₂).2) := by
  simp only [coord, add_div, Complex.add_re, Complex.add_im]
  exact Prod.ext (by ring) (by ring)

private lemma coord_sub (z v₀ w₁ w₂ : ℂ) :
    coord z v₀ (w₁ - w₂) =
      ((coord z v₀ w₁).1 - (coord z v₀ w₂).1, (coord z v₀ w₁).2 - (coord z v₀ w₂).2) := by
  simp only [coord, sub_div, Complex.sub_re, Complex.sub_im]
  exact Prod.ext (by ring) (by ring)

private lemma coord_zsmul (z v₀ : ℂ) (k : ℤ) (w : ℂ) :
    coord z v₀ ((k : ℂ) * w) = (k * (coord z v₀ w).1, k * (coord z v₀ w).2) := by
  have hdiv : (k : ℂ) * w / v₀ = ((k : ℝ) : ℂ) * (w / v₀) := by
    rw [mul_div_assoc]
    simp
  simp only [coord, hdiv, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact Prod.ext (by ring) (by ring)

private lemma norm_le_of_coord_unit {z v₀ w : ℂ} (hz : z.im ≠ 0) (hv₀ : v₀ ≠ 0)
    (h1l : 0 ≤ (coord z v₀ w).1) (h1u : (coord z v₀ w).1 ≤ 1)
    (h2l : 0 ≤ (coord z v₀ w).2) (h2u : (coord z v₀ w).2 ≤ 1) :
    ‖w‖ ≤ ‖v₀‖ + ‖z * v₀‖ := by
  rw [← coord_reconstruct hz hv₀ w]
  calc ‖((coord z v₀ w).1 : ℂ) * v₀ + ((coord z v₀ w).2 : ℂ) * (z * v₀)‖
      ≤ ‖((coord z v₀ w).1 : ℂ) * v₀‖ + ‖((coord z v₀ w).2 : ℂ) * (z * v₀)‖ :=
        norm_add_le _ _
    _ = |(coord z v₀ w).1| * ‖v₀‖ + |(coord z v₀ w).2| * ‖z * v₀‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = (coord z v₀ w).1 * ‖v₀‖ + (coord z v₀ w).2 * ‖z * v₀‖ := by
        rw [abs_of_nonneg h1l, abs_of_nonneg h2l]
    _ ≤ 1 * ‖v₀‖ + 1 * ‖z * v₀‖ := by
        gcongr
    _ = ‖v₀‖ + ‖z * v₀‖ := by ring

private lemma zsmul_mem_subgroup (P : AddSubgroup ℂ) {w : ℂ} (hw : w ∈ P) (k : ℤ) :
    (k : ℂ) * w ∈ P := by
  simpa [zsmul_eq_mul] using P.zsmul_mem hw k

end P_mo_295430_R1_H3

open OMA.S_mo_295430 MeasureTheory Set P_mo_295430_R1_H3 in
theorem OMA.solution : OMA.R_mo_295430_R1.H3 := by
  intro n z hn hznorm hc hzim hvol hdisj ⟨δ, hδ, hsep⟩ ⟨v₀, hv₀ne, hv₀per⟩
  -- Build the additive subgroup P of periods of `integers n z`.
  let Pset : Set ℂ := {v : ℂ | ∀ w ∈ integers n z, w + v ∈ integers n z}
  have hPzero : (0 : ℂ) ∈ Pset := fun w hw => by simpa using hw
  have hPadd : ∀ {a b : ℂ}, a ∈ Pset → b ∈ Pset → a + b ∈ Pset := fun {a _} ha hb w hw => by
    have := hb (w + a) (ha w hw)
    simpa [add_assoc] using this
  have hPneg : ∀ {a : ℂ}, a ∈ Pset → -a ∈ Pset := fun {_} ha =>
    neg_period_mem hc hvol hdisj ha
  let P : AddSubgroup ℂ :=
    { carrier := Pset
      zero_mem' := hPzero
      add_mem' := hPadd
      neg_mem' := hPneg }
  have hPsub : (P : Set ℂ) ⊆ integers n z := fun v hv => by
    have := hv 0 (zero_mem_integers n hn z)
    simpa using this
  have hPmulz : ∀ {v : ℂ}, v ∈ P → z * v ∈ P := fun {v} hv w hw => by
    obtain ⟨y, hy, d, hd, rfl⟩ := mem_integers_decomp hn hw
    have : z * y + (d : ℂ) + z * v = z * (y + v) + (d : ℂ) := by ring
    rw [this]
    exact mul_add_mem_integers (hv y hy) hd
  have hv₀P : v₀ ∈ P := hv₀per
  have hzv₀P : z * v₀ ∈ P := hPmulz hv₀P
  -- Bounded part of P is finite.
  let R : ℝ := ‖v₀‖ + ‖z * v₀‖
  let S : Set ℂ := (P : Set ℂ) ∩ Metric.closedBall (0 : ℂ) R
  have hSfin : S.Finite :=
    finite_separated_inter_closedBall hδ (fun a ha b hb hne => hsep a (hPsub ha) b (hPsub hb) hne)
  -- Step 1: Minimal positive first coordinate along the second-coordinate-zero line.
  let Aset : Set ℝ := {x : ℝ | 0 < x ∧ x ≤ 1 ∧ ∃ w ∈ P, coord z v₀ w = (x, 0)}
  have hAfin : Aset.Finite := by
    refine (hSfin.image (fun w => (coord z v₀ w).1)).subset ?_
    rintro x ⟨hxpos, hxle, w, hwP, hwc⟩
    refine ⟨w, ⟨hwP, ?_⟩, by simp [hwc]⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_coord_unit hzim hv₀ne
      (by rw [hwc]; linarith) (by rw [hwc]; exact hxle)
      (by rw [hwc]) (by rw [hwc]; norm_num)
  have hAne : hAfin.toFinset.Nonempty := by
    refine ⟨1, hAfin.mem_toFinset.mpr ⟨by norm_num, le_rfl, v₀, hv₀P, coord_v₀ hv₀ne⟩⟩
  let a : ℝ := hAfin.toFinset.min' hAne
  have ha_mem : a ∈ Aset := hAfin.mem_toFinset.mp (Finset.min'_mem _ hAne)
  obtain ⟨hapos, hale, u₁, hu₁P, hu₁c⟩ := ha_mem
  have ha_min : ∀ w ∈ P, (coord z v₀ w).2 = 0 → 0 < (coord z v₀ w).1 →
      a ≤ (coord z v₀ w).1 := by
    intro w hwP hw2 hw1
    by_contra hlt
    push Not at hlt
    have hmem : (coord z v₀ w).1 ∈ hAfin.toFinset :=
      hAfin.mem_toFinset.mpr ⟨hw1, le_trans hlt.le hale, w, hwP, Prod.ext rfl hw2⟩
    exact not_le_of_gt hlt (Finset.min'_le _ _ hmem)
  -- Step 2: Minimal positive second coordinate in P.
  let Bset : Set ℝ :=
    {y : ℝ | 0 < y ∧ y ≤ 1 ∧ ∃ w ∈ P, 0 ≤ (coord z v₀ w).1 ∧ (coord z v₀ w).1 < 1 ∧
      (coord z v₀ w).2 = y}
  have hBfin : Bset.Finite := by
    refine (hSfin.image (fun w => (coord z v₀ w).2)).subset ?_
    rintro y ⟨hypos, hyle, w, hwP, hw1l, hw1u, hw2⟩
    refine ⟨w, ⟨hwP, ?_⟩, hw2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_coord_unit hzim hv₀ne hw1l hw1u.le (by linarith) (by linarith)
  have hBne : hBfin.toFinset.Nonempty := by
    refine ⟨1, hBfin.mem_toFinset.mpr ⟨by norm_num, le_rfl, z * v₀, hzv₀P, ?_, ?_, ?_⟩⟩
    · simp [coord_zv₀ hzim hv₀ne]
    · simp [coord_zv₀ hzim hv₀ne]
    · simp [coord_zv₀ hzim hv₀ne]
  let b : ℝ := hBfin.toFinset.min' hBne
  have hb_mem : b ∈ Bset := hBfin.mem_toFinset.mp (Finset.min'_mem _ hBne)
  obtain ⟨hbpos, hble, u₂, hu₂P, -, -, hu₂c2⟩ := hb_mem
  have hb_min : ∀ w ∈ P, 0 < (coord z v₀ w).2 → b ≤ (coord z v₀ w).2 := by
    intro w hwP hw2
    by_contra hlt
    push Not at hlt
    let k : ℤ := ⌊(coord z v₀ w).1⌋
    let w' : ℂ := w - (k : ℂ) * v₀
    have hw'P : w' ∈ P := P.sub_mem hwP (zsmul_mem_subgroup P hv₀P k)
    have hw'c : coord z v₀ w' = ((coord z v₀ w).1 - k, (coord z v₀ w).2) := by
      simp [w', coord_sub, coord_zsmul, coord_v₀ hv₀ne]
    have hmem : (coord z v₀ w).2 ∈ hBfin.toFinset := by
      refine hBfin.mem_toFinset.mpr ⟨hw2, le_trans hlt.le hble, w', hw'P, ?_, ?_, ?_⟩
      · rw [hw'c]; dsimp; exact sub_nonneg.mpr (Int.floor_le _)
      · rw [hw'c]; dsimp; linarith [Int.lt_floor_add_one (coord z v₀ w).1]
      · rw [hw'c]
    exact not_le_of_gt hlt (Finset.min'_le _ _ hmem)
  -- Step 3: Every element of P is an integer linear combination of u₁ and u₂.
  have hbasis : ∀ w ∈ P, ∃ p q : ℤ, w = (p : ℂ) * u₁ + (q : ℂ) * u₂ := by
    intro w hwP
    let q : ℤ := ⌊(coord z v₀ w).2 / b⌋
    let w₁ : ℂ := w - (q : ℂ) * u₂
    have hw₁P : w₁ ∈ P := P.sub_mem hwP (zsmul_mem_subgroup P hu₂P q)
    have hw₁c2 : (coord z v₀ w₁).2 = (coord z v₀ w).2 - q * b := by
      simp [w₁, coord_sub, coord_zsmul, hu₂c2]
    have hw₁c2_ge : 0 ≤ (coord z v₀ w₁).2 := by
      rw [hw₁c2]
      have hfl : (q : ℝ) ≤ (coord z v₀ w).2 / b := Int.floor_le _
      have := (le_div_iff₀ hbpos).mp hfl
      linarith
    have hw₁c2_lt : (coord z v₀ w₁).2 < b := by
      rw [hw₁c2]
      have hfl : (coord z v₀ w).2 / b < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hbpos).mp hfl
      linarith
    have hw₁c2_eq : (coord z v₀ w₁).2 = 0 := by
      rcases lt_or_eq_of_le hw₁c2_ge with hpos | heq
      · exfalso
        exact not_le_of_gt hw₁c2_lt (hb_min w₁ hw₁P hpos)
      · exact heq.symm
    let p : ℤ := ⌊(coord z v₀ w₁).1 / a⌋
    let w₂ : ℂ := w₁ - (p : ℂ) * u₁
    have hw₂P : w₂ ∈ P := P.sub_mem hw₁P (zsmul_mem_subgroup P hu₁P p)
    have hw₂c1 : (coord z v₀ w₂).1 = (coord z v₀ w₁).1 - p * a := by
      simp [w₂, coord_sub, coord_zsmul, hu₁c]
    have hw₂c2 : (coord z v₀ w₂).2 = 0 := by
      simp [w₂, coord_sub, coord_zsmul, hu₁c, hw₁c2_eq]
    have hw₂c1_ge : 0 ≤ (coord z v₀ w₂).1 := by
      rw [hw₂c1]
      have hfl : (p : ℝ) ≤ (coord z v₀ w₁).1 / a := Int.floor_le _
      have := (le_div_iff₀ hapos).mp hfl
      linarith
    have hw₂c1_lt : (coord z v₀ w₂).1 < a := by
      rw [hw₂c1]
      have hfl : (coord z v₀ w₁).1 / a < (p : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hapos).mp hfl
      linarith
    have hw₂c1_eq : (coord z v₀ w₂).1 = 0 := by
      rcases lt_or_eq_of_le hw₂c1_ge with hpos | heq
      · exfalso
        exact not_le_of_gt hw₂c1_lt (ha_min w₂ hw₂P hw₂c2 hpos)
      · exact heq.symm
    have hw₂_zero : w₂ = 0 := by
      rw [← coord_reconstruct hzim hv₀ne w₂, hw₂c1_eq, hw₂c2]
      simp
    refine ⟨p, q, ?_⟩
    linear_combination hw₂_zero
  -- Step 4: Express z * u₁ and z * u₂ in the integer basis {u₁, u₂}.
  have hu₁ne : u₁ ≠ 0 := by
    intro h0
    rw [h0, coord_zero] at hu₁c
    have : (0 : ℝ) = a := congrArg Prod.fst hu₁c
    linarith
  obtain ⟨p, q, hzu₁⟩ := hbasis (z * u₁) (hPmulz hu₁P)
  obtain ⟨r, s, hzu₂⟩ := hbasis (z * u₂) (hPmulz hu₂P)
  have hchar : (z - (s : ℂ)) * (z - (p : ℂ)) = (q : ℂ) * (r : ℂ) := by
    apply mul_right_cancel₀ hu₁ne
    have h1 : (z - (p : ℂ)) * u₁ = (q : ℂ) * u₂ := by linear_combination hzu₁
    have h2 : (z - (s : ℂ)) * u₂ = (r : ℂ) * u₁ := by linear_combination hzu₂
    calc (z - (s : ℂ)) * (z - (p : ℂ)) * u₁
        = (z - (s : ℂ)) * ((z - (p : ℂ)) * u₁) := by ring
      _ = (z - (s : ℂ)) * ((q : ℂ) * u₂) := by rw [h1]
      _ = (q : ℂ) * ((z - (s : ℂ)) * u₂) := by ring
      _ = (q : ℂ) * ((r : ℂ) * u₁) := by rw [h2]
      _ = (q : ℂ) * (r : ℂ) * u₁ := by ring
  -- Compare imaginary parts of z^2 - (p+s)*z + (p*s - q*r) = 0 and z^2 - 2*Re(z)*z + ‖z‖^2 = 0.
  have hreal_id : z ^ 2 - ((2 * z.re : ℝ) : ℂ) * z + ((‖z‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hsq : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
      rw [← sq] at hsq ⊢
      linarith
    · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
      ring
  have hdiff : ((((p + s : ℤ) : ℝ) - 2 * z.re : ℝ) : ℂ) * z =
      ((((p * s - q * r : ℤ) : ℝ) - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at hreal_id ⊢
    linear_combination hreal_id - hchar
  have him_eq : (((p + s : ℤ) : ℝ) - 2 * z.re) * z.im = 0 := by
    have h := congrArg Complex.im hdiff
    rw [Complex.im_ofReal_mul, Complex.ofReal_im] at h
    exact h
  have hre : (2 : ℝ) * z.re = ((p + s : ℤ) : ℝ) := by
    have h0 : ((p + s : ℤ) : ℝ) - 2 * z.re = 0 := (mul_eq_zero.mp him_eq).resolve_right hzim
    linarith
  refine ⟨p + s, ?_⟩
  have hznormC : ((‖z‖ ^ 2 : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast hznorm
  have hreC : (((2 : ℝ) * z.re : ℝ) : ℂ) = ((p + s : ℤ) : ℂ) := by
    exact_mod_cast hre
  rw [hznormC, hreC] at hreal_id
  linear_combination hreal_id
