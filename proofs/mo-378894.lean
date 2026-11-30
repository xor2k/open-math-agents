import OMAStatements.S_mo_378894
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OMA.S_mo_378894.Aux
open Finset Matrix

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma gram_ext {n k : ℕ} (u u' : Fin k → E n)
    (h : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (u' i) (u' j)) :
    ∃ f : E n →ₗᵢ[ℝ] E n, ∀ i, f (u i) = u' i := by
  classical
  let L : (Fin k → ℝ) →ₗ[ℝ] E n := Fintype.linearCombination ℝ u
  let L' : (Fin k → ℝ) →ₗ[ℝ] E n := Fintype.linearCombination ℝ u'
  have hin : ∀ α β, inner ℝ (L α) (L β) = inner ℝ (L' α) (L' β) := by
    intro α β
    simp only [L, L', Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, h]
  have hker : LinearMap.ker L ≤ LinearMap.ker L' := by
    intro α hα
    simp only [LinearMap.mem_ker] at hα ⊢
    have := hin α α
    rw [hα, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  let g : LinearMap.range L →ₗ[ℝ] E n :=
    ((LinearMap.ker L).liftQ L' hker).comp (L.quotKerEquivRange.symm : _ →ₗ[ℝ] _)
  have hg : ∀ α, g ⟨L α, LinearMap.mem_range_self L α⟩ = L' α := by
    intro α
    have : (L.quotKerEquivRange.symm ⟨L α, LinearMap.mem_range_self L α⟩) =
        Submodule.Quotient.mk α := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  have hiso : ∀ x y, inner ℝ (g x) (g y) = inner ℝ x y := by
    rintro ⟨x, ⟨α, rfl⟩⟩ ⟨y, ⟨β, rfl⟩⟩
    rw [hg, hg, Submodule.coe_inner]
    exact (hin α β).symm
  let G := g.isometryOfInner hiso
  refine ⟨G.extend, fun i => ?_⟩
  have hu : u i = L (Pi.single i 1) := by
    simp [L, Fintype.linearCombination_apply, Pi.single_apply]
  have hu' : u' i = L' (Pi.single i 1) := by
    simp [L', Fintype.linearCombination_apply, Pi.single_apply]
  have := G.extend_apply ⟨L (Pi.single i 1), LinearMap.mem_range_self L _⟩
  simp only at this
  rw [hu, this, hu']
  exact hg _


open WithLp in
lemma inner_tt {n : ℕ} (x y : Fin n → ℝ) :
    inner ℝ (toLp 2 x : E n) (toLp 2 y) = dotProduct x y := by
  rw [EuclideanSpace.inner_toLp_toLp]; simp [dotProduct_comm]

open WithLp in
lemma iso_mat {n : ℕ} (f : E n →ₗᵢ[ℝ] E n) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.transpose * Q = 1 ∧
      ∀ v : Fin n → ℝ, ∀ i, (f (toLp 2 v)).ofLp i = ∑ j, Q i j * v j := by
  classical
  refine ⟨Matrix.of fun i j => (f (toLp 2 (Pi.single j 1))).ofLp i, ?_, ?_⟩
  · ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have h1 := f.inner_map_map (toLp 2 (Pi.single j 1)) (toLp 2 (Pi.single k 1))
    rw [inner_tt, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [dotProduct, star_trivial] at h1
    rw [Matrix.one_apply]
    simp only [mul_comm] at h1
    rw [h1]
    simp [Pi.single_apply, eq_comm]
  · intro v i
    have : toLp 2 v = ∑ j, v j • (toLp 2 (Pi.single j (1:ℝ)) : E n) := by
      ext l; simp [Pi.single_apply]
    rw [this, map_sum]
    simp [mul_comm]


open WithLp in
lemma iso_mat' {n : ℕ} (f : E n →ₗᵢ[ℝ] E n) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.transpose * Q = 1 ∧
      ∀ v w : Fin n → ℝ, f (toLp 2 v) = toLp 2 w → Q *ᵥ v = w := by
  obtain ⟨Q, h1, h2⟩ := iso_mat f
  refine ⟨Q, h1, fun v w h => ?_⟩
  ext i
  have := h2 v i
  rw [h, ofLp_toLp] at this
  rw [this]; rfl

lemma row_of {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (h : Q.transpose * Q = 1)
    (v : Fin n → ℝ) (i : Fin n) (hv : Q *ᵥ v = Pi.single i 1) : Q i = v := by
  have : v = (Q.transpose * Q) *ᵥ v := by rw [h, one_mulVec]
  rw [this, ← mulVec_mulVec, hv]
  ext j
  simp [mulVec, dotProduct, Pi.single_apply]

open WithLp in
lemma part1 {m : ℕ} (c d : Frame (m+2)) (hcd : orthoPair c d) (a b : Frame (m+2)) :
    (∃ Q, Completion c d Q ∧ Q 0 = a ∧ Q 1 = b) ↔ orthoPair a b ∧ rowBlock c d a b := by
  classical
  constructor
  · rintro ⟨Q, ⟨hQ, hc, hd⟩, rfl, rfl⟩
    have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
    have hr : ∀ i j, dotProduct (Q i) (Q j) = if i = j then 1 else 0 := by
      intro i j
      have := congrFun (congrFun hQ' i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← this]; rfl
    refine ⟨⟨by simpa using hr 0 0, by simpa using hr 1 1, by simpa using hr 0 1⟩, ?_⟩
    exact ⟨hc 0, hd 0, hc 1, hd 1⟩
  · rintro ⟨⟨ha, hb, hab⟩, h00, h01, h10, h11⟩
    obtain ⟨hc, hd, hcd'⟩ := hcd
    let e0 : Frame (m+2) := Pi.single 0 1
    let e1 : Frame (m+2) := Pi.single 1 1
    let U : Fin 4 → Frame (m+2) := ![e0, e1, a, b]
    let U' : Fin 4 → Frame (m+2) := ![c, d, e0, e1]
    let u : Fin 4 → E (m+2) := fun i => toLp 2 (U i)
    let u' : Fin 4 → E (m+2) := fun i => toLp 2 (U' i)
    have hg : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (u' i) (u' j) := by
      intro i j
      simp only [u, u', inner_tt]
      fin_cases i <;> fin_cases j <;>
        simp [U, U', e0, e1, dotProduct_comm, *]
    obtain ⟨f, hf⟩ := gram_ext u u' hg
    obtain ⟨Q, hQ, hQv⟩ := iso_mat' f
    have hcol : ∀ (j : Fin (m+2)) (w : Frame (m+2)), f (toLp 2 (Pi.single j 1)) = toLp 2 w →
        ∀ i, Q i j = w i := by
      intro j w hw i
      have := congrFun (hQv _ _ hw) i
      rw [← this]; simp [mulVec, dotProduct, Pi.single_apply]
    refine ⟨Q, ⟨hQ, hcol 0 c (hf 0), hcol 1 d (hf 1)⟩, ?_, ?_⟩
    · exact row_of Q hQ a 0 (hQv _ _ (hf 2))
    · exact row_of Q hQ b 1 (hQv _ _ (hf 3))


open WithLp in
lemma exists_completion {m : ℕ} (c d : Frame (m+2)) (hcd : orthoPair c d) :
    ∃ Q, Completion c d Q := by
  classical
  obtain ⟨hc, hd, hcd'⟩ := hcd
  let U : Fin 2 → Frame (m+2) := ![Pi.single 0 1, Pi.single 1 1]
  let U' : Fin 2 → Frame (m+2) := ![c, d]
  have hg : ∀ i j, inner ℝ ((fun i => (toLp 2 (U i) : E (m+2))) i) ((fun i => toLp 2 (U i)) j) =
      inner ℝ ((fun i => (toLp 2 (U' i) : E (m+2))) i) ((fun i => toLp 2 (U' i)) j) := by
    intro i j
    simp only [inner_tt]
    fin_cases i <;> fin_cases j <;> simp [U, U', dotProduct_comm, *]
  obtain ⟨f, hf⟩ := gram_ext _ _ hg
  obtain ⟨Q, hQ, hQv⟩ := iso_mat' f
  have hcol : ∀ (j : Fin (m+2)) (w : Frame (m+2)), f (toLp 2 (Pi.single j 1)) = toLp 2 w →
      ∀ i, Q i j = w i := by
    intro j w hw i
    have := congrFun (hQv _ _ hw) i
    rw [← this]; simp [mulVec, dotProduct, Pi.single_apply]
  exact ⟨Q, hQ, hcol 0 c (hf 0), hcol 1 d (hf 1)⟩

lemma breaks_mem {n : ℕ} (v w : Frame n) (y : ℝ) (hy : y ∈ breaks v w) : 0 ≤ y ∧ y ≤ 1 := by
  classical
  simp only [breaks, Finset.mem_insert, Finset.mem_filter] at hy
  rcases hy with rfl | rfl | ⟨_, h⟩
  · norm_num
  · norm_num
  · exact h

lemma term_aff (p q L R z : ℝ) (hL : L ≤ z) (hR : z ≤ R) (hpq : 0 ≤ p * q) :
    |(R - z) * p + (z - L) * q| = (R - z) * |p| + (z - L) * |q| := by
  rcases le_total 0 p with hp | hp
  · rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg]; positivity
    · have : p = 0 ∨ q = 0 := by
        by_contra h; push Not at h
        have : 0 < p := lt_of_le_of_ne hp (Ne.symm h.1)
        have : q < 0 := lt_of_le_of_ne hq h.2
        nlinarith
      rcases this with rfl | rfl <;> simp [abs_mul, abs_of_nonneg (sub_nonneg.2 hL),
        abs_of_nonneg (sub_nonneg.2 hR)]
  · rcases le_total 0 q with hq | hq
    · have : p = 0 ∨ q = 0 := by
        by_contra h; push Not at h
        have : p < 0 := lt_of_le_of_ne hp h.1
        have : 0 < q := lt_of_le_of_ne hq (Ne.symm h.2)
        nlinarith
      rcases this with rfl | rfl <;> simp [abs_mul, abs_of_nonneg (sub_nonneg.2 hL),
        abs_of_nonneg (sub_nonneg.2 hR)]
    · rw [abs_of_nonpos hp, abs_of_nonpos hq, abs_of_nonpos]
      · ring
      · nlinarith

lemma strip_min {n : ℕ} (v w : Frame n) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ y ∈ breaks v w, strip v w y ≤ strip v w z := by
  classical
  set B := breaks v w
  have h0 : (0:ℝ) ∈ B := by simp [B, breaks]
  have h1 : (1:ℝ) ∈ B := by simp [B, breaks]
  have hne1 : (B.filter (· ≤ z)).Nonempty := ⟨0, by simp [h0, hz0]⟩
  have hne2 : (B.filter (z ≤ ·)).Nonempty := ⟨1, by simp [h1, hz1]⟩
  set L := (B.filter (· ≤ z)).max' hne1
  set R := (B.filter (z ≤ ·)).min' hne2
  have hLm := Finset.max'_mem _ hne1
  have hRm := Finset.min'_mem _ hne2
  simp only [Finset.mem_filter] at hLm hRm
  have hLz : L ≤ z := hLm.2
  have hzR : z ≤ R := hRm.2
  have hmid : ∀ y ∈ B, y ≤ L ∨ R ≤ y := by
    intro y hy
    rcases le_total y z with h | h
    · left; exact Finset.le_max' _ y (by simp [hy, h])
    · right; exact Finset.min'_le _ y (by simp [hy, h])
  rcases eq_or_lt_of_le (hLz.trans hzR) with hLR | hLR
  · refine ⟨L, hLm.1, le_of_eq ?_⟩
    have : L = z := le_antisymm hLz (hLR ▸ hzR)
    rw [this]
  have hL0 := (breaks_mem v w L hLm.1).1
  have hR1 := (breaks_mem v w R hRm.1).2
  have key : ∀ i, (R - L) * |v i * z + w i| =
      (R - z) * |v i * L + w i| + (z - L) * |v i * R + w i| := by
    intro i
    have hpq : 0 ≤ (v i * L + w i) * (v i * R + w i) := by
      by_contra hneg
      push Not at hneg
      have hv : v i ≠ 0 := by
        intro hv; rw [hv] at hneg; nlinarith [sq_nonneg (w i)]
      set r := -w i / v i
      have hr : w i = - v i * r := by simp only [r]; field_simp
      rw [hr] at hneg
      have hneg' : v i ^ 2 * ((L - r) * (R - r)) < 0 := by nlinarith
      have hvv : 0 < v i ^ 2 := by positivity
      have hLRr : (L - r) * (R - r) < 0 := by
        by_contra h; push Not at h; nlinarith
      have hLr : L < r := by
        by_contra h; push Not at h; nlinarith
      have hrR : r < R := by
        by_contra h; push Not at h; nlinarith
      have hrB : r ∈ B := by
        simp only [B, breaks, Finset.mem_insert, Finset.mem_filter, Finset.mem_image,
          Finset.mem_univ, true_and]
        right; right
        exact ⟨⟨i, rfl⟩, by linarith, by linarith⟩
      rcases hmid r hrB with h | h <;> linarith
    have := term_aff (v i * L + w i) (v i * R + w i) L R z hLz hzR hpq
    rw [← this, ← abs_of_pos (sub_pos.2 hLR), ← abs_mul]
    congr 1; ring
  have hsum : (R - L) * strip v w z = (R - z) * strip v w L + (z - L) * strip v w R := by
    simp only [strip, Finset.mul_sum, key, Finset.sum_add_distrib]
  rcases le_total (strip v w L) (strip v w R) with h | h
  · refine ⟨L, hLm.1, ?_⟩
    have : (R - L) * strip v w L ≤ (R - L) * strip v w z := by
      rw [hsum]; nlinarith
    exact le_of_mul_le_mul_left this (sub_pos.2 hLR)
  · refine ⟨R, hRm.1, ?_⟩
    have : (R - L) * strip v w R ≤ (R - L) * strip v w z := by
      rw [hsum]; nlinarith
    exact le_of_mul_le_mul_left this (sub_pos.2 hLR)


def ballP {n : ℕ} (a b : Frame n) (c : ℝ) : Prop :=
  ∀ s ∈ ({(-1:ℝ),1} : Finset ℝ), ∀ z : ℝ, 0 ≤ z → z ≤ 1 → c ≤ planeSum a b z (s*(1-z))

lemma strip_eq {n : ℕ} (a b : Frame n) (s z : ℝ) :
    strip (fun i => a i - s*b i) (fun i => s*b i) z = planeSum a b z (s*(1-z)) := by
  unfold strip planeSum
  congr 1; ext i; congr 1; ring

lemma ff_iff {n : ℕ} (a b : Frame n) (c : ℝ) : finiteFloor a b c ↔ ballP a b c := by
  constructor
  · intro h s hs z hz0 hz1
    obtain ⟨y, hy, hle⟩ := strip_min (fun i => a i - s*b i) (fun i => s*b i) z hz0 hz1
    have := h s hs y hy
    rw [← strip_eq]; linarith
  · intro h s hs z hz
    obtain ⟨h0, h1⟩ := breaks_mem _ _ z hz
    rw [strip_eq]; exact h s hs z h0 h1

lemma ps_smul {n : ℕ} (a b : Frame n) (N x y : ℝ) :
    planeSum a b (N*x) (N*y) = |N| * planeSum a b x y := by
  unfold planeSum
  rw [Finset.mul_sum]; congr 1; ext i
  rw [← abs_mul]; congr 1; ring

lemma ps_nonneg {n : ℕ} (a b : Frame n) (x y : ℝ) : 0 ≤ planeSum a b x y :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma norm_iff {n : ℕ} (a b : Frame n) (t : ℝ) (ht : 0 < t) :
    normAtMost a b t ↔ ballP a b t⁻¹ := by
  constructor
  · intro h s hs z hz0 hz1
    have hs' : |s| = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> norm_num
    have := h z (s*(1-z))
    rw [abs_mul, hs', abs_of_nonneg hz0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - z)] at this
    rw [inv_le_iff_one_le_mul₀' ht]; linarith
  · intro h x y
    set N := |x| + |y|
    rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ N) with hN | hN
    · rw [← hN]; exact mul_nonneg ht.le (ps_nonneg _ _ _ _)
    set σ : ℝ := if 0 ≤ x then 1 else -1
    have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> norm_num
    have hσx : σ * x = |x| := by
      simp only [σ]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    set s : ℝ := if 0 ≤ σ * y then 1 else -1
    have hs : s ∈ ({(-1:ℝ),1} : Finset ℝ) := by simp only [s]; split_ifs <;> simp
    have hsy : s * |σ * y| = σ * y := by
      simp only [s]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    have hy' : |σ * y| = |y| := by rw [abs_mul, hσ, one_mul]
    have hz0 : 0 ≤ |x| / N := by positivity
    have hz1 : |x| / N ≤ 1 := by rw [div_le_one hN]; simp [N]
    have key := h s hs (|x| / N) hz0 hz1
    have e1 : σ * x = N * (|x| / N) := by rw [hσx]; field_simp
    have e2 : σ * y = N * (s * (1 - |x| / N)) := by
      rw [← hsy, hy']; field_simp; simp only [N]; ring
    have hps : planeSum a b x y = planeSum a b (σ * x) (σ * y) := by
      rw [ps_smul, hσ, one_mul]
    rw [hps, e1, e2, ps_smul, abs_of_pos hN]
    have : N * t⁻¹ ≤ N * planeSum a b (|x| / N) (s * (1 - |x| / N)) :=
      mul_le_mul_of_nonneg_left key hN.le
    calc N = t * (N * t⁻¹) := by field_simp
      _ ≤ t * (N * planeSum a b (|x| / N) (s * (1 - |x| / N))) :=
          mul_le_mul_of_nonneg_left this ht.le


lemma poly_iff {n : ℕ} (a b : Frame n) (t : ℝ) (ht : 0 < t) :
    polynomialFloor a b t⁻¹ ↔ normAtMost a b t := by
  classical
  constructor
  · rintro ⟨h10, h01, hj⟩
    rw [norm_iff a b t ht, ← ff_iff]
    intro s hs z hz
    have hs' : |s| = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> norm_num
    have hz01 := breaks_mem _ _ z hz
    rw [strip_eq]
    have case0 : t⁻¹ ≤ planeSum a b 0 (s * (1 - 0)) := by
      have := ps_smul a b s 0 1
      rw [mul_zero, hs', one_mul, mul_one] at this
      rw [sub_zero, mul_one, this]; exact h01
    simp only [breaks, Finset.mem_insert, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | ⟨⟨i, rfl⟩, -⟩
    · exact case0
    · simpa using h10
    · set D := a i - s * b i
      by_cases hD : D = 0
      · simp only [hD, div_zero]; exact case0
      have hz0 := hz01.1
      have hz1 := hz01.2
      set z := -(s * b i) / D with hzdef
      have e1 : z = (-s / D) * b i := by rw [hzdef]; ring
      have e2 : s * (1 - z) = (-s / D) * (-a i) := by
        rw [hzdef]; field_simp; simp only [D]; ring
      have hsum : |b i| + |a i| = |D| := by
        have h1 : |z| + |1 - z| = 1 := by
          rw [abs_of_nonneg hz0, abs_of_nonneg (by linarith)]; ring
        have h1z : 1 - z = a i / D := by rw [hzdef]; field_simp; simp only [D]; ring
        rw [hzdef, h1z, abs_div, abs_div, abs_neg, abs_mul, hs', one_mul] at h1
        have hDp : 0 < |D| := abs_pos.mpr hD
        field_simp at h1; linarith
      rw [e2, e1, ps_smul, abs_div, abs_neg, hs']
      have := hj i
      rw [hsum] at this
      have hDp : 0 < |D| := abs_pos.mpr hD
      calc t⁻¹ = t⁻¹ * |D| / |D| := by field_simp
        _ ≤ planeSum a b (b i) (-a i) / |D| := by gcongr
        _ = 1 / |D| * planeSum a b (b i) (-a i) := by ring
  · intro h
    refine ⟨?_, ?_, fun j => ?_⟩
    · have := h 1 0
      simp only [abs_one, abs_zero, add_zero] at this
      rw [inv_le_iff_one_le_mul₀' ht]; exact this
    · have := h 0 1
      simp only [abs_one, abs_zero, zero_add] at this
      rw [inv_le_iff_one_le_mul₀' ht]; exact this
    · have := h (b j) (-a j)
      rw [abs_neg] at this
      calc t⁻¹ * (|b j| + |a j|) ≤ t⁻¹ * (t * planeSum a b (b j) (-a j)) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 ht.le)
        _ = planeSum a b (b j) (-a j) := by field_simp


open Filter Topology

def feas {m : ℕ} (c d : Frame (m+2)) (t : ℝ) : Prop :=
  ∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t

lemma entry_le {n : ℕ} (Q : Square n) (hQ : Q.transpose * Q = 1) (i j : Fin n) :
    |Q i j| ≤ 1 := by
  have h := congrFun (congrFun hQ j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.transpose_apply] at h
  have : Q i j * Q i j ≤ ∑ l, Q l j * Q l j :=
    Finset.single_le_sum (f := fun l => Q l j * Q l j) (fun l _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [h] at this
  rw [abs_le]; constructor <;> nlinarith

lemma vec_le {n : ℕ} (a : Frame n) (ha : dotProduct a a = 1) (i : Fin n) : |a i| ≤ 1 := by
  have : a i * a i ≤ ∑ l, a l * a l :=
    Finset.single_le_sum (f := fun l => a l * a l) (fun l _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [← dotProduct, ha] at this
  rw [abs_le]; constructor <;> nlinarith

lemma feas_pos {m : ℕ} (c d : Frame (m+2)) (t : ℝ) (h : feas c d t) : 0 < t := by
  obtain ⟨Q, -, hn⟩ := h
  have := hn 1 0
  have h0 := ps_nonneg (Q 0) (Q 1) 1 0
  norm_num at this
  by_contra ht; push Not at ht
  nlinarith

lemma feas_mono {m : ℕ} (c d : Frame (m+2)) (t t' : ℝ) (h : feas c d t) (htt : t ≤ t') :
    feas c d t' := by
  obtain ⟨Q, hQ, hn⟩ := h
  refine ⟨Q, hQ, fun x y => ?_⟩
  have := hn x y
  have h0 := ps_nonneg (Q 0) (Q 1) x y
  nlinarith

lemma ortho_norm2 {n : ℕ} (a b : Frame n) (h : orthoPair a b) : normAtMost a b 2 := by
  obtain ⟨ha, hb, hab⟩ := h
  intro x y
  set N := |x| + |y|
  have hsq : ∑ i, (a i * x + b i * y)^2 = x^2 + y^2 := by
    have : ∑ i, (a i * x + b i * y)^2 =
        x^2 * (∑ i, a i * a i) + 2*x*y * (∑ i, a i * b i) + y^2 * (∑ i, b i * b i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      congr 1; ext i; ring
    rw [this, ← dotProduct, ← dotProduct, ← dotProduct, ha, hb, hab]; ring
  have hterm : ∀ i, (a i * x + b i * y)^2 ≤ |a i * x + b i * y| * N := by
    intro i
    have h1 : |a i * x + b i * y| ≤ N := by
      calc |a i * x + b i * y| ≤ |a i * x| + |b i * y| := abs_add_le _ _
        _ = |a i| * |x| + |b i| * |y| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |x| + 1 * |y| := by
          gcongr
          · exact vec_le a ha i
          · exact vec_le b hb i
        _ = N := by ring
    rw [← sq_abs]
    rw [sq]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hsum : x^2 + y^2 ≤ planeSum a b x y * N := by
    rw [← hsq, planeSum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hterm i)
  have hN2 : N^2 ≤ 2 * (x^2 + y^2) := by
    simp only [N]; nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ N) with hN | hN
  · rw [← hN]; exact mul_nonneg (by norm_num) (ps_nonneg _ _ _ _)
  · nlinarith

lemma feas_ex {m : ℕ} (c d : Frame (m+2)) (hcd : orthoPair c d) : feas c d 2 := by
  obtain ⟨Q, hQ⟩ := exists_completion c d hcd
  have := (part1 c d hcd (Q 0) (Q 1)).1 ⟨Q, hQ, rfl, rfl⟩
  exact ⟨Q, hQ, ortho_norm2 _ _ this.1⟩

lemma subseq_lim {n : ℕ} (Q : ℕ → Fin n → Fin n → ℝ) (hb : ∀ k i j, |Q k i j| ≤ 1) :
    ∃ Q0 : Fin n → Fin n → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j, Tendsto (fun k => Q (φ k) i j) atTop (𝓝 (Q0 i j)) := by
  have hc := isCompact_closedBall (0 : Fin n → Fin n → ℝ) 1
  have hmem : ∀ k, Q k ∈ Metric.closedBall (0 : Fin n → Fin n → ℝ) 1 := by
    intro k
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]; exact hb k i j
  obtain ⟨Q0, -, φ, hφ, ht⟩ := hc.tendsto_subseq hmem
  refine ⟨Q0, φ, hφ, fun i j => ?_⟩
  have h1 := tendsto_pi_nhds.1 ht i
  exact tendsto_pi_nhds.1 h1 j

lemma ps_tend {n : ℕ} (Qk : ℕ → Square n) (Q : Square n)
    (hlim : ∀ i j, Tendsto (fun k => Qk k i j) atTop (𝓝 (Q i j))) (i0 i1 : Fin n) (x y : ℝ) :
    Tendsto (fun k => planeSum (Qk k i0) (Qk k i1) x y) atTop
      (𝓝 (planeSum (Q i0) (Q i1) x y)) := by
  unfold planeSum
  apply tendsto_finsetSum
  intro i _
  exact (((hlim i0 i).mul_const x).add ((hlim i1 i).mul_const y)).abs

lemma gram_tend {n : ℕ} (Qk : ℕ → Square n) (Q : Square n)
    (hlim : ∀ i j, Tendsto (fun k => Qk k i j) atTop (𝓝 (Q i j))) (i j : Fin n) :
    Tendsto (fun k => gram (Qk k) i j) atTop (𝓝 (gram Q i j)) := by
  unfold gram
  apply tendsto_finsetSum
  intro l _
  exact (hlim l i).mul (hlim l j)

lemma lim_completion {m : ℕ} (c d : Frame (m+2)) (Qk : ℕ → Square (m+2)) (Q : Square (m+2))
    (hlim : ∀ i j, Tendsto (fun k => Qk k i j) atTop (𝓝 (Q i j)))
    (hg : ∀ i j, Tendsto (fun k => gram (Qk k) i j) atTop (𝓝 (if i = j then 1 else 0)))
    (hc : ∀ i, Tendsto (fun k => Qk k i 0) atTop (𝓝 (c i)))
    (hd : ∀ i, Tendsto (fun k => Qk k i 1) atTop (𝓝 (d i))) : Completion c d Q := by
  refine ⟨?_, fun i => tendsto_nhds_unique (hlim i 0) (hc i),
    fun i => tendsto_nhds_unique (hlim i 1) (hd i)⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact tendsto_nhds_unique (gram_tend Qk Q hlim i j) (hg i j)

lemma feas_closed {m : ℕ} (c d : Frame (m+2)) (v : ℝ)
    (h : ∀ k : ℕ, feas c d (v + 1 / ((k:ℝ) + 1))) : feas c d v := by
  choose Qk hQk hn using h
  obtain ⟨Q, φ, hφ, hlim⟩ := subseq_lim (fun k => Qk k) (fun k i j => entry_le _ (hQk k).1 i j)
  have hlim' : ∀ i j, Tendsto (fun k => Qk (φ k) i j) atTop (𝓝 (Q i j)) := hlim
  refine ⟨Q, lim_completion c d (fun k => Qk (φ k)) Q hlim' ?_ ?_ ?_, ?_⟩
  · intro i j
    have : ∀ k, gram (Qk (φ k)) i j = if i = j then 1 else 0 := by
      intro k
      have := congrFun (congrFun (hQk (φ k)).1 i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      exact this
    simp only [this]; exact tendsto_const_nhds
  · intro i; simp only [(hQk _).2.1 i]; exact tendsto_const_nhds
  · intro i; simp only [(hQk _).2.2 i]; exact tendsto_const_nhds
  · intro x y
    have ht : Tendsto (fun k => v + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 v) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using (tendsto_const_nhds (x := v)).add this
    have := ht.mul (ps_tend (fun k => Qk (φ k)) Q hlim' 0 1 x y)
    exact ge_of_tendsto' this (fun k => hn (φ k) x y)


lemma eps_pos (k : ℕ) : 0 < eps k := by unfold eps; positivity

lemma entry_abs (k : ℕ) (u : Digit k) : |entry k u| ≤ 1 := by
  unfold entry
  have hu := u.isLt
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hu' : (u.val : ℝ) ≤ 2 * ((k:ℝ) + 1) := by
    have : u.val ≤ 2 * (k+1) := by omega
    exact_mod_cast this
  rw [abs_le]; constructor
  · have : 0 ≤ (u.val:ℝ) / ((k:ℝ)+1) := by positivity
    linarith
  · have : (u.val:ℝ) / ((k:ℝ)+1) ≤ 2 := by rw [div_le_iff₀ hk]; linarith
    linarith

lemma round_ex (k : ℕ) (q : ℝ) (hq : |q| ≤ 1) : ∃ u : Digit k, |entry k u - q| ≤ eps k := by
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  obtain ⟨hq1, hq2⟩ := abs_le.mp hq
  have hx : 0 ≤ (q+1)*((k:ℝ)+1) := by nlinarith
  set u := ⌊(q+1)*((k:ℝ)+1)⌋₊
  have hu1 : (u:ℝ) ≤ (q+1)*((k:ℝ)+1) := Nat.floor_le hx
  have hu2 : (q+1)*((k:ℝ)+1) < u + 1 := Nat.lt_floor_add_one _
  have hult : u < 2*(k+1)+1 := by
    have : (u:ℝ) < 2*((k:ℝ)+1)+1 := by nlinarith
    exact_mod_cast this
  refine ⟨⟨u, hult⟩, ?_⟩
  show |(u:ℝ)/((k:ℝ)+1) - 1 - q| ≤ 1/((k:ℝ)+1)
  have e : (u:ℝ)/((k:ℝ)+1) - 1 - q = ((u:ℝ) - (q+1)*((k:ℝ)+1))/((k:ℝ)+1) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hk, div_le_div_iff_of_pos_right hk, abs_le]
  constructor <;> linarith

lemma ps_close {n : ℕ} (a b a' b' : Frame n) (e : ℝ) (ha : ∀ i, |a' i - a i| ≤ e)
    (hb : ∀ i, |b' i - b i| ≤ e) (z s : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hs : |s| = 1) :
    planeSum a b z (s*(1-z)) - n * e ≤ planeSum a' b' z (s*(1-z)) := by
  unfold planeSum
  have : ∀ i, |a i * z + b i * (s*(1-z))| - e ≤ |a' i * z + b' i * (s*(1-z))| := by
    intro i
    have h1 : |(a' i - a i) * z + (b' i - b i) * (s*(1-z))| ≤ e := by
      calc _ ≤ |(a' i - a i) * z| + |(b' i - b i) * (s*(1-z))| := abs_add_le _ _
        _ = |a' i - a i| * z + |b' i - b i| * (1-z) := by
          rw [abs_mul, abs_mul, abs_mul, hs, abs_of_nonneg hz0,
            abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - z)]
          ring
        _ ≤ e * z + e * (1 - z) :=
          add_le_add (mul_le_mul_of_nonneg_right (ha i) hz0)
            (mul_le_mul_of_nonneg_right (hb i) (by linarith))
        _ = e := by ring
    have h2 := abs_sub_abs_le_abs_sub (a' i * z + b' i * (s*(1-z))) (a i * z + b i * (s*(1-z)))
    have h3 : |a i * z + b i * (s*(1-z))| - |a' i * z + b' i * (s*(1-z))| ≤
        |(a' i - a i) * z + (b' i - b i) * (s*(1-z))| := by
      have := abs_sub_abs_le_abs_sub (a i * z + b i * (s*(1-z))) (a' i * z + b' i * (s*(1-z)))
      rw [abs_sub_comm] at this
      calc _ ≤ _ := this
        _ = _ := by congr 1; ring
    linarith
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => this i)
  rw [Finset.sum_sub_distrib] at this
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this

lemma pass_of_feas {m : ℕ} (c d : Frame (m+2)) (t : ℝ) (ht : 0 < t) (h : feas c d t) (k : ℕ) :
    passes c d t⁻¹ k := by
  obtain ⟨Q, ⟨hQ, hc, hd⟩, hn⟩ := h
  have hb := entry_le Q hQ
  choose z hz using fun i j => round_ex k (Q i j) (hb i j)
  refine ⟨z, ?_⟩
  show (∀ i j, |gram (decode k z) i j - (if i=j then 1 else 0)| ≤ 2*(m+2:ℕ)*eps k) ∧
    (∀ i, |decode k z i 0-c i| ≤ eps k ∧ |decode k z i 1-d i| ≤ eps k) ∧
    finiteFloor (decode k z 0) (decode k z 1) (t⁻¹-(m+2:ℕ)*eps k)
  have hQ' : ∀ i j, decode k z i j = entry k (z i j) := fun _ _ => rfl
  refine ⟨fun i j => ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · have hg : gram Q i j = if i = j then 1 else 0 := by
      have := congrFun (congrFun hQ i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      exact this
    rw [← hg]
    unfold gram
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ l, |decode k z l i * decode k z l j - Q l i * Q l j| ≤ 2 * eps k := by
      intro l
      have e : decode k z l i * decode k z l j - Q l i * Q l j =
          (decode k z l i - Q l i) * decode k z l j + Q l i * (decode k z l j - Q l j) := by ring
      rw [e]
      calc _ ≤ |(decode k z l i - Q l i) * decode k z l j| + |Q l i * (decode k z l j - Q l j)| :=
            abs_add_le _ _
        _ = |decode k z l i - Q l i| * |decode k z l j| + |Q l i| * |decode k z l j - Q l j| := by
            rw [abs_mul, abs_mul]
        _ ≤ eps k * 1 + 1 * eps k := by
          rw [hQ', hQ']
          exact add_le_add (mul_le_mul (hz l i) (entry_abs k _) (abs_nonneg _) (eps_pos k).le)
            (mul_le_mul (hb l i) (hz l j) (abs_nonneg _) zero_le_one)
        _ = 2 * eps k := by ring
    calc _ ≤ ∑ l, |decode k z l i * decode k z l j - Q l i * Q l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin (m+2), 2 * eps k := Finset.sum_le_sum (fun l _ => hterm l)
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  · rw [← hc i]; exact hz i 0
  · rw [← hd i]; exact hz i 1
  · rw [ff_iff]
    intro s hs zz hz0 hz1
    have hs' : |s| = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> norm_num
    have h1 := (norm_iff (Q 0) (Q 1) t ht).1 hn s hs zz hz0 hz1
    have h2 := ps_close (Q 0) (Q 1) (decode k z 0) (decode k z 1) (eps k) (fun i => hz 0 i)
      (fun i => hz 1 i) zz s hz0 hz1 hs'
    push_cast at h2 ⊢
    linarith


lemma eps_tend (φ : ℕ → ℕ) (hφ : StrictMono φ) : Tendsto (fun k => eps (φ k)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  exact this

lemma feas_of_pass {m : ℕ} (c d : Frame (m+2)) (t : ℝ) (ht : 0 < t)
    (h : ∀ k, passes c d t⁻¹ k) : feas c d t := by
  choose z hz using h
  set Qk : ℕ → Square (m+2) := fun k => decode k (z k)
  have hg : ∀ k i j, |gram (Qk k) i j - (if i=j then 1 else 0)| ≤ 2*(m+2:ℕ)*eps k :=
    fun k => (hz k).1
  have hcd : ∀ k i, |Qk k i 0 - c i| ≤ eps k ∧ |Qk k i 1 - d i| ≤ eps k := fun k => (hz k).2.1
  have hff : ∀ k, finiteFloor (Qk k 0) (Qk k 1) (t⁻¹ - (m+2:ℕ)*eps k) := fun k => (hz k).2.2
  obtain ⟨Q, φ, hφ, hlim⟩ := subseq_lim (fun k => Qk k) (fun k i j => entry_abs k _)
  have hlim' : ∀ i j, Tendsto (fun k => Qk (φ k) i j) atTop (𝓝 (Q i j)) := hlim
  have he := eps_tend φ hφ
  have conv : ∀ (f : ℕ → ℝ) (L C : ℝ), (∀ k, |f k - L| ≤ C * eps k) →
      Tendsto (fun k => f (φ k)) atTop (𝓝 L) := by
    intro f L C hf
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm (a := fun k => C * eps (φ k))
    · intro k; rw [Real.norm_eq_abs]; exact hf (φ k)
    · simpa using he.const_mul C
  refine ⟨Q, lim_completion c d (fun k => Qk (φ k)) Q hlim' ?_ ?_ ?_, ?_⟩
  · intro i j
    exact conv (fun k => gram (Qk k) i j) _ (2*(m+2:ℕ)) (fun k => hg k i j)
  · intro i
    exact conv (fun k => Qk k i 0) _ 1 (fun k => by rw [one_mul]; exact (hcd k i).1)
  · intro i
    exact conv (fun k => Qk k i 1) _ 1 (fun k => by rw [one_mul]; exact (hcd k i).2)
  · rw [norm_iff _ _ t ht]
    intro s hs zz hz0 hz1
    have hτ : Tendsto (fun k => t⁻¹ - (m+2:ℕ)*eps (φ k)) atTop (𝓝 t⁻¹) := by
      simpa using (tendsto_const_nhds (x := t⁻¹)).sub (he.const_mul ((m+2:ℕ):ℝ))
    have hps := ps_tend (fun k => Qk (φ k)) Q hlim' 0 1 zz (s*(1-zz))
    refine le_of_tendsto_of_tendsto' hτ hps (fun k => ?_)
    exact (ff_iff _ _ _).1 (hff (φ k)) s hs zz hz0 hz1


lemma pass_anti {m : ℕ} (c d : Frame (m+2)) (w w' : ℝ) (l : ℕ) (h : passes c d w l)
    (hw : w' ≤ w) : passes c d w' l := by
  obtain ⟨z, h1, h2, h3⟩ := h
  refine ⟨z, h1, h2, fun s hs y hy => ?_⟩
  have := h3 s hs y hy
  linarith

lemma feas_ub {m : ℕ} (c d : Frame (m+2)) (t : ℝ) (h : feas c d t) : t⁻¹ ≤ (m+2:ℕ) := by
  have ht := feas_pos c d t h
  obtain ⟨Q, ⟨hQ, -, -⟩, hn⟩ := h
  have h1 := hn 1 0
  norm_num at h1
  have h2 : planeSum (Q 0) (Q 1) 1 0 ≤ (m+2:ℕ) := by
    unfold planeSum
    calc ∑ i, |Q 0 i * 1 + Q 1 i * 0| ≤ ∑ _i : Fin (m+2), (1:ℝ) :=
          Finset.sum_le_sum (fun i _ => by simpa using entry_le Q hQ 0 i)
      _ = (m+2:ℕ) := by simp
  rw [inv_le_iff_one_le_mul₀' ht]
  nlinarith

lemma est_tend {m : ℕ} (c d : Frame (m+2)) (v : ℝ) (hv : 0 < v)
    (hfe : ∀ t, feas c d t ↔ v ≤ t) (hp : ∀ t, 0 < t → (feas c d t ↔ ∀ k, passes c d t⁻¹ k)) :
    Tendsto (fun k => estimate c d k) atTop (𝓝 v⁻¹) := by
  classical
  set W := v⁻¹
  have hW : 0 < W := inv_pos.2 hv
  have hWub : W ≤ (m+2:ℕ) := feas_ub c d v ((hfe v).2 le_rfl)
  have PW : ∀ l, passes c d W l := (hp v hv).1 ((hfe v).2 le_rfl)
  have notP : ∀ δ, 0 < δ → ∃ L, ¬ passes c d (W + δ) L := by
    intro δ hδ
    by_contra hcon
    push Not at hcon
    have hpos : 0 < W + δ := by linarith
    have := (hp (W+δ)⁻¹ (inv_pos.2 hpos)).2 (by rw [inv_inv]; exact hcon)
    rw [hfe, le_inv_comm₀ hv hpos] at this
    linarith
  have lower : ∀ k : ℕ, W - 1/((k:ℝ)+1) < estimate c d k := by
    intro k
    have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
    set j := ⌊W * ((k:ℝ)+1)⌋₊
    have hj1 : (j:ℝ) ≤ W * ((k:ℝ)+1) := Nat.floor_le (by positivity)
    have hj2 : W * ((k:ℝ)+1) < j + 1 := Nat.lt_floor_add_one _
    have hjle : (j:ℝ)/((k:ℝ)+1) ≤ W := by rw [div_le_iff₀ hk]; linarith
    have hjmem : j ∈ trials c d k := by
      unfold trials
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · have : (j:ℝ) < (((k+1)*(m+2)+1 : ℕ) : ℝ) := by
          push_cast
          have := mul_le_mul_of_nonneg_right hWub hk.le
          push_cast at this
          nlinarith
        exact_mod_cast this
      · intro l _
        exact pass_anti c d W _ l (PW l) hjle
    have := Finset.le_max' _ j hjmem
    unfold estimate
    have hcast : (j:ℝ) ≤ ((trials c d k).max' ⟨0, by simp [trials]⟩ : ℕ) := by exact_mod_cast this
    calc W - 1/((k:ℝ)+1) < (j:ℝ)/((k:ℝ)+1) := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hk]; linarith
      _ ≤ _ := div_le_div_of_nonneg_right hcast hk.le
  have upper : ∀ δ, 0 < δ → ∃ L, ∀ k, L ≤ k → estimate c d k < W + δ := by
    intro δ hδ
    obtain ⟨L, hL⟩ := notP δ hδ
    refine ⟨L, fun k hk => ?_⟩
    have hk0 : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hmem := Finset.max'_mem (trials c d k) ⟨0, by simp [trials]⟩
    unfold estimate
    set j := (trials c d k).max' ⟨0, by simp [trials]⟩
    unfold trials at hmem
    rw [Finset.mem_insert, Finset.mem_filter] at hmem
    rcases hmem with h0 | ⟨-, hpass⟩
    · rw [h0]; simp; linarith
    · by_contra hge
      push Not at hge
      exact hL (pass_anti c d _ _ L (hpass L hk) hge)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL⟩ := upper (ε/2) (by linarith)
  obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt hε
  refine ⟨max L N2, fun k hk => ?_⟩
  have h1 := hL k (le_of_max_le_left hk)
  have h2 := lower k
  have h3 : 1/((k:ℝ)+1) ≤ 1/((N2:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : N2 ≤ k := le_of_max_le_right hk
    exact_mod_cast Nat.add_le_add_right this 1
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end OMA.S_mo_378894.Aux

open OMA.S_mo_378894 OMA.S_mo_378894.Aux Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_378894.main := by
  intro m c d hcd
  refine ⟨part1 c d hcd, ?_, ?_⟩
  · intro t ht
    constructor
    · rintro ⟨Q, hQ, hn⟩
      have h1 := (part1 c d hcd (Q 0) (Q 1)).1 ⟨Q, hQ, rfl, rfl⟩
      exact ⟨Q 0, Q 1, h1.1, h1.2, (poly_iff _ _ t ht).2 hn⟩
    · rintro ⟨a, b, ho, hr, hp⟩
      obtain ⟨Q, hQ, rfl, rfl⟩ := (part1 c d hcd a b).2 ⟨ho, hr⟩
      exact ⟨Q, hQ, (poly_iff _ _ t ht).1 hp⟩
  · set S := {t | feas c d t}
    have hne : S.Nonempty := ⟨2, feas_ex c d hcd⟩
    have hbdd : BddBelow S := ⟨0, fun t ht => (feas_pos c d t ht).le⟩
    set v := sInf S
    have hfv : feas c d v := by
      apply feas_closed c d v
      intro k
      have hk : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
      obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf S < sInf S + 1/((k:ℝ)+1))
      exact feas_mono c d t _ ht hlt.le
    have hv : 0 < v := feas_pos c d v hfv
    have hfe : ∀ t, feas c d t ↔ v ≤ t :=
      fun t => ⟨fun h => csInf_le hbdd h, fun h => feas_mono c d v t hfv h⟩
    have hp : ∀ t, 0 < t → (feas c d t ↔ ∀ k, passes c d t⁻¹ k) :=
      fun t ht => ⟨fun h k => pass_of_feas c d t ht h k, fun h => feas_of_pass c d t ht h⟩
    refine ⟨v, hv, ?_, hfv, hfe, hp⟩
    have := (est_tend c d v hv hfe hp).inv₀ (inv_ne_zero hv.ne')
    simpa using this
