import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R2
import Mathlib

namespace OMA.BugeaudR2H1

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

local instance (F : Type) [CommRing F] [TopologicalSpace F] : TopologicalSpace SL(2, F) :=
  inferInstanceAs (TopologicalSpace {M : Matrix (Fin 2) (Fin 2) F // M.det = 1})

private lemma isCompact_sl2_box {F : Type} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] [T2Space F] {S : Set F} (hS : IsCompact S) :
    IsCompact {g : SL(2, F) | ∀ i j : Fin 2, g.1 i j ∈ S} := by
  have hind : Topology.IsInducing (fun g : SL(2, F) => (g.1 : Matrix (Fin 2) (Fin 2) F)) := ⟨rfl⟩
  rw [hind.isCompact_iff]
  have himg : (fun g : SL(2, F) => (g.1 : Matrix (Fin 2) (Fin 2) F)) ''
      {g : SL(2, F) | ∀ i j : Fin 2, g.1 i j ∈ S} =
      (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => S) ∩
        {M : Matrix (Fin 2) (Fin 2) F | M.det = 1} := by
    ext M
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨fun i _ j _ => hg i j, g.2⟩
    · rintro ⟨hmem, hdet⟩
      exact ⟨⟨M, hdet⟩, fun i j => hmem i trivial j trivial, rfl⟩
  rw [himg]
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => S) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hS
  have hdet_cont : Continuous fun M : Matrix (Fin 2) (Fin 2) F => M.det := by
    have heq : (fun M : Matrix (Fin 2) (Fin 2) F => M.det) =
        fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
      ext M; exact Matrix.det_fin_two M
    rw [heq]
    have c00 : Continuous fun M : Matrix (Fin 2) (Fin 2) F => M 0 0 :=
      (_root_.continuous_apply 0).comp (_root_.continuous_apply 0)
    have c11 : Continuous fun M : Matrix (Fin 2) (Fin 2) F => M 1 1 :=
      (_root_.continuous_apply 1).comp (_root_.continuous_apply 1)
    have c01 : Continuous fun M : Matrix (Fin 2) (Fin 2) F => M 0 1 :=
      (_root_.continuous_apply 1).comp (_root_.continuous_apply 0)
    have c10 : Continuous fun M : Matrix (Fin 2) (Fin 2) F => M 1 0 :=
      (_root_.continuous_apply 0).comp (_root_.continuous_apply 1)
    exact (c00.mul c11).sub (c01.mul c10)
  exact hbox.inter_right (isClosed_eq hdet_cont continuous_const)

private lemma exists_sl2_int_reduced (A : SL(2, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hshort : ∀ a c : ℤ, (a ≠ 0 ∨ c ≠ 0) →
      ε ^ 2 ≤ (A.1.mulVec ![(a : ℝ), (c : ℝ)] 0) ^ 2 +
        (A.1.mulVec ![(a : ℝ), (c : ℝ)] 1) ^ 2) :
    ∃ γ₁ : SL(2, ℤ), ∀ i j : Fin 2, |(A * map (Int.castRingHom ℝ) γ₁).1 i j| ≤ 2 + 2 / ε := by
  let f : ℤ × ℤ → ℝ := fun v =>
    (A.1.mulVec ![(v.1 : ℝ), (v.2 : ℝ)] 0) ^ 2 + (A.1.mulVec ![(v.1 : ℝ), (v.2 : ℝ)] 1) ^ 2
  let M₀ : ℝ := f (1, 0)
  let S₀ : Set (ℤ × ℤ) := {v | v ≠ (0, 0) ∧ f v ≤ M₀}
  have h10 : (1, 0) ∈ S₀ := ⟨by decide, le_rfl⟩
  have hA_det : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two A.1]; exact A.2
  have hS_fin : S₀.Finite := by
    let L : ℝ := (|A.1 0 0| + |A.1 0 1| + |A.1 1 0| + |A.1 1 1|) * (M₀ + 1)
    have hbox : (Set.Icc (-⌈L⌉) ⌈L⌉ ×ˢ Set.Icc (-⌈L⌉) ⌈L⌉).Finite :=
      (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    refine hbox.subset ?_
    rintro ⟨a, c⟩ ⟨_, hfac⟩
    let w₀ : ℝ := A.1.mulVec ![(a : ℝ), (c : ℝ)] 0
    let w₁ : ℝ := A.1.mulVec ![(a : ℝ), (c : ℝ)] 1
    have hw0_eq : w₀ = A.1 0 0 * (a : ℝ) + A.1 0 1 * (c : ℝ) := by
      simp [w₀]
    have hw1_eq : w₁ = A.1 1 0 * (a : ℝ) + A.1 1 1 * (c : ℝ) := by
      simp [w₁]
    have ha_eq : (a : ℝ) = A.1 1 1 * w₀ - A.1 0 1 * w₁ := by
      rw [hw0_eq, hw1_eq]
      linear_combination -(a : ℝ) * hA_det
    have hc_eq : (c : ℝ) = -A.1 1 0 * w₀ + A.1 0 0 * w₁ := by
      rw [hw0_eq, hw1_eq]
      linear_combination -(c : ℝ) * hA_det
    have hM₀ : 0 ≤ M₀ := by dsimp only [M₀, f]; positivity
    have hw_bound : ∀ x : ℝ, x ^ 2 ≤ M₀ → |x| ≤ M₀ + 1 := by
      intro x hx
      nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
    have hw0_le : |w₀| ≤ M₀ + 1 := hw_bound w₀ (by dsimp [f, w₀] at hfac ⊢; nlinarith [sq_nonneg (A.1.mulVec ![(a : ℝ), (c : ℝ)] 1)])
    have hw1_le : |w₁| ≤ M₀ + 1 := hw_bound w₁ (by dsimp [f, w₁] at hfac ⊢; nlinarith [sq_nonneg (A.1.mulVec ![(a : ℝ), (c : ℝ)] 0)])
    have ha_abs : |(a : ℝ)| ≤ L := by
      calc |(a : ℝ)| = |A.1 1 1 * w₀ - A.1 0 1 * w₁| := by rw [ha_eq]
        _ ≤ |A.1 1 1 * w₀| + |A.1 0 1 * w₁| := abs_sub _ _
        _ = |A.1 1 1| * |w₀| + |A.1 0 1| * |w₁| := by rw [abs_mul, abs_mul]
        _ ≤ |A.1 1 1| * (M₀ + 1) + |A.1 0 1| * (M₀ + 1) := by
            gcongr
        _ ≤ L := by
            dsimp only [L]
            nlinarith [abs_nonneg (A.1 0 0), abs_nonneg (A.1 1 0), hM₀]
    have hc_abs : |(c : ℝ)| ≤ L := by
      calc |(c : ℝ)| = |-(A.1 1 0 * w₀) + A.1 0 0 * w₁| := by rw [hc_eq]; ring_nf
        _ ≤ |-(A.1 1 0 * w₀)| + |A.1 0 0 * w₁| := abs_add_le _ _
        _ = |A.1 1 0| * |w₀| + |A.1 0 0| * |w₁| := by rw [abs_neg, abs_mul, abs_mul]
        _ ≤ |A.1 1 0| * (M₀ + 1) + |A.1 0 0| * (M₀ + 1) := by gcongr
        _ ≤ L := by
            dsimp only [L]
            nlinarith [abs_nonneg (A.1 0 1), abs_nonneg (A.1 1 1), hM₀]
    have hL_ceil : L ≤ (⌈L⌉ : ℝ) := Int.le_ceil L
    have ha_int : -⌈L⌉ ≤ a ∧ a ≤ ⌈L⌉ := by
      have ⟨h1, h2⟩ := abs_le.mp (ha_abs.trans hL_ceil)
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hc_int : -⌈L⌉ ≤ c ∧ c ≤ ⌈L⌉ := by
      have ⟨h1, h2⟩ := abs_le.mp (hc_abs.trans hL_ceil)
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact ⟨ha_int, hc_int⟩
  obtain ⟨⟨a, c⟩, hmem_fin, hmin_fin⟩ :=
    hS_fin.toFinset.exists_min_image f ⟨(1, 0), hS_fin.mem_toFinset.2 h10⟩
  have hmem : (a, c) ∈ S₀ := hS_fin.mem_toFinset.1 hmem_fin
  have hmin : ∀ v ∈ S₀, f (a, c) ≤ f v := fun v hv => hmin_fin v (hS_fin.mem_toFinset.2 hv)
  have hne : a ≠ 0 ∨ c ≠ 0 := by
    by_contra! h
    exact hmem.1 (Prod.ext h.1 h.2)
  have hmin_all : ∀ a' c' : ℤ, (a' ≠ 0 ∨ c' ≠ 0) → f (a, c) ≤ f (a', c') := by
    intro a' c' hne'
    by_cases hle : f (a', c') ≤ M₀
    · refine hmin (a', c') ⟨fun h => ?_, hle⟩
      have ha0 : a' = 0 := congrArg Prod.fst h
      have hc0 : c' = 0 := congrArg Prod.snd h
      omega
    · exact hmem.2.trans (le_of_not_ge hle)
  have hgcd : Int.gcd a c = 1 := by
    by_contra hgne
    have hgpos : 0 < Int.gcd a c := by
      rcases hne with ha | hc
      · exact Int.gcd_pos_of_ne_zero_left c ha
      · exact Int.gcd_pos_of_ne_zero_right a hc
    set g : ℕ := Int.gcd a c
    have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 2 ≤ g)
    have hda : (g : ℤ) ∣ a := Int.gcd_dvd_left a c
    have hdc : (g : ℤ) ∣ c := Int.gcd_dvd_right a c
    set a' : ℤ := a / (g : ℤ)
    set c' : ℤ := c / (g : ℤ)
    have ha_eq : a = (g : ℤ) * a' := (Int.mul_ediv_cancel' hda).symm
    have hc_eq : c = (g : ℤ) * c' := (Int.mul_ediv_cancel' hdc).symm
    have hne' : a' ≠ 0 ∨ c' ≠ 0 := by
      rcases hne with ha | hc
      · left; intro h0; rw [h0, mul_zero] at ha_eq; exact ha ha_eq
      · right; intro h0; rw [h0, mul_zero] at hc_eq; exact hc hc_eq
    have hf_scale : f (a, c) = (g : ℝ) ^ 2 * f (a', c') := by
      dsimp only [f]
      rw [ha_eq, hc_eq]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hf_pos : 0 < f (a', c') := lt_of_lt_of_le (sq_pos_of_pos hε) (hshort a' c' hne')
    have hlt : f (a', c') < f (a, c) := by
      calc f (a', c') = 1 * f (a', c') := (one_mul _).symm
        _ < (g : ℝ) ^ 2 * f (a', c') := mul_lt_mul_of_pos_right (by nlinarith) hf_pos
        _ = f (a, c) := hf_scale.symm
    exact not_le_of_gt hlt (hmin_all a' c' hne')
  have hbez : a * Int.gcdA a c + c * Int.gcdB a c = 1 := by
    have h := Int.gcd_eq_gcd_ab a c
    change (Int.gcd a c : ℤ) = a * Int.gcdA a c + c * Int.gcdB a c at h
    rw [hgcd, Nat.cast_one] at h
    exact h.symm
  let b₀ : ℤ := -Int.gcdB a c
  let d₀ : ℤ := Int.gcdA a c
  have hdet0 : a * d₀ - b₀ * c = 1 := by
    dsimp only [b₀, d₀]
    linarith
  let w₁ : Fin 2 → ℝ := A.1.mulVec ![(a : ℝ), (c : ℝ)]
  let w₂₀ : Fin 2 → ℝ := A.1.mulVec ![(b₀ : ℝ), (d₀ : ℝ)]
  have hfac_pos : 0 < f (a, c) := lt_of_lt_of_le (sq_pos_of_pos hε) (hshort a c hne)
  let qnum : ℝ := (w₁ 0 * w₂₀ 0 + w₁ 1 * w₂₀ 1) / f (a, c)
  let t : ℤ := -round qnum
  let b : ℤ := b₀ + t * a
  let d : ℤ := d₀ + t * c
  have hdet1 : a * d - b * c = 1 := by
    dsimp only [b, d]
    linarith
  let γ₁ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact hdet1⟩
  refine ⟨γ₁, ?_⟩
  let M : SL(2, ℝ) := A * map (Int.castRingHom ℝ) γ₁
  let w₂ : Fin 2 → ℝ := A.1.mulVec ![(b : ℝ), (d : ℝ)]
  have hw2_eq : ∀ i, w₂ i = w₂₀ i + (t : ℝ) * w₁ i := by
    intro i
    fin_cases i <;> simp [w₂, w₂₀, w₁, b, d, dotProduct, Fin.sum_univ_two] <;> ring
  have hg1_00 : (map (Int.castRingHom ℝ) γ₁).1 0 0 = (a : ℝ) := rfl
  have hg1_01 : (map (Int.castRingHom ℝ) γ₁).1 0 1 = (b : ℝ) := rfl
  have hg1_10 : (map (Int.castRingHom ℝ) γ₁).1 1 0 = (c : ℝ) := rfl
  have hg1_11 : (map (Int.castRingHom ℝ) γ₁).1 1 1 = (d : ℝ) := rfl
  have hM_mul : ∀ i j : Fin 2, M.1 i j =
      A.1 i 0 * (map (Int.castRingHom ℝ) γ₁).1 0 j +
      A.1 i 1 * (map (Int.castRingHom ℝ) γ₁).1 1 j :=
    fun i j => Matrix.mul_apply.trans (Fin.sum_univ_two _)
  have hM00 : M.1 0 0 = w₁ 0 := by
    rw [hM_mul 0 0, hg1_00, hg1_10]; simp [w₁, dotProduct, Fin.sum_univ_two]
  have hM10 : M.1 1 0 = w₁ 1 := by
    rw [hM_mul 1 0, hg1_00, hg1_10]; simp [w₁, dotProduct, Fin.sum_univ_two]
  have hM01 : M.1 0 1 = w₂ 0 := by
    rw [hM_mul 0 1, hg1_01, hg1_11]; simp [w₂, dotProduct, Fin.sum_univ_two]
  have hM11 : M.1 1 1 = w₂ 1 := by
    rw [hM_mul 1 1, hg1_01, hg1_11]; simp [w₂, dotProduct, Fin.sum_univ_two]
  have hdot_eq : w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 = f (a, c) * (qnum - round qnum) := by
    rw [hw2_eq 0, hw2_eq 1]
    have hqmul : f (a, c) * qnum = w₁ 0 * w₂₀ 0 + w₁ 1 * w₂₀ 1 := by
      dsimp only [qnum]
      field_simp [hfac_pos.ne']
    have ht_real : (t : ℝ) = -(round qnum : ℝ) := by simp [t]
    have hfac_eq : f (a, c) = w₁ 0 ^ 2 + w₁ 1 ^ 2 := rfl
    calc w₁ 0 * (w₂₀ 0 + (t : ℝ) * w₁ 0) + w₁ 1 * (w₂₀ 1 + (t : ℝ) * w₁ 1)
        = (w₁ 0 * w₂₀ 0 + w₁ 1 * w₂₀ 1) + (t : ℝ) * (w₁ 0 ^ 2 + w₁ 1 ^ 2) := by ring
      _ = f (a, c) * qnum - (round qnum : ℝ) * f (a, c) := by rw [hqmul, ht_real, ← hfac_eq]; ring
      _ = f (a, c) * (qnum - round qnum) := by ring
  have hdot_le : |w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1| ≤ (1 / 2 : ℝ) * f (a, c) := by
    rw [hdot_eq, abs_mul, abs_of_pos hfac_pos]
    have hr := abs_sub_round qnum
    nlinarith [hfac_pos]
  have hdotsq_le : (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) ^ 2 ≤ (1 / 4 : ℝ) * f (a, c) ^ 2 := by
    have h1 : (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) ^ 2 = |w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1| ^ 2 := (sq_abs _).symm
    rw [h1]
    nlinarith [abs_nonneg (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1), hdot_le, hfac_pos]
  have hdet_w : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 = 1 := by
    have hm_det : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two M.1]; exact M.2
    rw [hM00, hM11, hM01, hM10] at hm_det
    linarith
  have hlagrange : f (a, c) * f (b, d) =
      (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) ^ 2 + (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) ^ 2 := by
    dsimp only [f, w₁, w₂]
    ring
  have hbd_ne : b ≠ 0 ∨ d ≠ 0 := by
    by_contra! h
    rw [h.1, h.2] at hdet1
    norm_num at hdet1
  have hfac_le_bd : f (a, c) ≤ f (b, d) := hmin_all b d hbd_ne
  set fa : ℝ := f (a, c)
  set fb : ℝ := f (b, d)
  set dp : ℝ := w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1
  change 0 < fa at hfac_pos
  change dp ^ 2 ≤ (1 / 4 : ℝ) * fa ^ 2 at hdotsq_le
  change fa ≤ fb at hfac_le_bd
  change fa * fb = dp ^ 2 + (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) ^ 2 at hlagrange
  have h2_lag : fa * fb = dp ^ 2 + 1 := by rw [hlagrange, hdet_w]; ring
  have hfac_le2 : fa ≤ 2 := by
    have h1 : fa ^ 2 ≤ fa * fb := by rw [sq]; exact mul_le_mul_of_nonneg_left hfac_le_bd hfac_pos.le
    have hsq_le : fa ^ 2 ≤ (1 / 4 : ℝ) * fa ^ 2 + 1 := by linarith only [h1, h2_lag, hdotsq_le]
    nlinarith only [hfac_pos, hsq_le]
  have hbd_le : fb ≤ 2 / ε ^ 2 := by
    have hfa_sq : fa ^ 2 ≤ 4 := by nlinarith only [hfac_pos, hfac_le2]
    have hprod_le : fa * fb ≤ 2 := by linarith only [h2_lag, hdotsq_le, hfa_sq]
    have hlow : ε ^ 2 ≤ fa := hshort a c hne
    have hbd_nn : 0 ≤ fb := hfac_pos.le.trans hfac_le_bd
    have h1 : ε ^ 2 * fb ≤ 2 := (mul_le_mul_of_nonneg_right hlow hbd_nn).trans hprod_le
    exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith only [h1])
  have hB_pos : 0 ≤ 2 + 2 / ε := add_nonneg (by norm_num) (div_pos (by norm_num) hε).le
  have hsq_bound : ∀ i j : Fin 2, M.1 i j ^ 2 ≤ (2 + 2 / ε) ^ 2 := by
    have hinv_e : 0 < 2 / ε := div_pos (by norm_num) hε
    have hle1 : (2 : ℝ) ≤ 2 + 2 / ε := le_add_of_nonneg_right hinv_e.le
    have h2_le : (2 : ℝ) ≤ (2 + 2 / ε) ^ 2 := by nlinarith only [hle1]
    have h2e_le : 2 / ε ^ 2 ≤ (2 + 2 / ε) ^ 2 := by
      have hsub : 2 / ε ^ 2 ≤ 4 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
      have h4 : 4 / ε ^ 2 = (2 / ε) ^ 2 := by ring
      have hle2 : 2 / ε ≤ 2 + 2 / ε := le_add_of_nonneg_left (by norm_num)
      have h5 : (2 / ε) ^ 2 ≤ (2 + 2 / ε) ^ 2 := by nlinarith only [hinv_e, hle2]
      exact hsub.trans (h4 ▸ h5)
    have hfa_def : fa = w₁ 0 ^ 2 + w₁ 1 ^ 2 := rfl
    have hfb_def : fb = w₂ 0 ^ 2 + w₂ 1 ^ 2 := rfl
    intro i j
    fin_cases i <;> fin_cases j
    · change M.1 0 0 ^ 2 ≤ _; rw [hM00]
      exact le_trans (by rw [hfa_def]; exact le_add_of_nonneg_right (sq_nonneg _)) (hfac_le2.trans h2_le)
    · change M.1 0 1 ^ 2 ≤ _; rw [hM01]
      exact le_trans (by rw [hfb_def]; exact le_add_of_nonneg_right (sq_nonneg _)) (hbd_le.trans h2e_le)
    · change M.1 1 0 ^ 2 ≤ _; rw [hM10]
      exact le_trans (by rw [hfa_def]; exact le_add_of_nonneg_left (sq_nonneg _)) (hfac_le2.trans h2_le)
    · change M.1 1 1 ^ 2 ≤ _; rw [hM11]
      exact le_trans (by rw [hfb_def]; exact le_add_of_nonneg_left (sq_nonneg _)) (hbd_le.trans h2e_le)
  intro i j
  have hsq := hsq_bound i j
  rw [← sq_abs] at hsq
  nlinarith only [abs_nonneg (M.1 i j), hB_pos, hsq]

end OMA.BugeaudR2H1

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

local instance (F : Type) [CommRing F] [TopologicalSpace F] : TopologicalSpace SL(2, F) :=
  inferInstanceAs (TopologicalSpace {M : Matrix (Fin 2) (Fin 2) F // M.det = 1})

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R2.H1 := by
  intro p hp δ hδ hδ1
  let realEmbedding : Localization.Away (p : ℤ) →+* ℝ :=
    IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℝ) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (show (p : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
  let padicEmbedding : Localization.Away (p : ℤ) →+* ℚ_[p] :=
    IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℚ_[p]) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (show (p : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
  let diagonalLattice : Subgroup (SL(2, ℝ) × SL(2, ℚ_[p])) :=
    ((map (n := Fin 2) realEmbedding).prod (map (n := Fin 2) padicEmbedding)).range
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hp_gt1)
  rw [inv_pow] at hk
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  let ε : ℝ := δ / (p : ℝ) ^ k
  have hε : 0 < ε := div_pos hδ hpk_pos
  let B : ℝ := 2 + 2 / ε
  let C_inf : Set SL(2, ℝ) := {g | ∀ i j : Fin 2, g.1 i j ∈ Set.Icc (-B) B}
  let C_p : Set SL(2, ℚ_[p]) := {g | ∀ i j : Fin 2, g.1 i j ∈ Metric.closedBall (0 : ℚ_[p]) 1}
  have hC_inf : IsCompact C_inf := OMA.BugeaudR2H1.isCompact_sl2_box isCompact_Icc
  have hC_p : IsCompact C_p := OMA.BugeaudR2H1.isCompact_sl2_box (isCompact_closedBall 0 1)
  let K : Set ((SL(2, ℝ) × SL(2, ℚ_[p])) ⧸ diagonalLattice) :=
    QuotientGroup.mk '' (C_inf ×ˢ C_p)
  refine ⟨K, (hC_inf.prod hC_p).image continuous_quotient_mk', ?_⟩
  intro ξ _ hno m r hr
  have hno_unfold : ¬ ∃ (m : ℕ) (q b : ℚ) (r : ℝ), (q ≠ 0 ∨ b ≠ 0) ∧
      (∃ (a : ℤ) (d : ℕ), q = (a : ℚ) / (p : ℚ) ^ d) ∧
      (∃ (a : ℤ) (d : ℕ), b = (a : ℚ) / (p : ℚ) ^ d) ∧ 1 ≤ r ∧
      |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ ∧
      r * |(q : ℝ) * ξ - (b : ℝ)| < δ ∧
      (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ ∧
      (padicNorm p b : ℝ) < δ := hno
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hpℝ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpℚ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let tScale : ℝ := r * (p : ℝ) ^ m
  have htScale : tScale ≠ 0 := mul_ne_zero hr₀ (pow_ne_zero _ hpℝ)
  let padicScale : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hPadicScale : padicScale ≠ 0 := pow_ne_zero _ hpℚ
  let uTrans : SL(2, ℝ) := transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero ξ
  let g_inf : SL(2, ℝ) := diag2 tScale⁻¹ (inv_ne_zero htScale) * uTrans
  let g_p : SL(2, ℚ_[p]) := diag2 padicScale⁻¹ (inv_ne_zero hPadicScale)
  let uP : (Localization.Away (p : ℤ))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : ℤ)) (p : ℤ)).unit
  let uP_val : Localization.Away (p : ℤ) := (uP : Localization.Away (p : ℤ))
  let uP_inv : Localization.Away (p : ℤ) := ((uP⁻¹ : (Localization.Away (p : ℤ))ˣ) : Localization.Away (p : ℤ))
  have hmul1 : uP_val * uP_inv = 1 := Units.mul_inv uP
  have huP_real : realEmbedding uP_val = (p : ℝ) := by
    change IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℝ) _
      (algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ)) = (p : ℝ)
    rw [IsLocalization.Away.lift_eq]
    simp
  have huP_inv_real : realEmbedding uP_inv = (p : ℝ)⁻¹ := by
    have hm : realEmbedding uP_val * realEmbedding uP_inv = 1 := by
      rw [← map_mul, hmul1, map_one]
    rw [huP_real] at hm
    exact eq_inv_of_mul_eq_one_right hm
  have huP_padic : padicEmbedding uP_val = (p : ℚ_[p]) := by
    change IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℚ_[p]) _
      (algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ)) = (p : ℚ_[p])
    rw [IsLocalization.Away.lift_eq]
    simp
  have huP_inv_padic : padicEmbedding uP_inv = (p : ℚ_[p])⁻¹ := by
    have hm : padicEmbedding uP_val * padicEmbedding uP_inv = 1 := by
      rw [← map_mul, hmul1, map_one]
    rw [huP_padic] at hm
    exact eq_inv_of_mul_eq_one_right hm
  let γ₀ : SL(2, Localization.Away (p : ℤ)) :=
    ⟨!![uP_val ^ m, 0; 0, uP_inv ^ m], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
        ← mul_pow, hmul1, one_pow]⟩
  let A : SL(2, ℝ) := g_inf * map realEmbedding γ₀
  have hA_entries : A.1 0 0 = r⁻¹ ∧ A.1 0 1 = 0 ∧
      A.1 1 0 = r * (p : ℝ) ^ (2 * m) * ξ ∧ A.1 1 1 = r := by
    have h2m : (p : ℝ) ^ (2 * m) = (p : ℝ) ^ m * (p : ℝ) ^ m := by
      rw [two_mul, pow_add]
    have hg00 : g_inf.1 0 0 = (r * (p : ℝ) ^ m)⁻¹ := by
      simp [g_inf, uTrans, tScale, diag2_coe', transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
    have hg01 : g_inf.1 0 1 = 0 := by
      simp [g_inf, uTrans, diag2_coe', transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
    have hg10 : g_inf.1 1 0 = r * (p : ℝ) ^ m * ξ := by
      simp [g_inf, uTrans, tScale, diag2_coe', transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
    have hg11 : g_inf.1 1 1 = r * (p : ℝ) ^ m := by
      simp [g_inf, uTrans, tScale, diag2_coe', transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
    have hm00 : (map realEmbedding γ₀).1 0 0 = (p : ℝ) ^ m := by
      change realEmbedding (uP_val ^ m) = (p : ℝ) ^ m
      rw [map_pow, huP_real]
    have hm01 : (map realEmbedding γ₀).1 0 1 = 0 := by
      change realEmbedding 0 = 0; exact map_zero _
    have hm10 : (map realEmbedding γ₀).1 1 0 = 0 := by
      change realEmbedding 0 = 0; exact map_zero _
    have hm11 : (map realEmbedding γ₀).1 1 1 = ((p : ℝ) ^ m)⁻¹ := by
      change realEmbedding (uP_inv ^ m) = ((p : ℝ) ^ m)⁻¹
      rw [map_pow, huP_inv_real, inv_pow]
    have hmul : ∀ i j : Fin 2, A.1 i j =
        g_inf.1 i 0 * (map realEmbedding γ₀).1 0 j +
        g_inf.1 i 1 * (map realEmbedding γ₀).1 1 j := by
      intro i j
      exact Matrix.mul_apply.trans (Fin.sum_univ_two _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmul 0 0, hg00, hg01, hm00, hm10, zero_mul, add_zero]
      field_simp
    · rw [hmul 0 1, hg01, hm01, mul_zero, zero_mul, add_zero]
    · rw [hmul 1 0, hg10, hg11, hm00, hm10, mul_zero, add_zero, h2m]; ring
    · rw [hmul 1 1, hg10, hg11, hm01, hm11, mul_zero, zero_add]
      field_simp
  have hgp_eq : g_p * map padicEmbedding γ₀ = 1 := by
    have hm00 : (map padicEmbedding γ₀).1 0 0 = (p : ℚ_[p]) ^ m := by
      change padicEmbedding (uP_val ^ m) = (p : ℚ_[p]) ^ m
      rw [map_pow, huP_padic]
    have hm01 : (map padicEmbedding γ₀).1 0 1 = 0 := by
      change padicEmbedding 0 = 0; exact map_zero _
    have hm10 : (map padicEmbedding γ₀).1 1 0 = 0 := by
      change padicEmbedding 0 = 0; exact map_zero _
    have hm11 : (map padicEmbedding γ₀).1 1 1 = ((p : ℚ_[p]) ^ m)⁻¹ := by
      change padicEmbedding (uP_inv ^ m) = ((p : ℚ_[p]) ^ m)⁻¹
      rw [map_pow, huP_inv_padic, inv_pow]
    have hmul : ∀ i j : Fin 2, (g_p * map padicEmbedding γ₀).1 i j =
        g_p.1 i 0 * (map padicEmbedding γ₀).1 0 j +
        g_p.1 i 1 * (map padicEmbedding γ₀).1 1 j :=
      fun i j => Matrix.mul_apply.trans (Fin.sum_univ_two _)
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rw [hmul] <;>
      simp [g_p, padicScale, diag2_coe', hm00, hm01, hm10, hm11, pow_ne_zero m hpℚ]
  have hshort : ∀ a c : ℤ, (a ≠ 0 ∨ c ≠ 0) →
      ε ^ 2 ≤ (A.1.mulVec ![(a : ℝ), (c : ℝ)] 0) ^ 2 +
        (A.1.mulVec ![(a : ℝ), (c : ℝ)] 1) ^ 2 := by
    intro a c hac
    by_contra hlt
    push Not at hlt
    let w₀ : ℝ := A.1.mulVec ![(a : ℝ), (c : ℝ)] 0
    let w₁ : ℝ := A.1.mulVec ![(a : ℝ), (c : ℝ)] 1
    have hw0_lt : |w₀| < ε := by
      have hsq : w₀ ^ 2 < ε ^ 2 := by dsimp only [w₀]; nlinarith [sq_nonneg (A.1.mulVec ![(a : ℝ), (c : ℝ)] 1)]
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hε.le)
    have hw1_lt : |w₁| < ε := by
      have hsq : w₁ ^ 2 < ε ^ 2 := by dsimp only [w₁]; nlinarith [sq_nonneg (A.1.mulVec ![(a : ℝ), (c : ℝ)] 0)]
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hε.le)
    have hw0_eq : w₀ = (a : ℝ) / r := by
      dsimp only [w₀]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hA_entries.1, hA_entries.2.1]
      ring
    have hw1_eq : w₁ = r * ((p : ℝ) ^ (2 * m) * (a : ℝ) * ξ - (-(c : ℝ))) := by
      dsimp only [w₁]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hA_entries.2.2.1, hA_entries.2.2.2]
      ring
    let q : ℚ := (p : ℚ) ^ (2 * m + k) * (a : ℚ)
    let b : ℚ := -((p : ℚ) ^ k * (c : ℚ))
    have hqb_nz : q ≠ 0 ∨ b ≠ 0 := by
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      rcases hac with ha | hc
      · left; exact mul_ne_zero (pow_ne_zero _ hpQ) (Int.cast_ne_zero.mpr ha)
      · right; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hpQ) (Int.cast_ne_zero.mpr hc))
    have hq_loc : ∃ (n : ℤ) (d : ℕ), q = (n : ℚ) / (p : ℚ) ^ d :=
      ⟨(p : ℤ) ^ (2 * m + k) * a, 0, by simp [q]⟩
    have hb_loc : ∃ (n : ℤ) (d : ℕ), b = (n : ℚ) / (p : ℚ) ^ d :=
      ⟨-((p : ℤ) ^ k * c), 0, by simp [b]⟩
    have hfirst : |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ := by
      have hqR : (q : ℝ) = (p : ℝ) ^ k * (p : ℝ) ^ (2 * m) * (a : ℝ) := by
        simp only [q, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast]
        rw [pow_add]; ring
      have heq : |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) = (p : ℝ) ^ k * |w₀| := by
        rw [hqR, hw0_eq, abs_mul, abs_mul, abs_of_pos hpk_pos, abs_of_pos (pow_pos hp_pos _),
          abs_div, abs_of_pos hr_pos]
        field_simp [hr₀, pow_ne_zero (2 * m) hpℝ]
      rw [heq]
      calc (p : ℝ) ^ k * |w₀| < (p : ℝ) ^ k * ε := mul_lt_mul_of_pos_left hw0_lt hpk_pos
        _ = δ := by dsimp only [ε]; field_simp [hpk_pos.ne']
    have hsecond : r * |(q : ℝ) * ξ - (b : ℝ)| < δ := by
      have hqR : (q : ℝ) = (p : ℝ) ^ k * ((p : ℝ) ^ (2 * m) * (a : ℝ)) := by
        simp only [q, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast]
        rw [pow_add]; ring
      have hbR : (b : ℝ) = (p : ℝ) ^ k * (-(c : ℝ)) := by
        simp only [b, Rat.cast_neg, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast]
        ring
      have heq : r * |(q : ℝ) * ξ - (b : ℝ)| = (p : ℝ) ^ k * |w₁| := by
        rw [hqR, hbR, hw1_eq, abs_mul, abs_of_pos hr_pos]
        have hfac : (p : ℝ) ^ k * ((p : ℝ) ^ (2 * m) * (a : ℝ)) * ξ - (p : ℝ) ^ k * -(c : ℝ) =
            (p : ℝ) ^ k * ((p : ℝ) ^ (2 * m) * (a : ℝ) * ξ - -(c : ℝ)) := by ring
        rw [hfac, abs_mul, abs_of_pos hpk_pos]
        ring
      rw [heq]
      calc (p : ℝ) ^ k * |w₁| < (p : ℝ) ^ k * ε := mul_lt_mul_of_pos_left hw1_lt hpk_pos
        _ = δ := by dsimp only [ε]; field_simp [hpk_pos.ne']
    haveI : Fact p.Prime := ⟨hp.out⟩
    have hthird : (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ := by
      have hqZ : q = (((p : ℤ) ^ (2 * m + k) * a : ℤ) : ℚ) := by
        simp [q]
      have hnorm : (padicNorm p q : ℝ) ≤ ((p : ℝ) ^ (2 * m + k))⁻¹ := by
        have hm := padicNorm.mul (p := p) ((p : ℚ) ^ (2 * m + k)) (a : ℚ)
        have ha_le : padicNorm p (a : ℚ) ≤ 1 := padicNorm.of_int a
        have hp_pow : padicNorm p ((p : ℚ) ^ (2 * m + k)) = (p : ℚ) ^ (-((2 * m + k : ℕ) : ℤ)) := by
          have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          rw [padicNorm.eq_zpow_of_nonzero (pow_ne_zero _ hpq0), padicValRat.pow,
            padicValRat.self hp.out.one_lt, mul_one]
        have hq_norm : padicNorm p q ≤ (p : ℚ) ^ (-((2 * m + k : ℕ) : ℤ)) := by
          change padicNorm p ((p : ℚ) ^ (2 * m + k) * (a : ℚ)) ≤ _
          rw [hm, hp_pow]
          exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) ha_le
        have hq_real : (padicNorm p q : ℝ) ≤ ((p : ℚ) ^ (-((2 * m + k : ℕ) : ℤ)) : ℝ) := by
          exact_mod_cast hq_norm
        rw [zpow_neg, zpow_natCast] at hq_real
        push_cast at hq_real
        exact hq_real
      calc (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ)
          ≤ (p : ℝ) ^ (2 * m) * ((p : ℝ) ^ (2 * m + k))⁻¹ := by
            exact mul_le_mul_of_nonneg_left hnorm (pow_nonneg hp_pos.le _)
        _ = ((p : ℝ) ^ k)⁻¹ := by
            rw [pow_add, mul_inv, ← mul_assoc]
            field_simp [pow_ne_zero (2 * m) hpℝ, pow_ne_zero k hpℝ]
        _ < δ := hk
    have hfourth : (padicNorm p b : ℝ) < δ := by
      have hm := padicNorm.mul (p := p) ((p : ℚ) ^ k) (c : ℚ)
      have hc_le : padicNorm p (c : ℚ) ≤ 1 := padicNorm.of_int c
      have hp_pow : padicNorm p ((p : ℚ) ^ k) = (p : ℚ) ^ (-(k : ℤ)) := by
        have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        rw [padicNorm.eq_zpow_of_nonzero (pow_ne_zero _ hpq0), padicValRat.pow,
          padicValRat.self hp.out.one_lt, mul_one]
      have hb_norm : padicNorm p b ≤ (p : ℚ) ^ (-(k : ℤ)) := by
        change padicNorm p (-((p : ℚ) ^ k * (c : ℚ))) ≤ _
        rw [padicNorm.neg, hm, hp_pow]
        exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) hc_le
      have hb_real : (padicNorm p b : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ := by
        have h1 : (padicNorm p b : ℝ) ≤ ((p : ℚ) ^ (-(k : ℤ)) : ℝ) := by exact_mod_cast hb_norm
        rw [zpow_neg, zpow_natCast] at h1
        push_cast at h1
        exact h1
      exact hb_real.trans_lt hk
    exact hno_unfold ⟨m, q, b, r, hqb_nz, hq_loc, hb_loc, hr, hfirst, hsecond, hthird, hfourth⟩
  obtain ⟨γ₁, hγ₁⟩ := OMA.BugeaudR2H1.exists_sl2_int_reduced A hε hshort
  let γ : SL(2, Localization.Away (p : ℤ)) :=
    γ₀ * map (algebraMap ℤ (Localization.Away (p : ℤ))) γ₁
  have hreal_comp : realEmbedding.comp (algebraMap ℤ (Localization.Away (p : ℤ))) = Int.castRingHom ℝ :=
    IsLocalization.Away.lift_comp (p : ℤ) _
  have hpadic_comp : padicEmbedding.comp (algebraMap ℤ (Localization.Away (p : ℤ))) = Int.castRingHom ℚ_[p] :=
    IsLocalization.Away.lift_comp (p : ℤ) _
  have hmap_real : map realEmbedding (map (algebraMap ℤ (Localization.Away (p : ℤ))) γ₁) =
      map (Int.castRingHom ℝ) γ₁ := by
    apply Subtype.ext
    ext i j
    simp [map_apply_coe]
  have hmap_padic : map padicEmbedding (map (algebraMap ℤ (Localization.Away (p : ℤ))) γ₁) =
      map (Int.castRingHom ℚ_[p]) γ₁ := by
    apply Subtype.ext
    ext i j
    simp [map_apply_coe]
  have hg_inf_mem : g_inf * map realEmbedding γ ∈ C_inf := by
    intro i j
    have heq : g_inf * map realEmbedding γ = A * map (Int.castRingHom ℝ) γ₁ := by
      dsimp only [γ, A]
      rw [map_mul, ← mul_assoc, hmap_real]
    rw [heq]
    exact abs_le.mp (hγ₁ i j)
  have hg_p_mem : g_p * map padicEmbedding γ ∈ C_p := by
    intro i j
    have heq : g_p * map padicEmbedding γ = map (Int.castRingHom ℚ_[p]) γ₁ := by
      dsimp only [γ]
      rw [map_mul, ← mul_assoc, hgp_eq, one_mul, hmap_padic]
    rw [heq, Metric.mem_closedBall, dist_zero_right]
    simp only [map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    let _ : Fact p.Prime := ⟨hp.out⟩
    have hz : ((γ₁.1 i j : ℤ) : ℚ_[p]) = (((γ₁.1 i j : ℤ) : ℤ_[p]) : ℚ_[p]) := by simp
    rw [hz]
    exact PadicInt.norm_le_one _
  refine ⟨(g_inf * map realEmbedding γ, g_p * map padicEmbedding γ), ⟨hg_inf_mem, hg_p_mem⟩, ?_⟩
  change QuotientGroup.mk (s := diagonalLattice) (g_inf * map realEmbedding γ, g_p * map padicEmbedding γ) =
    QuotientGroup.mk (s := diagonalLattice) (g_inf, g_p)
  rw [QuotientGroup.eq]
  refine ⟨γ⁻¹, ?_⟩
  apply Prod.ext
  · simp [map_inv]
  · simp [map_inv]
