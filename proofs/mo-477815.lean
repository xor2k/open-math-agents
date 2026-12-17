import OMAStatements.S_mo_477815

open OMA.S_mo_477815

namespace Quadratic
variable {n : ℕ}

private lemma fixed (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → Fin n → ℝ)
    (hc : IsCompact S) (hf : Continuous F)
    (hm : Set.MapsTo F S S) (hmono : MonotoneOn F S)
    (ht : ∃ t ∈ S, F t ≤ t) : ∃ x ∈ S, F x = x := by
  obtain ⟨t, ht, h⟩ := ht
  obtain ⟨x, ⟨hx, hle⟩, hmin⟩ :=
    (hc.inter_right (isClosed_le hf continuous_id)).exists_isMinOn
      ⟨t, ht, h⟩ (f := fun z => ∑ i, z i) (by fun_prop)
  change F x ≤ x at hle
  refine ⟨x, hx, le_antisymm hle ?_⟩
  have hh := hmin (show F x ∈ S ∩ {z | F z ≤ id z} from
    ⟨hm hx, hmono (hm hx) hx hle⟩)
  intro i
  by_contra! hi
  exact (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩).not_ge hh

private lemma exponents [Nonempty (Fin n)] (d : Fin n → ℕ) (B : Fin n → Fin n → ℕ)
    (had : admissible d B) (s : Fin n → ℝ) (hs : feasible d B s) :
    ∃ v : Fin n → ℝ, ∀ i, (d i : ℝ) * v i < ∑ j, (B i j : ℝ) * v j := by
  let w := fun i => ∑ j, (B j i : ℝ) * s j
  have sp := fun i => (hs i).1
  have wp : ∀ i, 0 < w i := fun i =>
    lt_of_le_of_lt (by have := sp i; positivity) (hs i).2
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  let L := fun (x : Fin n → ℝ) i => ∑ j, (B i j : ℝ) * x j
  let F := fun x i => min 1 (s i * L x i / w i)
  let W := fun x : Fin n → ℝ => ∑ i, w i * x i
  let S := Set.Icc (0 : Fin n → ℝ) 1 ∩ {x | w k ≤ W x}
  have top : (1 : Fin n → ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    change w k ≤ ∑ i, w i * 1
    simpa using Finset.single_le_sum (f := w) (fun i _ => (wp i).le) (Finset.mem_univ k)
  have bd : ∀ x, F x ≤ 1 := fun x i => min_le_left _ _
  have maps : Set.MapsTo F S S := by
    intro x hx
    have xp : ∀ i, 0 ≤ x i := hx.1.1
    have fp : ∀ i, 0 ≤ F x i := by
      intro i
      unfold F L
      have := sp i
      have := wp i
      exact le_min zero_le_one (div_nonneg (mul_nonneg (sp i).le
        (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (xp j))) (wp i).le)
    refine ⟨⟨fp, bd x⟩, ?_⟩
    change w k ≤ W (F x)
    by_cases h : ∃ i, F x i = 1
    · obtain ⟨i, hi⟩ := h
      exact (hk i (Finset.mem_univ _)).trans (by
        simpa [hi] using Finset.single_le_sum (s := Finset.univ)
          (f := fun j => w j * F x j) (fun j _ => mul_nonneg (wp j).le (fp j))
          (Finset.mem_univ i))
    push Not at h
    apply le_trans (show w k ≤ W x from hx.2)
    apply le_of_eq
    calc
      W x = ∑ i, s i * L x i := by
        unfold W w L
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = W (F x) := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : s i * L x i / w i ≤ 1 := le_of_not_ge fun hh =>
          h i (min_eq_left hh)
        unfold F
        rw [min_eq_right hi, mul_div_cancel₀ _ (wp i).ne']
  have mono : MonotoneOn F S := by
    intro x _ y _ h i
    unfold F L
    exact min_le_min le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h j) (by positivity)) (sp i).le) (wp i).le)
  obtain ⟨v, hv, he⟩ := fixed S F
    (isCompact_Icc.inter_right (isClosed_le continuous_const (by unfold W; fun_prop)))
    (by unfold F L; fun_prop (disch := exact (wp _).ne')) maps mono ⟨1, top, bd 1⟩
  have vp : ∀ i, 0 ≤ v i := hv.1.1
  have eq : ∀ i, min 1 (s i * L v i / w i) = v i := congrFun he
  have pos : ∀ i, 0 < v i := by
    intro i
    by_contra! hi
    have hz : ∀ j, v j = 0 := by
      intro j
      induction had.2 i j with
      | refl => exact le_antisymm hi (vp i)
      | @tail a b hab hab' ih =>
        by_contra hb
        have hl : 0 < L v a := Finset.sum_pos'
          (fun j _ => mul_nonneg (by positivity) (vp j))
          ⟨b, Finset.mem_univ _, mul_pos (by exact_mod_cast hab') (lt_of_le_of_ne (vp b) (Ne.symm hb))⟩
        have hh := lt_min (by norm_num : (0 : ℝ) < 1) (div_pos (mul_pos (sp a) hl) (wp a))
        rw [eq a, ih] at hh
        exact lt_irrefl _ hh
    have hh : w k ≤ W v := hv.2
    exact (wp k).not_ge (by simpa [W, hz] using hh)
  refine ⟨v, fun i => ?_⟩
  have hi := (le_div_iff₀ (wp i)).mp (show v i ≤ s i * L v i / w i by
    exact (eq i).symm.le.trans (min_le_right _ _))
  have hh := mul_lt_mul_of_pos_left (show (d i : ℝ) * s i < w i from (hs i).2) (pos i)
  change _ < L v i
  apply lt_of_mul_lt_mul_left _ (sp i).le
  nlinarith only [hh, hi]

end Quadratic

open Quadratic

theorem OMA.solution : type_of% @OMA.S_mo_477815.main := by
  intro n d B a had ha h
  obtain ⟨s, hs⟩ := h
  cases isEmpty_or_nonempty (Fin n) with
  | inl he => exact ⟨1, isEmptyElim, isEmptyElim⟩
  | inr hn =>
    obtain ⟨v, hv⟩ := exponents d B had s hs
    let u := fun i => Real.exp (-v i)
    let P := fun (x : Fin n → ℝ) i => ∏ j, x j ^ B i j
    have up : ∀ i, 0 < u i := fun i => Real.exp_pos _
    have gap : ∀ i, P u i < u i ^ d i := by
      intro i
      unfold P u
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, mul_neg, Finset.sum_neg_distrib]
      exact Real.exp_lt_exp.mpr (neg_lt_neg (hv i))
    let r := fun i => (u i ^ d i - P u i) * a i / s i
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    have rp : 0 < r k := div_pos (mul_pos (sub_pos.mpr (gap k)) (ha k)) (hs k).1
    let T := fun x i => P x i + r k * s i / a i
    let F := fun x i => if d i = 1 then T x i else Real.sqrt (T x i)
    let S := Set.Icc (0 : Fin n → ℝ) u
    have deg (i) (hi : d i ≠ 1) : d i = 2 := ((had.1 i).2.resolve_left
      (fun h => hi h.1)).1
    have tp (x) (hx : x ∈ S) (i) : 0 < T x i :=
      add_pos_of_nonneg_of_pos (Finset.prod_nonneg fun j _ =>
        pow_nonneg (show 0 ≤ x j from hx.1 j) _)
        (div_pos (mul_pos rp (hs i).1) (ha i))
    have fp (x) (hx : x ∈ S) (i) : 0 < F x i := by
      unfold F
      split
      · exact tp x hx i
      · exact Real.sqrt_pos.2 (tp x hx i)
    have hu : u ∈ S := ⟨fun i => (up i).le, le_rfl⟩
    have ub : F u ≤ u := by
      intro i
      have hti : T u i ≤ u i ^ d i := by
        apply add_le_of_le_sub_left
        exact (div_le_iff₀ (ha i)).2 ((le_div_iff₀ (hs i).1).1 (hk i (Finset.mem_univ _)))
      unfold F
      split <;> rename_i hi
      · simpa [hi] using hti
      · exact Real.sqrt_le_iff.mpr ⟨(up i).le, by simpa [deg i hi] using hti⟩
    have mono : MonotoneOn F S := by
      intro x hx y _ hxy i
      have ht : T x i ≤ T y i := by
        apply add_le_add_left
        exact Finset.prod_le_prod (fun j _ => pow_nonneg (show 0 ≤ x j from hx.1 j) _)
          (fun j _ => pow_le_pow_left₀ (hx.1 j) (hxy j) _)
      unfold F
      split
      · exact ht
      · exact Real.sqrt_le_sqrt ht
    have fc : Continuous F := by
      apply continuous_pi
      intro i
      unfold F
      split <;> unfold T P <;> fun_prop
    obtain ⟨x, hx, he⟩ := fixed S F isCompact_Icc fc
      (fun x hx => ⟨fun i => (fp x hx i).le, (mono hx hu hx.2).trans ub⟩)
      mono ⟨u, hu, ub⟩
    have sl : ∀ i, slack d B a x i = r k * s i := by
      intro i
      have hxpow : x i ^ d i = T x i := by
        rw [← congrFun he i]
        unfold F
        split <;> rename_i hi
        · simp [hi]
        · rw [deg i hi, Real.sq_sqrt (tp x hx i).le]
      change a i * (x i ^ d i - P x i) = _
      rw [hxpow]
      unfold T
      rw [add_sub_cancel_left, mul_div_cancel₀ _ (ha i).ne']
    refine ⟨x, fun i => by rw [← congrFun he i]; exact fp x hx i, fun i => ?_⟩
    simp_rw [sl]
    refine ⟨mul_pos rp (hs i).1, ?_⟩
    simp_rw [mul_left_comm (↑(B _ _) : ℝ) (r k), ← Finset.mul_sum,
      mul_left_comm (↑(d i) : ℝ) (r k)]
    exact mul_lt_mul_of_pos_left (hs i).2 rp
