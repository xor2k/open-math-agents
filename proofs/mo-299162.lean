import OMAStatements.S_mo_299162
open OMA.S_mo_299162
open scoped BigOperators

noncomputable def paveDist {N : ℕ} (x y : Fin N) : ℝ :=
  |(x.val : ℝ) - (y.val : ℝ)|

def paveShift {N n : ℕ} (s : ℕ) (hs : s + n ≤ N) (t : Fin n) : Fin N :=
  ⟨s + t.val, by omega⟩

lemma paveShift_inj {N n : ℕ} (s : ℕ) (hs : s + n ≤ N) :
    Function.Injective (paveShift s hs) := by
  intro i j h
  have hv := congrArg Fin.val h
  change s + i.val = s + j.val at hv
  exact Fin.ext (by omega)

lemma paveDist_shift {N n : ℕ} (s : ℕ) (hs : s + n ≤ N) (i j : Fin n) :
    paveDist (paveShift s hs i) (paveShift s hs j) = paveDist i j := by
  unfold paveDist
  change |((s + i.val : ℕ) : ℝ) - ((s + j.val : ℕ) : ℝ)| = _
  push_cast
  ring_nf

lemma paveDist_tri {N : ℕ} (i j k : Fin N) :
    paveDist i k ≤ paveDist i j + paveDist j k := by
  unfold paveDist
  exact abs_sub_le _ _ _

lemma paveEntry {N n : ℕ} (s : ℕ) (hs : s + n ≤ N)
    (a : ℤ) (v : ℝ → ℝ) (θ ω E : ℝ) (i j : Fin n) :
    schrodingerMat v θ ω E a N (paveShift s hs i) (paveShift s hs j) =
      schrodingerMat v θ ω E (a + (s : ℤ)) n i j := by
  have h₁ : ((paveShift s hs i : Fin N) : ℤ) = (s : ℤ) + (i : ℤ) := by
    change ((s + i.val : ℕ) : ℤ) = _
    push_cast
    rfl
  have h₂ : ((paveShift s hs j : Fin N) : ℤ) = (s : ℤ) + (j : ℤ) := by
    change ((s + j.val : ℕ) : ℤ) = _
    push_cast
    rfl
  have h₃ : (paveShift s hs i = paveShift s hs j) ↔ i = j :=
    (paveShift_inj s hs).eq_iff
  unfold schrodingerMat
  rw [h₁, h₂]
  have h₄ : (s : ℤ) + (i : ℤ) = (s : ℤ) + (j : ℤ) + 1 ↔ (i : ℤ) = (j : ℤ) + 1 := by omega
  have h₅ : (s : ℤ) + (i : ℤ) + 1 = (s : ℤ) + (j : ℤ) ↔ (i : ℤ) + 1 = (j : ℤ) := by omega
  simp only [h₃, h₄, h₅]
  rw [add_assoc a]

lemma paveCross {N n : ℕ} (s : ℕ) (hs : s + n ≤ N)
    (a : ℤ) (v : ℝ → ℝ) (θ ω E : ℝ) (t : Fin n) (y : Fin N)
    (hy : ¬ (s ≤ y.val ∧ y.val < s + n)) :
    schrodingerMat v θ ω E a N (paveShift s hs t) y ≠ 0 →
      (y.val + 1 = s ∧ t.val = 0) ∨ (y.val = s + n ∧ t.val + 1 = n) := by
  intro h
  have hne : paveShift s hs t ≠ y := by
    intro he
    have hv := congrArg Fin.val he
    change s + t.val = y.val at hv
    have ht := t.isLt
    omega
  unfold schrodingerMat at h
  simp only [hne, if_false, add_zero] at h
  change (if ((s + t.val : ℕ) : ℤ) = (y.val : ℤ) + 1 then (1 : ℝ) else 0) +
    (if ((s + t.val : ℕ) : ℤ) + 1 = (y.val : ℤ) then 1 else 0) ≠ 0 at h
  have ht := t.isLt
  split at h <;> split at h <;> first | omega | norm_num at h

lemma paveCross_value {N n : ℕ} (s : ℕ) (hs : s + n ≤ N)
    (a : ℤ) (v : ℝ → ℝ) (θ ω E : ℝ) (t : Fin n) (y : Fin N)
    (h : (y.val + 1 = s ∧ t.val = 0) ∨ (y.val = s + n ∧ t.val + 1 = n)) :
    schrodingerMat v θ ω E a N (paveShift s hs t) y = 1 ∧
      paveDist (paveShift s hs t) y = 1 := by
  have hv : (paveShift s hs t).val = s + t.val := rfl
  have hne : paveShift s hs t ≠ y := by
    intro he
    have hz := congrArg Fin.val he
    omega
  have hk : (paveShift s hs t : ℤ) = ((s + t.val : ℕ) : ℤ) := rfl
  constructor
  · unfold schrodingerMat
    rw [hk]
    rcases h with h | h
    · have h₁ : ((s + t.val : ℕ) : ℤ) = (y : ℤ) + 1 := by omega
      have h₂ : ¬ (((s + t.val : ℕ) : ℤ) + 1 = (y : ℤ)) := by omega
      rw [if_neg h₂, if_pos h₁, if_neg hne, add_zero, add_zero]
    · have h₁ : ¬ (((s + t.val : ℕ) : ℤ) = (y : ℤ) + 1) := by omega
      have h₂ : ((s + t.val : ℕ) : ℤ) + 1 = (y : ℤ) := by omega
      simp only [h₁, h₂, hne, if_true, if_false, add_zero, zero_add]
  · unfold paveDist
    rw [hv]
    rcases h with ⟨h, ht⟩ | ⟨h, ht⟩
    · have hh : s + t.val = y.val + 1 := by omega
      rw [hh]
      push_cast
      ring_nf
      norm_num
    · have hh : y.val = s + t.val + 1 := by omega
      rw [hh]
      push_cast
      ring_nf
      norm_num

set_option maxHeartbeats 600000 in
lemma paveLocal {N n : ℕ} (s : ℕ) (hs : s + n ≤ N)
    (a : ℤ) (v : ℝ → ℝ) (θ ω E c η : ℝ) (hc : 0 ≤ c)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L * schrodingerMat v θ ω E (a + (s : ℤ)) n = 1)
    (hdec : ∀ i j, |L i j| < Real.exp (-c * paveDist i j + η))
    (i : Fin n) (u : Fin N → ℝ) :
    ∃ (S : Finset (Fin N)) (R : Fin N → ℝ),
      S.card ≤ 2 ∧
      (∀ y ∈ S, ¬ (s ≤ y.val ∧ y.val < s + n)) ∧
      (∀ y ∈ S, |R y| ≤ Real.exp (-c * paveDist (paveShift s hs i) y + η + c)) ∧
      u (paveShift s hs i) =
        (∑ t, L i t * (schrodingerMat v θ ω E a N).mulVec u (paveShift s hs t)) -
          ∑ y ∈ S, R y * u y := by
  classical
  let A := schrodingerMat v θ ω E a N
  let e := paveShift s hs
  let x := e i
  let S := Finset.univ.filter (fun y : Fin N => y.val + 1 = s ∨ y.val = s + n)
  let F (y : Fin N) := ∑ t, L i t * A (e t) y
  have hsimp (y : Fin N) : y ∈ S ↔ y.val + 1 = s ∨ y.val = s + n := by
    simp [S]
  have hcard : S.card ≤ 2 := by
    calc
      S.card = (S.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ ({s - 1, s + n} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        have hh := (hsimp y).mp hy
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      _ ≤ 2 := by
        calc
          _ ≤ ({s + n} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
  have hout (y : Fin N) (hy : y ∈ S) : ¬ (s ≤ y.val ∧ y.val < s + n) := by
    have hh := (hsimp y).mp hy
    omega
  have hcros (y : Fin N) (hy : ¬ (s ≤ y.val ∧ y.val < s + n)) (t : Fin n)
      (ht : A (e t) y ≠ 0) :=
    paveCross s hs a v θ ω E t y hy ht
  have hF (y : Fin N) :
      F y = (if x = y then 1 else 0) + (if y ∈ S then F y else 0) := by
    by_cases hy : s ≤ y.val ∧ y.val < s + n
    · let j : Fin n := ⟨y.val - s, by omega⟩
      have hj : e j = y := Fin.ext (by
        change s + (y.val - s) = y.val
        omega)
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hL
      change (∑ t, L i t * schrodingerMat v θ ω E (a + (s : ℤ)) n t j) = _ at hh
      have heq : F y = if i = j then 1 else 0 := by
        rw [← hj]
        change (∑ t, L i t * schrodingerMat v θ ω E a N (e t) (e j)) = _
        simp only [e, paveEntry]
        simpa [Matrix.one_apply] using hh
      have hj' : x = y ↔ i = j := by
        rw [← hj]
        exact (paveShift_inj s hs).eq_iff
      simp only [heq, hj', if_neg (fun h => hout y h hy), add_zero]
    · have hxy : x ≠ y := by
        intro h
        have hv := congrArg Fin.val h
        change s + i.val = y.val at hv
        have hi := i.isLt
        omega
      by_cases hys : y ∈ S
      · simp [hxy, hys]
      · have hz : F y = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          have ha : A (e t) y = 0 := by
            by_contra hn
            have hh := hcros y hy t hn
            apply hys
            apply (hsimp y).mpr
            omega
          rw [ha, mul_zero]
        simp [hxy, hys, hz]
  have hbound (y : Fin N) (hy : y ∈ S) :
      |F y| ≤ Real.exp (-c * paveDist x y + η + c) := by
    by_cases hex : ∃ t, A (e t) y ≠ 0
    · obtain ⟨t, ht⟩ := hex
      have htc := hcros y (hout y hy) t ht
      have hval := paveCross_value s hs a v θ ω E t y htc
      have hsum : F y = L i t := by
        unfold F
        rw [Finset.sum_eq_single t]
        · rw [show A (e t) y = 1 from hval.1, mul_one]
        · intro z hz hne
          have ha : A (e z) y = 0 := by
            by_contra hn
            have hzc := hcros y (hout y hy) z hn
            apply hne
            apply Fin.ext
            omega
          rw [ha, mul_zero]
        · simp
      have hdist : paveDist x y ≤ paveDist i t + 1 := by
        calc
          _ ≤ paveDist x (e t) + paveDist (e t) y := paveDist_tri _ _ _
          _ = _ := by rw [show paveDist (e t) y = 1 from hval.2, show paveDist x (e t) = _ from paveDist_shift s hs i t]
      have hmul := mul_le_mul_of_nonneg_left hdist hc
      rw [hsum]
      exact (hdec i t).le.trans (Real.exp_le_exp.mpr (by linarith))
    · have hz : F y = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        have ha : A (e t) y = 0 := by
          by_contra hn
          exact hex ⟨t, hn⟩
        rw [ha, mul_zero]
      rw [hz, abs_zero]
      exact (Real.exp_pos _).le
  refine ⟨S, F, hcard, hout, hbound, ?_⟩
  have hsum :
      (∑ t, L i t * A.mulVec u (e t)) = ∑ y, F y * u y := by
    calc
      _ = ∑ t : Fin n, ∑ y : Fin N, L i t * (A (e t) y * u y) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ y : Fin N, ∑ t : Fin n, L i t * (A (e t) y * u y) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y hy
        change (∑ t, L i t * (A (e t) y * u y)) = (∑ t, L i t * A (e t) y) * u y
        simp only [Finset.sum_mul, mul_assoc]
  change u x = (∑ t, L i t * A.mulVec u (e t)) - _
  rw [hsum]
  have heq :
      (∑ y, F y * u y) = u x + ∑ y ∈ S, F y * u y := by
    have hrewrite : (∑ y, F y * u y) =
        ∑ y, ((if x = y then 1 else 0) + (if y ∈ S then F y else 0)) * u y :=
      Finset.sum_congr rfl (fun y _ => congrArg (· * u y) (hF y))
    rw [hrewrite]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun y => y ∈ S) = S := by ext y; simp
    have hsing : Finset.univ.filter (fun y => x = y) = {x} := by
      ext y
      simp [eq_comm]
    rw [hfilter, hsing, Finset.sum_singleton]
  rw [heq, add_sub_cancel_right]

set_option maxHeartbeats 800000 in
lemma paveEstimate {n N : ℕ} (a : ℤ) (v : ℝ → ℝ) (θ ω E c η : ℝ)
    (hc : 0 < c) (hsmall : η ≤ c * (n : ℝ) / 40)
    (hlarge : c + 4 ≤ c * (n : ℝ) / 40)
    (cover : ∀ x : Fin N, ∃ (s : ℕ) (_hs : s + n ≤ N)
      (L : Matrix (Fin n) (Fin n) ℝ),
      schrodingerMat v θ ω E (a + (s : ℤ)) n * L = 1 ∧
      L * schrodingerMat v θ ω E (a + (s : ℤ)) n = 1 ∧
      (∀ y : Fin N, paveDist x y < (n : ℝ) / 10 → s ≤ y.val ∧ y.val < s + n) ∧
      (∀ i j, |L i j| < Real.exp (-c * paveDist i j + η)))
    (j : Fin N) (u : Fin N → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hu : ∀ y, |(schrodingerMat v θ ω E a N).mulVec u y| ≤
      if y = j then K else 0) :
    ∀ y, |u y| * Real.exp ((c / 2) * paveDist y j) ≤ 2 * (K * Real.exp η) := by
  classical
  let A := schrodingerMat v θ ω E a N
  let w (y : Fin N) := Real.exp ((c / 2) * paveDist y j)
  have hw (y) : 0 < w y := Real.exp_pos _
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ
    (fun y => |u y| * w y) ⟨j, Finset.mem_univ _⟩
  let M := |u x| * w x
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (hw x).le
  have hmax (y) : |u y| * w y ≤ M := hx y (Finset.mem_univ _)
  obtain ⟨s, hs, L, _, hL, hcover, hdec⟩ := cover x
  have hwin : s ≤ x.val ∧ x.val < s + n := by
    apply hcover x
    have hn : (0 : ℝ) ≤ n := by positivity
    have hcn : 0 < c * (n : ℝ) := by linarith
    have hn' : (0 : ℝ) < n := by
      by_contra! h
      have hh := mul_nonpos_of_nonneg_of_nonpos hc.le h
      linarith
    simpa [paveDist] using (show (0 : ℝ) < (n : ℝ) / 10 by positivity)
  let i : Fin n := ⟨x.val - s, by omega⟩
  let e := paveShift s hs
  have hix : e i = x := Fin.ext (by
    change s + (x.val - s) = x.val
    omega)
  obtain ⟨S, R, hcard, hout, hR, heq⟩ :=
    paveLocal s hs a v θ ω E c η hc.le L hL hdec i u
  change u (e i) = (∑ t, L i t * A.mulVec u (e t)) - ∑ y ∈ S, R y * u y at heq
  rw [hix] at heq
  have hf (t : Fin n) (ht : e t ≠ j) : A.mulVec u (e t) = 0 := by
    have hh := hu (e t)
    rw [if_neg ht] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  have hsource : |∑ t, L i t * A.mulVec u (e t)| * w x ≤ K * Real.exp η := by
    by_cases hj : ∃ t, e t = j
    · obtain ⟨t, hty⟩ := hj
      rw [Finset.sum_eq_single t]
      · have hh := hu (e t)
        rw [if_pos hty] at hh
        have hd : paveDist i t = paveDist x j := by
          rw [← hix, ← hty]
          exact (paveDist_shift s hs i t).symm
        have hdist : 0 ≤ paveDist x j := abs_nonneg _
        have hh' : 0 ≤ c * paveDist x j := mul_nonneg hc.le hdist
        calc
          _ = |L i t| * |A.mulVec u (e t)| * w x := by rw [abs_mul]
          _ ≤ (Real.exp (-c * paveDist i t + η) * K) * w x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hdec i t).le hh (abs_nonneg _) (Real.exp_pos _).le) (hw x).le
          _ = K * Real.exp (-c * paveDist i t + η + (c / 2) * paveDist x j) := by
            rw [Real.exp_add (-c * paveDist i t + η) ((c / 2) * paveDist x j)]
            change _ = K * (Real.exp (-c * paveDist i t + η) * w x)
            ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hK
            apply Real.exp_le_exp.mpr
            rw [hd]
            linarith
      · intro t' ht' hne
        have hne' : e t' ≠ j := fun h => hne (paveShift_inj s hs (h.trans hty.symm))
        rw [hf t' hne', mul_zero]
      · simp
    · have hzero : (∑ t, L i t * A.mulVec u (e t)) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [hf t (fun h => hj ⟨t, h⟩), mul_zero]
      rw [hzero, abs_zero, zero_mul]
      exact mul_nonneg hK (Real.exp_pos _).le
  have hquarter : Real.exp (-4 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have hh := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hterm (y : Fin N) (hy : y ∈ S) : |R y * u y| * w x ≤ M / 4 := by
    have hfar : (n : ℝ) / 10 ≤ paveDist x y :=
      le_of_not_gt (fun h => hout y hy (hcover y h))
    have hb := hR y hy
    change |R y| ≤ Real.exp (-c * paveDist (e i) y + η + c) at hb
    rw [hix] at hb
    have htri := mul_le_mul_of_nonneg_left (paveDist_tri x y j) (show 0 ≤ c / 2 by positivity)
    have hfar' := mul_le_mul_of_nonneg_left hfar (show 0 ≤ c / 2 by positivity)
    calc
      _ = |R y| * |u y| * w x := by rw [abs_mul]
      _ ≤ Real.exp (-c * paveDist x y + η + c) * |u y| * w x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) (hw x).le
      _ = |u y| * Real.exp ((-c * paveDist x y + η + c) + (c / 2) * paveDist x j) := by
        rw [Real.exp_add (-c * paveDist x y + η + c) ((c / 2) * paveDist x j)]
        change _ = |u y| * (Real.exp (-c * paveDist x y + η + c) * w x)
        ring
      _ ≤ |u y| * Real.exp ((c / 2) * paveDist y j + (-4)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        linarith
      _ = (|u y| * w y) * Real.exp (-4 : ℝ) := by rw [Real.exp_add, ← mul_assoc]
      _ ≤ M * (1 / 4) := mul_le_mul (hmax y) hquarter (Real.exp_pos _).le hM
      _ = M / 4 := by ring
  have herr : |∑ y ∈ S, R y * u y| * w x ≤ M / 2 := by
    calc
      _ ≤ (∑ y ∈ S, |R y * u y|) * w x :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hw x).le
      _ = ∑ y ∈ S, |R y * u y| * w x := Finset.sum_mul _ _ _
      _ ≤ ∑ _y ∈ S, M / 4 := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (M / 4) := by simp
      _ ≤ 2 * (M / 4) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = M / 2 := by ring
  have hfinal : M ≤ K * Real.exp η + M / 2 := by
    change |u x| * w x ≤ _
    rw [heq]
    calc
      _ ≤ (|∑ t, L i t * A.mulVec u (e t)| + |∑ y ∈ S, R y * u y|) * w x :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (hw x).le
      _ ≤ _ := by rw [add_mul]; exact add_le_add hsource herr
  intro y
  exact (hmax y).trans (by linarith)

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_299162.main := by
  classical
  intro c hc η hη
  have hevent : ∀ᶠ n : ℕ in Filter.atTop, η n / (n : ℝ) < c / 40 :=
    (tendsto_order.1 hη).2 _ (by positivity)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hevent
  obtain ⟨b, hb⟩ := exists_nat_gt (40 * (c + 4) / c)
  have hb' := (div_lt_iff₀ hc).1 hb
  refine ⟨fun n => η n + 2, max m (max b 1), ?_, ?_⟩
  · simp only [add_div]
    simpa using hη.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  intro n N hn hN a v θ ω E cover
  have hnm : m ≤ n := (le_max_left _ _).trans hn
  have hnb : b ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall : η n ≤ c * (n : ℝ) / 40 := by
    have hh := (div_lt_iff₀ hnpos).1 (hm n hnm)
    linarith
  have hlarge : c + 4 ≤ c * (n : ℝ) / 40 := by
    have hh : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnb
    have hh' := mul_le_mul_of_nonneg_right hh hc.le
    linarith
  let A := schrodingerMat v θ ω E a N
  let j₀ : Fin N := ⟨0, by omega⟩
  have hzero (u : Fin N → ℝ) (hu : A.mulVec u = 0) : u = 0 := by
    have hsource (y : Fin N) : |A.mulVec u y| ≤ if y = j₀ then (0 : ℝ) else 0 := by
      simp [hu]
    have hest := paveEstimate a v θ ω E c (η n) hc hsmall hlarge cover
      j₀ u 0 (le_refl 0) hsource
    funext y
    have hy := hest y
    simp only [zero_mul, mul_zero] at hy
    have hp := Real.exp_pos ((c / 2) * paveDist y j₀)
    have hnon : |u y| ≤ 0 := by
      by_contra! h
      exact (not_lt_of_ge hy) (mul_pos h hp)
    exact abs_eq_zero.mp (le_antisymm hnon (abs_nonneg _))
  have hinj : Function.Injective A.mulVecLin := by
    intro f g h
    have hz : A.mulVec (f - g) = 0 := by
      change A.mulVecLin (f - g) = 0
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hzero (f - g) hz)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  have hex (j : Fin N) : ∃ u : Fin N → ℝ, A.mulVec u = fun y => if y = j then 1 else 0 :=
    hsurj _
  choose u hu using hex
  let G : Matrix (Fin N) (Fin N) ℝ := fun i j => u j i
  have hright : A * G = 1 := by
    ext i j
    have hh := congrFun (hu j) i
    change A.mulVec (u j) i = (if i = j then 1 else 0) at hh
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hh
  have hleft : G * A = 1 := by
    have hassoc : A * (G * A) = A * 1 := by rw [← mul_assoc, hright, one_mul, mul_one]
    ext i j
    have hcols : (fun k => (G * A) k j) = fun k => (1 : Matrix (Fin N) (Fin N) ℝ) k j := by
      apply hinj
      funext k
      exact congrFun (congrFun hassoc k) j
    exact congrFun hcols i
  refine ⟨G, hright, hleft, ?_⟩
  intro i j
  have hsource (y : Fin N) : |A.mulVec (u j) y| ≤ if y = j then (1 : ℝ) else 0 := by
    rw [hu]
    by_cases h : y = j <;> simp [h]
  have hest := paveEstimate a v θ ω E c (η n) hc hsmall hlarge cover
    j (u j) 1 zero_le_one hsource i
  rw [one_mul] at hest
  change |u j i| < Real.exp (-(c / 2) * paveDist i j + (η n + 2))
  by_contra! h
  have hp := Real.exp_pos ((c / 2) * paveDist i j)
  apply (not_lt_of_ge (mul_le_mul_of_nonneg_right h hp.le))
  refine hest.trans_lt ?_
  rw [← Real.exp_add, show -(c / 2) * paveDist i j + (η n + 2) + (c / 2) * paveDist i j =
    η n + 2 by ring, Real.exp_add]
  have htwo : (2 : ℝ) < Real.exp 2 := by
    have hh := Real.add_one_le_exp (2 : ℝ)
    linarith
  calc
    _ = Real.exp (η n) * 2 := mul_comm _ _
    _ < _ := mul_lt_mul_of_pos_left htwo (Real.exp_pos _)
