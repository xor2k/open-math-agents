import OMAStatements.S_mo_168954
import Mathlib

namespace OMA.S_mo_168954_proof

noncomputable section

def p3 (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]

@[simp] lemma p3_0 (x y z : ℝ) : p3 x y z 0 = x := rfl
@[simp] lemma p3_1 (x y z : ℝ) : p3 x y z 1 = y := rfl
@[simp] lemma p3_2 (x y z : ℝ) : p3 x y z 2 = z := rfl

def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

def rectSet : Set (Fin 3 → ℝ) :=
  {q | q 2 = 0 ∧ -1 ≤ q 0 ∧ q 0 ≤ 1 ∧ -1 ≤ q 1 ∧ q 1 ≤ 0 ∧
    (q 0 = -1 ∨ q 0 = 1 ∨ q 1 = -1 ∨ q 1 = 0)}

def handleSet (n : ℕ) : Set (Fin 3 → ℝ) :=
  {q | 0 ≤ q 1 ∧ q 1 ≤ 1 ∧ q 2 = rad n * q 1 ∧ -rad n ≤ q 0 ∧ q 0 ≤ rad n ∧
    (q 0 = -rad n ∨ q 0 = rad n ∨ q 1 = 1)}

def spaceSet : Set (Fin 3 → ℝ) :=
  rectSet ∪ ⋃ n : ℕ, handleSet n

abbrev XSpace : Type := spaceSet

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  positivity

lemma rad_le_half (n : ℕ) : rad n ≤ 1 / 2 := by
  unfold rad
  have h : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  exact one_div_le_one_div_of_le (by norm_num) h

lemma rad_strictAnti : StrictAnti rad := by
  intro m n hmn
  unfold rad
  apply one_div_lt_one_div_of_lt
  · positivity
  · exact_mod_cast Nat.add_lt_add_right hmn 2

lemma zero_mem_rectSet : p3 0 0 0 ∈ rectSet := by
  refine ⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩

lemma qbot_mem_rectSet : p3 0 (-1) 0 ∈ rectSet := by
  refine ⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl rfl))⟩

lemma rad_mem_rectSet (n : ℕ) : p3 (rad n) 0 0 ∈ rectSet := by
  have hpos := rad_pos n
  have hle := rad_le_half n
  refine ⟨rfl, by simp; linarith, by simp; linarith, by norm_num, by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩

lemma neg_rad_mem_rectSet (n : ℕ) : p3 (-rad n) 0 0 ∈ rectSet := by
  have hpos := rad_pos n
  have hle := rad_le_half n
  refine ⟨rfl, by simp; linarith, by simp; linarith, by norm_num, by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩

lemma neg_rad_mem_handleSet (n : ℕ) : p3 (-rad n) 0 0 ∈ handleSet n := by
  have hpos := rad_pos n
  refine ⟨by norm_num, by norm_num, by simp, by simp, by simp; linarith, Or.inl rfl⟩

lemma rad_mem_handleSet (n : ℕ) : p3 (rad n) 0 0 ∈ handleSet n := by
  have hpos := rad_pos n
  refine ⟨by norm_num, by norm_num, by simp, by simp; linarith, by simp, Or.inr (Or.inl rfl)⟩

lemma mid_mem_handleSet (n : ℕ) : p3 0 1 (rad n) ∈ handleSet n := by
  have hpos := rad_pos n
  refine ⟨by norm_num, by norm_num, by simp, by simp; linarith, by simp; linarith, Or.inr (Or.inr rfl)⟩

lemma isClosed_handleSet (n : ℕ) : IsClosed (handleSet n) := by
  have hc0 : Continuous fun q : Fin 3 → ℝ => q 0 := continuous_apply 0
  have hc1 : Continuous fun q : Fin 3 → ℝ => q 1 := continuous_apply 1
  have hc2 : Continuous fun q : Fin 3 → ℝ => q 2 := continuous_apply 2
  have h01 : IsClosed {q : Fin 3 → ℝ | 0 ≤ q 1} := isClosed_le continuous_const hc1
  have h11 : IsClosed {q : Fin 3 → ℝ | q 1 ≤ 1} := isClosed_le hc1 continuous_const
  have h21 : IsClosed {q : Fin 3 → ℝ | q 2 = rad n * q 1} :=
    isClosed_eq hc2 (continuous_const.mul hc1)
  have hl0 : IsClosed {q : Fin 3 → ℝ | -rad n ≤ q 0} := isClosed_le continuous_const hc0
  have hr0 : IsClosed {q : Fin 3 → ℝ | q 0 ≤ rad n} := isClosed_le hc0 continuous_const
  have heq : IsClosed {q : Fin 3 → ℝ | q 0 = -rad n ∨ q 0 = rad n ∨ q 1 = 1} :=
    (isClosed_eq hc0 continuous_const).union
      ((isClosed_eq hc0 continuous_const).union (isClosed_eq hc1 continuous_const))
  exact h01.inter (h11.inter (h21.inter (hl0.inter (hr0.inter heq))))

lemma infinite_XSpace : Infinite XSpace := by
  refine Infinite.of_injective
    (fun n : ℕ => (⟨p3 (rad n) 0 0, Or.inl (rad_mem_rectSet n)⟩ : XSpace)) ?_
  intro m n hmn
  have h0 : rad m = rad n := by
    simpa using congr_fun (congr_arg Subtype.val hmn) 0
  exact rad_strictAnti.injective h0

lemma continuous_p3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => p3 (f a) (g a) (h a)) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simpa [p3]

def γRect (t : ℝ) : Fin 3 → ℝ :=
  if t ≤ 1 then p3 (2 * t - 1) 0 0
  else if t ≤ 2 then p3 1 (-(t - 1)) 0
  else if t ≤ 3 then p3 (1 - 2 * (t - 2)) (-1) 0
  else p3 (-1) ((t - 3) - 1) 0

lemma continuous_γRect : Continuous γRect := by
  unfold γRect
  refine Continuous.if_le (continuous_p3 (by fun_prop) continuous_const continuous_const)
    ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (continuous_p3 continuous_const (by fun_prop) continuous_const)
      ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (continuous_p3 (by fun_prop) continuous_const continuous_const)
        (continuous_p3 continuous_const (by fun_prop) continuous_const)
        continuous_id continuous_const ?_
      · intro x hx
        simp [hx]
        norm_num
    · intro x hx
      simp [hx]
      norm_num
  · intro x hx
    simp [hx]
    norm_num

lemma γRect_zero : γRect 0 = p3 (-1) 0 0 := by
  simp [γRect]

lemma γRect_four : γRect 4 = p3 (-1) 0 0 := by
  simp [γRect]
  norm_num

lemma γRect_mem_rectSet {t : ℝ} (ht : t ∈ Set.Icc 0 4) : γRect t ∈ rectSet := by
  rcases ht with ⟨ht0, ht4⟩
  unfold γRect
  split_ifs with h1 h2 h3
  · refine ⟨rfl, by simp; linarith, by simp; linarith, by norm_num, by norm_num,
      Or.inr (Or.inr (Or.inr rfl))⟩
  · refine ⟨rfl, by norm_num, by norm_num, by simp; linarith, by simp; linarith,
      Or.inr (Or.inl rfl)⟩
  · refine ⟨rfl, by simp; linarith, by simp; linarith, by norm_num, by norm_num,
      Or.inr (Or.inr (Or.inl rfl))⟩
  · refine ⟨rfl, by norm_num, by norm_num, by simp; linarith, by simp; linarith,
      Or.inl rfl⟩

lemma exists_mem_Ico_γRect {q : Fin 3 → ℝ} (hq : q ∈ rectSet) :
    ∃ t ∈ Set.Ico 0 4, γRect t = q := by
  rcases hq with ⟨hq2, hq0l, hq0r, hq1l, hq1r, hqeq⟩
  by_cases h10 : q 1 = 0
  · refine ⟨(q 0 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hle1 : (q 0 + 1) / 2 ≤ 1 := by linarith
    ext i
    fin_cases i <;> (simp [γRect, hle1, h10, hq2]; try linarith)
  · by_cases h01 : q 0 = 1
    · refine ⟨1 - q 1, ⟨by linarith, by linarith⟩, ?_⟩
      have hnot1 : ¬ (1 - q 1 ≤ 1) := by linarith [lt_of_le_of_ne hq1r h10]
      have hle2 : 1 - q 1 ≤ 2 := by linarith
      ext i
      fin_cases i <;> simp [γRect, hnot1, hle2, h01, hq2]
    · by_cases h1m1 : q 1 = -1
      · refine ⟨2 + (1 - q 0) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hnot1 : ¬ (2 + (1 - q 0) / 2 ≤ 1) := by linarith
        have hnot2 : ¬ (2 + (1 - q 0) / 2 ≤ 2) := by linarith [lt_of_le_of_ne hq0r h01]
        have hle3 : 2 + (1 - q 0) / 2 ≤ 3 := by linarith
        ext i
        fin_cases i <;> (simp [γRect, hnot1, hnot2, hle3, h1m1, hq2]; try linarith)
      · have h0m1 : q 0 = -1 := by
          rcases hqeq with h | h | h | h
          · exact h
          · exact False.elim (h01 h)
          · exact False.elim (h1m1 h)
          · exact False.elim (h10 h)
        refine ⟨4 + q 1, ⟨by linarith, by linarith [lt_of_le_of_ne hq1r h10]⟩, ?_⟩
        have hlt1 : (1 : ℝ) < 4 + q 1 := by linarith
        have hlt2 : (2 : ℝ) < 4 + q 1 := by linarith
        have hlt3 : (3 : ℝ) < 4 + q 1 := by linarith [lt_of_le_of_ne hq1l (Ne.symm h1m1)]
        ext i
        fin_cases i <;>
          (simp [γRect, not_le.mpr hlt1, not_le.mpr hlt2, not_le.mpr hlt3, h0m1, hq2]; try linarith)

lemma γRect_injOn : Set.InjOn γRect (Set.Ico 0 4) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rcases ht₁ with ⟨ht1_0, ht1_4⟩
  rcases ht₂ with ⟨ht2_0, ht2_4⟩
  have hx := congr_fun heq 0
  have hy := congr_fun heq 1
  unfold γRect at hx hy
  split_ifs at hx hy with h1a h2a h3a h1b h2b h3b h1b' h2b' h3b' h1b'' h2b'' h3b''
  all_goals simp at hx hy
  all_goals linarith

lemma isPreconnected_rectSet_sdiff (q : Fin 3 → ℝ) :
    IsPreconnected (rectSet \ {q}) := by
  by_cases hq : q ∈ rectSet
  · obtain ⟨t₀, ht0, rfl⟩ := exists_mem_Ico_γRect hq
    rcases eq_or_lt_of_le ht0.1 with rfl | ht0_pos
    · have himg : rectSet \ {γRect 0} = γRect '' Set.Ioo 0 4 := by
        ext y
        constructor
        · rintro ⟨hy, hyne⟩
          obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_γRect hy
          have hne0 : t ≠ 0 := by intro h; exact hyne (by subst h; rfl)
          exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hne0), ht.2⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          refine ⟨γRect_mem_rectSet ⟨ht.1.le, ht.2.le⟩, ?_⟩
          intro heq
          have := γRect_injOn ⟨ht.1.le, ht.2⟩ ⟨le_rfl, by norm_num⟩ heq
          linarith [ht.1]
      rw [himg]
      exact isPreconnected_Ioo.image γRect continuous_γRect.continuousOn
    · have himg : rectSet \ {γRect t₀} =
          (γRect '' Set.Ico 0 t₀) ∪ (γRect '' Set.Ioc t₀ 4) := by
        ext y
        constructor
        · rintro ⟨hy, hyne⟩
          obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_γRect hy
          have hne : t ≠ t₀ := by intro h; exact hyne (by subst h; rfl)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨t, ⟨ht.1, hlt⟩, rfl⟩
          · exact Or.inr ⟨t, ⟨hgt, ht.2.le⟩, rfl⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · refine ⟨γRect_mem_rectSet ⟨ht.1, ht.2.le.trans ht0.2.le⟩, ?_⟩
            intro heq
            have := γRect_injOn ⟨ht.1, ht.2.trans ht0.2⟩ ht0 heq
            linarith [ht.2]
          · refine ⟨γRect_mem_rectSet ⟨ht0.1.trans ht.1.le, ht.2⟩, ?_⟩
            intro heq
            rcases eq_or_lt_of_le ht.2 with rfl | ht4
            · rw [γRect_four, ← γRect_zero] at heq
              have := γRect_injOn ⟨le_rfl, by norm_num⟩ ht0 heq
              linarith
            · have := γRect_injOn ⟨ht0.1.trans ht.1.le, ht4⟩ ht0 heq
              linarith [ht.1]
      rw [himg]
      refine IsPreconnected.union (p3 (-1) 0 0) ?_ ?_
        (isPreconnected_Ico.image γRect continuous_γRect.continuousOn)
        (isPreconnected_Ioc.image γRect continuous_γRect.continuousOn)
      · exact ⟨0, ⟨le_rfl, ht0_pos⟩, γRect_zero⟩
      · exact ⟨4, ⟨ht0.2, le_rfl⟩, γRect_four⟩
  · have himg : rectSet \ {q} = γRect '' Set.Icc 0 4 := by
      ext y
      constructor
      · rintro ⟨hy, -⟩
        obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_γRect hy
        exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨γRect_mem_rectSet ht, fun h => hq (h ▸ γRect_mem_rectSet ht)⟩
    rw [himg]
    exact isPreconnected_Icc.image γRect continuous_γRect.continuousOn

def γHandle (n : ℕ) (t : ℝ) : Fin 3 → ℝ :=
  if t ≤ 1 then p3 (-rad n) t (rad n * t)
  else if t ≤ 2 then p3 (-rad n + 2 * rad n * (t - 1)) 1 (rad n)
  else p3 (rad n) (3 - t) (rad n * (3 - t))

lemma continuous_γHandle (n : ℕ) : Continuous (γHandle n) := by
  unfold γHandle
  refine Continuous.if_le (continuous_p3 continuous_const continuous_id (by fun_prop))
    ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (continuous_p3 (by fun_prop) continuous_const continuous_const)
      (continuous_p3 continuous_const (by fun_prop) (by fun_prop))
      continuous_id continuous_const ?_
    · intro x hx
      ext i
      fin_cases i <;> simp [hx] <;> ring
  · intro x hx
    ext i
    fin_cases i <;> simp [hx]

lemma γHandle_zero (n : ℕ) : γHandle n 0 = p3 (-rad n) 0 0 := by
  simp [γHandle]

lemma γHandle_three (n : ℕ) : γHandle n 3 = p3 (rad n) 0 0 := by
  simp [γHandle]
  norm_num

lemma γHandle_mem_handleSet {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 3) :
    γHandle n t ∈ handleSet n := by
  rcases ht with ⟨ht0, ht3⟩
  have hpos := rad_pos n
  unfold γHandle
  split_ifs with h1 h2
  · refine ⟨by simp; try linarith, by simp; try linarith, by simp,
      by simp; try linarith, by simp; try linarith, Or.inl rfl⟩
  · refine ⟨by norm_num, by norm_num, by simp, by simp; nlinarith, by simp; nlinarith,
      Or.inr (Or.inr rfl)⟩
  · refine ⟨by simp; try linarith, by simp; try linarith, by simp,
      by simp; try linarith, by simp; try linarith, Or.inr (Or.inl rfl)⟩

lemma exists_mem_Icc_γHandle {n : ℕ} {q : Fin 3 → ℝ} (hq : q ∈ handleSet n) :
    ∃ t ∈ Set.Icc 0 3, γHandle n t = q := by
  rcases hq with ⟨hq1l, hq1r, hq2, hq0l, hq0r, hqeq⟩
  have hpos := rad_pos n
  by_cases h0l : q 0 = -rad n
  · refine ⟨q 1, ⟨hq1l, by linarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp [γHandle, hq1r, h0l, hq2]
  · by_cases h11 : q 1 = 1
    · have hnonneg : 0 ≤ q 0 + rad n := by linarith
      refine ⟨1 + (q 0 + rad n) / (2 * rad n), ⟨by positivity, ?_⟩, ?_⟩
      · have hdiv : (q 0 + rad n) / (2 * rad n) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith
      · have hnot1 : ¬ (1 + (q 0 + rad n) / (2 * rad n) ≤ 1) := by
          have hpos' : 0 < q 0 + rad n := lt_of_le_of_ne (by linarith) (fun h => h0l (by linarith))
          have hdiv : 0 < (q 0 + rad n) / (2 * rad n) := div_pos hpos' (by positivity)
          linarith
        have hle2 : 1 + (q 0 + rad n) / (2 * rad n) ≤ 2 := by
          have hdiv : (q 0 + rad n) / (2 * rad n) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          linarith
        ext i
        fin_cases i <;> simp [γHandle, hnot1, hle2, h11, hq2]
        have hne : (2 : ℝ) * rad n ≠ 0 := by positivity
        field_simp [hne]
        ring
    · have h0r : q 0 = rad n := by
        rcases hqeq with h | h | h
        · exact False.elim (h0l h)
        · exact h
        · exact False.elim (h11 h)
      refine ⟨3 - q 1, ⟨by linarith, by linarith⟩, ?_⟩
      have hlt1 : (1 : ℝ) < 3 - q 1 := by linarith
      have hlt2 : (2 : ℝ) < 3 - q 1 := by linarith [lt_of_le_of_ne hq1r h11]
      ext i
      fin_cases i <;> simp [γHandle, not_le.mpr hlt1, not_le.mpr hlt2, h0r, hq2]

lemma γHandle_injOn (n : ℕ) : Set.InjOn (γHandle n) (Set.Icc 0 3) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hpos := rad_pos n
  have hx := congr_fun heq 0
  have hy := congr_fun heq 1
  unfold γHandle at hx hy
  split_ifs at hx hy with h1a h2a h1b h2b h1b' h2b'
  all_goals simp at hx hy
  all_goals try linarith
  · rcases hx with h | h <;> linarith
  · rcases hx with h | h <;> linarith
  · rcases hx with h | h <;> linarith

lemma handleSet_sdiff_connected_to_endpoint (n : ℕ) (q y : Fin 3 → ℝ)
    (hy : y ∈ handleSet n \ {q}) :
    ∃ e ∈ ({p3 (-rad n) 0 0, p3 (rad n) 0 0} : Set (Fin 3 → ℝ)),
      ∃ C, C ⊆ handleSet n \ {q} ∧ e ∈ C ∧ y ∈ C ∧ IsPreconnected C := by
  obtain ⟨ty, hty, rfl⟩ := exists_mem_Icc_γHandle hy.1
  by_cases hq : q ∈ handleSet n
  · obtain ⟨tq, htq, rfl⟩ := exists_mem_Icc_γHandle hq
    have hne : ty ≠ tq := fun h => hy.2 (by subst h; rfl)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨p3 (-rad n) 0 0, Or.inl rfl, γHandle n '' Set.Ico 0 tq, ?_,
        ⟨0, ⟨le_rfl, hty.1.trans_lt hlt⟩, γHandle_zero n⟩,
        ⟨ty, ⟨hty.1, hlt⟩, rfl⟩,
        isPreconnected_Ico.image (γHandle n) (continuous_γHandle n).continuousOn⟩
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨γHandle_mem_handleSet ⟨ht.1, ht.2.le.trans htq.2⟩, ?_⟩
      intro heq
      have := γHandle_injOn n ⟨ht.1, ht.2.le.trans htq.2⟩ htq heq
      linarith [ht.2]
    · refine ⟨p3 (rad n) 0 0, Or.inr rfl, γHandle n '' Set.Ioc tq 3, ?_,
        ⟨3, ⟨hgt.trans_le hty.2, le_rfl⟩, γHandle_three n⟩,
        ⟨ty, ⟨hgt, hty.2⟩, rfl⟩,
        isPreconnected_Ioc.image (γHandle n) (continuous_γHandle n).continuousOn⟩
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨γHandle_mem_handleSet ⟨htq.1.trans ht.1.le, ht.2⟩, ?_⟩
      intro heq
      have := γHandle_injOn n ⟨htq.1.trans ht.1.le, ht.2⟩ htq heq
      linarith [ht.1]
  · refine ⟨p3 (-rad n) 0 0, Or.inl rfl, γHandle n '' Set.Icc 0 3, ?_,
      ⟨0, ⟨le_rfl, by norm_num⟩, γHandle_zero n⟩, ⟨ty, hty, rfl⟩,
      isPreconnected_Icc.image (γHandle n) (continuous_γHandle n).continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨γHandle_mem_handleSet ht, fun heq => hq (heq ▸ γHandle_mem_handleSet ht)⟩

lemma isPreconnected_spaceSet_sdiff (q : Fin 3 → ℝ) :
    IsPreconnected (spaceSet \ {q}) := by
  let base : Fin 3 → ℝ := if q = p3 (-1) 0 0 then p3 1 0 0 else p3 (-1) 0 0
  have hbase_rect : base ∈ rectSet \ {q} := by
    dsimp only [base]
    split_ifs with hq
    · refine ⟨⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl rfl)⟩, ?_⟩
      intro h
      rw [hq] at h
      have := congr_fun h 0
      simp at this
      norm_num at this
    · exact ⟨⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl⟩, Ne.symm hq⟩
  apply isPreconnected_of_forall base
  intro y hy
  rcases hy with ⟨hy_space, hy_ne⟩
  rcases hy_space with hy_rect | hy_uni
  · exact ⟨rectSet \ {q}, Set.sdiff_subset_sdiff_left Set.subset_union_left,
      hbase_rect, ⟨hy_rect, hy_ne⟩, isPreconnected_rectSet_sdiff q⟩
  · rw [Set.mem_iUnion] at hy_uni
    rcases hy_uni with ⟨n, hy_handle⟩
    obtain ⟨e, he_end, C, hC_sub, heC, hyC, hC_pre⟩ :=
      handleSet_sdiff_connected_to_endpoint n q y ⟨hy_handle, hy_ne⟩
    have he_rect : e ∈ rectSet \ {q} := by
      have he_in_rect : e ∈ rectSet := by
        rcases he_end with rfl | rfl
        · exact neg_rad_mem_rectSet n
        · exact rad_mem_rectSet n
      refine ⟨he_in_rect, ?_⟩
      intro heq
      have hye : e ∈ handleSet n \ {q} := hC_sub heC
      exact hye.2 heq
    refine ⟨(rectSet \ {q}) ∪ C, ?_, Or.inl hbase_rect, Or.inr hyC, ?_⟩
    · refine Set.union_subset (Set.sdiff_subset_sdiff_left Set.subset_union_left) ?_
      exact hC_sub.trans (Set.sdiff_subset_sdiff_left (Set.subset_union_of_subset_right
        (Set.subset_iUnion _ n) _))
    · exact (isPreconnected_rectSet_sdiff q).union e he_rect heC hC_pre

lemma connected_XSpace : ConnectedSpace XSpace := by
  rw [connectedSpace_iff_univ]
  refine ⟨⟨⟨p3 0 0 0, Or.inl zero_mem_rectSet⟩, Set.mem_univ _⟩, ?_⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_univ, Subtype.range_val]
  have huniv : spaceSet = spaceSet \ {p3 0 1 0} := by
    ext y
    constructor
    · intro hy
      refine ⟨hy, ?_⟩
      intro heq
      subst heq
      rcases hy with hr | hu
      · have : (1 : ℝ) ≤ 0 := hr.2.2.2.2.1
        linarith
      · rw [Set.mem_iUnion] at hu
        rcases hu with ⟨n, hn⟩
        have hpos := rad_pos n
        have : (0 : ℝ) = rad n * 1 := hn.2.2.1
        linarith
    · exact fun h => h.1
  rw [huniv]
  exact isPreconnected_spaceSet_sdiff (p3 0 1 0)

def seg (a b : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := (1 - t) • a + t • b

lemma continuous_seg (a b : Fin 3 → ℝ) : Continuous (seg a b) := by
  unfold seg
  fun_prop

@[simp] lemma seg_zero (a b : Fin 3 → ℝ) : seg a b 0 = a := by simp [seg]
@[simp] lemma seg_one (a b : Fin 3 → ℝ) : seg a b 1 = b := by simp [seg]
@[simp] lemma seg_self (a : Fin 3 → ℝ) (t : ℝ) : seg a a t = a := by
  unfold seg
  rw [← add_smul]
  simp
@[simp] lemma seg_apply (a b : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    seg a b t i = (1 - t) * a i + t * b i := by simp [seg]

lemma seg_mem_ball {q₀ a b : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : a ∈ Metric.ball q₀ δ) (hb : b ∈ Metric.ball q₀ δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    seg a b t ∈ Metric.ball q₀ δ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hδ] at ha hb ⊢
  intro i
  have hai := ha i
  have hbi := hb i
  rw [Real.dist_eq] at hai hbi ⊢
  have hti : seg a b t i - q₀ i = (1 - t) * (a i - q₀ i) + t * (b i - q₀ i) := by
    simp [seg]
    ring
  rw [hti]
  rcases ht with ⟨ht0, ht1⟩
  have h1t : 0 ≤ 1 - t := by linarith
  have hM : max |a i - q₀ i| |b i - q₀ i| < δ := max_lt hai hbi
  have htri : |(1 - t) * (a i - q₀ i) + t * (b i - q₀ i)| ≤ max |a i - q₀ i| |b i - q₀ i| := by
    calc |(1 - t) * (a i - q₀ i) + t * (b i - q₀ i)|
        ≤ |(1 - t) * (a i - q₀ i)| + |t * (b i - q₀ i)| := abs_add_le _ _
      _ = (1 - t) * |a i - q₀ i| + t * |b i - q₀ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
      _ ≤ (1 - t) * max |a i - q₀ i| |b i - q₀ i| + t * max |a i - q₀ i| |b i - q₀ i| := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = max |a i - q₀ i| |b i - q₀ i| := by ring
  exact htri.trans_lt hM

lemma isPreconnected_of_seg_to {S : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ}
    (h : ∀ p ∈ S, ∃ m ∈ S,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, seg c m t ∈ S) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, seg m p t ∈ S)) :
    IsPreconnected S := by
  apply isPreconnected_of_forall c
  intro p hp
  obtain ⟨m, hm, hcm, hmp⟩ := h p hp
  refine ⟨(seg c m '' Set.Icc 0 1) ∪ (seg m p '' Set.Icc 0 1), ?_, ?_, ?_, ?_⟩
  · exact Set.union_subset (Set.image_subset_iff.mpr hcm) (Set.image_subset_iff.mpr hmp)
  · exact Or.inl ⟨0, Set.left_mem_Icc.mpr zero_le_one, seg_zero c m⟩
  · exact Or.inr ⟨1, Set.right_mem_Icc.mpr zero_le_one, seg_one m p⟩
  · exact (isPreconnected_Icc.image (seg c m) (continuous_seg c m).continuousOn).union m
      ⟨1, Set.right_mem_Icc.mpr zero_le_one, seg_one c m⟩
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, seg_zero m p⟩
      (isPreconnected_Icc.image (seg m p) (continuous_seg m p).continuousOn)

lemma seg_mem_rectSet {a b : Fin 3 → ℝ} (ha : a ∈ rectSet) (hb : b ∈ rectSet)
    (hedge : (a 0 = -1 ∧ b 0 = -1) ∨ (a 0 = 1 ∧ b 0 = 1) ∨
      (a 1 = -1 ∧ b 1 = -1) ∨ (a 1 = 0 ∧ b 1 = 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    seg a b t ∈ rectSet := by
  rcases ha with ⟨ha2, ha0l, ha0r, ha1l, ha1r, -⟩
  rcases hb with ⟨hb2, hb0l, hb0r, hb1l, hb1r, -⟩
  rcases ht with ⟨ht0, ht1⟩
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨by simp [ha2, hb2], by simp; nlinarith, by simp; nlinarith,
    by simp; nlinarith, by simp; nlinarith, ?_⟩
  rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; simp [h1, h2]; ring
  · right; left; simp [h1, h2]
  · right; right; left; simp [h1, h2]; ring
  · right; right; right; simp [h1, h2]

lemma seg_mem_handleSet {n : ℕ} {a b : Fin 3 → ℝ}
    (ha : a ∈ handleSet n) (hb : b ∈ handleSet n)
    (hedge : (a 0 = -rad n ∧ b 0 = -rad n) ∨ (a 0 = rad n ∧ b 0 = rad n) ∨
      (a 1 = 1 ∧ b 1 = 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    seg a b t ∈ handleSet n := by
  rcases ha with ⟨ha1l, ha1r, ha2, ha0l, ha0r, -⟩
  rcases hb with ⟨hb1l, hb1r, hb2, hb0l, hb0r, -⟩
  rcases ht with ⟨ht0, ht1⟩
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨by simp; nlinarith, by simp; nlinarith, ?_,
    by simp; nlinarith, by simp; nlinarith, ?_⟩
  · simp [ha2, hb2]; ring
  · rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [h1, h2]; ring
    · right; left; simp [h1, h2]; ring
    · right; right; simp [h1, h2]

lemma rectSet_ball_seg (q₀ : Fin 3 → ℝ) (hq₀ : q₀ ∈ rectSet) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (p : Fin 3 → ℝ) (hp : p ∈ rectSet ∩ Metric.ball q₀ δ) :
    ∃ m ∈ rectSet ∩ Metric.ball q₀ δ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, seg q₀ m t ∈ rectSet ∩ Metric.ball q₀ δ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, seg m p t ∈ rectSet ∩ Metric.ball q₀ δ) := by
  have hq₀_ball : q₀ ∈ Metric.ball q₀ δ := Metric.mem_ball_self hδ0
  have hdist := hp.2
  rw [Metric.mem_ball, dist_pi_lt_iff hδ0] at hdist
  have h0_lt : |p 0 - q₀ 0| < 1 / 2 := by
    have := hdist 0
    rw [Real.dist_eq] at this
    linarith
  have h1_lt : |p 1 - q₀ 1| < 1 / 2 := by
    have := hdist 1
    rw [Real.dist_eq] at this
    linarith
  rw [abs_lt] at h0_lt h1_lt
  by_cases hsame : (q₀ 0 = -1 ∧ p 0 = -1) ∨ (q₀ 0 = 1 ∧ p 0 = 1) ∨
      (q₀ 1 = -1 ∧ p 1 = -1) ∨ (q₀ 1 = 0 ∧ p 1 = 0)
  · refine ⟨q₀, ⟨hq₀, hq₀_ball⟩, ?_, ?_⟩
    · intro t ht
      refine ⟨?_, seg_mem_ball hδ0 hq₀_ball hq₀_ball ht⟩
      simpa using hq₀
    · intro t ht
      exact ⟨seg_mem_rectSet hq₀ hp.1 hsame ht, seg_mem_ball hδ0 hq₀_ball hp.2 ht⟩
  · by_cases hqp : (q₀ 0 = -1 ∨ q₀ 0 = 1) ∧ (p 1 = -1 ∨ p 1 = 0)
    · let m : Fin 3 → ℝ := p3 (q₀ 0) (p 1) 0
      have hm_rect : m ∈ rectSet := by
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rcases hqp.1 with h | h <;> simp [m, h]
        · rcases hqp.1 with h | h <;> simp [m, h]
        · rcases hqp.2 with h | h <;> simp [m, h]
        · rcases hqp.2 with h | h <;> simp [m, h]
        · rcases hqp.1 with h | h
          · left; simp [m, h]
          · right; left; simp [m, h]
      have hm_ball : m ∈ Metric.ball q₀ δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ0]
        intro i
        fin_cases i
        · simpa [m] using hδ0
        · simpa [m] using hdist 1
        · simpa [m, hq₀.1] using hδ0
      refine ⟨m, ⟨hm_rect, hm_ball⟩, ?_, ?_⟩
      · intro t ht
        refine ⟨seg_mem_rectSet hq₀ hm_rect ?_ ht, seg_mem_ball hδ0 hq₀_ball hm_ball ht⟩
        rcases hqp.1 with h | h
        · left; exact ⟨h, by simp [m, h]⟩
        · right; left; exact ⟨h, by simp [m, h]⟩
      · intro t ht
        refine ⟨seg_mem_rectSet hm_rect hp.1 ?_ ht, seg_mem_ball hδ0 hm_ball hp.2 ht⟩
        rcases hqp.2 with h | h
        · right; right; left; exact ⟨by simp [m, h], h⟩
        · right; right; right; exact ⟨by simp [m, h], h⟩
    · have hpq : (q₀ 1 = -1 ∨ q₀ 1 = 0) ∧ (p 0 = -1 ∨ p 0 = 1) := by
        have hq_y : q₀ 1 = -1 ∨ q₀ 1 = 0 := by
          by_contra hnot
          have hq_x : q₀ 0 = -1 ∨ q₀ 0 = 1 := by
            rcases hq₀.2.2.2.2.2 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hnot (Or.inl h))
            · exact False.elim (hnot (Or.inr h))
          have hp_ny : ¬ (p 1 = -1 ∨ p 1 = 0) := fun hp_y => hqp ⟨hq_x, hp_y⟩
          have hp_x : p 0 = -1 ∨ p 0 = 1 := by
            rcases hp.1.2.2.2.2.2 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hp_ny (Or.inl h))
            · exact False.elim (hp_ny (Or.inr h))
          rcases hq_x with hqx | hqx <;> rcases hp_x with hpx | hpx
          · exact hsame (Or.inl ⟨hqx, hpx⟩)
          · linarith
          · linarith
          · exact hsame (Or.inr (Or.inl ⟨hqx, hpx⟩))
        refine ⟨hq_y, ?_⟩
        by_contra hnot
        have hp_y : p 1 = -1 ∨ p 1 = 0 := by
          rcases hp.1.2.2.2.2.2 with h | h | h | h
          · exact False.elim (hnot (Or.inl h))
          · exact False.elim (hnot (Or.inr h))
          · exact Or.inl h
          · exact Or.inr h
        rcases hq_y with hqy | hqy <;> rcases hp_y with hpy | hpy
        · exact hsame (Or.inr (Or.inr (Or.inl ⟨hqy, hpy⟩)))
        · linarith
        · linarith
        · exact hsame (Or.inr (Or.inr (Or.inr ⟨hqy, hpy⟩)))
      let m : Fin 3 → ℝ := p3 (p 0) (q₀ 1) 0
      have hm_rect : m ∈ rectSet := by
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rcases hpq.2 with h | h <;> simp [m, h]
        · rcases hpq.2 with h | h <;> simp [m, h]
        · rcases hpq.1 with h | h <;> simp [m, h]
        · rcases hpq.1 with h | h <;> simp [m, h]
        · rcases hpq.1 with h | h
          · right; right; left; simp [m, h]
          · right; right; right; simp [m, h]
      have hm_ball : m ∈ Metric.ball q₀ δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ0]
        intro i
        fin_cases i
        · simpa [m] using hdist 0
        · simpa [m] using hδ0
        · simpa [m, hq₀.1] using hδ0
      refine ⟨m, ⟨hm_rect, hm_ball⟩, ?_, ?_⟩
      · intro t ht
        refine ⟨seg_mem_rectSet hq₀ hm_rect ?_ ht, seg_mem_ball hδ0 hq₀_ball hm_ball ht⟩
        rcases hpq.1 with h | h
        · right; right; left; exact ⟨h, by simp [m, h]⟩
        · right; right; right; exact ⟨h, by simp [m, h]⟩
      · intro t ht
        refine ⟨seg_mem_rectSet hm_rect hp.1 ?_ ht, seg_mem_ball hδ0 hm_ball hp.2 ht⟩
        rcases hpq.2 with h | h
        · left; exact ⟨by simp [m, h], h⟩
        · right; left; exact ⟨by simp [m, h], h⟩

lemma handleSet_ball_seg {n : ℕ} (q₀ : Fin 3 → ℝ) (hq₀ : q₀ ∈ handleSet n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ rad n) (p : Fin 3 → ℝ) (hp : p ∈ handleSet n ∩ Metric.ball q₀ δ) :
    ∃ m ∈ handleSet n ∩ Metric.ball q₀ δ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, seg q₀ m t ∈ handleSet n ∩ Metric.ball q₀ δ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, seg m p t ∈ handleSet n ∩ Metric.ball q₀ δ) := by
  have hpos := rad_pos n
  have hq₀_ball : q₀ ∈ Metric.ball q₀ δ := Metric.mem_ball_self hδ0
  have hdist := hp.2
  rw [Metric.mem_ball, dist_pi_lt_iff hδ0] at hdist
  have h0_lt : |p 0 - q₀ 0| < rad n := by
    have := hdist 0
    rw [Real.dist_eq] at this
    linarith
  rw [abs_lt] at h0_lt
  by_cases hsame : (q₀ 0 = -rad n ∧ p 0 = -rad n) ∨ (q₀ 0 = rad n ∧ p 0 = rad n) ∨
      (q₀ 1 = 1 ∧ p 1 = 1)
  · refine ⟨q₀, ⟨hq₀, hq₀_ball⟩, ?_, ?_⟩
    · intro t ht
      refine ⟨?_, seg_mem_ball hδ0 hq₀_ball hq₀_ball ht⟩
      simpa using hq₀
    · intro t ht
      exact ⟨seg_mem_handleSet hq₀ hp.1 hsame ht, seg_mem_ball hδ0 hq₀_ball hp.2 ht⟩
  · by_cases hqp : (q₀ 0 = -rad n ∨ q₀ 0 = rad n) ∧ p 1 = 1
    · let m : Fin 3 → ℝ := p3 (q₀ 0) 1 (rad n)
      have hm_h : m ∈ handleSet n := by
        refine ⟨by simp [m], by simp [m], by simp [m], ?_, ?_, Or.inr (Or.inr (by simp [m]))⟩
        · rcases hqp.1 with h | h <;> (simp [m, h]; try linarith)
        · rcases hqp.1 with h | h <;> (simp [m, h]; try linarith)
      have hm_ball : m ∈ Metric.ball q₀ δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ0]
        intro i
        fin_cases i
        · simpa [m] using hδ0
        · simpa [m, hqp.2] using hdist 1
        · have hp2 : p 2 = rad n := by simpa [hqp.2] using hp.1.2.2.1
          simpa [m, hp2] using hdist 2
      refine ⟨m, ⟨hm_h, hm_ball⟩, ?_, ?_⟩
      · intro t ht
        refine ⟨seg_mem_handleSet hq₀ hm_h ?_ ht, seg_mem_ball hδ0 hq₀_ball hm_ball ht⟩
        rcases hqp.1 with h | h
        · left; exact ⟨h, by simp [m, h]⟩
        · right; left; exact ⟨h, by simp [m, h]⟩
      · intro t ht
        refine ⟨seg_mem_handleSet hm_h hp.1 ?_ ht, seg_mem_ball hδ0 hm_ball hp.2 ht⟩
        right; right; exact ⟨by simp [m], hqp.2⟩
    · have hpq : q₀ 1 = 1 ∧ (p 0 = -rad n ∨ p 0 = rad n) := by
        have hq_y : q₀ 1 = 1 := by
          by_contra hnot
          have hq_x : q₀ 0 = -rad n ∨ q₀ 0 = rad n := by
            rcases hq₀.2.2.2.2.2 with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hnot h)
          have hp_ny : p 1 ≠ 1 := fun hpy => hqp ⟨hq_x, hpy⟩
          have hp_x : p 0 = -rad n ∨ p 0 = rad n := by
            rcases hp.1.2.2.2.2.2 with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hp_ny h)
          rcases hq_x with hqx | hqx <;> rcases hp_x with hpx | hpx
          · exact hsame (Or.inl ⟨hqx, hpx⟩)
          · linarith
          · linarith
          · exact hsame (Or.inr (Or.inl ⟨hqx, hpx⟩))
        refine ⟨hq_y, ?_⟩
        by_contra hnot
        have hp_y : p 1 = 1 := by
          rcases hp.1.2.2.2.2.2 with h | h | h
          · exact False.elim (hnot (Or.inl h))
          · exact False.elim (hnot (Or.inr h))
          · exact h
        exact hsame (Or.inr (Or.inr ⟨hq_y, hp_y⟩))
      let m : Fin 3 → ℝ := p3 (p 0) 1 (rad n)
      have hm_h : m ∈ handleSet n := by
        refine ⟨by simp [m], by simp [m], by simp [m], ?_, ?_, Or.inr (Or.inr (by simp [m]))⟩
        · rcases hpq.2 with h | h <;> (simp [m, h]; try linarith)
        · rcases hpq.2 with h | h <;> (simp [m, h]; try linarith)
      have hm_ball : m ∈ Metric.ball q₀ δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ0]
        intro i
        fin_cases i
        · simpa [m] using hdist 0
        · simpa [m, hpq.1] using hδ0
        · have hq2 : q₀ 2 = rad n := by simpa [hpq.1] using hq₀.2.2.1
          simpa [m, hq2] using hδ0
      refine ⟨m, ⟨hm_h, hm_ball⟩, ?_, ?_⟩
      · intro t ht
        refine ⟨seg_mem_handleSet hq₀ hm_h ?_ ht, seg_mem_ball hδ0 hq₀_ball hm_ball ht⟩
        right; right; exact ⟨hpq.1, by simp [m]⟩
      · intro t ht
        refine ⟨seg_mem_handleSet hm_h hp.1 ?_ ht, seg_mem_ball hδ0 hm_ball hp.2 ht⟩
        rcases hpq.2 with h | h
        · left; exact ⟨by simp [m, h], h⟩
        · right; left; exact ⟨by simp [m, h], h⟩

lemma exists_pos_forall_lt_handle (x₀ : ℝ) (hx₀ : x₀ ≠ 0) :
    ∃ η > 0, ∀ n : ℕ, |x₀| ≠ rad n → η ≤ abs (|x₀| - rad n) := by
  have hxpos : 0 < |x₀| / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hxpos
  have hradN : rad N < |x₀| / 2 := by
    have hle : rad N ≤ 1 / ((N : ℝ) + 1) := by
      unfold rad
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    exact hle.trans_lt hN
  have hfin : ∀ k : ℕ, ∃ η > 0, ∀ n < k, |x₀| ≠ rad n → η ≤ abs (|x₀| - rad n) := by
    intro k
    induction k with
    | zero => exact ⟨1, zero_lt_one, fun n hn => by omega⟩
    | succ k ih =>
      obtain ⟨η, hη, hprev⟩ := ih
      by_cases hk : |x₀| = rad k
      · refine ⟨η, hη, fun n hn hne => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact hprev n hlt hne
        · exact False.elim (hne hk)
      · refine ⟨min η (abs (|x₀| - rad k)), lt_min hη (abs_pos.mpr (sub_ne_zero.mpr hk)),
          fun n hn hne => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact (min_le_left _ _).trans (hprev n hlt hne)
        · exact min_le_right _ _
  obtain ⟨η, hη, hle⟩ := hfin N
  refine ⟨min η (|x₀| / 2), lt_min hη hxpos, fun n hne => ?_⟩
  by_cases hn : n < N
  · exact (min_le_left _ _).trans (hle n hn hne)
  · have hNle : N ≤ n := Nat.le_of_not_lt hn
    have hrad_n : rad n < |x₀| / 2 := by
      rcases eq_or_lt_of_le hNle with rfl | hlt
      · exact hradN
      · exact (rad_strictAnti hlt).trans hradN
    have hdiff : |x₀| / 2 ≤ abs (|x₀| - rad n) := by
      have hpos_r := rad_pos n
      have hpos_diff : 0 < |x₀| - rad n := by linarith
      rw [abs_of_pos hpos_diff]
      linarith
    exact (min_le_right _ _).trans hdiff

lemma exists_pos_rad_sep (m : ℕ) :
    ∃ η > 0, ∀ k : ℕ, k ≠ m → η ≤ |rad k - rad m| := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨rad 0 - rad 1, sub_pos.mpr (rad_strictAnti Nat.zero_lt_one), fun k hk => ?_⟩
    have h1k : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hk_le : rad k ≤ rad 1 := rad_strictAnti.antitone h1k
    rw [abs_sub_comm, abs_of_nonneg (by linarith [rad_strictAnti Nat.zero_lt_one])]
    linarith
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have h1 : 0 < rad (m - 1) - rad m :=
      sub_pos.mpr (rad_strictAnti (Nat.sub_lt hm_pos Nat.zero_lt_one))
    have h2 : 0 < rad m - rad (m + 1) :=
      sub_pos.mpr (rad_strictAnti (Nat.lt_succ_self m))
    refine ⟨min (rad (m - 1) - rad m) (rad m - rad (m + 1)), lt_min h1 h2, fun k hk => ?_⟩
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk_le : k ≤ m - 1 := Nat.le_sub_one_of_lt hlt
      have hr : rad (m - 1) ≤ rad k := rad_strictAnti.antitone hk_le
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have hk_ge : m + 1 ≤ k := hgt
      have hr : rad k ≤ rad (m + 1) := rad_strictAnti.antitone hk_ge
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact (min_le_right _ _).trans (by linarith)

lemma locallyConnected_XSpace : LocallyConnectedSpace XSpace := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro q U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  suffices h : ∃ δ > 0, δ ≤ ε ∧ IsPreconnected (spaceSet ∩ Metric.ball q.1 δ) by
    obtain ⟨δ, hδ_pos, hδε, hpre⟩ := h
    refine ⟨Metric.ball q δ, Metric.ball_mem_nhds q hδ_pos, ?_, (Metric.ball_subset_ball hδε).trans hεU⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' (Metric.ball q δ : Set XSpace) = spaceSet ∩ Metric.ball q.1 δ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, hz⟩
      · rintro ⟨hy, hyb⟩
        exact ⟨⟨y, hy⟩, hyb, rfl⟩
    rw [himg]
    exact hpre
  by_cases hq0 : q.1 = p3 0 0 0
  · refine ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _, ?_⟩
    set δ := min ε (1 / 2)
    have hδ0 : 0 < δ := lt_min hε (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have hq_mem : q.1 ∈ spaceSet ∩ Metric.ball q.1 δ := ⟨q.2, Metric.mem_ball_self hδ0⟩
    apply isPreconnected_of_seg_to (c := q.1)
    intro p hp
    have hp_ball := hp.2
    rw [Metric.mem_ball, dist_pi_lt_iff hδ0] at hp_ball
    rcases hp.1 with hp_rect | hp_uni
    · have hp1 : p 1 = 0 := by
        have h0_lt : |p 0| < 1 / 2 := by
          have := hp_ball 0
          rw [hq0, p3_0, Real.dist_eq, sub_zero] at this
          linarith
        have h1_lt : |p 1| < 1 / 2 := by
          have := hp_ball 1
          rw [hq0, p3_1, Real.dist_eq, sub_zero] at this
          linarith
        rw [abs_lt] at h0_lt h1_lt
        rcases hp_rect.2.2.2.2.2 with h | h | h | h
        · linarith
        · linarith
        · linarith
        · exact h
      refine ⟨q.1, hq_mem, fun t ht => ?_, fun t ht => ?_⟩
      · simpa using hq_mem
      · refine ⟨Or.inl (seg_mem_rectSet (hq0 ▸ zero_mem_rectSet) hp_rect (Or.inr (Or.inr (Or.inr ⟨by simp [hq0], hp1⟩))) ht),
          seg_mem_ball hδ0 (Metric.mem_ball_self hδ0) hp.2 ht⟩
    · rw [Set.mem_iUnion] at hp_uni
      rcases hp_uni with ⟨n, hp_h⟩
      have hp1_lt : p 1 < 1 := by
        have := hp_ball 1
        rw [hq0, p3_1, Real.dist_eq, sub_zero] at this
        have := abs_lt.mp this
        linarith
      have hp0_or : p 0 = -rad n ∨ p 0 = rad n := by
        rcases hp_h.2.2.2.2.2 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · linarith
      let m : Fin 3 → ℝ := p3 (p 0) 0 0
      have hm_rect : m ∈ rectSet := by
        rcases hp0_or with h | h
        · simpa [m, h] using neg_rad_mem_rectSet n
        · simpa [m, h] using rad_mem_rectSet n
      have hm_h : m ∈ handleSet n := by
        rcases hp0_or with h | h
        · simpa [m, h] using neg_rad_mem_handleSet n
        · simpa [m, h] using rad_mem_handleSet n
      have hm_ball : m ∈ Metric.ball q.1 δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ0]
        intro i
        fin_cases i
        · simpa [m, hq0] using hp_ball 0
        · simpa [m, hq0] using hδ0
        · simpa [m, hq0] using hδ0
      refine ⟨m, ⟨Or.inl hm_rect, hm_ball⟩, fun t ht => ?_, fun t ht => ?_⟩
      · refine ⟨Or.inl (seg_mem_rectSet (hq0 ▸ zero_mem_rectSet) hm_rect
          (Or.inr (Or.inr (Or.inr ⟨by simp [hq0], by simp [m]⟩))) ht),
          seg_mem_ball hδ0 (Metric.mem_ball_self hδ0) hm_ball ht⟩
      · refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨n, seg_mem_handleSet hm_h hp_h ?_ ht⟩),
          seg_mem_ball hδ0 hm_ball hp.2 ht⟩
        rcases hp0_or with h | h
        · left; exact ⟨by simp [m, h], h⟩
        · right; left; exact ⟨by simp [m, h], h⟩
  · by_cases hq_rect : q.1 ∈ rectSet
    · by_cases hq1 : q.1 1 < 0
      · set δ := min ε (min (-q.1 1) (1 / 2))
        have hδ0 : 0 < δ := lt_min hε (lt_min (neg_pos.mpr hq1) (by norm_num))
        have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        refine ⟨δ, hδ0, min_le_left _ _, ?_⟩
        have hq_mem : q.1 ∈ spaceSet ∩ Metric.ball q.1 δ := ⟨q.2, Metric.mem_ball_self hδ0⟩
        apply isPreconnected_of_seg_to (c := q.1)
        intro p hp
        have hp_rect : p ∈ rectSet := by
          rcases hp.1 with hr | hu
          · exact hr
          · exfalso
            rw [Set.mem_iUnion] at hu
            rcases hu with ⟨n, hn⟩
            have hp_ball := hp.2
            rw [Metric.mem_ball, dist_pi_lt_iff hδ0] at hp_ball
            have := hp_ball 1
            rw [Real.dist_eq, abs_lt] at this
            have hδy : δ ≤ -q.1 1 := (min_le_right _ _).trans (min_le_left _ _)
            linarith [hn.1]
        obtain ⟨m, hm, hqm, hmp⟩ := rectSet_ball_seg q.1 hq_rect hδ0 hδ1 p ⟨hp_rect, hp.2⟩
        exact ⟨m, ⟨Or.inl hm.1, hm.2⟩,
          fun t ht => ⟨Or.inl (hqm t ht).1, (hqm t ht).2⟩,
          fun t ht => ⟨Or.inl (hmp t ht).1, (hmp t ht).2⟩⟩
      · have hq1_0 : q.1 1 = 0 := le_antisymm hq_rect.2.2.2.2.1 (not_lt.mp hq1)
        have hq0_ne : q.1 0 ≠ 0 := by
          intro h0
          apply hq0
          ext i
          fin_cases i
          · exact h0
          · exact hq1_0
          · exact hq_rect.1
        obtain ⟨η, hη, hη_sep⟩ := exists_pos_forall_lt_handle (q.1 0) hq0_ne
        set δ := min ε (min (1 / 2) (min (|q.1 0| / 2) η))
        have hδ0 : 0 < δ := lt_min hε (lt_min (by norm_num) (lt_min (by positivity) hη))
        have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hδx : δ ≤ |q.1 0| / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hδη : δ ≤ η :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        refine ⟨δ, hδ0, min_le_left _ _, ?_⟩
        have hq_mem : q.1 ∈ spaceSet ∩ Metric.ball q.1 δ := ⟨q.2, Metric.mem_ball_self hδ0⟩
        apply isPreconnected_of_seg_to (c := q.1)
        intro p hp
        rcases hp.1 with hp_rect | hp_uni
        · obtain ⟨m, hm, hqm, hmp⟩ := rectSet_ball_seg q.1 hq_rect hδ0 hδ1 p ⟨hp_rect, hp.2⟩
          exact ⟨m, ⟨Or.inl hm.1, hm.2⟩,
            fun t ht => ⟨Or.inl (hqm t ht).1, (hqm t ht).2⟩,
            fun t ht => ⟨Or.inl (hmp t ht).1, (hmp t ht).2⟩⟩
        · rw [Set.mem_iUnion] at hp_uni
          rcases hp_uni with ⟨n, hp_h⟩
          have hp_ball := hp.2
          rw [Metric.mem_ball, dist_pi_lt_iff hδ0] at hp_ball
          have hp1_lt : p 1 < 1 := by
            have := hp_ball 1
            rw [hq1_0, Real.dist_eq, sub_zero, abs_lt] at this
            linarith
          have hp0_or : p 0 = -rad n ∨ p 0 = rad n := by
            rcases hp_h.2.2.2.2.2 with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · linarith
          have hp0_abs : |p 0| = rad n := by
            rcases hp0_or with h | h <;> simp [h, abs_of_pos (rad_pos n)]
          have hdist0 : |p 0 - q.1 0| < δ := by
            have := hp_ball 0
            rwa [Real.dist_eq] at this
          have hq0_abs : |q.1 0| = rad n := by
            by_contra hne
            have h1 := hη_sep n hne
            have h2 : abs (|q.1 0| - rad n) ≤ |p 0 - q.1 0| := by
              rw [← hp0_abs, abs_sub_comm]
              exact abs_le.mpr
                ⟨by linarith [abs_sub_abs_le_abs_sub (q.1 0) (p 0), abs_sub_comm (q.1 0) (p 0)],
                 abs_sub_abs_le_abs_sub (p 0) (q.1 0)⟩
            linarith
          have hp0_eq : p 0 = q.1 0 := by
            rcases hp0_or with h | h
            · rcases le_or_gt 0 (q.1 0) with hnn | hneg
              · rw [abs_of_nonneg hnn] at hq0_abs hδx
                have := abs_lt.mp hdist0
                linarith [rad_pos n]
              · rw [abs_of_neg hneg] at hq0_abs hδx
                linarith
            · rcases le_or_gt 0 (q.1 0) with hnn | hneg
              · rw [abs_of_nonneg hnn] at hq0_abs hδx
                linarith
              · rw [abs_of_neg hneg] at hq0_abs hδx
                have := abs_lt.mp hdist0
                linarith [rad_pos n]
          have hq_h : q.1 ∈ handleSet n := by
            have : q.1 = p3 (p 0) 0 0 := by
              ext i
              fin_cases i
              · exact hp0_eq.symm
              · exact hq1_0
              · exact hq_rect.1
            rw [this]
            rcases hp0_or with h | h
            · simpa [h] using neg_rad_mem_handleSet n
            · simpa [h] using rad_mem_handleSet n
          refine ⟨q.1, hq_mem, fun t ht => ?_, fun t ht => ?_⟩
          · simpa using hq_mem
          · refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨n, seg_mem_handleSet hq_h hp_h ?_ ht⟩),
              seg_mem_ball hδ0 (Metric.mem_ball_self hδ0) hp.2 ht⟩
            rcases hp0_or with h | h
            · left; exact ⟨hp0_eq.symm.trans h, h⟩
            · right; left; exact ⟨hp0_eq.symm.trans h, h⟩
    · have hq_uni : q.1 ∈ ⋃ n : ℕ, handleSet n := Or.resolve_left q.2 hq_rect
      rw [Set.mem_iUnion] at hq_uni
      rcases hq_uni with ⟨m, hq_h⟩
      have hq1_pos : 0 < q.1 1 := by
        by_contra hle
        have hq1_0 : q.1 1 = 0 := le_antisymm (not_lt.mp hle) hq_h.1
        have hq2_0 : q.1 2 = 0 := by simpa [hq1_0] using hq_h.2.2.1
        have hq0_or : q.1 0 = -rad m ∨ q.1 0 = rad m := by
          rcases hq_h.2.2.2.2.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · linarith
        apply hq_rect
        have hqm_eq : q.1 = p3 (q.1 0) 0 0 := by
          ext i
          fin_cases i <;> simp [hq1_0, hq2_0]
        rw [hqm_eq]
        rcases hq0_or with h | h
        · simpa [h] using neg_rad_mem_rectSet m
        · simpa [h] using rad_mem_rectSet m
      obtain ⟨η, hη, hη_sep⟩ := exists_pos_rad_sep m
      set δ := min ε (min (rad m) (min (q.1 1 / 2) ((q.1 1 * η) / 2)))
      have hδ0 : 0 < δ :=
        lt_min hε (lt_min (rad_pos m) (lt_min (by positivity) (by positivity)))
      have hδr : δ ≤ rad m := (min_le_right _ _).trans (min_le_left _ _)
      have hδy : δ ≤ q.1 1 / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hδη : δ ≤ (q.1 1 * η) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨δ, hδ0, min_le_left _ _, ?_⟩
      have hq_mem : q.1 ∈ spaceSet ∩ Metric.ball q.1 δ := ⟨q.2, Metric.mem_ball_self hδ0⟩
      apply isPreconnected_of_seg_to (c := q.1)
      intro p hp
      have hp_ball := hp.2
      rw [Metric.mem_ball, dist_pi_lt_iff hδ0] at hp_ball
      have hp_h : p ∈ handleSet m := by
        rcases hp.1 with hp_rect | hp_uni
        · exfalso
          have := hp_ball 1
          rw [Real.dist_eq, abs_lt] at this
          linarith [hp_rect.2.2.2.2.1]
        · rw [Set.mem_iUnion] at hp_uni
          rcases hp_uni with ⟨k, hp_hk⟩
          by_cases hkm : k = m
          · subst hkm; exact hp_hk
          · exfalso
            have h1 := hp_ball 1
            have h2 := hp_ball 2
            rw [Real.dist_eq, abs_lt] at h1 h2
            rw [hp_hk.2.2.1, hq_h.2.2.1] at h2
            have hdiff : |(rad k - rad m) * q.1 1| ≤
                rad k * |q.1 1 - p 1| + |rad k * p 1 - rad m * q.1 1| := by
              have hid : (rad k - rad m) * q.1 1 =
                  rad k * (q.1 1 - p 1) + (rad k * p 1 - rad m * q.1 1) := by ring
              rw [hid]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_of_pos (rad_pos k)]
            have h_radk := rad_le_half k
            have h_radk_pos := rad_pos k
            have h_abs1 : |q.1 1 - p 1| < δ := by
              rw [abs_sub_comm]
              exact abs_lt.mpr h1
            have h_abs2 : |rad k * p 1 - rad m * q.1 1| < δ := abs_lt.mpr h2
            have h_bound1 : rad k * |q.1 1 - p 1| ≤ (1 / 2) * δ := by
              nlinarith
            have h_sep : η * q.1 1 ≤ |(rad k - rad m) * q.1 1| := by
              rw [abs_mul, abs_of_pos hq1_pos]
              exact mul_le_mul_of_nonneg_right (hη_sep k hkm) hq1_pos.le
            linarith
      obtain ⟨M, hM, hqM, hMp⟩ := handleSet_ball_seg q.1 hq_h hδ0 hδr p ⟨hp_h, hp.2⟩
      exact ⟨M, ⟨Or.inr (Set.mem_iUnion.mpr ⟨m, hM.1⟩), hM.2⟩,
        fun t ht => ⟨Or.inr (Set.mem_iUnion.mpr ⟨m, (hqM t ht).1⟩), (hqM t ht).2⟩,
        fun t ht => ⟨Or.inr (Set.mem_iUnion.mpr ⟨m, (hMp t ht).1⟩), (hMp t ht).2⟩⟩

lemma no_cut_points_XSpace : ∀ x : XSpace, IsConnected ({x}ᶜ : Set XSpace) := by
  intro x
  refine ⟨?_, ?_⟩
  · by_cases hx : x.1 = p3 0 0 0
    · refine ⟨⟨p3 0 (-1) 0, Or.inl qbot_mem_rectSet⟩, ?_⟩
      intro hmem
      have h0 : p3 0 (-1) 0 = p3 0 0 0 := (congr_arg Subtype.val hmem).trans hx
      have := congr_fun h0 1
      simp at this
    · refine ⟨⟨p3 0 0 0, Or.inl zero_mem_rectSet⟩, ?_⟩
      intro hmem
      exact hx ((congr_arg Subtype.val hmem).symm)
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' ({x}ᶜ : Set XSpace) = spaceSet \ {x.1} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, fun h => hz (Subtype.ext h)⟩
      · rintro ⟨hy, hne⟩
        exact ⟨⟨y, hy⟩, fun h => hne (congr_arg Subtype.val h), rfl⟩
    rw [himg]
    exact isPreconnected_spaceSet_sdiff x.1

lemma no_good_basis_XSpace :
    ¬ ∃ B : Set (Set XSpace), TopologicalSpace.IsTopologicalBasis B ∧
      ∀ U ∈ B, IsPreconnected U ∧ IsPreconnected Uᶜ := by
  rintro ⟨B, hB, hprop⟩
  let p : XSpace := ⟨p3 0 0 0, Or.inl zero_mem_rectSet⟩
  let W : Set XSpace := Metric.ball p (1 / 2)
  obtain ⟨U, hUB, hpU, hUW⟩ :=
    hB.exists_subset_of_mem_open (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
      Metric.isOpen_ball
  have hU_open : IsOpen U := hB.isOpen hUB
  have hUc_pre : IsPreconnected Uᶜ := (hprop U hUB).2
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU_open p hpU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  have hradN_lt : rad N < δ := by
    have hle : rad N ≤ 1 / ((N : ℝ) + 1) := by
      unfold rad
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    exact hle.trans_lt hN
  let a : XSpace := ⟨p3 (-rad N) 0 0, Or.inl (neg_rad_mem_rectSet N)⟩
  let b : XSpace := ⟨p3 (rad N) 0 0, Or.inl (rad_mem_rectSet N)⟩
  let m : XSpace := ⟨p3 0 1 (rad N), Or.inr (Set.mem_iUnion.mpr ⟨N, mid_mem_handleSet N⟩)⟩
  let qbot : XSpace := ⟨p3 0 (-1) 0, Or.inl qbot_mem_rectSet⟩
  have haU : a ∈ U := by
    apply hδU
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hδ_pos]
    intro i
    fin_cases i
    · simpa [a, p, Real.dist_eq, abs_of_pos (rad_pos N)] using hradN_lt
    · simpa [a, p] using hδ_pos
    · simpa [a, p] using hδ_pos
  have hbU : b ∈ U := by
    apply hδU
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hδ_pos]
    intro i
    fin_cases i
    · simpa [b, p, Real.dist_eq, abs_of_pos (rad_pos N)] using hradN_lt
    · simpa [b, p] using hδ_pos
    · simpa [b, p] using hδ_pos
  have hmUc : m ∈ Uᶜ := by
    intro hmU
    have hmW : dist m p < 1 / 2 := hUW hmU
    have h1 : (1 : ℝ) ≤ dist m p := by
      calc (1 : ℝ) = dist (m.1 1) (p.1 1) := by simp [m, p]
        _ ≤ dist m.1 p.1 := dist_le_pi_dist m.1 p.1 1
        _ = dist m p := (Subtype.dist_eq m p).symm
    linarith
  have hqbotUc : qbot ∈ Uᶜ := by
    intro hqU
    have hqW : dist qbot p < 1 / 2 := hUW hqU
    have h1 : (1 : ℝ) ≤ dist qbot p := by
      calc (1 : ℝ) = dist (qbot.1 1) (p.1 1) := by simp [qbot, p]
        _ ≤ dist qbot.1 p.1 := dist_le_pi_dist qbot.1 p.1 1
        _ = dist qbot p := (Subtype.dist_eq qbot p).symm
    linarith
  let lo : ℝ := 1 / ((N : ℝ) + 3)
  let hi : ℝ := 1 / ((N : ℝ) + 1)
  have hlo_lt : lo < rad N := by
    unfold rad lo
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  have hlt_hi : rad N < hi := by
    unfold rad hi
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  let S : Set XSpace := {x | 0 < x.1 1 ∧ lo * x.1 1 < x.1 2 ∧ x.1 2 < hi * x.1 1}
  let H : Set XSpace := {x | x.1 ∈ handleSet N}
  have hc1 : Continuous fun x : XSpace => x.1 1 := (continuous_apply 1).comp continuous_subtype_val
  have hc2 : Continuous fun x : XSpace => x.1 2 := (continuous_apply 2).comp continuous_subtype_val
  have hS_open : IsOpen S := by
    exact (isOpen_lt continuous_const hc1).inter
      ((isOpen_lt (continuous_const.mul hc1) hc2).inter (isOpen_lt hc2 (continuous_const.mul hc1)))
  have hH_closed : IsClosed H := (isClosed_handleSet N).preimage continuous_subtype_val
  have hSH : S ⊆ H := by
    intro x hxS
    rcases hxS with ⟨hx1_pos, hxlo, hxhi⟩
    rcases x.2 with hxrect | hxuni
    · exfalso
      have hx1_le : x.1 1 ≤ 0 := hxrect.2.2.2.2.1
      linarith
    · rw [Set.mem_iUnion] at hxuni
      rcases hxuni with ⟨k, hxk⟩
      have hx2 : x.1 2 = rad k * x.1 1 := hxk.2.2.1
      rw [hx2] at hxlo hxhi
      have hlo_k : lo < rad k := by nlinarith
      have hhi_k : rad k < hi := by nlinarith
      have hk_eq : k = N := by
        dsimp only [lo, hi] at hlo_k hhi_k
        unfold rad at hlo_k hhi_k
        have hk_lt : (k : ℝ) + 2 < (N : ℝ) + 3 := by
          rw [one_div_lt_one_div (by positivity) (by positivity)] at hlo_k
          linarith
        have hN_lt : (N : ℝ) + 1 < (k : ℝ) + 2 := by
          rw [one_div_lt_one_div (by positivity) (by positivity)] at hhi_k
          linarith
        have h1 : k < N + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (N : ℝ) + 1)
        have h2 : N < k + 1 := by exact_mod_cast (by linarith : (N : ℝ) < (k : ℝ) + 1)
        omega
      subst hk_eq
      exact hxk
  have hUc_cov : Uᶜ ⊆ S ∪ Hᶜ := by
    intro x hxUc
    by_cases hxH : x ∈ H
    · left
      have hx1_nonneg : 0 ≤ x.1 1 := hxH.1
      have hx1_ne : x.1 1 ≠ 0 := by
        intro hx1_0
        have hx2_0 : x.1 2 = 0 := by simpa [hx1_0] using hxH.2.2.1
        have hx0_or : x.1 0 = -rad N ∨ x.1 0 = rad N := by
          rcases hxH.2.2.2.2.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · linarith
        rcases hx0_or with h | h
        · have hxa : x = a := by
            ext i
            fin_cases i <;> simp [a, h, hx1_0, hx2_0]
          exact hxUc (hxa ▸ haU)
        · have hxb : x = b := by
            ext i
            fin_cases i <;> simp [b, h, hx1_0, hx2_0]
          exact hxUc (hxb ▸ hbU)
      have hx1_pos : 0 < x.1 1 := lt_of_le_of_ne hx1_nonneg (Ne.symm hx1_ne)
      have hx2 : x.1 2 = rad N * x.1 1 := hxH.2.2.1
      refine ⟨hx1_pos, ?_, ?_⟩
      · rw [hx2]; exact mul_lt_mul_of_pos_right hlo_lt hx1_pos
      · rw [hx2]; exact mul_lt_mul_of_pos_right hlt_hi hx1_pos
    · exact Or.inr hxH
  have hmS : m ∈ Uᶜ ∩ S := by
    refine ⟨hmUc, ?_⟩
    simp only [S, Set.mem_ofPred, m, p3_1, p3_2]
    refine ⟨by norm_num, ?_, ?_⟩
    · simpa using hlo_lt
    · simpa using hlt_hi
  have hqbotHc : qbot ∈ Uᶜ ∩ Hᶜ := by
    refine ⟨hqbotUc, ?_⟩
    intro hqH
    have : (0 : ℝ) ≤ -1 := by simpa [qbot] using hqH.1
    linarith
  obtain ⟨z, -, hzS, hzHc⟩ := hUc_pre S Hᶜ hS_open hH_closed.isOpen_compl hUc_cov ⟨m, hmS⟩ ⟨qbot, hqbotHc⟩
  exact hzHc (hSH hzS)

end

end OMA.S_mo_168954_proof

theorem OMA.solution : type_of% @OMA.S_mo_168954.main := by
  intro h
  have : Infinite OMA.S_mo_168954_proof.XSpace := OMA.S_mo_168954_proof.infinite_XSpace
  have : ConnectedSpace OMA.S_mo_168954_proof.XSpace := OMA.S_mo_168954_proof.connected_XSpace
  have : LocallyConnectedSpace OMA.S_mo_168954_proof.XSpace :=
    OMA.S_mo_168954_proof.locallyConnected_XSpace
  exact OMA.S_mo_168954_proof.no_good_basis_XSpace
    (h OMA.S_mo_168954_proof.XSpace OMA.S_mo_168954_proof.no_cut_points_XSpace)
