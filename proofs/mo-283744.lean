import OMAStatements.S_mo_283744
import Mathlib

/-! Proof. Necessity by splitting row masses. Sufficiency: group the rows by their support type
(a subset of the finitely many columns), solve the finite problem for types with exact support
(Gale supply-demand theorem via convex separation and a layer-cake inequality, then a uniform
positive allocation of a small share on every allowed edge), and split each type back among its
rows proportionally to the row margins. -/

namespace OMA.P_mo_283744

open Finset

section finite

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem layer_cake_aux (P : α → Finset β) (a : α → ℝ) (b : β → ℝ) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t, a t = ∑ j, b j)
    (hcond : ∀ L : Finset β, ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t ≤ ∑ j ∈ L, b j)
    (m : α → β) : ∀ (k : ℕ) (y : β → ℝ), (∀ j, 0 ≤ y j) →
      (univ.filter (fun j => 0 < y j)).card ≤ k →
      (∀ t, 0 < a t → m t ∈ P t ∧ ∀ j ∈ P t, y j ≤ y (m t)) →
      ∑ j, b j * y j ≤ ∑ t, a t * y (m t) := by
  intro k
  induction k with
  | zero =>
    intro y hy hk _
    have h0 : ∀ j, y j = 0 := by
      intro j
      have hc : univ.filter (fun j => 0 < y j) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have : j ∉ univ.filter (fun j => 0 < y j) := by rw [hc]; simp
      simp only [mem_filter, mem_univ, true_and, not_lt] at this
      exact le_antisymm this (hy j)
    simp [h0]
  | succ k ih =>
    intro y hy hk hm
    set L := univ.filter (fun j => 0 < y j) with hLdef
    rcases L.eq_empty_or_nonempty with hLe | hne
    · apply ih y hy (by show L.card ≤ k; rw [hLe]; simp) hm
    obtain ⟨j0, hj0L, hj0⟩ := L.exists_mem_eq_inf' hne y
    set δ := L.inf' hne y with hδ
    have hmemL : ∀ j, j ∈ L ↔ 0 < y j := fun j => by simp [hLdef]
    have hδle : ∀ j ∈ L, δ ≤ y j := fun j hj => L.inf'_le y hj
    have hδpos : 0 < δ := by rw [hj0]; exact (hmemL j0).1 hj0L
    set y' : β → ℝ := fun j => if j ∈ L then y j - δ else y j with hy'
    have hdec : ∀ j, y j = y' j + δ * (if j ∈ L then 1 else 0) := by
      intro j; by_cases h : j ∈ L <;> simp [hy', h]
    have hnotL : ∀ j, j ∉ L → y j = 0 := by
      intro j h
      exact le_antisymm (not_lt.mp (fun h' => h ((hmemL j).2 h'))) (hy j)
    have hy'0 : ∀ j, 0 ≤ y' j := by
      intro j; by_cases h : j ∈ L
      · simp only [hy', h, if_true]; linarith [hδle j h]
      · simp only [hy', h, if_false]; exact hy j
    have hk' : (univ.filter (fun j => 0 < y' j)).card ≤ k := by
      have hsub : univ.filter (fun j => 0 < y' j) ⊆ L.erase j0 := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        by_cases h : j ∈ L
        · simp only [hy', h, if_true] at hj
          refine Finset.mem_erase.mpr ⟨?_, h⟩
          rintro rfl; rw [← hj0] at hj; linarith
        · simp only [hy', h, if_false] at hj
          exact absurd ((hmemL j).2 hj) h
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hj0L] at this
      omega
    have hm' : ∀ t, 0 < a t → m t ∈ P t ∧ ∀ j ∈ P t, y' j ≤ y' (m t) := by
      intro t ht
      refine ⟨(hm t ht).1, fun j hj => ?_⟩
      have hyj := (hm t ht).2 j hj
      by_cases hmt : m t ∈ L
      · simp only [hy', hmt, if_true]
        by_cases h : j ∈ L
        · simp only [h, if_true]; linarith
        · simp only [h, if_false]; rw [hnotL j h]; linarith [hδle _ hmt]
      · have h1 := hnotL _ hmt
        have hj' : j ∉ L := fun h => by
          have := (hmemL j).1 h; linarith
        simp only [hy', hmt, hj', if_false]; rw [h1, hnotL j hj']
    have IH := ih y' hy'0 hk' hm'
    -- key inequality
    have hkey : ∑ j ∈ L, b j ≤ ∑ t ∈ univ.filter (fun t => m t ∈ L), a t := by
      have h1 := hcond Lᶜ
      have h2 : ∑ t ∈ univ.filter (fun t => m t ∉ L), a t ≤
          ∑ t ∈ univ.filter (fun t => P t ⊆ Lᶜ), a t := by
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro t _
        by_cases hmt : m t ∈ L
        · simp only [hmt, not_true_eq_false, if_false]
          split_ifs <;> simp [ha t]
        · simp only [hmt, not_false_eq_true, if_true]
          rcases (ha t).lt_or_eq with hpos | hz
          · have : P t ⊆ Lᶜ := by
              intro j hj
              have hyj := (hm t hpos).2 j hj
              rw [hnotL _ hmt] at hyj
              rw [Finset.mem_compl]
              intro h; have := (hmemL j).1 h; linarith
            simp [this]
          · rw [← hz]; split_ifs <;> simp
      have h3 := Finset.sum_filter_add_sum_filter_not univ (fun t => m t ∈ L) a
      have h4 := Finset.sum_add_sum_compl L b
      linarith
    have eL : ∑ j, b j * y j = ∑ j, b j * y' j + δ * ∑ j ∈ L, b j := by
      calc ∑ j, b j * y j = ∑ j, (b j * y' j + δ * (if j ∈ L then b j else 0)) :=
            Finset.sum_congr rfl (fun j _ => by rw [hdec j]; split_ifs <;> ring)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, univ_inter]
    have eA : ∑ t, a t * y (m t) = ∑ t, a t * y' (m t) +
        δ * ∑ t ∈ univ.filter (fun t => m t ∈ L), a t := by
      calc ∑ t, a t * y (m t) = ∑ t, (a t * y' (m t) + δ * (if m t ∈ L then a t else 0)) :=
            Finset.sum_congr rfl (fun t _ => by rw [hdec (m t)]; split_ifs <;> ring)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
    have := mul_le_mul_of_nonneg_left hkey hδpos.le
    linarith

/-- Layer-cake inequality, with a fixed choice m of maximizers. -/
theorem layer_cake (P : α → Finset β) (a : α → ℝ) (b : β → ℝ) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t, a t = ∑ j, b j)
    (hcond : ∀ L : Finset β, ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t ≤ ∑ j ∈ L, b j)
    (y : β → ℝ) (m : α → β) (hm : ∀ t, 0 < a t → m t ∈ P t ∧ ∀ j ∈ P t, y j ≤ y (m t)) :
    ∑ j, b j * y j ≤ ∑ t, a t * y (m t) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have : IsEmpty α := m.isEmpty
    simp
  set mn := univ.inf' univ_nonempty y
  have hmn : ∀ j, mn ≤ y j := fun j => univ.inf'_le y (mem_univ j)
  have h := layer_cake_aux P a b ha hsum hcond m _ (fun j => y j - mn) (fun j => by linarith [hmn j])
    le_rfl (fun t ht => ⟨(hm t ht).1, fun j hj => by linarith [(hm t ht).2 j hj]⟩)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  rw [hsum] at h
  linarith

/-- Gale supply-demand theorem with support inside P. -/
theorem gale (P : α → Finset β) (a : α → ℝ) (b : β → ℝ) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t, a t = ∑ j, b j)
    (hcond : ∀ L : Finset β, ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t ≤ ∑ j ∈ L, b j) :
    ∃ x : α → β → ℝ, (∀ t j, 0 ≤ x t j) ∧ (∀ t j, j ∉ P t → x t j = 0) ∧
      (∀ t, ∑ j, x t j = a t) ∧ (∀ j, ∑ t, x t j = b j) := by
  classical
  -- rows of positive mass have nonempty support
  have hne : ∀ t, 0 < a t → (P t).Nonempty := by
    intro t ht
    by_contra hP
    rw [Finset.not_nonempty_iff_eq_empty] at hP
    have h1 := hcond ∅
    simp only [Finset.sum_empty] at h1
    have h2 : a t ≤ ∑ s ∈ univ.filter (fun s => P s ⊆ ∅), a s :=
      Finset.single_le_sum (f := a) (fun s _ => ha s) (by simp [hP])
    linarith
  rcases isEmpty_or_nonempty β with hβ | hβ
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, fun j => isEmptyElim j⟩
    intro t
    have h0 : ∑ s, a s = 0 := by rw [hsum]; simp
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => ha s)).1 h0 t (Finset.mem_univ _)
    simp [this]
  let X : Set (α → β → ℝ) := {x | (∀ t j, 0 ≤ x t j) ∧ (∀ t j, j ∉ P t → x t j = 0) ∧
      ∀ t, ∑ j, x t j = a t}
  let g : (α → β → ℝ) →ₗ[ℝ] (β → ℝ) := ∑ t : α, (LinearMap.proj t : (α → β → ℝ) →ₗ[ℝ] (β → ℝ))
  have hg : ∀ x j, g x j = ∑ t, x t j := by
    intro x j
    simp [g, Finset.sum_apply]
  have hXc : IsClosed X := by
    have : X = (⋂ t, ⋂ j, {x : α → β → ℝ | 0 ≤ x t j}) ∩
        ((⋂ t, ⋂ j, {x : α → β → ℝ | j ∉ P t → x t j = 0}) ∩
          ⋂ t, {x : α → β → ℝ | ∑ j, x t j = a t}) := by
      ext x; simp [X]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun t => isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun t => isClosed_iInter fun j => ?_)
        (isClosed_iInter fun t => ?_))
    · exact isClosed_le continuous_const (by fun_prop)
    · by_cases h : j ∈ P t
      · simp [h]
      · simp only [h, not_false_eq_true, forall_const]
        exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have hXb : Bornology.IsBounded X := by
    refine (Metric.isBounded_Icc (0 : α → β → ℝ) (fun t _ => a t)).subset ?_
    intro x hx
    refine ⟨fun t j => hx.1 t j, fun t j => ?_⟩
    show x t j ≤ a t
    rw [← hx.2.2 t]
    exact Finset.single_le_sum (f := x t) (fun k _ => hx.1 t k) (Finset.mem_univ j)
  have hXk : IsCompact X := Metric.isCompact_of_isClosed_isBounded hXc hXb
  have hXcv : Convex ℝ X := by
    intro x hx z hz p q hp hq hpq
    refine ⟨fun t j => ?_, fun t j hj => ?_, fun t => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx.1 t j; have := hz.1 t j; positivity
    · simp [hx.2.1 t j hj, hz.2.1 t j hj]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.2 t, hz.2.2 t]
      rw [← add_mul, hpq, one_mul]
  have hgc : Continuous g := LinearMap.continuous_of_finiteDimensional g
  have hCk : IsCompact (g '' X) := hXk.image hgc
  have hCcv : Convex ℝ (g '' X) := hXcv.linear_image g
  by_cases hb : b ∈ g '' X
  · obtain ⟨x, hx, hxb⟩ := hb
    refine ⟨x, hx.1, hx.2.1, hx.2.2, fun j => ?_⟩
    rw [← hg, hxb]
  exfalso
  obtain ⟨f, u, hfu, hub⟩ := geometric_hahn_banach_closed_point hCcv hCk.isClosed hb
  let y : β → ℝ := fun j => f (fun k => if j = k then 1 else 0)
  have hf : ∀ z : β → ℝ, f z = ∑ j, z j * y j := by
    intro z
    have := LinearMap.pi_apply_eq_sum_univ (f : (β → ℝ) →ₗ[ℝ] ℝ) z
    simpa [y, smul_eq_mul] using this
  have hm : ∀ t, ∃ m : β, 0 < a t → m ∈ P t ∧ ∀ j ∈ P t, y j ≤ y m := by
    intro t
    by_cases h : 0 < a t
    · obtain ⟨m, hm1, hm2⟩ := Finset.exists_max_image (P t) y (hne t h)
      exact ⟨m, fun _ => ⟨hm1, hm2⟩⟩
    · exact ⟨Classical.arbitrary β, fun h' => absurd h' h⟩
  choose m hm using hm
  let x0 : α → β → ℝ := fun t j => if 0 < a t then (if j = m t then a t else 0) else 0
  have hrow0 : ∀ t, ∑ j, x0 t j = a t := by
    intro t
    by_cases h : 0 < a t
    · simp [x0, h]
    · simp only [x0, h, if_false, Finset.sum_const_zero]
      exact le_antisymm (not_lt.1 h) (ha t) |>.symm
  have hx0 : x0 ∈ X := by
    refine ⟨fun t j => ?_, fun t j hj => ?_, hrow0⟩
    · simp only [x0]; split_ifs <;> first | exact ha t | exact le_rfl
    · simp only [x0]
      split_ifs with h1 h2
      · exact absurd (h2 ▸ (hm t h1).1) hj
      · rfl
      · rfl
  have hval : f (g x0) = ∑ t, a t * y (m t) := by
    rw [hf]
    simp_rw [hg, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : 0 < a t
    · simp [x0, h]
    · have : a t = 0 := le_antisymm (not_lt.1 h) (ha t)
      simp [x0, this]
  have hlc := layer_cake P a b ha hsum hcond y m hm
  have h1 := hfu (g x0) ⟨x0, hx0, rfl⟩
  rw [hval] at h1
  rw [hf] at hub
  linarith

/-- Exact support version. -/
theorem exact (P : α → Finset β) (a : α → ℝ) (b : β → ℝ) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t, a t = ∑ j, b j)
    (hcond : ∀ L : Finset β, ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t ≤ ∑ j ∈ L, b j)
    (htight : ∀ L : Finset β, ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t = ∑ j ∈ L, b j →
      ∀ t, 0 < a t → (∃ j ∈ L, j ∈ P t) → P t ⊆ L) :
    ∃ x : α → β → ℝ, (∀ t j, 0 ≤ x t j) ∧ (∀ t j, 0 < x t j ↔ (0 < a t ∧ j ∈ P t)) ∧
      (∀ t, ∑ j, x t j = a t) ∧ (∀ j, ∑ t, x t j = b j) := by
  classical
  have hne : ∀ t, 0 < a t → (P t).Nonempty := by
    intro t ht
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have h0 := hcond ∅
    simp only [Finset.sum_empty] at h0
    have : a t ≤ ∑ s ∈ univ.filter (fun s => P s ⊆ ∅), a s :=
      Finset.single_le_sum (f := a) (fun s _ => ha s) (by simp [hcon])
    linarith
  have hA0 : 0 ≤ ∑ t, a t := Finset.sum_nonneg (fun t _ => ha t)
  let h : Finset β → ℝ := fun L =>
    if ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t < ∑ j ∈ L, b j then
      ∑ j ∈ L, b j - ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t else 1
  have hpos : ∀ L, 0 < h L := by
    intro L
    simp only [h]
    split_ifs with hl
    · linarith
    · exact one_pos
  obtain ⟨L0, -, hL0⟩ :=
    Finset.exists_min_image (univ : Finset (Finset β)) h ⟨∅, Finset.mem_univ _⟩
  have hδ : 0 < h L0 := hpos L0
  obtain ⟨ε, hε0, hε1, hεA⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε * ∑ t, a t ≤ h L0 := by
    refine ⟨min (1 / 2) (h L0 / (∑ t, a t + 1)), lt_min (by norm_num) (div_pos hδ (by linarith)),
      min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (h L0 / (∑ t, a t + 1)) ≤ h L0 / (∑ t, a t + 1) := min_le_right _ _
    have h2 : h L0 / (∑ t, a t + 1) * ∑ t, a t ≤ h L0 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    calc min (1 / 2) (h L0 / (∑ t, a t + 1)) * ∑ t, a t ≤ h L0 / (∑ t, a t + 1) * ∑ t, a t :=
          mul_le_mul_of_nonneg_right h1 hA0
      _ ≤ h L0 := h2
  let x0 : α → β → ℝ := fun t j => if 0 < a t ∧ j ∈ P t then ε * a t / (P t).card else 0
  have hx0nn : ∀ t j, 0 ≤ x0 t j := by
    intro t j
    simp only [x0]
    split_ifs with hc
    · exact div_nonneg (mul_nonneg hε0.le (ha t)) (Nat.cast_nonneg _)
    · exact le_rfl
  have hx0out : ∀ t j, j ∉ P t → x0 t j = 0 := by
    intro t j hj
    simp [x0, hj]
  have hx0zero : ∀ t j, a t = 0 → x0 t j = 0 := by
    intro t j hj
    simp [x0, hj]
  have hx0row : ∀ t, ∑ j, x0 t j = ε * a t := by
    intro t
    by_cases hat : 0 < a t
    · have hcard : ((P t).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr (hne t hat)).ne'
      simp only [x0, hat, true_and]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
    · have h0 : a t = 0 := le_antisymm (not_lt.mp hat) (ha t)
      simp [hx0zero t _ h0, h0]
  let c : β → ℝ := fun j => ∑ t, x0 t j
  have hcL : ∀ L : Finset β, ∑ j ∈ L, c j = ∑ t, ∑ j ∈ L, x0 t j := fun L => Finset.sum_comm
  have hcle : ∀ L : Finset β, ∑ j ∈ L, c j ≤ ε * ∑ t, a t := by
    intro L
    rw [hcL, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [← hx0row t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hx0nn t j)
  have hctot : ∑ j, c j = ε * ∑ t, a t := by
    rw [hcL, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => hx0row t)
  have hctight : ∀ L : Finset β, ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t = ∑ j ∈ L, b j →
      ∑ j ∈ L, c j = ε * ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t := by
    intro L hL
    rw [hcL, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs with hsub
    · rw [← hx0row t]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      exact hx0out t j (fun hp => hj (hsub hp))
    · rw [mul_zero]
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hat : 0 < a t
      · apply hx0out
        intro hp
        exact hsub (htight L hL t hat ⟨j, hj, hp⟩)
      · exact hx0zero t j (le_antisymm (not_lt.mp hat) (ha t))
  obtain ⟨x', hx'nn, hx'out, hx'row, hx'col⟩ :=
    gale P (fun t => (1 - ε) * a t) (fun j => b j - c j)
      (fun t => mul_nonneg (by linarith) (ha t))
      (by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hctot, ← hsum]
        ring)
      (by
        intro L
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hS0 : 0 ≤ ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t :=
          Finset.sum_nonneg (fun t _ => ha t)
        have hm := mul_nonneg hε0.le hS0
        by_cases hlt : ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t < ∑ j ∈ L, b j
        · have hg : h L0 ≤ h L := hL0 L (Finset.mem_univ _)
          have hh : h L = ∑ j ∈ L, b j - ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t := by
            simp only [h, if_pos hlt]
          have := hcle L
          linarith
        · have heq : ∑ t ∈ univ.filter (fun t => P t ⊆ L), a t = ∑ j ∈ L, b j :=
            le_antisymm (hcond L) (not_lt.mp hlt)
          rw [hctight L heq]
          linarith)
  refine ⟨fun t j => x0 t j + x' t j, ?_, ?_, ?_, ?_⟩
  · intro t j
    exact add_nonneg (hx0nn t j) (hx'nn t j)
  · intro t j
    constructor
    · intro hp
      by_contra hn
      by_cases hj : j ∈ P t
      · have hat : a t = 0 := le_antisymm (not_lt.mp (fun h' => hn ⟨h', hj⟩)) (ha t)
        have hrow0 : ∑ k, x' t k = 0 := by
          rw [hx'row t, hat, mul_zero]
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hx'nn t k)).mp hrow0 j
          (Finset.mem_univ _)
        have h0 := hx0zero t j hat
        simp only [h0, hz, add_zero, lt_irrefl] at hp
      · have h1 := hx0out t j hj
        have h2 := hx'out t j hj
        simp only [h1, h2, add_zero, lt_irrefl] at hp
    · rintro ⟨hat, hj⟩
      have hx0p : 0 < x0 t j := by
        simp only [x0, hat, hj, and_self, if_true]
        exact div_pos (mul_pos hε0 hat) (by exact_mod_cast Finset.card_pos.mpr (hne t hat))
      have := hx'nn t j
      show 0 < x0 t j + x' t j
      linarith
  · intro t
    rw [Finset.sum_add_distrib, hx0row, hx'row]
    ring
  · intro j
    rw [Finset.sum_add_distrib, hx'col]
    simp only [c]
    ring

end finite

open OMA.S_mo_283744

theorem necessity (n : ℕ) (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Fin n → Prop)
    (hr : ∀ i, 0 < r i) (hS : HasSum r 1)
    (A : Matrix ℕ (Fin n) ℝ) (hA0 : ∀ i j, 0 ≤ A i j) (hAW : ∀ i j, 0 < A i j ↔ W i j)
    (hrow : ∀ i, ∑ j, A i j = r i) (hcol : ∀ j, HasSum (fun i => A i j) (s j)) :
    supportCondition r s W := by
  intro K L hKL
  have hz : ∀ i ∈ K, ∀ j ∉ L, A i j = 0 := fun i hi j hj =>
    le_antisymm (not_lt.1 (fun h => hKL i hi j hj ((hAW i j).1 h))) (hA0 i j)
  have hsm : ∀ j, Summable (fun i => A i j) := fun j => (hcol j).summable
  have hrK : ∀ i : K, r i = ∑ j ∈ L, A i j := by
    intro i
    rw [← hrow]
    exact (Finset.sum_subset (Finset.subset_univ L)
      (fun j _ hj => hz i i.2 j hj)).symm
  have h1 : rowMass r K = ∑ j ∈ L, ∑' i : K, A i j := by
    unfold rowMass
    rw [tsum_congr hrK]
    exact Summable.tsum_finsetSum (fun j _ => (hsm j).subtype K)
  have h2 : ∀ j, s j = ∑' i : K, A i j + ∑' i : (Kᶜ : Set ℕ), A i j := fun j =>
    (hcol j).tsum_eq.symm.trans
      (Summable.tsum_add_tsum_compl ((hsm j).subtype K) ((hsm j).subtype Kᶜ)).symm
  have h3 : ∑ j ∈ L, s j = rowMass r K + ∑ j ∈ L, ∑' i : (Kᶜ : Set ℕ), A i j := by
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => h2 j)
  have hnn : ∀ j, 0 ≤ ∑' i : (Kᶜ : Set ℕ), A i j := fun j => tsum_nonneg (fun i => hA0 i j)
  have hD : 0 ≤ ∑ j ∈ L, ∑' i : (Kᶜ : Set ℕ), A i j := Finset.sum_nonneg (fun j _ => hnn j)
  refine ⟨by rw [h3]; linarith, ?_⟩
  rw [h3]
  constructor
  · intro heq i hi j hj hW
    have h0 : ∑ j ∈ L, ∑' i : (Kᶜ : Set ℕ), A i j = 0 := by linarith
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 h0 j hj
    have hle : A i j ≤ ∑' k : (Kᶜ : Set ℕ), A k j :=
      ((hsm j).subtype Kᶜ).le_tsum (⟨i, hi⟩ : (Kᶜ : Set ℕ)) (fun k _ => hA0 k j)
    have hpos := (hAW i j).2 hW
    linarith
  · intro h
    have h0 : ∑ j ∈ L, ∑' i : (Kᶜ : Set ℕ), A i j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      refine (tsum_congr (fun i => ?_)).trans tsum_zero
      exact le_antisymm (not_lt.1 (fun hp => h i i.2 j hj ((hAW i j).1 hp))) (hA0 i j)
    linarith

theorem sufficiency (n : ℕ) (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Fin n → Prop)
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j) (hS : HasSum r 1) (hs1 : (∑ j, s j) = 1)
    (hc : supportCondition r s W) :
    ∃ A : Matrix ℕ (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 < A i j ↔ W i j) ∧
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, HasSum (fun i => A i j) (s j)) := by
  classical
  let τ : ℕ → Finset (Fin n) := fun i => univ.filter (W i)
  have hτ : ∀ i j, j ∈ τ i ↔ W i j := fun i j => by simp [τ]
  let f : Finset (Fin n) → ℕ → ℝ := fun T i => if τ i = T then r i else 0
  have hf0 : ∀ T i, 0 ≤ f T i := fun T i => by
    simp only [f]; split_ifs <;> [exact (hr i).le; exact le_rfl]
  have hfs : ∀ T, Summable (f T) := fun T =>
    Summable.of_nonneg_of_le (hf0 T) (fun i => by
      simp only [f]; split_ifs <;> [exact le_rfl; exact (hr i).le]) hS.summable
  let R : Finset (Fin n) → ℝ := fun T => ∑' i, f T i
  have hR : ∀ T, HasSum (f T) (R T) := fun T => (hfs T).hasSum
  have hR0 : ∀ T, 0 ≤ R T := fun T => tsum_nonneg (hf0 T)
  have hRi : ∀ i, r i ≤ R (τ i) := fun i => by
    have := (hfs (τ i)).le_tsum i (fun j _ => hf0 _ j)
    simpa [f] using this
  have hRpos : ∀ i, 0 < R (τ i) := fun i => lt_of_lt_of_le (hr i) (hRi i)
  -- grouping over a finset of types
  have hgroup : ∀ F : Finset (Finset (Fin n)),
      HasSum (fun i => if τ i ∈ F then r i else 0) (∑ T ∈ F, R T) := fun F => by
    have := hasSum_sum (s := F) (fun T _ => hR T)
    convert this using 1
    funext i
    simp only [f]
    rw [Finset.sum_ite_eq]
  have htot : ∑ T, R T = 1 := by
    have := hgroup univ
    simp only [Finset.mem_univ, if_true] at this
    exact this.unique hS
  have hmass : ∀ L : Finset (Fin n),
      rowMass r {i | τ i ⊆ L} = ∑ T ∈ univ.filter (fun T => T ⊆ L), R T := fun L => by
    unfold rowMass
    rw [_root_.tsum_subtype]
    apply HasSum.tsum_eq
    convert hgroup (univ.filter (fun T => T ⊆ L)) using 1
    funext i
    simp [Set.indicator]
  have hK : ∀ L : Finset (Fin n), ∀ i ∈ {i | τ i ⊆ L}, ∀ j ∉ L, ¬ W i j :=
    fun L i hi j hj hW => hj (hi ((hτ i j).2 hW))
  obtain ⟨x, hx0, hxpos, hxrow, hxcol⟩ := exact (fun T => T) R s hR0
    (by rw [htot, hs1])
    (fun L => by rw [← hmass]; exact (hc _ L (hK L)).1)
    (fun L heq T hT hTL => by
      obtain ⟨j, hjL, hjT⟩ := hTL
      have hall := ((hc _ L (hK L)).2).1 (by rw [hmass]; exact heq)
      obtain ⟨i, hi⟩ : ∃ i, τ i = T := by
        by_contra hne
        simp only [not_exists] at hne
        have : f T = 0 := funext fun i => by simp [f, hne i]
        have h0 : R T = 0 := by simp only [R, this, Pi.zero_apply, tsum_zero]
        linarith
      have hiK : i ∈ {i | τ i ⊆ L} := by
        by_contra hiK
        exact hall i hiK j hjL ((hτ i j).1 (hi ▸ hjT))
      exact hi ▸ hiK)
  refine ⟨fun i j => r i * x (τ i) j / R (τ i), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact div_nonneg (mul_nonneg (hr i).le (hx0 _ _)) (hR0 _)
  · intro i j
    simp only
    rw [mul_div_assoc, mul_pos_iff_of_pos_left (hr i), div_pos_iff_of_pos_right (hRpos i),
      hxpos, hτ]
    exact and_iff_right (hRpos i)
  · intro i
    simp only
    simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hxrow,
      div_self (hRpos i).ne', mul_one]
  · intro j
    have := hasSum_sum (s := univ) (fun T _ => (hR T).mul_right (x T j / R T))
    have e1 : (fun i => ∑ T, f T i * (x T j / R T)) = fun i => r i * x (τ i) j / R (τ i) := by
      funext i
      simp only [f, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [mul_div_assoc]
    have e2 : ∑ T, R T * (x T j / R T) = s j := by
      rw [← hxcol j]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases h : R T = 0
      · have : x T j = 0 := by
          rcases (hx0 T j).lt_or_eq with hlt | heq
          · have := ((hxpos T j).1 hlt).1; linarith
          · exact heq.symm
        simp [h, this]
      · field_simp
    rw [e1, e2] at this
    exact this

end OMA.P_mo_283744

open OMA.P_mo_283744 in
theorem OMA.solution : type_of% @OMA.S_mo_283744.main := by
  intro n r s W hr hs hS hs1
  constructor
  · rintro ⟨A, hA0, hAW, hrow, hcol⟩
    exact necessity n r s W hr hS A hA0 hAW hrow hcol
  · exact sufficiency n r s W hr hs hS hs1
