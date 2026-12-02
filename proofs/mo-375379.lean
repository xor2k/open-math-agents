import OMAStatements.S_mo_375379
import Mathlib

open Finset Set MeasureTheory
open scoped BigOperators

namespace H375379

lemma alt_low {n : ℕ} (s u : Finset (Fin n)) (h : s ⊆ u) :
    ∑ t ∈ Finset.Icc s u, (-1 : ℝ) ^ (t.card - s.card) = if s = u then 1 else 0 := by
  rw [Finset.Icc_eq_image_powerset h, Finset.sum_image]
  · have e : ∀ r ∈ (u \ s).powerset, (-1 : ℝ) ^ ((s ∪ r).card - s.card) = ((-1 : ℤ) ^ r.card : ℤ) := by
      intro r hr
      rw [Finset.mem_powerset] at hr
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hr Finset.disjoint_sdiff)]
      push_cast; simp
    rw [Finset.sum_congr rfl e, ← Int.cast_sum, Finset.sum_powerset_neg_one_pow_card]
    have : u \ s = ∅ ↔ s = u := by
      rw [Finset.sdiff_eq_empty_iff_subset]; exact ⟨fun h' => le_antisymm h h', fun h' => h' ▸ le_rfl⟩
    by_cases hs : s = u <;> simp [hs, this.mpr, (not_congr this).mpr]
  · intro r hr r' hr' hrr
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hr hr'
    have d1 := Finset.disjoint_of_subset_right hr (Finset.disjoint_sdiff (s := s) (t := u))
    have d2 := Finset.disjoint_of_subset_right hr' (Finset.disjoint_sdiff (s := s) (t := u))
    have := congrArg (· \ s) hrr
    simp only at this
    rwa [Finset.union_sdiff_cancel_left d1, Finset.union_sdiff_cancel_left d2] at this

lemma alt_high {n : ℕ} (s u : Finset (Fin n)) (h : s ⊆ u) :
    ∑ t ∈ Finset.Icc s u, (-1 : ℝ) ^ (u.card - t.card) = if s = u then 1 else 0 := by
  have e : ∀ t ∈ Finset.Icc s u, (-1 : ℝ) ^ (u.card - t.card)
      = (-1) ^ (u.card - s.card) * (-1) ^ (t.card - s.card) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have h1 := Finset.card_le_card ht.1
    have h2 := Finset.card_le_card ht.2
    rw [← pow_add]
    have : u.card - s.card + (t.card - s.card) = (u.card - t.card) + 2 * (t.card - s.card) := by omega
    rw [this, pow_add, pow_mul]; simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, alt_low s u h]
  split_ifs with hs <;> simp [hs]

open OMA.S_mo_375379

def minv {n : ℕ} (m : Index n → ℝ) (s : Index n) : ℝ :=
  ∑ t ∈ Finset.Ici s, (-1 : ℝ) ^ (t.card - s.card) * m t

lemma comm_iff {n : ℕ} (s : Index n) : ∀ t u : Index n,
    t ∈ Finset.Ici s ∧ u ∈ Finset.Ici t ↔ t ∈ Finset.Icc s u ∧ u ∈ Finset.Ici s := by
  intro t u
  simp only [Finset.mem_Ici, Finset.mem_Icc]
  exact ⟨fun ⟨a, b⟩ => ⟨⟨a, b⟩, a.trans b⟩, fun ⟨⟨a, b⟩, _⟩ => ⟨a, b⟩⟩

lemma minv_moment {n : ℕ} (x : Index n → ℝ) : minv (moment x) = x := by
  funext s
  unfold minv moment
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (comm_iff s)]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single s]
  · rw [alt_low s s le_rfl]; simp
  · intro u hu hne
    rw [alt_low s u (Finset.mem_Ici.1 hu), if_neg (Ne.symm hne)]; simp
  · intro h; exact absurd (Finset.mem_Ici.2 le_rfl) h

lemma moment_minv {n : ℕ} (m : Index n → ℝ) : moment (minv m) = m := by
  funext s
  unfold minv moment
  rw [Finset.sum_comm' (comm_iff s) (f := fun t u => (-1 : ℝ) ^ (u.card - t.card) * m u)]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single s]
  · rw [alt_high s s le_rfl]; simp
  · intro u hu hne
    rw [alt_high s u (Finset.mem_Ici.1 hu), if_neg (Ne.symm hne)]; simp
  · intro h; exact absurd (Finset.mem_Ici.2 le_rfl) h

def J (n k : ℕ) := {s : Index n // s.card = 1 ∨ k < s.card}
instance (n k : ℕ) : Fintype (J n k) := by unfold J; infer_instance

noncomputable def full {n k : ℕ} (y : J n k → ℝ) (s : Index n) : ℝ :=
  if h : s.card = 1 ∨ k < s.card then y ⟨s, h⟩
  else ∏ i ∈ s, y ⟨{i}, Or.inl (Finset.card_singleton i)⟩

noncomputable def psi {n k : ℕ} (y : J n k → ℝ) : Index n → ℝ := minv (full y)

lemma psi_contDiff {n k : ℕ} : ContDiff ℝ 1 (psi (n := n) (k := k)) := by
  have hf : ∀ s, ContDiff ℝ 1 (fun y : J n k → ℝ => full y s) := by
    intro s; unfold full; split_ifs <;> fun_prop
  refine contDiff_pi.2 fun s => ?_
  unfold psi minv
  exact ContDiff.sum fun t _ => contDiff_const.mul (hf t)

lemma full_singleton {n k : ℕ} (y : J n k → ℝ) (i : Fin n) :
    full y {i} = y ⟨{i}, Or.inl (Finset.card_singleton i)⟩ := by
  unfold full; rw [dif_pos (Or.inl (Finset.card_singleton i))]

lemma psi_valid {n k : ℕ} (y : J n k → ℝ) (hy : ∀ s, 0 < psi y s) :
    valid (k := k) (psi y) ∧ (fun t : J n k => moment (psi y) t.1) = y := by
  have hm : moment (psi y) = full y := moment_minv _
  refine ⟨⟨hy, fun s hs => ?_⟩, ?_⟩
  · rw [hm]
    simp_rw [full_singleton]
    by_cases h1 : s.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      rw [Finset.prod_singleton, full_singleton]
    · unfold full; rw [dif_neg (by omega)]
  · funext t; rw [hm]; unfold full; rw [dif_pos t.2]; rfl

lemma valid_psi {n k : ℕ} (x : Index n → ℝ) (hx : valid (k := k) x) :
    psi (fun t : J n k => moment x t.1) = x := by
  have : full (fun t : J n k => moment x t.1) = moment x := by
    funext s; unfold full
    split_ifs with h
    · rfl
    · rw [hx.2 s (by omega)]
  unfold psi; rw [this, minv_moment]

lemma card_Ici' {n : ℕ} (s : Index n) : (Finset.Ici s).card = 2 ^ (n - s.card) := by
  have : Finset.Ici s = Finset.Icc s Finset.univ := by
    ext t; simp
  rw [this, Finset.Icc_eq_image_powerset (Finset.subset_univ _), Finset.card_image_of_injOn,
    Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  intro r hr r' hr' hrr
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hr hr'
  have d1 := Finset.disjoint_of_subset_right hr (Finset.disjoint_sdiff (s := s) (t := Finset.univ))
  have d2 := Finset.disjoint_of_subset_right hr' (Finset.disjoint_sdiff (s := s) (t := Finset.univ))
  have := congrArg (· \ s) hrr
  simp only at this
  rwa [Finset.union_sdiff_cancel_left d1, Finset.union_sdiff_cancel_left d2] at this

lemma x0_valid (n k : ℕ) : valid (k := k) (fun _ : Index n => ((1:ℝ)/2) ^ n) := by
  have hm : ∀ s : Index n, moment (fun _ : Index n => ((1:ℝ)/2) ^ n) s = (1/2) ^ s.card := by
    intro s
    unfold moment
    rw [Finset.sum_const, card_Ici', nsmul_eq_mul]
    have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
    obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le hs
    have e1 : ((1:ℝ)/2) ^ n = (1/2) ^ s.card * (1/2) ^ m := by rw [← pow_add, ← hm']
    rw [show n - s.card = m by omega, e1]
    push_cast
    rw [mul_left_comm, ← mul_pow]
    norm_num
  refine ⟨fun s => by positivity, fun s _ => ?_⟩
  rw [hm]; simp_rw [hm]; simp

lemma card_J (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Fintype.card (J n k) = 2 ^ n - ((∑ j ∈ Finset.range (k + 1), Nat.choose n j) - n) := by
  have hfib : ∀ j, (Finset.univ.filter (fun s : Index n => s.card = j)).card = Nat.choose n j := by
    intro j
    have e : Finset.univ.filter (fun s : Index n => s.card = j) = Finset.powersetCard j Finset.univ := by
      ext s; simp [Finset.mem_powersetCard_univ]
    rw [e, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hA : (Finset.univ.filter (fun s : Index n => s.card ≤ k)).card
      = ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hfib j]; congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      omega
    · intro s hs; simp at hs ⊢; omega
  have hB : (Finset.univ.filter (fun s : Index n => s.card = 1)).card = n := by
    rw [hfib 1, Nat.choose_one_right]
  have hsplit : (Finset.univ.filter (fun s : Index n => s.card ≤ k)).card
      = (Finset.univ.filter (fun s : Index n => s.card = 1)).card
        + (Finset.univ.filter (fun s : Index n => ¬ (s.card = 1 ∨ k < s.card))).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    · rw [Finset.disjoint_filter]; intro s _ h1 h2; exact h2 (Or.inl h1)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Index n))) (p := fun s : Index n => s.card = 1 ∨ k < s.card)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  have hJ : Fintype.card (J n k)
      = (Finset.univ.filter (fun s : Index n => s.card = 1 ∨ k < s.card)).card := by
    unfold J; convert Fintype.card_subtype (fun s : Index n => s.card = 1 ∨ k < s.card)
  omega

end H375379

open OMA.S_mo_375379 in
theorem OMA.solution : type_of% @OMA.S_mo_375379.main := by
  intro n k hk hkn
  rw [← H375379.card_J n k hk hkn]
  set S := {x : Index n → ℝ | valid (k := k) x}
  let L : (Index n → ℝ) →L[ℝ] (H375379.J n k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x t => moment x t.1
        map_add' := by intro x y; funext t; simp [moment, Finset.sum_add_distrib]
        map_smul' := by intro c x; funext t; simp [moment, Finset.mul_sum] }
  apply le_antisymm
  · have hS : S ⊆ H375379.psi '' Set.univ := fun x hx => ⟨_, trivial, H375379.valid_psi x hx⟩
    calc dimH S ≤ dimH (H375379.psi (n := n) (k := k) '' Set.univ) := dimH_mono hS
      _ ≤ dimH (Set.univ : Set (H375379.J n k → ℝ)) :=
          H375379.psi_contDiff.contDiffOn.dimH_image_le convex_univ le_rfl
      _ = _ := Real.dimH_univ_pi _
  · have hU : {y : H375379.J n k → ℝ | ∀ s, 0 < H375379.psi y s} ⊆ L '' S := fun y hy =>
      ⟨_, (H375379.psi_valid y hy).1, (H375379.psi_valid y hy).2⟩
    have hopen : IsOpen {y : H375379.J n k → ℝ | ∀ s, 0 < H375379.psi y s} := by
      have : {y : H375379.J n k → ℝ | ∀ s, 0 < H375379.psi y s} = ⋂ s, {y | 0 < H375379.psi y s} := by
        ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun s =>
        isOpen_lt continuous_const ((continuous_apply s).comp H375379.psi_contDiff.continuous)
    have hne : (interior (L '' S)).Nonempty := by
      refine ⟨L (fun _ => ((1:ℝ)/2) ^ n), interior_mono hU (hopen.interior_eq.symm ▸ ?_)⟩
      intro s
      have := H375379.valid_psi _ (H375379.x0_valid n k)
      change 0 < H375379.psi (fun t => moment _ t.1) s
      rw [this]; positivity
    calc ((Fintype.card (H375379.J n k) : ℕ) : ENNReal)
        = dimH (L '' S) := by
          rw [Real.dimH_of_nonempty_interior hne, Module.finrank_fintype_fun_eq_card]
      _ ≤ dimH S := L.lipschitz.dimH_image_le S
