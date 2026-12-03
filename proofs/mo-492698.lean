import OMAStatements.S_mo_492698
import Mathlib

namespace OMA.S_mo_492698.Aux

lemma ne1 (p : V) : p.1.1 ≠ 0 := by
  have := p.2; simp only [V, Set.mem_setOf_eq] at this
  intro h; rw [h] at this; simp at this
lemma ne2 (p : V) : p.1.2.1 ≠ 0 := by
  have := p.2; simp only [V, Set.mem_setOf_eq] at this
  intro h; rw [h] at this; simp at this
lemma ne3 (p : V) : p.1.2.2 ≠ 0 := by
  have := p.2; simp only [V, Set.mem_setOf_eq] at this
  intro h; rw [h] at this; simp at this

lemma contBool (g : V → ℝ) (hg : Continuous g) (h0 : ∀ p, g p ≠ 0) :
    Continuous (fun p : V => decide (0 < g p)) := by
  apply continuous_discrete_rng.2
  intro b
  cases b
  · have : (fun p : V => decide (0 < g p)) ⁻¹' {false} = {p | g p < 0} := by
      ext p; simp [h0 p, lt_of_le_of_ne]
      constructor
      · intro h; exact lt_of_le_of_ne h (h0 p)
      · intro h; exact h.le
    rw [this]; exact isOpen_lt hg continuous_const
  · have : (fun p : V => decide (0 < g p)) ⁻¹' {true} = {p | 0 < g p} := by
      ext p; simp
    rw [this]; exact isOpen_lt continuous_const hg

noncomputable def sg (p : V) : Bool × Bool := (decide (0 < p.1.1), decide (0 < p.1.2.1))

lemma sg_cont : Continuous sg :=
  Continuous.prodMk (contBool _ (continuous_fst.comp continuous_subtype_val) ne1)
    (contBool _ (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) ne2)

lemma prod_pos (x x' : ℝ) (hx : x ≠ 0) (hx' : x' ≠ 0) (h : decide (0 < x) = decide (0 < x')) : 0 < x * x' := by
  simp only [decide_eq_decide] at h
  rcases lt_or_gt_of_ne hx with h1 | h1
  · have : x' < 0 := lt_of_le_of_ne (not_lt.1 (fun h2 => by linarith [h.2 h2])) hx'
    nlinarith
  · have := h.1 h1
    nlinarith

lemma inj (p q : V) (h : sg p = sg q) : (ConnectedComponents.mk p = ConnectedComponents.mk q) := by
  have hx := prod_pos _ _ (ne1 p) (ne1 q) (congrArg Prod.fst h)
  have hy := prod_pos _ _ (ne2 p) (ne2 q) (congrArg Prod.snd h)
  obtain ⟨⟨x, y, z⟩, hp⟩ := p
  obtain ⟨⟨x', y', z'⟩, hq⟩ := q
  simp only at hx hy
  have hp' : x * y * z = 1 := by simpa [V, sub_eq_zero] using hp
  have hq' : x' * y' * z' = 1 := by simpa [V, sub_eq_zero] using hq
  let a : ℝ → ℝ := fun t => (1 - t) * x + t * x'
  let b : ℝ → ℝ := fun t => (1 - t) * y + t * y'
  have ha : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < a t * x := by
    intro t ht
    have : a t * x = (1 - t) * (x * x) + t * (x * x') := by simp only [a]; ring
    rw [this]
    have hxx : 0 < x * x := by
      exact mul_self_pos.2 (show x ≠ 0 by intro h0; simp [h0] at hp')
    rcases ht with ⟨h0, h1⟩
    rcases eq_or_lt_of_le h0 with h2 | h2
    · subst h2; simpa using hxx
    · nlinarith [mul_pos h2 hx]
  have hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < b t * y := by
    intro t ht
    have : b t * y = (1 - t) * (y * y) + t * (y * y') := by simp only [b]; ring
    rw [this]
    have hyy : 0 < y * y := by
      exact mul_self_pos.2 (show y ≠ 0 by intro h0; simp [h0] at hp')
    rcases ht with ⟨h0, h1⟩
    rcases eq_or_lt_of_le h0 with h2 | h2
    · subst h2; simpa using hyy
    · nlinarith [mul_pos h2 hy]
  have hane : ∀ t ∈ Set.Icc (0:ℝ) 1, a t ≠ 0 := fun t ht h0 => by have := ha t ht; rw [h0] at this; simp at this
  have hbne : ∀ t ∈ Set.Icc (0:ℝ) 1, b t ≠ 0 := fun t ht h0 => by have := hb t ht; rw [h0] at this; simp at this
  let γ : ℝ → ℝ × ℝ × ℝ := fun t => (a t, b t, 1 / (a t * b t))
  have hγ : ContinuousOn γ (Set.Icc 0 1) := by
    refine ContinuousOn.prodMk (by fun_prop) (ContinuousOn.prodMk (by fun_prop) ?_)
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht; exact mul_ne_zero (hane t ht) (hbne t ht)
  have hS : IsPreconnected (γ '' Set.Icc 0 1) := isPreconnected_Icc.image _ hγ
  have hsub : γ '' Set.Icc 0 1 ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [V, Set.mem_setOf_eq, γ]
    have := hane t ht; have := hbne t ht
    field_simp; ring
  have hT : IsPreconnected (Subtype.val ⁻¹' (γ '' Set.Icc 0 1) : Set V) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 hsub]
    exact hS
  have m1 : (⟨(x, y, z), hp⟩ : V) ∈ (Subtype.val ⁻¹' (γ '' Set.Icc 0 1) : Set V) := by
    refine ⟨0, by simp, ?_⟩
    have : z = 1 / (x * y) := by
      have : x * y ≠ 0 := mul_ne_zero (show x ≠ 0 by intro h0; simp [h0] at hp') (show y ≠ 0 by intro h0; simp [h0] at hp')
      rw [eq_div_iff this]; linear_combination hp'
    simp [γ, a, b, this]
  have m2 : (⟨(x', y', z'), hq⟩ : V) ∈ (Subtype.val ⁻¹' (γ '' Set.Icc 0 1) : Set V) := by
    refine ⟨1, by simp, ?_⟩
    have : z' = 1 / (x' * y') := by
      have : x' * y' ≠ 0 := mul_ne_zero (show x' ≠ 0 by intro h0; simp [h0] at hq') (show y' ≠ 0 by intro h0; simp [h0] at hq')
      rw [eq_div_iff this]; linear_combination hq'
    simp [γ, a, b, this]
  rw [ConnectedComponents.coe_eq_coe']
  exact hT.subset_connectedComponent m2 m1

theorem mainAux : Nat.card (ConnectedComponents V) = 4 := by
  have hb : Function.Bijective (sg_cont.connectedComponentsLift) := by
    constructor
    · intro u v huv
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe u
      obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe v
      exact inj p q huv
    · rintro ⟨s, t⟩
      let x : ℝ := if s then 1 else -1
      let y : ℝ := if t then 1 else -1
      have hx : x ≠ 0 := by simp only [x]; split_ifs <;> norm_num
      have hy : y ≠ 0 := by simp only [y]; split_ifs <;> norm_num
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      have hm : (x, y, 1 / (x * y)) ∈ V := by
        simp only [V, Set.mem_setOf_eq]; field_simp; ring
      refine ⟨ConnectedComponents.mk ⟨_, hm⟩, ?_⟩
      show sg _ = _
      simp only [sg, x, y]
      cases s <;> cases t <;> simp
  rw [Nat.card_congr (Equiv.ofBijective _ hb)]
  simp
end OMA.S_mo_492698.Aux

theorem OMA.solution : type_of% @OMA.S_mo_492698.main := OMA.S_mo_492698.Aux.mainAux
