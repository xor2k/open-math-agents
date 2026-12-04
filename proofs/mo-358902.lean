import OMAStatements.S_mo_358902
import Mathlib

namespace OMA.P_mo_358902

open OMA.S_mo_358902 Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma bdry_edge (a b y : V) :
    ∑ x : V, edgeChain a b x y = (if y = b then 1 else 0) - (if y = a then 1 else 0) := by
  simp only [edgeChain, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : y = b
    · subst h; simp
    · simp [h]
  · by_cases h : y = a
    · subst h; simp
    · simp [h]

lemma bdry_walk {u v : V} (w : G.Walk u v) (y : V) :
    bdry1 (walkChain w) y = (if y = v then 1 else 0) - (if y = u then 1 else 0) := by
  induction w with
  | nil => simp [bdry1, walkChain]
  | cons h w ih =>
    simp only [bdry1, walkChain, Finset.sum_add_distrib] at ih ⊢
    rw [bdry_edge, ih]
    ring

omit [Fintype V] in
lemma walk_oneChain {u v : V} (w : G.Walk u v) : IsOneChain G (walkChain w) := by
  induction w with
  | nil => exact ⟨fun _ _ _ => rfl, fun _ _ => by simp [walkChain]⟩
  | @cons a b c h w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun x y hxy => ?_, fun x y => ?_⟩
    · simp only [walkChain, ih1 x y hxy, add_zero, edgeChain]
      have h1 : ¬ (x = a ∧ y = b) := by
        rintro ⟨rfl, rfl⟩; exact hxy h
      have h2 : ¬ (x = b ∧ y = a) := by
        rintro ⟨rfl, rfl⟩; exact hxy h.symm
      rw [if_neg h1, if_neg h2]; rfl
    · have hE : edgeChain a b x y = - edgeChain a b y x := by
        unfold edgeChain
        by_cases e1 : x = a <;> by_cases e2 : y = b <;> by_cases e3 : x = b <;>
          by_cases e4 : y = a <;> simp [e1, e2, e3, e4, h.ne, h.ne.symm]
      simp only [walkChain, hE, ih2 x y]
      ring

/-- position of a vertex in a fixed enumeration -/
noncomputable def pos (x : V) : ℕ := (Fintype.equivFin V x : ℕ)

/-- parity functional: sum of the chain over pairs in increasing position -/
noncomputable def phi (c : V → V → ℤ) : ℤ :=
  ∑ x : V, ∑ y : V, if pos x < pos y then c x y else 0

omit [DecidableEq V] in
lemma phi_add (c d : V → V → ℤ) : phi (fun x y => c x y + d x y) = phi c + phi d := by
  simp only [phi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

omit [DecidableEq V] in
lemma phi_comb {F : Type} [Fintype F] (α : F → ℤ) (c : F → V → V → ℤ) :
    phi (fun x y => ∑ f : F, α f * c f x y) = ∑ f : F, α f * phi (c f) := by
  have e : ∀ x y : V, (if pos x < pos y then ∑ f : F, α f * c f x y else 0) =
      ∑ f : F, α f * (if pos x < pos y then c f x y else 0) := by
    intro x y; split_ifs <;> simp
  simp only [phi, e, Finset.mul_sum]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma phi_single (a b : V) :
    (∑ x : V, ∑ y : V, if pos x < pos y then (if x = a ∧ y = b then (1 : ℤ) else 0) else 0) =
      if pos a < pos b then 1 else 0 := by
  have : ∀ x y : V, (if pos x < pos y then (if x = a ∧ y = b then (1 : ℤ) else 0) else 0) =
      if x = a then (if y = b then (if pos a < pos b then 1 else 0) else 0) else 0 := by
    intro x y
    by_cases hx : x = a
    · subst hx
      by_cases hy : y = b
      · subst hy; simp
      · simp [hy]
    · simp [hx]
  simp only [this]
  simp

lemma phi_edge {a b : V} (hab : a ≠ b) : ((phi (edgeChain a b) : ℤ) : ZMod 2) = 1 := by
  have e : phi (edgeChain a b) =
      (if pos a < pos b then 1 else 0) - (if pos b < pos a then 1 else 0) := by
    rw [← phi_single, ← phi_single]
    simp only [phi, edgeChain, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have hne : pos a ≠ pos b := by
    intro h
    exact hab ((Fintype.equivFin V).injective (Fin.ext h))
  rw [e]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

lemma phi_walk {u v : V} (w : G.Walk u v) : ((phi (walkChain w) : ℤ) : ZMod 2) = w.length := by
  induction w with
  | nil => simp [phi, walkChain]
  | @cons a b c h w ih =>
    have := phi_add (edgeChain a b) (walkChain w)
    simp only [walkChain, SimpleGraph.Walk.length_cons]
    rw [this]
    push_cast
    rw [phi_edge h.ne, ih]
    ring

end OMA.P_mo_358902

theorem OMA.solution : type_of% @OMA.S_mo_358902.main := by
  intro V F _ _ _ G faceBase faceCycle hcyc hH
  rw [SimpleGraph.two_colorable_iff_forall_loop_even]
  constructor
  · intro h f
    exact h _ (faceCycle f)
  · intro hf u w
    obtain ⟨α, hα⟩ := hH (OMA.S_mo_358902.walkChain w) (OMA.P_mo_358902.walk_oneChain w)
      (fun y => by rw [OMA.P_mo_358902.bdry_walk]; simp)
    have h1 := OMA.P_mo_358902.phi_walk w
    have h2 : OMA.P_mo_358902.phi (OMA.S_mo_358902.walkChain w) =
        ∑ f : F, α f * OMA.P_mo_358902.phi (OMA.S_mo_358902.walkChain (faceCycle f)) := by
      rw [← OMA.P_mo_358902.phi_comb]
      congr 1
      funext x y
      exact hα x y
    rw [h2] at h1
    push_cast at h1
    have h3 : ∀ f : F, ((OMA.P_mo_358902.phi
        (OMA.S_mo_358902.walkChain (faceCycle f)) : ℤ) : ZMod 2) = 0 := by
      intro f
      rw [OMA.P_mo_358902.phi_walk, (ZMod.natCast_eq_zero_iff_even).2 (hf f)]
    simp only [h3, mul_zero, Finset.sum_const_zero] at h1
    exact (ZMod.natCast_eq_zero_iff_even).1 h1.symm
