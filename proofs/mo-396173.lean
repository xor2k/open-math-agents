import OMAStatements.S_mo_396173
import Mathlib

open OMA.S_mo_396173

namespace OMA.S_mo_396173

def translateConfig {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (a : ℝ × ℝ) (p : Config G w) : Config G w :=
  ⟨fun i => p.val i + a, by
    intro i j hij
    change
      ((p.val i).1 + a.1 - ((p.val j).1 + a.1)) ^ 2 +
        ((p.val i).2 + a.2 - ((p.val j).2 + a.2)) ^ 2 = _
    calc
      _ = ((p.val i).1 - (p.val j).1) ^ 2 +
          ((p.val i).2 - (p.val j).2) ^ 2 := by ring
      _ = _ := p.property i j hij⟩

lemma continuous_configEval {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (v : V) : Continuous (fun p : Config G w => p.val v) := by
  have h : Continuous (fun p : Config G w => p.val) := continuous_subtype_val
  exact (continuous_apply v).comp h

lemma continuous_translateConfig {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {Y : Type*} [TopologicalSpace Y] {a : Y → ℝ × ℝ} {p : Y → Config G w}
    (ha : Continuous a) (hp : Continuous p) :
    Continuous (fun y => translateConfig (a y) (p y)) := by
  have h : Continuous (fun y : Y => fun i : V => (p y).val i + a y) := by
    apply continuous_pi
    intro i
    exact ((continuous_configEval i).comp hp).add ha
  exact h.subtype_mk (fun y => (translateConfig (a y) (p y)).property)

def configHomeomorphPinned {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (v : V) : Config G w ≃ₜ ((ℝ × ℝ) × Pinned G w v) where
  toFun p := (p.val v, ⟨translateConfig (-(p.val v)) p, by
    change p.val v + -(p.val v) = 0
    exact add_neg_cancel _⟩)
  invFun q := translateConfig q.1 q.2.val
  left_inv p := by
    apply Subtype.ext
    funext i
    change (p.val i + -(p.val v)) + p.val v = p.val i
    simp [add_assoc]
  right_inv q := by
    have hv : q.2.val.val v = 0 := q.2.property
    apply Prod.ext
    · change q.2.val.val v + q.1 = q.1
      rw [hv, zero_add]
    · apply Subtype.ext
      apply Subtype.ext
      funext i
      change (q.2.val.val i + q.1) + -(q.2.val.val v + q.1) = q.2.val.val i
      simp [hv, add_assoc]
  continuous_toFun := by
    have hv : Continuous (fun p : Config G w => p.val v) := continuous_configEval v
    have ht : Continuous (fun p : Config G w => translateConfig (-(p.val v)) p) :=
      continuous_translateConfig hv.neg continuous_id
    have hz (p : Config G w) : (translateConfig (-(p.val v)) p).val v = 0 := by
      change p.val v + -(p.val v) = 0
      exact add_neg_cancel _
    have hpin : Continuous (fun p : Config G w =>
        (⟨translateConfig (-(p.val v)) p, hz p⟩ : Pinned G w v)) :=
      ht.subtype_mk hz
    exact hv.prodMk hpin
  continuous_invFun := by
    have hval : Continuous (fun q : Pinned G w v => q.val) := continuous_subtype_val
    exact continuous_translateConfig continuous_fst (hval.comp continuous_snd)

end OMA.S_mo_396173

theorem OMA.solution : type_of% @OMA.S_mo_396173.main := by
  intro n G w _hw
  constructor
  · intro p X _ _ _ h
    obtain ⟨e⟩ := h
    by_cases hn : n = 0
    · subst n
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      apply hxy
      apply e.injective
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    · let v : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let splitConfig := configHomeomorphPinned (G := G) (w := w) v
      let orbit : (ℝ × ℝ) → Config G w := fun a => splitConfig.symm (a, (splitConfig p).2)
      have horbit : Continuous orbit :=
        splitConfig.symm.continuous.comp (continuous_id.prodMk continuous_const)
      have hp : p ∈ Set.range orbit := by
        refine ⟨(splitConfig p).1, ?_⟩
        exact splitConfig.symm_apply_apply p
      have hsubset : Set.range orbit ⊆ connectedComponent p :=
        (isPreconnected_range horbit).subset_connectedComponent hp
      let f : X → ℝ := fun x => (splitConfig (e x).val).1.1
      have hval : Continuous (fun q : ↥(connectedComponent p) => q.val) :=
        continuous_subtype_val
      have hf : Continuous f :=
        (splitConfig.continuous.comp (hval.comp e.continuous)).fst.fst
      have hsurj : Function.Surjective f := by
        intro r
        have hq : orbit (r, 0) ∈ connectedComponent p :=
          hsubset ⟨(r, 0), rfl⟩
        obtain ⟨x, hx⟩ := e.surjective ⟨orbit (r, 0), hq⟩
        refine ⟨x, ?_⟩
        change (splitConfig (e x).val).1.1 = r
        rw [hx]
        change (splitConfig (splitConfig.symm ((r, 0), (splitConfig p).2))).1.1 = r
        rw [splitConfig.apply_symm_apply]
      have hc : IsCompact (Set.range f) := isCompact_range hf
      rw [Set.range_eq_univ.2 hsurj] at hc
      exact not_bddAbove_univ hc.bddAbove
  · intro v
    refine ⟨configHomeomorphPinned v, ?_⟩
    intro p
    rfl
