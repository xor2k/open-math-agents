import OMAStatements.S_mo_501427
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_501427

namespace Destabilization

private theorem sum_apply {d n : Nat} (f : Fin n → Fin d → Int) (k : Fin d) :
    zVecSum n f k = ∑ i, f i k := by
  induction n with
  | zero => simp [zVecSum, zVecZero]
  | succ n ih =>
    rw [zVecSum, Fin.sum_univ_castSucc]
    exact congrArg (· + f (Fin.last n) k) (ih (fun i => f i.castSucc))

private theorem slide_indep {d m : Nat} (v : Fin (m + 1) → Fin d → Int)
    (t : Fin m → Int) (hv : ZLinIndep (m + 1) v) :
    ZLinIndep m (fun i => zVecAdd (v i.succ) (zVecSmul (t i) (v 0))) := by
  intro c hc i
  let e : Fin (m + 1) → Int := Fin.cons (∑ j, c j * t j) c
  have he : zVecSum (m + 1) (fun j => zVecSmul (e j) (v j)) = zVecZero d := by
    funext k
    have hk := congrFun hc k
    rw [sum_apply, Fin.sum_univ_succ]
    simp only [e, Fin.cons_zero, Fin.cons_succ, zVecSmul, Finset.sum_mul, mul_assoc]
    rw [add_comm]
    simpa only [sum_apply, zVecSmul, zVecAdd, mul_add, Finset.sum_add_distrib] using hk
  simpa only [e, Fin.cons_succ] using hv e he i.succ

private theorem split_pair {d : Nat} (L : SympLattice d) (u v : Fin d → Int)
    (hs : L.ω u v = 1 ∨ L.ω u v = -1) (x : Fin d → Int) :
    ∃ (a b : Int) (y : Fin d → Int),
      x = zVecAdd (zVecAdd (zVecSmul a u) (zVecSmul b v)) y ∧
      L.ω y u = 0 ∧ L.ω y v = 0 ∧
      ∀ (a' b' : Int) (y' : Fin d → Int),
        x = zVecAdd (zVecAdd (zVecSmul a' u) (zVecSmul b' v)) y' →
        L.ω y' u = 0 → L.ω y' v = 0 → a' = a ∧ b' = b ∧ y' = y := by
  let a := L.ω u v * L.ω x v
  let b := -(L.ω u v * L.ω x u)
  let p := zVecAdd (zVecSmul a u) (zVecSmul b v)
  let y := zVecAdd x (zVecSmul (-1) p)
  have hx : x = zVecAdd p y := by
    funext k
    change x k = p k + (x k + -1 * p k)
    ring
  refine ⟨a, b, y, hx, ?_, ?_, ?_⟩
  · rcases hs with h | h <;>
      simp [y, p, a, b, L.ω_add_left, L.ω_smul_left, L.ω_alt, L.ω_skew v u, h]
  · rcases hs with h | h <;>
      simp [y, p, a, b, L.ω_add_left, L.ω_smul_left, L.ω_alt, h]
  · intro a' b' y' hx' hu hv
    have ha : a' = a := by
      have eq := congrArg (fun z => L.ω z v) hx'
      simp only [L.ω_add_left, L.ω_smul_left, L.ω_alt, hv, mul_zero, add_zero] at eq
      unfold a
      rw [eq]
      rcases hs with h | h <;> simp [h]
    have hb : b' = b := by
      have eq := congrArg (fun z => L.ω z u) hx'
      simp only [L.ω_add_left, L.ω_smul_left, L.ω_alt, hu, mul_zero, zero_add,
        add_zero, L.ω_skew v u] at eq
      unfold b
      rw [eq]
      rcases hs with h | h <;> simp [h]
    refine ⟨ha, hb, ?_⟩
    rw [ha, hb] at hx'
    funext k
    exact add_left_cancel (a := p k) (congrFun (hx'.symm.trans hx) k)

private theorem slide_family {d m : Nat} (L : SympLattice d)
    (v : Fin (m + 1) → Fin d → Int) (w : Fin d → Int)
    (hs : L.ω (v 0) w = 1 ∨ L.ω (v 0) w = -1)
    (hv : ∀ i j, L.ω (v i) (v j) = 0) :
    ∃ f : Fin m → Fin d → Int,
      (∀ i, L.ω (f i) (v 0) = 0 ∧ L.ω (f i) w = 0) ∧
      (∀ i j, L.ω (f i) (f j) = 0) ∧
      (ZLinIndep (m + 1) v → ZLinIndep m f) := by
  let t (i : Fin m) := -(L.ω (v 0) w * L.ω (v i.succ) w)
  let f (i : Fin m) := zVecAdd (v i.succ) (zVecSmul (t i) (v 0))
  have hz (i : Fin m) (j : Fin (m + 1)) : L.ω (f i) (v j) = 0 := by
    simp [f, L.ω_add_left, L.ω_smul_left, hv]
  refine ⟨f, ?_, ?_, slide_indep v t⟩
  · intro i
    refine ⟨hz i 0, ?_⟩
    rcases hs with h | h <;> simp [f, t, L.ω_add_left, L.ω_smul_left, h]
  · intro i j
    have h (k : Fin (m + 1)) : L.ω (v k) (f j) = 0 := by
      rw [L.ω_skew, hz, neg_zero]
    change L.ω (zVecAdd (v i.succ) (zVecSmul (t i) (v 0))) (f j) = 0
    simp only [L.ω_add_left, L.ω_smul_left, h, mul_zero, add_zero]

end Destabilization

open Destabilization

theorem OMA.solution : type_of% @OMA.S_mo_501427.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h : ∀ x y : Fin 4, ∃ k : Fin 4, iterPerm boundaryPerm k.val x = y := by
      decide
    intro x y
    obtain ⟨k, hk⟩ := h x y
    exact ⟨k.val, k.isLt, hk⟩
  · decide
  · intro k hk hk'
    have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  · intro g hg
    unfold closedSurfaceEuler
    omega
  · intro g hg M hs
    let o : Fin g := ⟨0, hg⟩
    refine ⟨fun i => -(M o o * M i o), fun j => -(M o o * M o j), rfl, ?_, ?_⟩
    · intro j hj
      rcases hs with h | h <;> simp [applyColSlides, applyRowSlides, o, hj, h]
    · intro i hi
      rcases hs with h | h <;> simp [applyColSlides, applyRowSlides, o, hi, h]
  · intro d g hg L α β hs hα hβ
    refine ⟨split_pair L _ _ hs, ?_⟩
    cases g with
    | zero => omega
    | succ m =>
      have hr : L.ω (β 0) (α 0) = 1 ∨ L.ω (β 0) (α 0) = -1 := by
        change L.ω (α 0) (β 0) = 1 ∨ L.ω (α 0) (β 0) = -1 at hs
        rw [L.ω_skew]
        omega
      obtain ⟨f, hf, isoF, lf⟩ := slide_family L α (β 0) hs hα
      obtain ⟨q, hq, isoQ, lq⟩ := slide_family L β (α 0) hr hβ
      exact ⟨f, q, fun i => ⟨(hf i).1, (hf i).2, (hq i).2, (hq i).1⟩,
        fun i j => ⟨isoF i j, isoQ i j⟩, lf, lq⟩
  · intro V G rest bd hb conn u v hu hv
    let node (a : Fin V) := if rest a = true then some a else none
    have liftPath (a b : Fin V) (p : Reachable G.adj a b) :
        Reachable (cappedAdj G rest bd) (node a) (node b) := by
      induction p with
      | refl a => exact .refl _
      | @step a b c hab _ ih =>
        cases ha : rest a <;> cases he : rest b <;>
          simp [node, ha, he] at ih ⊢
        · exact ih
        · exact .step (y := some b) ⟨he, hb b a he ha (G.symm a b hab)⟩ ih
        · exact .step (y := none) ⟨ha, hb a b ha he hab⟩ ih
        · exact .step (y := some b) ⟨ha, he, hab⟩ ih
    simpa [node, hu, hv] using liftPath u v (conn u v)
