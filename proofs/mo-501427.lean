import OMAStatements.S_mo_501427
import Mathlib

open OMA.S_mo_501427
open BigOperators

namespace OMA.P_mo_501427

theorem sum_eval {d : Nat} (k : Nat) (f : Fin k → Fin d → Int) (p : Fin d) :
    zVecSum k f p = ∑ i, f i p := by
  induction k with
  | zero => simp [zVecSum, zVecZero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [zVecSum, zVecAdd, ih]
    rfl

theorem slide_indep {d n : Nat} (f : Fin (n + 1) → Fin d → Int)
    (hf : ZLinIndep (n + 1) f) (m : Fin n → Int) :
    ZLinIndep n (fun i => zVecAdd (f i.succ) (zVecSmul (m i) (f 0))) := by
  intro c hc i
  let C : Fin (n + 1) → Int := Fin.cons (∑ j, c j * m j) c
  have hC : zVecSum (n + 1) (fun j => zVecSmul (C j) (f j)) = zVecZero d := by
    funext p
    have hp := congrFun hc p
    simp only [sum_eval, zVecSmul, zVecAdd, zVecZero, mul_add, ← mul_assoc,
      Finset.sum_add_distrib, ← Finset.sum_mul] at hp
    rw [sum_eval, Fin.sum_univ_succ]
    simp only [C, Fin.cons_zero, Fin.cons_succ, zVecSmul, zVecZero]
    linarith
  simpa [C] using hf C hC i.succ

theorem split_pair {d : Nat} (L : SympLattice d) (A B : Fin d → Int)
    (h : L.ω A B = 1 ∨ L.ω A B = -1) (x : Fin d → Int) :
    ∃ (a b : Int) (y : Fin d → Int),
      x = zVecAdd (zVecAdd (zVecSmul a A) (zVecSmul b B)) y ∧
      L.ω y A = 0 ∧ L.ω y B = 0 ∧
      ∀ (a' b' : Int) (y' : Fin d → Int),
        x = zVecAdd (zVecAdd (zVecSmul a' A) (zVecSmul b' B)) y' →
        L.ω y' A = 0 → L.ω y' B = 0 → a' = a ∧ b' = b ∧ y' = y := by
  let s := L.ω A B
  have hs : L.ω B A = -s := L.ω_skew B A
  let a := s * L.ω x B
  let b := -s * L.ω x A
  let y := zVecAdd (zVecAdd (zVecSmul (-a) A) (zVecSmul (-b) B)) x
  have hx : x = zVecAdd (zVecAdd (zVecSmul a A) (zVecSmul b B)) y := by
    funext p
    simp only [y, zVecAdd, zVecSmul]
    ring
  have hyA : L.ω y A = 0 := by
    simp only [y, L.ω_add_left, L.ω_smul_left, L.ω_alt, hs, b]
    rcases h with h | h <;> simp [s, h]
  have hyB : L.ω y B = 0 := by
    simp only [y, L.ω_add_left, L.ω_smul_left, L.ω_alt, a]
    rcases h with h | h <;> simp [s, h]
  refine ⟨a, b, y, hx, hyA, hyB, ?_⟩
  intro a' b' y' he hA hB
  have ha := congrArg (fun v => L.ω v B) he
  have hb := congrArg (fun v => L.ω v A) he
  simp only [L.ω_add_left, L.ω_smul_left, L.ω_alt, hs, hA, hB, mul_zero,
    zero_add, add_zero] at ha hb
  have ea : a' = a := by
    rcases h with h | h <;> simp [a, s, h] at ha ⊢ <;> omega
  have eb : b' = b := by
    rcases h with h | h <;> simp [b, s, h] at hb ⊢ <;> omega
  refine ⟨ea, eb, ?_⟩
  rw [ea, eb] at he
  funext p
  have hp := congrFun (he.symm.trans hx) p
  simp only [zVecAdd, zVecSmul] at hp
  omega

theorem reachable_trans {X : Type} {R : X → X → Prop} {x y z : X}
    (h : Reachable R x y) (h' : Reachable R y z) : Reachable R x z := by
  induction h with
  | refl => exact h'
  | step e _ ih => exact .step e (ih h')

theorem cap_path {V : Nat} (G : RegionGraph V) (r b : Fin V → Bool)
    (hb : ∀ u v, r u = true → r v = false → G.adj u v → b u = true)
    (u v : Fin V) (p : Reachable G.adj u v) (hu : r u = true) (hv : r v = true) :
    Reachable (cappedAdj G r b) (some u) (some v) := by
  let f : Fin V → Option (Fin V) := fun i => if r i = true then some i else none
  have edge (i j : Fin V) (e : G.adj i j) :
      Reachable (cappedAdj G r b) (f i) (f j) := by
    cases hi : r i <;> cases hj : r j <;> simp [f, hi, hj]
    · exact .refl _
    · exact .step (y := some j) ⟨hj, hb j i hj hi (G.symm i j e)⟩ (.refl _)
    · exact .step (y := none) ⟨hi, hb i j hi hj e⟩ (.refl _)
    · exact .step (y := some j) ⟨hi, hj, e⟩ (.refl _)
  have path : Reachable (cappedAdj G r b) (f u) (f v) := by
    clear hu hv
    induction p with
    | refl => exact .refl _
    | step e _ ih => exact reachable_trans (edge _ _ e) ih
  simpa [f, hu, hv] using path

theorem slide_pair {d n : Nat} (L : SympLattice d) (f : Fin (n + 1) → Fin d → Int)
    (B : Fin d → Int) (h : L.ω (f 0) B = 1 ∨ L.ω (f 0) B = -1)
    (hf : ∀ i j, L.ω (f i) (f j) = 0) :
    ∃ f' : Fin n → Fin d → Int,
      (∀ i, L.ω (f' i) (f 0) = 0 ∧ L.ω (f' i) B = 0) ∧
      (∀ i j, L.ω (f' i) (f' j) = 0) ∧ (ZLinIndep (n + 1) f → ZLinIndep n f') := by
  let m : Fin n → Int := fun i => -(L.ω (f 0) B) * L.ω (f i.succ) B
  let f' : Fin n → Fin d → Int := fun i => zVecAdd (f i.succ) (zVecSmul (m i) (f 0))
  have orth (i j) : L.ω (f' i) (f j) = 0 := by
    simp [f', L.ω_add_left, L.ω_smul_left, hf]
  refine ⟨f', ?_, ?_, fun hi => slide_indep f hi m⟩
  · intro i
    refine ⟨orth i 0, ?_⟩
    rcases h with h | h <;> simp [f', m, L.ω_add_left, L.ω_smul_left, h]
  · intro i j
    have back (k) : L.ω (f k) (f' i) = 0 := by rw [L.ω_skew, orth, neg_zero]
    rw [L.ω_skew]
    change -L.ω (zVecAdd (f j.succ) (zVecSmul (m j) (f 0))) (f' i) = 0
    simp [L.ω_add_left, L.ω_smul_left, back]

end OMA.P_mo_501427

open OMA.P_mo_501427

theorem OMA.solution : type_of% @OMA.S_mo_501427.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h : ∀ x y : Fin 4, ∃ k : Fin 4, iterPerm boundaryPerm k.val x = y := by decide
    intro x y
    obtain ⟨k, hk⟩ := h x y
    exact ⟨k.val, k.isLt, hk⟩
  · decide
  · intro k hk hk'
    interval_cases k <;> decide
  · intro g hg
    simp only [closedSurfaceEuler]
    omega
  · intro g hg M h
    let z : Fin g := ⟨0, hg⟩
    refine ⟨fun i => -(M z z) * M i z, fun j => -(M z z) * M z j, ?_, ?_, ?_⟩
    · simp [applyColSlides, applyRowSlides]
    · intro j hj
      change _ = 0
      rcases h with h | h <;>
        simp [applyColSlides, applyRowSlides, hj, z, h]
    · intro i hi
      rcases h with h | h <;>
        simp [applyColSlides, applyRowSlides, hi, z, h]
  · intro d g hg L α β h hα hβ
    cases g with
    | zero => omega
    | succ n =>
      have h' : L.ω (β 0) (α 0) = 1 ∨ L.ω (β 0) (α 0) = -1 := by
        rw [L.ω_skew (β 0) (α 0)]
        rcases h with h | h
        · exact Or.inr (congrArg Neg.neg h)
        · exact Or.inl (by simpa using congrArg Neg.neg h)
      obtain ⟨α', oα, iα, lα⟩ := slide_pair L α (β 0) h hα
      obtain ⟨β', oβ, iβ, lβ⟩ := slide_pair L β (α 0) h' hβ
      exact ⟨split_pair L (α 0) (β 0) h,
        α', β', fun i => ⟨(oα i).1, (oα i).2, (oβ i).2, (oβ i).1⟩,
        fun i j => ⟨iα i j, iβ i j⟩, lα, lβ⟩
  · intro V G r b hb hc u v hu hv
    exact cap_path G r b hb u v (hc u v) hu hv
