import OMAStatements.S_mo_278737
import Mathlib

open OMA.S_mo_278737
open scoped ContDiff

namespace OMA_Helpers

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {k : ℕ} {C : Calculus E k} (w : PlotForm C)

def value (x : E) (v : K k → E) := w.val (aff x v) 0 basis

theorem jet {I : Type} [Fintype I] (p : V I → E) (hp : C.plot p)
    (a : V I) (u : K k → V I) :
    w.val p a u = value w (p a) (C.D p a ∘ u) := by
  obtain ⟨r, hr, h⟩ := C.taylor p hp a u
  let q := extend (p a) (C.D p a ∘ u) r
  have hq : C.plot q := C.extendPlot _ _ _ hr
  have ht : p ∘ aff a u = q ∘ graph true := by
    funext t
    simpa [q, extend, graph, Function.comp_def] using h t
  have hf : q ∘ graph false = aff (p a) (C.D p a ∘ u) := by
    funext t
    simp [q, extend, graph, Function.comp_def]
  rw [w.slice p hp, ht, w.graphs q hq true, ← w.graphs q hq false, hf]
  rfl

variable {I : Type} [Fintype I]

def L (v : I → E) : V I →ₗ[ℝ] E where
  toFun := lin v
  map_add' := by intros; simp [lin, add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [lin, Finset.smul_sum, mul_smul]

omit [TopologicalSpace E] in
theorem single [DecidableEq I] (v : I → E) (i : I) :
    L v (Pi.single i 1) = v i := by
  change lin v _ = _
  simp [lin, Pi.single_apply, ite_smul]

theorem liftVal (x : E) (v : I → E) (u : K k → V I) :
    value w x (L v ∘ u) = w.val (aff x v) 0 u := by
  rw [jet w _ (C.affine x v)]
  have h : C.D (aff x v) 0 = L v := funext (C.daff x v)
  rw [h, show aff x v 0 = x by simp [aff, lin]]

open Function

theorem liftUpdate [DecidableEq (K k)] (x : E) (v : I → E) (u : K k → V I) (i : K k) (y : V I) :
    value w x (update (L v ∘ u) i (L v y)) = w.val (aff x v) 0 (update u i y) := by
  rw [← liftVal, comp_update]

omit [TopologicalSpace E] in
theorem lifts (v : K k → E) (y z : E) :
    ∃ (d : K k ⊕ Bool → E) (u : K k → V (K k ⊕ Bool)) (a b : V (K k ⊕ Bool)),
      L d ∘ u = v ∧ L d a = y ∧ L d b = z := by
  let d : K k ⊕ Bool → E := Sum.elim v (fun t => if t then y else z)
  refine ⟨d, fun i => Pi.single (.inl i) 1, Pi.single (.inr true) 1,
    Pi.single (.inr false) 1, ?_, single d _, single d _⟩
  funext i
  exact single d (.inl i)

def form (x : E) : AlternatingMap ℝ E ℝ (K k) where
  toFun := value w x
  map_update_add' := by
    intro inst v i y z
    obtain ⟨d, u, a, b, rfl, rfl, rfl⟩ := lifts v y z
    rw [← map_add, liftUpdate, liftUpdate, liftUpdate, AlternatingMap.map_update_add]
  map_update_smul' := by
    intro inst v i c y
    obtain ⟨d, u, a, b, hv, hy, _⟩ := lifts v y 0
    rw [← hv, ← hy, ← map_smul, liftUpdate, liftUpdate, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' := by
    intro v i j h hij
    have hu : L v ∘ update basis i (basis j) = v := by
      have hb : L v ∘ basis = v := funext (fun l => single v l)
      rw [comp_update, hb, show L v (basis j) = v j from single v j, ← h, update_eq_self]
    have he := liftVal w x v (update basis i (basis j))
    rw [hu] at he
    rw [he]
    exact AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hij.symm]) hij

theorem smoothForm (x : V I → E) (v : K k → V I → E)
    (hx : C.plot x) (hv : ∀ i, C.plot (v i)) :
    ContDiff ℝ ∞ (fun t => form w (x t) (fun i => v i t)) := by
  let e : V I → V (I ⊕ K k) := fun t => Sum.elim t 0
  let u : K k → V (I ⊕ K k) := fun i => Sum.elim 0 (basis i)
  have he : ContDiff ℝ ∞ e := by
    apply contDiff_pi.mpr
    rintro (i | i)
    · exact contDiff_apply ℝ ℝ i
    · exact contDiff_const
  have hp := C.families x v hx hv
  have h (t : V I) : family x v ∘ aff (e t) u = aff (x t) (fun i => v i t) := by
    funext s
    have hl : aff (e t) u s ∘ Sum.inl = t := by
      funext i
      simp [aff, lin, e, u, Finset.sum_apply]
    have hr : aff (e t) u s ∘ Sum.inr = s := by
      funext i
      simp [aff, lin, e, u, basis, Pi.single_apply, Finset.sum_apply]
    change family x v (aff (e t) u s) = _
    unfold family
    rw [hl, hr]
  have heq : (fun t => form w (x t) (fun i => v i t)) =
      (fun a => w.val (family x v) a u) ∘ e := by
    funext t
    rw [comp_apply, w.slice _ hp, h]
    rfl
  rw [heq]
  exact (w.smooth _ hp u).comp he

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_278737.main := by
  intro E _ _ _ k C w
  refine ⟨form w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply C.detect
    intro I _ v hv
    exact smoothForm w (fun _ => x) v (C.constant x) hv
  · intro I _ x v hx hv
    exact smoothForm w x v hx hv
  · intro I _ p hp a u
    exact jet w p hp a u
  · intro θ hθ
    funext x
    apply AlternatingMap.ext
    intro v
    have h := hθ.2.2 (aff x v) (C.affine x v) 0 basis
    have hd : C.D (aff x v) 0 ∘ basis = v := by
      funext i
      rw [Function.comp_apply, C.daff]
      exact single v i
    rw [hd, show aff x v 0 = x by simp [aff, lin]] at h
    exact h.symm
