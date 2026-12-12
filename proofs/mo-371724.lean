import OMAStatements.S_mo_371724
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace OMA.S_mo_371724_proof

open OMA.S_mo_371724
open scoped BigOperators

universe u

variable {K B : Type u} [Field K] [Ring B] [Algebra K B]

private lemma trivExt_eq {s t : TrivExt K B}
    (h₁ : s.fst = t.fst) (h₂ : s.snd = t.snd) : s = t := by
  cases s
  cases t
  cases h₁
  cases h₂
  rfl

private lemma mul_fst (s t : TrivExt K B) :
    (trivExtMul s t).fst = s.fst * t.fst := rfl

private lemma mul_snd_apply (s t : TrivExt K B) (x : B) :
    (trivExtMul s t).snd x = t.snd (x * s.fst) + s.snd (t.fst * x) := rfl

private lemma laws (K B : Type u) [Field K] [Ring B] [Algebra K B] :
    (∀ s t w : TrivExt K B,
      trivExtMul (trivExtMul s t) w = trivExtMul s (trivExtMul t w)) ∧
    (∀ s : TrivExt K B, trivExtMul ⟨1, 0⟩ s = s ∧ trivExtMul s ⟨1, 0⟩ = s) ∧
    (∀ q q' : Module.Dual K B, trivExtMul (⟨0, q⟩ : TrivExt K B) ⟨0, q'⟩ = ⟨0, 0⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t w
    apply trivExt_eq
    · simp only [mul_fst, mul_assoc]
    · apply LinearMap.ext
      intro x
      simp only [mul_snd_apply, mul_fst, mul_assoc, add_assoc]
  · intro s
    constructor
    · apply trivExt_eq
      · exact one_mul s.fst
      · apply LinearMap.ext
        intro x
        rw [mul_snd_apply]
        change s.snd (x * 1) + (0 : Module.Dual K B) (s.fst * x) = s.snd x
        simp
    · apply trivExt_eq
      · exact mul_one s.fst
      · apply LinearMap.ext
        intro x
        rw [mul_snd_apply]
        change (0 : Module.Dual K B) (x * s.fst) + s.snd (1 * x) = s.snd x
        simp
  · intro q q'
    apply trivExt_eq
    · exact zero_mul (0 : B)
    · apply LinearMap.ext
      intro x
      rw [mul_snd_apply]
      change q' (x * 0) + q (0 * x) = 0
      simp

private lemma trace_mul (s t : TrivExt K B) :
    trivExtTrace (trivExtMul s t) = t.snd s.fst + s.snd t.fst := by
  simp only [trivExtTrace, mul_snd_apply, one_mul, mul_one]

private lemma trace_properties (K B : Type u) [Field K] [Ring B] [Algebra K B] :
    (∀ s t : TrivExt K B, trivExtTrace (trivExtMul s t) = trivExtTrace (trivExtMul t s)) ∧
    (∀ s : TrivExt K B,
      (∀ t : TrivExt K B, trivExtTrace (trivExtMul s t) = 0) → s = ⟨0, 0⟩) := by
  constructor
  · intro s t
    rw [trace_mul, trace_mul, add_comm]
  · intro s h
    apply trivExt_eq
    · apply (Module.Free.chooseBasis K B).eval_injective
      apply LinearMap.ext
      intro p
      change p s.fst = p 0
      rw [map_zero]
      have hp := h ⟨0, p⟩
      rw [trace_mul] at hp
      change p s.fst + s.snd 0 = 0 at hp
      simpa using hp
    · apply LinearMap.ext
      intro b
      change s.snd b = 0
      have hb := h ⟨b, 0⟩
      rw [trace_mul] at hb
      change (0 : Module.Dual K B) s.fst + s.snd b = 0 at hb
      simpa using hb

private lemma scalarDual_apply (a x : K) :
    (a • (LinearMap.id : Module.Dual K K)) x = a * x := by
  simp [smul_eq_mul]

private lemma dual_numbers (K : Type u) [Field K] :
    ∃ (f : DualNumbers K → TrivExt K K) (g : TrivExt K K → DualNumbers K),
      IsDualNumTrivExtIso K f g := by
  refine ⟨fun x => ⟨x.a0, x.a1 • LinearMap.id⟩, fun y => ⟨y.fst, y.snd 1⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    change DualNumbers.mk a ((b • (LinearMap.id : Module.Dual K K)) 1) = ⟨a, b⟩
    rw [scalarDual_apply, mul_one]
  · intro y
    refine trivExt_eq rfl ?_
    apply LinearMap.ext
    intro z
    change (y.snd 1 • (LinearMap.id : Module.Dual K K)) z = y.snd z
    rw [scalarDual_apply, mul_comm]
    simpa [smul_eq_mul] using (y.snd.map_smul z (1 : K)).symm
  · intro x y
    refine trivExt_eq rfl ?_
    apply LinearMap.ext
    intro z
    rw [mul_snd_apply]
    change ((x.a0 * y.a1 + x.a1 * y.a0) • (LinearMap.id : Module.Dual K K)) z =
      (y.a1 • (LinearMap.id : Module.Dual K K)) (z * x.a0) +
      (x.a1 • (LinearMap.id : Module.Dual K K)) (y.a0 * z)
    simp only [scalarDual_apply]
    ring
  · intro c x
    refine trivExt_eq rfl ?_
    exact (smul_smul c x.a1 LinearMap.id).symm
  · intro x y
    refine trivExt_eq rfl ?_
    exact add_smul x.a1 y.a1 LinearMap.id

private lemma no_linear_equiv (f : TruncPoly3 K → TrivExt K B)
    (g : TrivExt K B → TruncPoly3 K) : ¬ IsTruncPoly3LinearEquiv f g := by
  rintro ⟨hgf, hfg, hadd, hsmul⟩
  let e : (K × (K × K)) ≃ₗ[K] (B × Module.Dual K B) := {
    toFun p := ((f ⟨p.1, p.2.1, p.2.2⟩).fst, (f ⟨p.1, p.2.1, p.2.2⟩).snd)
    invFun p := ((g ⟨p.1, p.2⟩).a0, (g ⟨p.1, p.2⟩).a1, (g ⟨p.1, p.2⟩).a2)
    left_inv p :=
      congrArg (fun x : TruncPoly3 K => (x.a0, x.a1, x.a2)) (hgf ⟨p.1, p.2.1, p.2.2⟩)
    right_inv p :=
      congrArg (fun x : TrivExt K B => (x.fst, x.snd)) (hfg ⟨p.1, p.2⟩)
    map_add' p q :=
      congrArg (fun x : TrivExt K B => (x.fst, x.snd))
        (hadd ⟨p.1, p.2.1, p.2.2⟩ ⟨q.1, q.2.1, q.2.2⟩)
    map_smul' c p :=
      congrArg (fun x : TrivExt K B => (x.fst, x.snd)) (hsmul c ⟨p.1, p.2.1, p.2.2⟩) }
  let _ : Module.Finite K (B × Module.Dual K B) := Module.Finite.equiv e
  let _ : Module.Finite K B :=
    Module.Finite.of_surjective (LinearMap.fst K B (Module.Dual K B)) LinearMap.fst_surjective
  let _ : Module.Finite K (Module.Dual K B) :=
    Module.Finite.of_surjective (LinearMap.snd K B (Module.Dual K B)) LinearMap.snd_surjective
  have h := e.finrank_eq
  simp only [Module.finrank_prod, CommSemiring.finrank_self, Subspace.dual_finrank_eq] at h
  omega

private lemma truncated (K : Type u) [Field K] :
    (∀ s t : TruncPoly3 K, (truncPoly3Mul s t).a2 = (truncPoly3Mul t s).a2) ∧
    (∀ s : TruncPoly3 K, (∀ t : TruncPoly3 K, (truncPoly3Mul s t).a2 = 0) →
      s = ⟨0, 0, 0⟩) ∧
    (∀ (B : Type u) [Ring B] [Algebra K B]
      (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K),
      ¬ IsTruncPoly3LinearEquiv f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    simp only [truncPoly3Mul]
    ring
  · rintro ⟨a, b, c⟩ h
    have ha : a = 0 := by simpa [truncPoly3Mul] using h ⟨0, 0, 1⟩
    have hb : b = 0 := by simpa [truncPoly3Mul] using h ⟨0, 1, 0⟩
    have hc : c = 0 := by simpa [truncPoly3Mul] using h ⟨1, 0, 0⟩
    subst a b c
    rfl
  · intro B _ _ f g
    exact no_linear_equiv f g

private lemma cartan (r : ℕ) (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ) :
    Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ∧
    (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ≠ 3 := by
  have hswap : (∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j) =
      ∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [mul_add, add_mul, Finset.sum_add_distrib, hswap, ← two_mul]
  exact ⟨even_two_mul _, by omega⟩

end OMA.S_mo_371724_proof

theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  refine ⟨?_, ?_, ?_, ?_, OMA.S_mo_371724_proof.cartan⟩
  · intro K _ B _ _
    exact OMA.S_mo_371724_proof.laws K B
  · intro K _ B _ _
    exact OMA.S_mo_371724_proof.trace_properties K B
  · intro K _
    exact OMA.S_mo_371724_proof.dual_numbers K
  · intro K _
    exact OMA.S_mo_371724_proof.truncated K
