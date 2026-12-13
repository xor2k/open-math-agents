import OMAStatements.S_mo_351055
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_351055

namespace AdjProof

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {d : M → M} {δ : N → N} {T : M → N} {x y z : M}

lemma atSub (a : ∀ u v, T (u + v) = T u + T v) (u v : M) :
    T (u - v) = T u - T v := by
  apply eq_sub_iff_add_eq.mpr
  rw [← a, sub_add_cancel]

lemma atZero (a : ∀ u v, T (u + v) = T u + T v) : T 0 = 0 := by
  simpa using atSub a 0 0

lemma closed (a : ∀ u v, T (u + v) = T u + T v)
    (c : ∀ u, δ (T u) = T (d u)) (h : IsCocycle d x) : IsCocycle δ (T x) := by
  unfold IsCocycle at *
  rw [c, h, atZero a]

lemma transport (a : ∀ u v, T (u + v) = T u + T v)
    (c : ∀ u, δ (T u) = T (d u)) (h : Cohomologous d x y) :
    Cohomologous δ (T x) (T y) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨T w, by rw [← atSub a, hw, c]⟩

lemma common (a : ∀ u v, d (u + v) = d u + d v)
    (h : Cohomologous d x y) (k : Cohomologous d x z) : Cohomologous d y z := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  exact ⟨v - u, by rw [atSub a, ← hv, ← hu, sub_sub_sub_cancel_left]⟩

end AdjProof

open AdjProof

theorem OMA.solution : type_of% @OMA.S_mo_351055.main := by
  intro R A B _ H K _ _ _ _ d m t s e D M T S E F L P G J Q φ ψ hA hB hF hG h
  obtain ⟨da, _, ml, mr, leib, inv, sign, assoc, t₁, t₂, t₃, ce, el, er⟩ := hA
  obtain ⟨Da, _, _, _, _, _, _, _, _, _, _, cE, El, Er⟩ := hB
  obtain ⟨la, lc, comp, p₁, p₂⟩ := hF
  obtain ⟨ja, jc, _⟩ := hG
  obtain ⟨pa, pc, qa, qc, qp, pq, pl, pr, ql, qr⟩ := h
  have zl (X Y Z : A) (f : H X Y) : m X Y Z 0 f = 0 :=
    atZero (T := fun g => m X Y Z g f) (fun u v => ml X Y Z u v f)
  have zr (X Y Z : A) (g : H Y Z) : m X Y Z g 0 = 0 :=
    atZero (mr X Y Z g)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro X Y Z g f hg hf
    unfold IsCocycle at hg hf ⊢
    rw [leib, hg, hf, zl, zr, add_zero]
  · intro X Y Z g g' f f' hg hf hgg hff
    obtain ⟨u, hu⟩ := hgg
    obtain ⟨v, hv⟩ := hff
    unfold IsCocycle at hg hf
    refine ⟨m X Y Z (s Y Z g) v + m X Y Z u f', ?_⟩
    have left := atSub (T := fun w => m X Y Z w f')
      (fun a b => ml X Y Z a b f') g g'
    rw [da, leib, leib, sign, hg, neg_zero, inv, hf, zl, zr, zero_add, add_zero,
      ← hv, ← hu, atSub (mr X Y Z g), left, sub_add_sub_cancel]
  · intro W X Y Z h g f hh hg hf
    unfold IsCocycle at hh hg hf
    exact ⟨t W X Y Z h g f, by rw [assoc, hh, hg, hf, t₁, t₂, t₃, add_zero, add_zero, add_zero]⟩
  · exact fun X Y _ => closed (la X Y) (lc X Y)
  · exact fun X Y _ _ => transport (la X Y) (lc X Y)
  · intro X Y Z g f hg hf
    unfold IsCocycle at hg hf
    exact ⟨P X Y Z g f, by rw [comp, hg, hf, p₁, p₂, add_zero, add_zero]⟩
  · intro η ε
    have unit (X : A) : IsCocycle (d X (G (F X))) (η X) :=
      closed (pa X (F X)) (pc X (F X)) (cE (F X))
    have counit (Y : B) : IsCocycle (D (F (G Y)) Y) (ε Y) :=
      closed (qa (G Y) Y) (qc (G Y) Y) (ce (G Y))
    have rp (X : A) (Y : B) (u : K (F X) Y) (hu : IsCocycle (D (F X) Y) u) :
        Cohomologous (d X (G Y)) (φ X Y u) (m X (G (F X)) (G Y) (J (F X) Y u) (η X)) :=
      common (da X (G Y))
        (transport (pa X Y) (pc X Y) (Er _ _ u hu))
        (pr X (F X) Y u _ hu (cE (F X)))
    have rq (X : A) (Y : B) (v : H X (G Y)) (hv : IsCocycle (d X (G Y)) v) :
        Cohomologous (D (F X) Y) (ψ X Y v) (M (F X) (F (G Y)) Y (ε Y) (L X (G Y) v)) :=
      common (Da (F X) Y)
        (transport (qa X Y) (qc X Y) (el _ _ v hv))
        (ql X (G Y) Y v _ hv (ce (G Y)))
    refine ⟨unit, counit, rp, rq, ?_, ?_, ?_, ?_⟩
    · intro X Y f hf
      have hf' := closed (la X Y) (lc X Y) hf
      exact common (da X (G (F Y))) (rp X (F Y) _ hf')
        (common (da X (G (F Y)))
          (transport (pa X (F Y)) (pc X (F Y)) (El _ _ _ hf'))
          (pl X Y (F Y) f _ hf (cE (F Y))))
    · intro X Y g hg
      have hg' := closed (ja X Y) (jc X Y) hg
      exact common (Da (F (G X)) Y)
        (common (Da (F (G X)) Y)
          (transport (qa (G X) Y) (qc (G X) Y) (er _ _ _ hg'))
          (qr (G X) X Y g _ hg (ce (G X))))
        (rq (G X) Y _ hg')
    · intro X
      exact common (Da (F X) (F X)) (rq X (F X) _ (unit X)) (qp X (F X) _ (cE (F X)))
    · intro Y
      exact common (da (G Y) (G Y)) (rp (G Y) Y _ (counit Y)) (pq (G Y) Y _ (ce (G Y)))
