import OMAStatements.S_mo_486363
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.Tuple.Basic

namespace OMA.S_mo_486363.Helper

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
variable {s r : ℕ}

lemma genMap (u : R →+* S) {I : Ideal R} (h : IsSetTheoreticGen I s) :
    IsSetTheoreticGen (I.map u) s := by
  obtain ⟨f, hf⟩ := h
  have aux (J : Ideal R) :
      (J.map u).radical = (J.radical.map u).radical := by
    exact le_antisymm (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
      (Ideal.radical_le_radical_iff.mpr (J.map_radical_le u))
  refine ⟨u ∘ f, ?_⟩
  rw [Set.range_comp, ← Ideal.map_span, aux, hf, ← aux]

lemma genSup {I J : Ideal R} (h : IsSetTheoreticGen I s) (k : IsSetTheoreticGen J r) :
    IsSetTheoreticGen (I ⊔ J) (s + r) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  refine ⟨Fin.append f g, ?_⟩
  have e : Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases ?_ ?_ i
      · intro j
        exact Or.inl ⟨j, (Fin.append_left f g j).symm⟩
      · intro j
        exact Or.inr ⟨j, (Fin.append_right f g j).symm⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd r j, Fin.append_left f g j⟩
      · exact ⟨Fin.natAdd s j, Fin.append_right f g j⟩
  rw [e, Ideal.span_union, Ideal.radical_sup, hf, hg, ← Ideal.radical_sup]

lemma genComap (u : S →+* R) (hu : Function.Surjective u) {I : Ideal R}
    (h : IsSetTheoreticGen I s) (k : IsSetTheoreticGen (RingHom.ker u) r) :
    IsSetTheoreticGen (I.comap u) (s + r) := by
  obtain ⟨f, hf⟩ := h
  choose F hF using fun i => hu (f i)
  have e : (Ideal.span (Set.range F)).map u = Ideal.span (Set.range f) := by
    rw [Ideal.map_span, ← Set.range_comp, show u ∘ F = f from funext hF]
  have hsup := genSup (I := Ideal.span (Set.range F)) (s := s) ⟨F, rfl⟩ k
  obtain ⟨g, hg⟩ := hsup
  refine ⟨g, ?_⟩
  rw [hg, RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective u hu, e,
    ← Ideal.comap_radical, hf, Ideal.comap_radical]

lemma descend (u : S →+* R) (hu : Function.Surjective u) (pi : R →+* A)
    (h : IsSetTheoreticGen (RingHom.ker (pi.comp u)) s) :
    IsSetTheoreticGen (RingHom.ker pi) s := by
  change IsSetTheoreticGen ((RingHom.ker pi).comap u) s at h
  rw [← Ideal.map_comap_of_surjective u hu (RingHom.ker pi)]
  exact genMap u h

lemma poly (pi : R →+* A) (a : R) :
    RingHom.ker (polyExtHom pi a) =
      Ideal.map Polynomial.C (RingHom.ker pi) ⊔ Ideal.span {Polynomial.X - Polynomial.C a} ∧
    (∀ s, IsSetTheoreticGen (RingHom.ker pi) s →
      IsSetTheoreticGen (RingHom.ker (polyExtHom pi a)) (s + 1)) ∧
    (∀ t, IsSetTheoreticGen (RingHom.ker (polyExtHom pi a)) t →
      IsSetTheoreticGen (RingHom.ker pi) t) := by
  let u := Polynomial.evalRingHom a
  have hu : Function.Surjective u := fun x => ⟨Polynomial.C x, by simp [u]⟩
  have e : polyExtHom pi a = pi.comp u := by
    apply Polynomial.ringHom_ext <;> simp [polyExtHom, u]
  rw [e]
  have eq : RingHom.ker (pi.comp u) =
      Ideal.map Polynomial.C (RingHom.ker pi) ⊔ Ideal.span {Polynomial.X - Polynomial.C a} := by
    have hc : u.comp Polynomial.C = RingHom.id R := by ext x; simp [u]
    rw [← Polynomial.ker_evalRingHom, RingHom.ker_eq_comap_bot u,
      ← Ideal.comap_map_of_surjective u hu, Ideal.map_map, hc, Ideal.map_id]
    rfl
  refine ⟨eq, ?_, fun _ => descend u hu pi⟩
  intro n hn
  rw [eq]
  apply genSup (genMap Polynomial.C hn)
  exact ⟨fun _ => Polynomial.X - Polynomial.C a, by rw [Set.range_const]⟩

lemma kerSpan (v : S →+* R) (u : R →+* S) (f : Fin r → S)
    (hf : ∀ i, v (f i) = 0)
    (he : let q := Ideal.Quotient.mk (Ideal.span (Set.range f))
          q = (q.comp u).comp v) :
    IsSetTheoreticGen (RingHom.ker v) r := by
  refine ⟨f, congrArg Ideal.radical (le_antisymm ?_ ?_)⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hf i
  · intro x hx
    rw [RingHom.mem_ker] at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [he, RingHom.comp_apply, hx, map_zero]

open MvPolynomial

lemma mvKer (p : Fin r → R) :
    IsSetTheoreticGen (RingHom.ker (eval p)) r := by
  apply kerSpan (eval p) C (fun i => X i - C (p i))
  · intro i
    simp
  · intro q
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      rw [RingHom.comp_apply, eval_X, RingHom.comp_apply]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)

lemma multi (pi : R →+* A) (p : Fin r → R) :
    (∀ s, IsSetTheoreticGen (RingHom.ker pi) s →
      IsSetTheoreticGen (RingHom.ker (mvPolyExtHom pi p)) (s + r)) ∧
    (∀ t, IsSetTheoreticGen (RingHom.ker (mvPolyExtHom pi p)) t →
      IsSetTheoreticGen (RingHom.ker pi) t) := by
  have e : mvPolyExtHom pi p = pi.comp (eval p) := by
    apply MvPolynomial.ringHom_ext <;> simp [mvPolyExtHom]
  have hu : Function.Surjective (eval p) := fun x => ⟨C x, by simp⟩
  rw [e]
  exact ⟨fun _ h => genComap (eval p) hu h (mvKer p), fun _ => descend (eval p) hu pi⟩

lemma compare {k : Type} [CommRing k] [Algebra k A] {N m : ℕ}
    (a : MvPolynomial (Fin N) k →ₐ[k] A) (b : MvPolynomial (Fin m) k →ₐ[k] A)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : IsSetTheoreticGen (RingHom.ker a.toRingHom) s) :
    IsSetTheoreticGen (RingHom.ker b.toRingHom) (s + m) := by
  choose p hp using fun j : Fin m => ha (b (X j))
  choose q hq using fun i : Fin N => hb (a (X i))
  let v : MvPolynomial (Fin N) k →+* MvPolynomial (Fin m) k := eval₂Hom C q
  have hv : b.toRingHom.comp v = a.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply, show v (C x) = C x from eval₂Hom_C _ _ _]
      exact (b.commutes x).trans (a.commutes x).symm
    · intro i
      rw [RingHom.comp_apply, show v (X i) = q i from eval₂Hom_X' _ _ _]
      exact hq i
  let u : MvPolynomial (Fin m) (MvPolynomial (Fin N) k) →+* MvPolynomial (Fin m) k :=
    eval₂Hom v X
  have hu : Function.Surjective u := by
    let w : MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) (MvPolynomial (Fin N) k) :=
      eval₂Hom (C.comp C) X
    have e : u.comp w = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext <;> simp [u, w, v]
    exact fun x => ⟨w x, RingHom.congr_fun e x⟩
  have e : mvPolyExtHom a.toRingHom p = b.toRingHom.comp u := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [mvPolyExtHom, u, eval₂Hom_C, RingHom.comp_apply]
      exact (RingHom.congr_fun hv x).symm
    · intro j
      simp only [mvPolyExtHom, u, eval₂Hom_X', RingHom.comp_apply]
      exact hp j
  have hh := (multi a.toRingHom p).1 s h
  rw [e] at hh
  exact descend u hu b.toRingHom hh

lemma curve {k : Type} [CommRing k] (p : Fin (r + 1) → Polynomial k)
    (hp : p 0 = Polynomial.X) :
    IsSetTheoreticGen (RingHom.ker (eval₂Hom Polynomial.C p)) r := by
  let u : Polynomial k →+* MvPolynomial (Fin (r + 1)) k :=
    Polynomial.eval₂RingHom C (X 0)
  let v : MvPolynomial (Fin (r + 1)) k →+* Polynomial k := eval₂Hom Polynomial.C p
  have vu : v.comp u = RingHom.id _ := by
    apply Polynomial.ringHom_ext <;> simp [u, v, hp]
  apply kerSpan v u (fun i : Fin r => X i.succ - u (p i.succ))
  · intro i
    rw [map_sub, ← RingHom.comp_apply, vu, RingHom.id_apply, sub_eq_zero]
    exact eval₂Hom_X' _ _ _
  · intro q
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply,
        show v (C a) = Polynomial.C a from eval₂Hom_C _ _ _]
      simp [u]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, show v (X i) = p i from eval₂Hom_X' _ _ _]
      refine Fin.cases ?_ ?_ i
      · simp [hp, u]
      · intro j
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨j, rfl⟩)

end OMA.S_mo_486363.Helper

open OMA.S_mo_486363.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_486363.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R A _ _ pi a
    exact poly pi a
  · intro R A _ _ r pi p
    exact multi pi p
  · intro k A _ _ _ N m a b ha hb
    refine ⟨fun _ h => OMA.S_mo_486363.Helper.compare a b ha hb h, ?_⟩
    intro psi r hpsi e hr s hs
    rw [← e]
    exact genComap psi.toRingHom hpsi hs hr
  · intro R _ S I s h
    exact genMap (algebraMap R (Localization S)) h
  · intro k _ pi1 pi2
    constructor
    · apply curve (r := 1)
      rfl
    · apply curve (r := 2)
      rfl
