import OMAStatements.S_mo_218835
import Mathlib.Algebra.TrivSqZeroExt.Ideal

open MvPolynomial
namespace Chart
noncomputable section

open IsLocalization.Away
set_option maxHeartbeats 800000 in
lemma chart (A : Type) [CommRing A] {r : ℕ} (i : Fin r)
    (t : Fin r → Prop) [DecidablePred t] (hi : ¬ t i) :
    let P := MvPolynomial (Fin r) A
    let L := Localization.Away (X i : P)
    let q := fun j : Fin r => algebraMap P L (X j) * invSelf (X i : P)
    ∀ s : Set L, (∀ j, t j → q j ∈ s) →
      (∀ z ∈ s, z = 1 ∨ ∃ j, t j ∧ z = q j) →
      Nonempty ((Algebra.adjoin P s) ≃ₐ[A] P) := by
  intro P L q s hs ht
  let U := Algebra.adjoin P s
  let m := algebraMap P L
  let v : Fin r → U := fun j =>
    if h : t j then ⟨q j, Algebra.subset_adjoin (hs j h)⟩ else algebraMap P U (X j)
  let f : P →ₐ[A] U := aeval v
  have fx (j : Fin r) : f (X j) = v j := aeval_X _ _
  have fv (j : Fin r) : (f (X j) : L) = if t j then q j else m (X j) := by
    rw [fx]
    by_cases h : t j <;> simp only [v, h, ↓reduceDIte, ↓reduceIte]
    rfl
  have fm (j : Fin r) : m (X j) ∈ (U.val.restrictScalars A |>.comp f).range := by
    by_cases h : t j
    · refine ⟨X j * X i, ?_⟩
      change (f (X j * X i) : L) = _
      rw [map_mul, Subalgebra.coe_mul, fv, fv, if_pos h, if_neg hi]
      change m (X j) * invSelf (X i : P) * m (X i) = _
      rw [mul_assoc, mul_comm _ (m (X i)), mul_invSelf, mul_one]
    · exact ⟨X j, (fv j).trans (if_neg h)⟩
  let b := (U.val.restrictScalars A).comp f
  have sur : Function.Surjective f := by
    intro u
    have hu : (u : L) ∈ b.range := by
      refine Algebra.adjoin_induction (p := fun z _ => z ∈ b.range) ?_ ?_ ?_ ?_ u.property
      · intro z hz
        rcases ht z hz with rfl | ⟨j,hj,rfl⟩
        · exact b.range.one_mem
        · exact ⟨X j, (fv j).trans (if_pos hj)⟩
      · intro p
        induction p using MvPolynomial.induction_on with
        | C a =>
          rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply A P L]
          exact b.range.algebraMap_mem a
        | add p q hp hq => rw [map_add]; exact b.range.add_mem hp hq
        | mul_X p j hp => rw [map_mul]; exact b.range.mul_mem hp (fm j)
      · exact fun _ _ _ _ => b.range.add_mem
      · exact fun _ _ _ _ => b.range.mul_mem
    obtain ⟨p,hp⟩ := hu
    exact ⟨p, Subtype.ext hp⟩
  let g : P →ₐ[A] L := aeval (fun j => if t j then m (X j) * m (X i) else m (X j))
  have gx (j : Fin r) : g (X j) = if t j then m (X j) * m (X i) else m (X j) :=
    aeval_X _ _
  have gi : IsUnit (g.toRingHom (X i)) := by
    change IsUnit (g (X i))
    rw [gx, if_neg hi]
    exact algebraMap_isUnit _
  let d : L →+* L := IsLocalization.Away.lift (X i : P) gi
  have dm (p : P) : d (m p) = g p := IsLocalization.Away.lift_eq _ gi _
  have dx (j : Fin r) : d (b (X j)) = m (X j) := by
    change d (f (X j) : L) = _
    rw [fv]
    split
    next h =>
      change d (m (X j) * invSelf (X i : P)) = _
      have e := congrArg d (mul_invSelf (S := L) (X i : P))
      rw [map_mul, map_one, dm, gx, if_neg hi] at e
      rw [map_mul, dm, gx, if_pos h, mul_assoc, e, mul_one]
    next h => rw [dm, gx, if_neg h]
  have db (p : P) : d (b p) = m p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have e : m (C a) = algebraMap A L a := (IsScalarTower.algebraMap_apply A P L a).symm
      rw [← MvPolynomial.algebraMap_eq, b.commutes, ← e, dm, ← MvPolynomial.algebraMap_eq,
        g.commutes]
      exact e.symm
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p j hp => rw [map_mul, map_mul, hp, dx, map_mul]
  have inj : Function.Injective m := by
    apply (IsLocalization.injective_iff_isRegular (Submonoid.powers (X i : P))).2
    rintro ⟨_, n, rfl⟩
    exact isRegular_X_pow n
  refine ⟨(AlgEquiv.ofBijective f ⟨?_, sur⟩).symm⟩
  intro x y h
  apply inj
  rw [← db, ← db y]
  exact congrArg d (congrArg (U.val.restrictScalars A) h)

open TrivSqZeroExt

lemma obstruction (R U : Type) [CommRing R] [Nontrivial R] [CommRing U]
    (p : MvPolynomial (Fin 1) R →+* U) (w : U →+* R)
    (x y z : U) (hx : w x = 0) (hy : w y = 1) (hz : w z = 0)
    (he : p (X 0) = x * (1 - y) + z ^ 2)
    (hc : ∀ a, w (p (C a)) = a) :
    ¬ @Algebra.Smooth _ _ U _ p.toAlgebra := by
  let B := MvPolynomial (Fin 1) R
  let E := TrivSqZeroExt R R
  let e : B →ₐ[R] E := aeval (fun _ => inr (1 : R))
  let k := fstHom R R R
  have eq : k.toRingHom.comp e.toRingHom = w.comp p := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change k (e (C a)) = w (p (C a))
      rw [hc, ← MvPolynomial.algebraMap_eq, e.commutes, k.commutes]
      rfl
    · intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change k (e (X 0)) = w (p (X 0))
      rw [show e (X 0) = inr (1 : R) from aeval_X _ _, he]
      simp [k, hx, hz]
  let : Algebra B U := p.toAlgebra
  let : Algebra B E := e.toRingHom.toAlgebra
  let : Algebra B R := (w.comp p).toAlgebra
  let a : U →ₐ[B] R := { w with commutes' := fun _ => rfl }
  let b : E →ₐ[B] R := { k.toRingHom with commutes' := fun j => DFunLike.congr_fun eq j }
  have hb : Function.Surjective b := fun r => ⟨inl r, rfl⟩
  have hn : IsNilpotent (RingHom.ker b) := ⟨2, kerIdeal_sq R R⟩
  intro sm
  let l := Algebra.FormallySmooth.liftOfSurjective a b hb hn
  have hl (u : U) : (l u).fst = w u :=
    Algebra.FormallySmooth.liftOfSurjective_apply a b hb hn u
  have h : l (p (X 0)) = inr (1 : R) := by
    change l (algebraMap B U (X 0)) = _
    rw [l.commutes]
    exact aeval_X (fun _ : Fin 1 => (inr (1 : R) : E)) 0
  rw [he, map_add, map_mul, map_sub, map_one, map_pow, sq] at h
  have h' := congrArg TrivSqZeroExt.snd h
  rw [snd_add, snd_mul, snd_mul, fst_sub, fst_one, hl, hl, hl, hx, hy, hz] at h'
  simp at h'

end
end Chart

open Chart IsLocalization.Away

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_218835.main := by
  constructor
  · intro R _ _ B S π σ L U p
    have hu : Nonempty (U ≃ₐ[R] S) := by
      apply chart R (1 : Fin 3) (fun j => j = 2) (by decide)
      · intro j hj
        subst j
        exact Set.mem_singleton _
      · intro z hz
        exact Or.inr ⟨2, rfl, Set.mem_singleton_iff.mp hz⟩
    obtain ⟨e⟩ := hu
    have hb : Algebra.Smooth R B := {}
    have hs : Algebra.Smooth R S := {}
    refine ⟨hb, hs, ?_, Algebra.Smooth.of_equiv e.symm, ?_⟩
    · apply MvPolynomial.algHom_ext
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have sx (k : Fin 3) : σ (X k) = if k = 0 then X 0 else 0 := aeval_X _ _
      change σ (π (X 0)) = X 0
      unfold π
      rw [aeval_X, map_add, map_mul, map_sub, map_one, map_pow, sx, sx, sx]
      simp
    · let v : Fin 3 → R := fun j => if j = 1 then 1 else 0
      let g : S →ₐ[R] R := aeval v
      have gx (j : Fin 3) : g (X j) = v j := aeval_X _ _
      have h : IsUnit (g.toRingHom (X 1)) := by
        change IsUnit (g (X 1))
        rw [gx]
        exact isUnit_one
      let d : L →+* R := IsLocalization.Away.lift (X (1 : Fin 3) : S) h
      let w := d.comp U.val.toRingHom
      let m := algebraMap S U
      have wm (a : S) : w (m a) = g a := by
        change d (algebraMap S L a) = _
        exact IsLocalization.Away.lift_eq (S := L) (X (1 : Fin 3) : S) h a
      apply obstruction R U p.toRingHom w (m (X 0)) (m (X 1)) (m (X 2))
      · rw [wm, gx]; rfl
      · rw [wm, gx]; rfl
      · rw [wm, gx]; rfl
      · change m (π (X 0)) = _
        unfold π
        rw [aeval_X, map_add, map_mul, map_sub, map_one, map_pow]
      · intro a
        change w (m (π (C a))) = a
        rw [wm, ← MvPolynomial.algebraMap_eq, π.commutes, g.commutes]
        rfl
  · intro R A _ _ _ _ r i P L U
    have hu : Nonempty (U ≃ₐ[A] P) := by
      apply chart A i (fun j => j ≠ i) (by simp)
      · intro j _
        exact ⟨j, rfl⟩
      · rintro _ ⟨j,rfl⟩
        by_cases h : j = i
        · subst j
          exact Or.inl (mul_invSelf _)
        · exact Or.inr ⟨j,h,rfl⟩
    obtain ⟨e⟩ := hu
    have hp : Algebra.Smooth A P := {}
    have ha := Algebra.Smooth.of_equiv e.symm
    have hr := Algebra.Smooth.comp R A U
    refine ⟨⟨e⟩, ha, hr, ?_⟩
    intro D _ _ _
    exact ⟨Algebra.Smooth.comp A U _, Algebra.Smooth.comp R U _⟩
