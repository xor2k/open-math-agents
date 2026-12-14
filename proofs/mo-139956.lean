import OMAStatements.S_mo_139956

open OMA.S_mo_139956 Polynomial DualNumber TrivSqZeroExt

namespace FiberProof

variable {k : Type} [Field k]

lemma extendDual {S : Type} [CommRing S] (i : k →+* S) (x : S) (h : x * x = 0) :
    ∃ g : DualNumber k →+* S, (∀ a, g (algebraMap k (DualNumber k) a) = i a) ∧ g eps = x := by
  letI := i.toAlgebra
  let f : k →ₐ[k] S := Algebra.ofId k S
  let g : DualNumber k →ₐ[k] S := DualNumber.lift ⟨(f, x), h, fun _ => Commute.all _ _⟩
  refine ⟨g.toRingHom, fun a => g.commutes a, ?_⟩
  change g eps = x
  simp [g, DualNumber.lift_apply_apply]

lemma rootSq (k : Type) [Field k] :
    AdjoinRoot.root (defPoly k) ^ 2 = algebraMap (DualNumber k) (DefRing k) eps := by
  have h := AdjoinRoot.mk_self (f := defPoly k)
  change AdjoinRoot.mk (defPoly k) (X ^ 2 - C eps) = 0 at h
  rw [map_sub, map_pow, sub_eq_zero, AdjoinRoot.mk_C] at h
  exact h

lemma noSq (x : DualNumber k) (h : x ^ 2 = eps) : False := by
  rw [pow_two] at h
  have a := congrArg fst h
  have b := congrArg snd h
  simp at a
  simp [DualNumber.snd_mul, a] at b

end FiberProof

open FiberProof

theorem OMA.solution : type_of% @OMA.S_mo_139956.main := by
  intro k _
  have hm : (defPoly k).Monic := monic_X_pow_sub_C _ (by decide)
  let b := AdjoinRoot.powerBasisAux' hm
  letI : Module.Free (DualNumber k) (DefRing k) := Module.Free.of_basis b
  refine ⟨inferInstance, inferInstance, Module.Finite.of_basis b, ?_, ?_⟩
  · let j := algebraMap k (DualNumber k)
    let u := algebraMap (DualNumber k) (DefRing k)
    let t := AdjoinRoot.root (defPoly k)
    let I := Ideal.span ({u eps} : Set (DefRing k))
    let q := Ideal.Quotient.mk I
    have hq : q (u eps) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    have ht : q t * q t = 0 := by
      rw [← map_mul, ← pow_two, rootSq]
      exact hq
    obtain ⟨g, gj, gt⟩ := extendDual ((q.comp u).comp j) (q t) ht
    let p := j.comp (fstHom k k k).toRingHom
    have pe : p eps = 0 := show j (0 : k) = 0 from map_zero j
    have hp : (defPoly k).eval₂ p eps = 0 := by
      simp [defPoly, pe, pow_two]
    let F := AdjoinRoot.lift p eps hp
    have Fu (a) : F (u a) = p a := AdjoinRoot.lift_of hp
    have Ft : F t = eps := AdjoinRoot.lift_root hp
    let f := Ideal.Quotient.lift I F (by
      change I ≤ RingHom.ker F
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, Fu, pe])
    have fq (a) : f (q a) = F a := rfl
    have left : g.comp F = q := by
      apply AdjoinRoot.ringHom_ext
      · change (g.comp F).comp u = q.comp u
        apply DualNumber.ringHom_ext
        · apply RingHom.ext
          intro a
          change g (F (u (j a))) = q (u (j a))
          rw [Fu]
          exact gj a
        · change g (F (u eps)) = q (u eps)
          rw [Fu, pe, map_zero, hq]
      · change g (F t) = q t
        rw [Ft, gt]
    have right : f.comp g = RingHom.id _ := by
      apply DualNumber.ringHom_ext
      · apply RingHom.ext
        intro a
        change f (g (j a)) = j a
        rw [show g (j a) = q (u (j a)) from gj a, fq, Fu]
        rfl
      · change f (g eps) = eps
        rw [gt, fq, Ft]
    refine ⟨RingEquiv.ofRingHom f g right ?_⟩
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun left a
  · refine ⟨fun e => ?_⟩
    have h := congrArg e (rootSq k)
    rw [map_pow, e.commutes] at h
    apply noSq (fst (e (AdjoinRoot.root (defPoly k))))
    rw [pow_two] at h ⊢
    exact congrArg fst h
