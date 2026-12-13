import OMAStatements.S_mo_369971
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.Max

namespace TorusProof
open AddMonoidAlgebra OMA.S_mo_369971
variable {k : Type} [CommRing k] [IsDomain k] {n : ℕ}

omit [IsDomain k] in
lemma monomialUnit {M : Type} [AddGroup M] (m : M) (c : kˣ) :
    IsUnit (single m (c : k) : AddMonoidAlgebra k M) := by
  refine ⟨⟨_, single (-m) (↑c⁻¹ : k), ?_, ?_⟩, rfl⟩ <;> simp [single_mul_single, one_def]

lemma classify (f : AddMonoidAlgebra k ℤ) :
    IsUnit f ↔ ∃ (c : kˣ) (m : ℤ), f = single m (c : k) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_right_inv
    have hf : f.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp h.ne_zero)
    have hn : g.coeff.support.Nonempty := by
      apply Finsupp.support_nonempty_iff.mpr
      intro he
      simp [coeff_eq_zero.mp he] at hg
    have edge (a b : ℤ) (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
        (hu : UniqueAdd f.coeff.support g.coeff.support a b) :
        a + b = 0 ∧ f.coeff a * g.coeff b = 1 := by
      have e := coeff_mul_add_of_uniqueAdd hu
      rw [hg, one_def, coeff_single, Finsupp.single_apply] at e
      split at e
      · exact ⟨by omega, e.symm⟩
      · exact False.elim (mul_ne_zero (Finsupp.mem_support_iff.mp ha)
          (Finsupp.mem_support_iff.mp hb) e.symm)
    have lo := edge _ _ (Finset.min'_mem _ hf) (Finset.min'_mem _ hn) (by
      intro a b ha hb he
      have := Finset.min'_le _ a ha
      have := Finset.min'_le _ b hb
      omega)
    have hi := edge _ _ (Finset.max'_mem _ hf) (Finset.max'_mem _ hn) (by
      intro a b ha hb he
      have := Finset.le_max' _ a ha
      have := Finset.le_max' _ b hb
      omega)
    refine ⟨⟨_, _, lo.2, (mul_comm _ _).trans lo.2⟩, f.coeff.support.min' hf, ?_⟩
    apply coeff_inj.mp
    ext a
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst a
      rfl
    · apply Finsupp.notMem_support_iff.mp
      intro ha
      have := Finset.min'_le _ a ha
      have := Finset.le_max' _ a ha
      have := Finset.min'_le _ _ (Finset.max'_mem _ hn)
      omega
  · rintro ⟨c,m,rfl⟩
    exact monomialUnit m c

abbrev Pointed (k : Type) [CommRing k] (n : ℕ) :=
  {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
    (aug k ℤ).comp φ = aug k (Fin n → ℤ)}

def dot (a : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun x := ∑ i, x i * a i
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

lemma basis (a : Fin n → ℤ) (i : Fin n) : dot a (Pi.single i 1) = a i := by
  simp [dot, Pi.single_apply]

noncomputable def build (k : Type) [CommRing k] (a : Fin n → ℤ) : Pointed k n := by
  let F : Multiplicative (Fin n → ℤ) →* AddMonoidAlgebra k ℤ :=
    { toFun := fun x => single (dot a x.toAdd) 1
      map_one' := by simp [one_def]
      map_mul' := by intros; simp [single_mul_single] }
  refine ⟨lift k _ _ F, ?_⟩
  apply (lift k k (Fin n → ℤ)).symm.injective
  apply MonoidHom.ext
  intro x
  change aug k ℤ (lift k _ _ F (single x.toAdd 1)) = aug k _ (single x.toAdd 1)
  simp [aug, lift_single, F]

omit [IsDomain k] in
lemma build_apply (a x : Fin n → ℤ) :
    (build k a).1 (single x 1) = single (dot a x) 1 := by
  simp [build, lift_single]

lemma exponent (φ : Pointed k n) (x : Fin n → ℤ) :
    ∃ m : ℤ, φ.1 (single x 1) = single m 1 := by
  have h : IsUnit (single x (1 : k)) := monomialUnit x (1 : kˣ)
  obtain ⟨c,m,hm⟩ := (classify _).mp (h.map φ.1)
  have he := DFunLike.congr_fun φ.2 (single x 1)
  rw [AlgHom.comp_apply, hm] at he
  have hc : (c : k) = 1 := by simpa [aug, lift_single] using he
  exact ⟨m, by rw [hm, hc]⟩

lemma bij (k : Type) [CommRing k] [IsDomain k] (n : ℕ) :
    Function.Bijective (build k (n := n)) := by
  constructor
  · intro a b h
    funext i
    have e := congrArg (fun φ : Pointed k n => φ.1 (single (Pi.single i 1) 1)) h
    simpa only [build_apply, basis, single_left_inj (one_ne_zero : (1 : k) ≠ 0)] using e
  · intro φ
    choose d hd using exponent φ
    have add (x y : Fin n → ℤ) : d (x + y) = d x + d y := by
      apply (single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp
      have e := map_mul φ.1 (single x 1) (single y 1)
      simpa only [single_mul_single, one_mul, hd] using e
    let D : (Fin n → ℤ) →+ ℤ :=
      { toFun := d
        map_zero' := by have := add 0 0; simp at this; exact this
        map_add' := add }
    refine ⟨fun i => D (Pi.single i 1), ?_⟩
    apply Subtype.ext
    apply (lift k (AddMonoidAlgebra k ℤ) (Fin n → ℤ)).symm.injective
    apply MonoidHom.ext
    intro z
    let x := z.toAdd
    change (build k _).1 (single x 1) = φ.1 (single x 1)
    rw [build_apply, hd]
    have hx : (∑ i, x i • (Pi.single i 1 : Fin n → ℤ)) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have e := congrArg D hx
    rw [map_sum] at e
    simp only [map_zsmul] at e
    simp only [zsmul_eq_mul] at e
    exact congrArg (fun m => single m (1 : k)) e

end TorusProof

open TorusProof in
theorem OMA.solution : type_of% @OMA.S_mo_369971.main := by
  intro k _ _ n
  refine ⟨classify, Equiv.ofBijective (build k) (bij k n), ?_⟩
  intro a i
  exact (build_apply a (Pi.single i 1)).trans (by rw [basis])
