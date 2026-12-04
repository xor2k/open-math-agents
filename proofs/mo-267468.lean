import OMAStatements.S_mo_267468

open OMA.S_mo_267468
open scoped BigOperators

namespace Mo267468

abbrev K := ZMod 2
abbrev J := Fin 2
abbrev A := MvPolynomial J K
abbrev R := Matrix J J A

noncomputable def twist (i : J) : A ≃+* A :=
  if i = 0 then RingEquiv.refl A
  else (MvPolynomial.renameEquiv K (Equiv.swap (0 : J) 1)).toRingEquiv

noncomputable def emb : A →+* R :=
  (Matrix.diagonalRingHom J A).comp
    { toFun := fun a i => twist i a
      map_one' := funext fun i => map_one (twist i)
      map_mul' := fun a b => funext fun i => map_mul (twist i) a b
      map_zero' := funext fun i => map_zero (twist i)
      map_add' := fun a b => funext fun i => map_add (twist i) a b }

noncomputable abbrev S : Subring R := emb.range

noncomputable def equivS : A ≃+* S :=
  RingEquiv.ofLeftInverse (f := emb) (g := fun M => M 0 0) (by
    intro a
    change Matrix.diagonal (fun i => twist i a) 0 0 = a
    simp [twist])

lemma coe_equivS (a : A) : (equivS a : R) = emb a := rfl

noncomputable def basisMat (n : Fin 4) : R :=
  Matrix.single ((finProdFinEquiv (m := 2) (n := 2)).symm n).1
    ((finProdFinEquiv (m := 2) (n := 2)).symm n).2 1

noncomputable def expansion (left : Bool) (c : Fin 4 → S) : R :=
  ∑ n, if left then (c n : R) * basisMat n else basisMat n * (c n : R)

lemma expansion_apply (left : Bool) (c : Fin 4 → S) (i j : J) :
    expansion left c i j =
      twist (if left then i else j) (equivS.symm (c (finProdFinEquiv (i, j)))) := by
  classical
  unfold expansion
  rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp]
  rw [Matrix.sum_apply]
  have entry (k : J × J) :
      (if left then (c (finProdFinEquiv k) : R) * basisMat (finProdFinEquiv k)
       else basisMat (finProdFinEquiv k) * (c (finProdFinEquiv k) : R)) i j =
      if k = (i,j) then
        twist (if left then i else j) (equivS.symm (c (finProdFinEquiv k))) else 0 := by
    have hc : (c (finProdFinEquiv k) : R) =
        Matrix.diagonal (fun l => twist l (equivS.symm (c (finProdFinEquiv k)))) := by
      conv_lhs => rw [← equivS.apply_symm_apply (c (finProdFinEquiv k))]
      exact coe_equivS _
    cases left <;>
      simp [hc, basisMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply,
        Prod.ext_iff]
  simp only [entry, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma expansion_unique (left : Bool) (r : R) : ∃! c, r = expansion left c := by
  let c : Fin 4 → S := fun n =>
    let k := (finProdFinEquiv (m := 2) (n := 2)).symm n
    equivS ((twist (if left then k.1 else k.2)).symm (r k.1 k.2))
  refine ⟨c, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [expansion_apply]
    simp [c]
  · intro d hd
    funext n
    obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective n
    apply equivS.symm.injective
    apply (twist (if left then i else j)).injective
    have h := congrArg (fun M : R => M i j) hd
    change r i j = expansion left d i j at h
    rw [expansion_apply] at h
    simpa [c] using h.symm

noncomputable def filt (n : ℕ) : AddSubgroup R :=
  if n = 0 then (Subring.center R).toAddSubgroup else ⊤

lemma filtration : IsAlmostCommFiltration filt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      simp [hi, hj]
    · simp [filt, hj]
  · exact (Subring.center R).one_mem
  · intro i j a b ha hb
    by_cases h : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst i
      subst j
      exact (Subring.center R).mul_mem ha hb
    · rw [filt, if_neg h]
      exact AddSubgroup.mem_top _
  · intro r
    exact ⟨1, by simp [filt]⟩
  · intro i j a b ha hb
    by_cases h : 1 < i + j
    · have h₁ : i + j ≠ 0 := by omega
      have h₂ : i + j - 1 ≠ 0 := by omega
      rw [if_neg h₁, filt, if_neg h₂]
      exact AddSubgroup.mem_top _
    · have hab : a * b = b * a := by
        by_cases hi : i = 0
        · subst i
          exact (Subring.mem_center_iff.mp ha b).symm
        · have hj : j = 0 := by omega
          subst j
          exact Subring.mem_center_iff.mp hb a
      rw [hab, sub_self]
      exact AddSubgroup.zero_mem _

lemma primeKer {D T : Type*} [Ring D] [Ring T] [Nontrivial T] [NoZeroDivisors T]
    (f : D →+* T) : IsPrimeTS (TwoSidedIdeal.ker f) := by
  constructor
  · intro h
    have H : (1 : D) ∈ TwoSidedIdeal.ker f := h ▸ TwoSidedIdeal.mem_top _
    simp [TwoSidedIdeal.mem_ker] at H
  · intro a b h
    have H := (TwoSidedIdeal.mem_ker f).mp (h 1)
    simpa only [TwoSidedIdeal.mem_ker, mul_one, map_mul, mul_eq_zero] using H

lemma primeMat : IsPrimeTS (⊥ : TwoSidedIdeal R) := by
  constructor
  · intro h
    have H : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ TwoSidedIdeal.mem_top _
    exact one_ne_zero ((TwoSidedIdeal.mem_bot R).mp H)
  · intro a b h
    simp only [TwoSidedIdeal.mem_bot] at h ⊢
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have hn : ∃ i j, a i j ≠ 0 := by
        by_contra! hz
        exact ha (Matrix.ext fun i j => hz i j)
      obtain ⟨i,j,hij⟩ := hn
      apply Matrix.ext
      intro k l
      change b k l = 0
      have H := congrArg (fun M : R => M i l) (h ((Matrix.single j k 1 : R)))
      change (a * (Matrix.single j k 1 : R) * b) i l = 0 at H
      have H' : (a * (Matrix.single j k 1 : R) * b) i l = a i j * b k l := by
        fin_cases j <;> fin_cases k <;>
          simp [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
      rw [H'] at H
      exact (mul_eq_zero.mp H).resolve_left hij

noncomputable def ev : S →+* K :=
  (MvPolynomial.eval fun i : J => if i = 0 then 0 else 1).comp equivS.symm.toRingHom

lemma swap_mem (Q : TwoSidedIdeal R)
    (h : emb (MvPolynomial.X 0) ∈ Q) : emb (MvPolynomial.X 1) ∈ Q := by
  let u : R := Matrix.single 0 1 1
  let v : R := Matrix.single 1 0 1
  have H := Q.add_mem
    (Q.mul_mem_right _ _ (Q.mul_mem_left u _ h) : u * emb (MvPolynomial.X 0) * v ∈ Q)
    (Q.mul_mem_right _ _ (Q.mul_mem_left v _ h) : v * emb (MvPolynomial.X 0) * u ∈ Q)
  have he : u * emb (MvPolynomial.X 0) * v + v * emb (MvPolynomial.X 0) * u =
      emb (MvPolynomial.X 1) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u, v, emb, twist, Matrix.diagonal, MvPolynomial.renameEquiv,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact he ▸ H

end Mo267468

open Mo267468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267468.main) := by
  intro h
  have hRop : IsNoetherianRing Rᵐᵒᵖ :=
    isNoetherianRing_of_surjective R _ (Matrix.transposeRingEquiv J A).toRingHom
      (Matrix.transposeRingEquiv J A).surjective
  have hS : IsNoetherianRing S :=
    isNoetherianRing_of_surjective A _ equivS.toRingHom equivS.surjective
  have eop : A ≃+* (↥S)ᵐᵒᵖ := (RingEquiv.toOpposite A).trans (RingEquiv.op equivS)
  have hSop : IsNoetherianRing (↥S)ᵐᵒᵖ :=
    isNoetherianRing_of_surjective A _ eop.toRingHom eop.surjective
  have hleft : FreeLeft S := ⟨4, basisMat, fun r => by
    simpa [expansion] using expansion_unique true r⟩
  have hright : FreeRight S := ⟨4, basisMat, fun r => by
    simpa [expansion] using expansion_unique false r⟩
  have gu := h R S inferInstance hRop hS hSop hleft hright ⟨filt, filtration⟩
  have hp : IsPrimeTS (⊥ : TwoSidedIdeal S) := by
    have he : TwoSidedIdeal.ker equivS.symm.toRingHom = (⊥ : TwoSidedIdeal S) := by
      ext s
      simp [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_bot]
    rw [← he]
    exact primeKer equivS.symm.toRingHom
  obtain ⟨Q, _, _, hQ⟩ := gu ⊥ (TwoSidedIdeal.ker ev) hp (primeKer ev) bot_le
    ⊥ primeMat (fun s => by simp [TwoSidedIdeal.mem_bot])
  have hx : equivS (MvPolynomial.X 0) ∈ TwoSidedIdeal.ker ev := by
    simp [TwoSidedIdeal.mem_ker, ev]
  have H := (hQ _).mp (show (equivS (MvPolynomial.X 1) : R) ∈ Q from
    swap_mem Q ((hQ _).mpr hx))
  simp [TwoSidedIdeal.mem_ker, ev] at H
