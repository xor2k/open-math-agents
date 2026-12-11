import OMAStatements.S_mo_476068
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleModule.Rank

namespace OMA.S_mo_476068.Private

open OMA.S_mo_476068

private lemma finrank_coker
    {k A B C D E : Type*} [Field k]
    [AddCommGroup A] [Module k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    [AddCommGroup C] [Module k C] [Module.Finite k C]
    [AddCommGroup D] [Module k D] [Module.Finite k D]
    [AddCommGroup E] [Module k E] [Module.Finite k E]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : C →ₗ[k] D) (i : D →ₗ[k] E)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hhi : Function.Exact h i) (hi : Function.Surjective i)
    (hχ : eulerChar k B E = eulerChar k A D + 1) :
    Module.finrank k C = 1 := by
  have hr := LinearMap.finrank_range_of_inj hf
  have hg := g.finrank_range_add_finrank_ker
  have hh := h.finrank_range_add_finrank_ker
  have hi' := i.finrank_range_add_finrank_ker
  rw [hfg.linearMap_ker_eq, hr] at hg
  rw [hgh.linearMap_ker_eq] at hh
  rw [hhi.linearMap_ker_eq, LinearMap.range_eq_top.mpr hi, finrank_top] at hi'
  simp only [eulerChar] at hχ
  omega

private lemma length_of_finrank_one
    {k R M : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (h : Module.finrank k M = 1) :
    Module.length R M = 1 := by
  have : IsSimpleModule k M := isSimpleModule_iff_finrank_eq_one.mpr h
  have : Nontrivial M := IsSimpleModule.nontrivial k M
  have : IsSimpleModule R M := (isSimpleModule_iff R M).mpr {
    toNontrivial := inferInstance
    eq_bot_or_eq_top := fun N => by
      have : IsSimpleOrder (Submodule k M) := (isSimpleModule_iff k M).mp inferInstance
      rcases IsSimpleOrder.eq_bot_or_eq_top (N.restrictScalars k) with hN | hN
      · left
        exact Submodule.restrictScalars_injective k R M hN
      · right
        exact Submodule.restrictScalars_injective k R M hN }
  exact Module.length_eq_one R M

end OMA.S_mo_476068.Private

theorem OMA.solution : type_of% @OMA.S_mo_476068.main := by
  classical
  intro k _ X _ P O _ _ FNext _ _ _ _ Fn PullFn _ _ α S
    hflag_supp hflag_len hflag_P hcoker_supp hnot_surj
    H0Pull H1Pull H0Next H1Next H0Coker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    H0α H0q δ H1α hH0α_inj hex1 hex2 hex3 hH1α_surj ecoker hχ
  have hcoker_finrank : Module.finrank k H0Coker = 1 :=
    OMA.S_mo_476068.Private.finrank_coker H0α H0q δ H1α
      hH0α_inj hex1 hex2 hex3 hH1α_surj hχ
  let C (x : S) := FNext x.1 ⧸ LinearMap.range (α x.1)
  let d (x : S) := Module.finrank k (C x)
  have : Module.Finite k (∀ x : S, C x) := Module.Finite.equiv ecoker
  have (x : S) : Module.Finite k (C x) :=
    Module.Finite.of_surjective
      (LinearMap.proj x : (∀ y : S, C y) →ₗ[k] C x) (LinearMap.proj_surjective x)
  have hsum : ∑ x, d x = 1 := by
    change (∑ x : S, Module.finrank k (C x)) = 1
    rw [← Module.finrank_pi_fintype, ← ecoker.finrank_eq, hcoker_finrank]
  obtain ⟨Q, hQP, hQ⟩ := hnot_surj
  have hQS : Q ∈ S := by
    by_contra hn
    exact hQ (hcoker_supp Q hn)
  let q : S := ⟨Q, hQS⟩
  have : Nontrivial (C q) :=
    Submodule.Quotient.nontrivial_iff.mpr (fun hr => hQ (LinearMap.range_eq_top.mp hr))
  have hqpos : 0 < d q := Module.finrank_pos
  have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ q)
  rw [hsum] at hsplit
  have hq : d q = 1 := by omega
  have hrest : ∑ x ∈ Finset.univ.erase q, d x = 0 := by omega
  have hsurj : ∀ x : X, x ≠ Q → Function.Surjective (α x) := by
    intro x hne
    by_cases hx : x ∈ S
    · let y : S := ⟨x, hx⟩
      have hy : y ∈ Finset.univ.erase q :=
        Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_univ y⟩
      have hy_le := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hy
      rw [hrest] at hy_le
      have hzero : Module.finrank k (C y) = 0 := Nat.eq_zero_of_le_zero hy_le
      have hsub : Subsingleton (C y) := Module.finrank_zero_iff.mp hzero
      exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hsub)
    · exact hcoker_supp x hx
  have hQlen : Module.length (O Q) (FNext Q ⧸ LinearMap.range (α Q)) = 1 :=
    OMA.S_mo_476068.Private.length_of_finrank_one (k := k) (M := C q) hq
  have hcoker_len :
      OMA.S_mo_476068.totalStalkLength O (fun x => FNext x ⧸ LinearMap.range (α x)) S = 1 := by
    unfold OMA.S_mo_476068.totalStalkLength
    refine (Finset.sum_eq_single Q (fun x hx hne => ?_) (fun hn => (hn hQS).elim)).trans hQlen
    exact Module.length_eq_zero_iff.mpr
      (Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (hsurj x hne)))
  have hsurjP : Function.Surjective (α P) := hsurj P hQP.symm
  have hPS : P ∈ S := by
    by_contra hn
    exact hflag_P (hflag_supp P hn)
  let l (x : X) := Module.length (O x) (FNext x ⧸ Fn x)
  change (∑ x ∈ S, l x) = 1 at hflag_len
  have hPlen : l P = 1 := by
    refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr ?_)
    · rw [← hflag_len]
      exact Finset.single_le_sum (f := l) (fun _ _ => zero_le) hPS
    · intro hz
      exact hflag_P (Submodule.Quotient.subsingleton_iff.mp (Module.length_eq_zero_iff.mp hz))
  have hflag_split := Finset.add_sum_erase S l hPS
  rw [hPlen, hflag_len] at hflag_split
  have hflag_rest : ∑ x ∈ S.erase P, l x = 0 :=
    ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
      (hflag_split.trans (add_zero 1).symm)
  have hFn : ∀ x : X, x ≠ P → Fn x = ⊤ := by
    intro x hne
    by_cases hx : x ∈ S
    · have hle := Finset.single_le_sum (f := l) (fun _ _ => zero_le)
        (Finset.mem_erase.mpr ⟨hne, hx⟩)
      rw [hflag_rest] at hle
      exact Submodule.Quotient.subsingleton_iff.mp
        (Module.length_eq_zero_iff.mp (le_antisymm hle zero_le))
    · exact hflag_supp x hx
  have hcoatom : IsCoatom (Fn P) :=
    isSimpleModule_iff_isCoatom.mp (Module.length_eq_one_iff.mp hPlen)
  have hmax :
      ∀ G : ∀ x : X, Submodule (O x) (FNext x),
        (∀ x : X, Fn x ≤ G x) → (∀ x : X, G x = Fn x) ∨ (∀ x : X, G x = ⊤) := by
    intro G hG
    have hGtop (x : X) (hne : x ≠ P) : G x = ⊤ :=
      top_le_iff.mp ((hFn x hne).symm.le.trans (hG x))
    rcases hcoatom.le_iff.mp (hG P) with ht | he
    · right
      intro x
      by_cases hx : x = P
      · subst x
        exact ht
      · exact hGtop x hx
    · left
      intro x
      by_cases hx : x = P
      · subst x
        exact he
      · exact (hGtop x hx).trans (hFn x hx).symm
  have hsup : ∀ x : X, Fn x ⊔ LinearMap.range (α x) = ⊤ := by
    intro x
    by_cases hx : x = P
    · subst x
      rw [LinearMap.range_eq_top.mpr hsurjP, sup_top_eq]
    · rw [hFn x hx, top_sup_eq]
  have hαP : α P ≠ 0 := by
    intro hz
    have hr := LinearMap.range_eq_top.mpr hsurjP
    rw [hz, LinearMap.range_zero] at hr
    have : Subsingleton (Submodule (O P) (FNext P)) := subsingleton_iff_bot_eq_top.mp hr
    exact hflag_P (Subsingleton.elim _ _)
  have hsection (s : H0Pull) (hs : s ≠ 0) : H0α s ≠ 0 := by
    intro hz
    exact hs (hH0α_inj (hz.trans H0α.map_zero.symm))
  refine ⟨⟨hcoker_len, hcoker_finrank⟩, ⟨hsurjP, ?_⟩, ⟨hmax, hsup⟩,
    ⟨hαP, fun h => hαP (h P), hsection⟩, ?_⟩
  · intro x _ hx
    have he : x = Q := by
      by_contra hne
      exact hx (hsurj x hne)
    subst x
    exact ⟨hQlen, hsurj⟩
  · intro σPull s0 hσ hσ0 hs0 m
    induction m with
    | zero => exact hs0
    | succ m ih =>
      apply hsection
      intro hz
      exact ih (hσ (hz.trans hσ0.symm))
