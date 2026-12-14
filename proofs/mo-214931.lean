import OMAStatements.S_mo_214931
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Group.Commute.Basic

open Multiplicative OMA.S_mo_214931

namespace HNNHelper

variable {G H K : Type} [Group G] [Group H] [Group K] (α β : H →* G)

private lemma relation (h : H) :
    hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h) := by
  let q := QuotientGroup.mk' (hnnRel α β)
  have he : q (Monoid.Coprod.inr (ofAdd (1 : ℤ)) * Monoid.Coprod.inl (α h) *
      (Monoid.Coprod.inr (ofAdd (1 : ℤ)))⁻¹ * (Monoid.Coprod.inl (β h))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨h, rfl⟩)
  simp only [map_mul, map_inv] at he
  exact eq_of_mul_inv_eq_one he

private lemma hom_ext {p q : HNNExt α β →* K}
    (hi : ∀ g, p (hnnInl α β g) = q (hnnInl α β g))
    (ht : p (hnnStable α β) = q (hnnStable α β)) : p = q := by
  have he : p.comp (QuotientGroup.mk' (hnnRel α β)) =
      q.comp (QuotientGroup.mk' (hnnRel α β)) := by
    apply Monoid.Coprod.hom_ext
    · exact MonoidHom.ext hi
    · exact (zpowersHom K).symm.injective ht
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  exact DFunLike.congr_fun he y

private lemma extend (f : G →* K) (t : K)
    (ht : ∀ h, t * f (α h) * t⁻¹ = f (β h)) :
    ∃ p : HNNExt α β →* K, (∀ g, p (hnnInl α β g) = f g) ∧ p (hnnStable α β) = t := by
  let F := Monoid.Coprod.lift f (zpowersHom K t)
  have hk : hnnRel α β ≤ F.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp [F, ht]
  refine ⟨QuotientGroup.lift _ F hk, ?_, ?_⟩
  · intro g
    simp [hnnInl, F]
  · simp [hnnStable, F]

private def sign : Bool → ℤˣ
  | true => 1
  | false => -1

private lemma chain :
    ∀ w : List (Bool × G), IsPinchFree α β w →
      List.IsChain
        (fun a b => a.2 ∈ HNNExtension.toSubgroup α.range β.range a.1 → a.1 = b.1)
        (w.map (Prod.map sign id))
  | [], _ => .nil
  | [_], _ => .singleton _
  | (true, g) :: (false, g') :: rest, h => by
    simp only [IsPinchFree] at h
    refine List.IsChain.cons_cons ?_ (chain ((false, g') :: rest) h.2)
    simpa [sign, HNNExtension.toSubgroup] using h.1
  | (false, g) :: (true, g') :: rest, h => by
    simp only [IsPinchFree] at h
    refine List.IsChain.cons_cons ?_ (chain ((true, g') :: rest) h.2)
    simpa [sign, HNNExtension.toSubgroup] using h.1
  | (true, _) :: (true, g') :: rest, h => by
    simp only [IsPinchFree] at h
    exact List.IsChain.cons_cons (fun _ => rfl) (chain ((true, g') :: rest) h)
  | (false, _) :: (false, g') :: rest, h => by
    simp only [IsPinchFree] at h
    exact List.IsChain.cons_cons (fun _ => rfl) (chain ((false, g') :: rest) h)

private lemma map_tail (φ : α.range ≃* β.range)
    (p : HNNExt α β →* HNNExtension G α.range β.range φ)
    (hi : ∀ g, p (hnnInl α β g) = HNNExtension.of g)
    (ht : p (hnnStable α β) = HNNExtension.t) (w : List (Bool × G)) :
    p (evalHNNTail α β w) =
      ((w.map (Prod.map sign id)).map
        (fun x => HNNExtension.t ^ (x.1 : ℤ) * HNNExtension.of x.2)).prod := by
  induction w with
  | nil => simp [evalHNNTail]
  | cons a w ih =>
    rcases a with ⟨b, g⟩
    cases b <;> simp [evalHNNTail, hi, ht, ih, sign]

private lemma gen_pow (n : ℤ) : (ofAdd (1 : ℤ)) ^ n = ofAdd n := by
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one]

end HNNHelper

open HNNHelper

theorem OMA.solution : type_of% @OMA.S_mo_214931.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H _ _ α β
    refine ⟨relation α β, ?_⟩
    intro K _ f t ht
    obtain ⟨p, hi, hs⟩ := extend α β f t ht
    refine ⟨p, ⟨MonoidHom.ext hi, hs⟩, ?_⟩
    rintro q ⟨hq, hqt⟩
    exact hom_ext α β (fun g => (DFunLike.congr_fun hq g).trans (hi g).symm)
      (hqt.trans hs.symm)
  · intro G H _ _ α β hα hβ
    let φ := (MonoidHom.ofInjective hα).symm.trans (MonoidHom.ofInjective hβ)
    have rel : ∀ h, (HNNExtension.t : HNNExtension G α.range β.range φ) *
        HNNExtension.of (α h) * HNNExtension.t⁻¹ = HNNExtension.of (β h) := by
      intro h
      have e := HNNExtension.equiv_eq_conj (φ := φ) (MonoidHom.ofInjective hα h)
      simpa [φ, MonoidHom.ofInjective_apply] using e.symm
    obtain ⟨p, hi, ht⟩ := extend α β HNNExtension.of HNNExtension.t rel
    constructor
    · intro x y he
      apply HNNExtension.of_injective (φ := φ)
      rw [← hi, ← hi, he]
    · intro g₀ w hw hf
      rintro ⟨g, hg⟩
      let r : HNNExtension.NormalWord.ReducedWord G α.range β.range :=
        ⟨g₀, w.map (Prod.map sign id), chain α β w hf⟩
      have hm : r.prod φ ∈ HNNExtension.of.range := by
        refine ⟨g, ?_⟩
        have eq := congrArg p hg
        rw [map_mul, hi, hi, map_tail α β φ p hi ht] at eq
        exact eq
      have hn := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ r hm
      exact hw (List.map_eq_nil_iff.mp hn)
  · intro G H _ _ α β
    obtain ⟨π, hi, ht⟩ := extend α β 1 (ofAdd (1 : ℤ)) (by simp)
    have hpow (n : ℤ) : π (hnnStable α β ^ n) = ofAdd n := by
      rw [map_zpow, ht, gen_pow]
    refine ⟨⟨π, fun z => ⟨hnnStable α β ^ z.toAdd, hpow z.toAdd⟩, hi, ht⟩, ?_⟩
    intro _ _ n
    constructor
    · rintro ⟨g, hg⟩
      have e := congrArg π hg
      rw [hpow, hi] at e
      exact ofAdd.injective e.symm
    · rintro rfl
      exact ⟨1, by simp⟩
  · intro G _
    let i := MonoidHom.id G
    obtain ⟨p, hi, ht⟩ := extend i i (MonoidHom.inl G (Multiplicative ℤ))
      (1, ofAdd (1 : ℤ)) (by intro h; ext <;> simp [i])
    have hc (g : G) : Commute (hnnInl i i g) (hnnStable i i) :=
      (show Commute (hnnStable i i) (hnnInl i i g) from
        mul_inv_eq_iff_eq_mul.mp (relation i i g)).symm
    let q := MonoidHom.noncommCoprod (hnnInl i i) (zpowersHom _ (hnnStable i i))
      (fun g z => (hc g).zpow_right z.toAdd)
    have hq (g : G) (z : Multiplicative ℤ) :
        q (g, z) = hnnInl i i g * hnnStable i i ^ z.toAdd := rfl
    refine ⟨MonoidHom.toMulEquiv p q ?_ ?_⟩
    · apply hom_ext i i
      · intro g
        simp [hi, MonoidHom.inl_apply, hq] <;> rfl
      · simp [ht, hq] <;> rfl
    · apply MonoidHom.ext
      rintro ⟨g, z⟩
      apply Prod.ext <;> simp [hq, hi, ht, MonoidHom.inl_apply, gen_pow]
