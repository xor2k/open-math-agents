import OMAStatements.S_arxiv_2610_04634
import Mathlib

open OMA.S_arxiv_2610_04634

namespace OMA.Arxiv261004634Proof

def expand (k : ℕ) : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | a :: w => List.replicate ((if a.1 then k else 0) + 1) a ++ expand k w

lemma reduced_replicate_cons (a : Bool × Bool) (w : List (Bool × Bool))
    (hr : FreeGroup.IsReduced (a :: w)) (m : ℕ) :
    FreeGroup.IsReduced (a :: (List.replicate m a ++ w)) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, FreeGroup.isReduced_cons_cons]
    exact ⟨fun _ => rfl, ih⟩

lemma reduced_expand (k : ℕ) (w : List (Bool × Bool)) (hr : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced (expand k w) := by
  induction w with
  | nil => exact hr
  | cons a w ih =>
    rw [expand, List.replicate_succ, List.cons_append]
    apply reduced_replicate_cons
    cases w with
    | nil => exact hr
    | cons b w =>
      obtain ⟨hab, hw⟩ := FreeGroup.isReduced_cons_cons.mp hr
      have hh := ih hw
      rw [expand, List.replicate_succ, List.cons_append] at hh ⊢
      exact FreeGroup.isReduced_cons_cons.mpr ⟨hab, hh⟩

def basisMap (u v : FreeGroup Bool) : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun b => if b then v else u

@[local simp] lemma basisMap_x (u v : FreeGroup Bool) : basisMap u v x = u := by
  simp [basisMap]

@[local simp] lemma basisMap_h (u v : FreeGroup Bool) : basisMap u v h = v := by
  simp [basisMap]

def powerNat (k : ℕ) : FreeGroup Bool →* FreeGroup Bool :=
  basisMap x (h ^ (k + 1))

lemma mk_replicate (a : Bool × Bool) (n : ℕ) :
    FreeGroup.mk (List.replicate n a) = FreeGroup.mk [a] ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, ← FreeGroup.mul_mk, ih, pow_succ']

lemma powerNat_singleton (k : ℕ) (a : Bool × Bool) :
    powerNat k (FreeGroup.mk [a]) =
      FreeGroup.mk [a] ^ ((if a.1 then k else 0) + 1) := by
  have ha : FreeGroup.mk [a] = (bif a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹) := by
    rcases a with ⟨b, s⟩
    cases s <;> rfl
  rw [ha]
  rcases a with ⟨b, s⟩
  cases b <;> cases s <;>
    simp [powerNat, ← inv_pow]

lemma powerNat_mk (k : ℕ) (w : List (Bool × Bool)) :
    powerNat k (FreeGroup.mk w) = FreeGroup.mk (expand k w) := by
  induction w with
  | nil => exact map_one (powerNat k)
  | cons a w ih =>
    calc
      powerNat k (FreeGroup.mk (a :: w)) =
          powerNat k (FreeGroup.mk [a] * FreeGroup.mk w) := by
        rw [FreeGroup.mul_mk]
        rfl
      _ = FreeGroup.mk (expand k (a :: w)) := by
        rw [map_mul, ih, powerNat_singleton, expand, ← FreeGroup.mul_mk, mk_replicate]

lemma powerNat_injective (k : ℕ) : Function.Injective (powerNat k) := by
  suffices ker : ∀ g, powerNat k g = 1 → g = 1 by
    intro a b hab
    apply mul_inv_eq_one.mp
    apply ker
    simp [hab]
  intro g hg
  rw [← FreeGroup.mk_toWord (x := g), powerNat_mk] at hg
  have hw := congrArg FreeGroup.toWord hg
  rw [FreeGroup.toWord_mk, (reduced_expand k g.toWord FreeGroup.isReduced_toWord).reduce_eq,
    FreeGroup.toWord_one] at hw
  have hg' : g.toWord = [] := by
    cases hh : g.toWord with
    | nil => rfl
    | cons a w =>
      rw [hh, expand, List.replicate_succ, List.cons_append] at hw
      contradiction
  rw [← FreeGroup.mk_toWord (x := g), hg']
  rfl

lemma hom_eq (f g : FreeGroup Bool →* FreeGroup Bool)
    (hx : f x = g x) (hh : f h = g h) : f = g := by
  apply FreeGroup.ext_hom
  intro b
  cases b
  · exact hx
  · exact hh

lemma injective_of_basis_inverse (f g : FreeGroup Bool →* FreeGroup Bool)
    (hx : g (f x) = x) (hh : g (f h) = h) : Function.Injective f := by
  have he : g.comp f = MonoidHom.id _ := hom_eq _ _ hx hh
  have hleft (a : FreeGroup Bool) : g (f a) = a := DFunLike.congr_fun he a
  intro a b hab
  simpa only [hleft] using congrArg g hab

def powerInt (z : ℤ) : FreeGroup Bool →* FreeGroup Bool :=
  basisMap x (h ^ z)

lemma powerInt_injective (z : ℤ) (hz : z ≠ 0) : Function.Injective (powerInt z) := by
  have hflip : Function.Injective (basisMap x h⁻¹) :=
    injective_of_basis_inverse _ (basisMap x h⁻¹) (by simp) (by simp)
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg z
  · cases k with
    | zero => exact (hz (by simpa using hk)).elim
    | succ k =>
      rw [hk]
      simpa only [powerInt, zpow_natCast, powerNat] using powerNat_injective k
  · cases k with
    | zero => exact (hz (by simpa using hk)).elim
    | succ k =>
      have he : powerInt z = (powerNat k).comp (basisMap x h⁻¹) := by
        apply hom_eq
        · simp [powerInt, powerNat]
        · simp only [powerInt, powerNat, hk, MonoidHom.comp_apply, basisMap_h, map_inv,
            zpow_neg, zpow_natCast]
      rw [he]
      exact (powerNat_injective k).comp hflip

lemma lower_injective (p N : ℤ) (hN : N ≠ 0) : Function.Injective (lowerEnd p N) := by
  have htwist : Function.Injective (basisMap x (h * x ^ (-p))) := by
    apply injective_of_basis_inverse _ (basisMap x (h * x ^ p))
    · simp
    · simp only [basisMap_h, map_mul, map_zpow, basisMap_x]
      group
  have he : lowerEnd p N = (powerInt (-N)).comp (basisMap x (h * x ^ (-p))) := by
    apply hom_eq <;> simp [lowerEnd, powerInt]
  rw [he]
  exact (powerInt_injective _ (neg_ne_zero.mpr hN)).comp htwist

lemma upper_injective (N : ℤ) (hN : N ≠ 0) : Function.Injective (upperEnd N) := by
  have htwist : Function.Injective (basisMap (h * x) h) := by
    apply injective_of_basis_inverse _ (basisMap (h⁻¹ * x) h)
    · simp
    · simp
  have he : upperEnd N = (basisMap (h * x) h).comp (powerInt (-N)) := by
    apply hom_eq <;> simp [upperEnd, powerInt]
  rw [he]
  exact htwist.comp (powerInt_injective _ (neg_ne_zero.mpr hN))

lemma lower_boundary (p N : ℤ) :
    lowerEnd p N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x := by
  simp [lowerEnd]
  group

lemma upper_boundary (N : ℤ) :
    upperEnd N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x := by
  simp [upperEnd]
  group

lemma boundary_ne_one : h * x⁻¹ * h⁻¹ * x ≠ 1 := by
  have e : h * x⁻¹ * h⁻¹ * x =
      FreeGroup.mk [(true, true), (false, false), (true, false), (false, true)] := by
    change FreeGroup.mk [(true, true)] * FreeGroup.mk [(false, false)] *
      FreeGroup.mk [(true, false)] * FreeGroup.mk [(false, true)] = _
    simp only [FreeGroup.mul_mk]
    rfl
  intro he
  have ew := congrArg FreeGroup.toWord (e.symm.trans he)
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_one] at ew
  revert ew
  decide

lemma exponent_eq_zero (g : FreeGroup Bool) (hg : g ≠ 1) (n : ℤ)
    (hn : g ^ n = 1) : n = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hp : g ^ k = g ^ (0 : ℕ) := by simpa using hn
    have hk : k = 0 := IsMulTorsionFree.pow_right_injective hg hp
    simp [hk]
  · have hp : g ^ k = g ^ (0 : ℕ) := by simpa [zpow_neg] using hn
    have hk : k = 0 := IsMulTorsionFree.pow_right_injective hg hp
    simp [hk]

end OMA.Arxiv261004634Proof

open OMA.Arxiv261004634Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04634.main := by
  intro p N hN
  refine ⟨lower_injective p N hN, upper_injective N hN, lower_boundary p N, upper_boundary N, ?_⟩
  have hg : h ^ (-N) * x⁻¹ * h ^ N * x ≠ 1 := by
    intro he
    apply boundary_ne_one
    apply lower_injective p N hN
    rw [lower_boundary, map_one, he]
  exact exponent_eq_zero _ hg
