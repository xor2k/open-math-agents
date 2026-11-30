import OMAStatements.S_mo_334883
import Mathlib

namespace OMA.P_mo_334883

open OMA.S_mo_334883 Finset

/-! ## Counting placements -/

/-- Split off the last entry of a placement. -/
def splitEquiv (t m : ℕ) :
    Placement (t + 1) m ≃ Σ f : Placement t m, {x : Fin m // f.val (Fin.last t) ≠ x} where
  toFun g := ⟨⟨Fin.init g.val, fun i j h => g.prop i.castSucc j.castSucc (by simpa using h)⟩,
    ⟨g.val (Fin.last _), g.prop (Fin.last t).castSucc (Fin.last (t + 1)) (by simp)⟩⟩
  invFun p := ⟨Fin.snoc p.1.val p.2.val, by
    intro i j h
    have hi : i.val < t + 1 := by have := j.isLt; omega
    obtain ⟨i', rfl⟩ : ∃ i' : Fin (t + 1), i = Fin.castSucc i' := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    rw [Fin.snoc_castSucc]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rw [Fin.snoc_castSucc]
      exact p.1.prop _ _ (by simpa using h)
    · rw [Fin.snoc_last]
      have : i' = Fin.last t := Fin.ext (by simp only [Fin.val_last, Fin.coe_castSucc] at h ⊢; omega)
      subst this
      exact p.2.prop⟩
  left_inv g := by
    apply Subtype.ext
    exact Fin.snoc_init_self g.val
  right_inv p := by
    rcases p with ⟨⟨f, hf⟩, ⟨x, hx⟩⟩
    simp only [Fin.init_snoc, Fin.snoc_last, Sigma.mk.injEq, true_and]
    rw [Subtype.heq_iff_coe_eq]
    intro y
    simp [Fin.init_snoc]

lemma card_placement (t m : ℕ) : Nat.card (Placement t m) = placementCount t m := by
  rw [Nat.card_eq_fintype_card]
  induction t with
  | zero =>
    unfold placementCount
    simp only [pow_zero, mul_one]
    have : Fintype.card (Placement 0 m) = Fintype.card (Fin 1 → Fin m) := by
      apply Fintype.card_congr
      exact
        { toFun := fun f => f.val
          invFun := fun g => ⟨g, fun i j h => by have := j.isLt; have := i.isLt; omega⟩
          left_inv := fun f => rfl
          right_inv := fun g => rfl }
    rw [this]; simp
  | succ t ih =>
    rw [Fintype.card_congr (splitEquiv t m), Fintype.card_sigma]
    have : ∀ f : Placement t m, Fintype.card {x : Fin m // f.val (Fin.last t) ≠ x} = m - 1 := by
      intro f
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq']
      simp
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih, placementCount]
    ring

/-! ## Profiles and weighted sums -/

lemma weightedSum_eq {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (f : Placement t m) :
    weightedSum ℓ a f = ∑ j, a j * profile ℓ f j := by
  unfold weightedSum profile
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f.val i)]
  · simp [mul_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma profile_inj_of_ruler {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (h : IsRuler (t := t) ℓ a) :
    Function.Injective (profile (t := t) (m := m) ℓ) := by
  intro f g hfg
  apply h.2
  rw [weightedSum_eq, weightedSum_eq, hfg]

/-- Push a placement with m marks into q ≥ m marks. -/
def embed {t m q : ℕ} (hmq : m ≤ q) (f : Placement t m) : Placement t q :=
  ⟨fun i => Fin.castLE hmq (f.val i), fun i j h e => f.prop i j h (Fin.castLE_injective hmq e)⟩

lemma embed_injective {t m q : ℕ} (hmq : m ≤ q) :
    Function.Injective (embed (t := t) hmq) := by
  intro f g h
  apply Subtype.ext
  funext i
  have := congrArg (fun p : Placement t q => p.val i) h
  exact Fin.castLE_injective hmq this

lemma ruler_restrict {t m q : ℕ} (ℓ : ℕ) (hmq : m ≤ q) (a : Fin q → ℤ)
    (h : IsRuler (t := t) ℓ a) : IsRuler (t := t) ℓ (a ∘ Fin.castLE hmq) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    exact h.1 (show Fin.castLE hmq x ≤ Fin.castLE hmq y from hxy)
  · intro f g hfg
    apply embed_injective hmq
    apply h.2
    exact hfg

lemma abs_profile_le {t m : ℕ} (ℓ : ℕ) (f : Placement t m) (j : Fin m) :
    |profile ℓ f j| ≤ ∑ i : Fin (t + 1), |weight t ℓ i| := by
  unfold profile
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp

lemma digits_zero (B : ℤ) : ∀ (m : ℕ) (D : Fin m → ℤ), (∀ j, |D j| < B) →
    ∑ j : Fin m, B ^ (j : ℕ) * D j = 0 → ∀ j, D j = 0 := by
  intro m
  induction m with
  | zero => intro D _ _ j; exact j.elim0
  | succ m ih =>
    intro D hD hs
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at hs
    have hrest : ∑ x : Fin m, B ^ (x : ℕ) * B * D x.succ = B * ∑ x : Fin m, B ^ (x : ℕ) * D x.succ := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hrest] at hs
    have hd0 : D 0 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd _ (hD 0)
      exact ⟨-(∑ x : Fin m, B ^ (x : ℕ) * D x.succ), by linarith⟩
    have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) (hD 0)
    have hs' : ∑ x : Fin m, B ^ (x : ℕ) * D x.succ = 0 := by
      rw [hd0, zero_add] at hs
      rcases mul_eq_zero.mp hs with h | h
      · exact absurd h hB.ne'
      · exact h
    have := ih (fun x => D x.succ) (fun x => hD _) hs'
    intro j
    refine Fin.cases hd0 (fun x => this x) j

/-- The separating ruler with marks B^j - 1. -/
def sepRuler (t ℓ m : ℕ) : Fin m → ℕ := fun j => separatingBase t ℓ ^ (j : ℕ) - 1

lemma sepBase_pos (t ℓ : ℕ) : 1 ≤ separatingBase t ℓ := by unfold separatingBase; omega

lemma sepRuler_cast (t ℓ m : ℕ) (j : Fin m) :
    ((sepRuler t ℓ m j : ℕ) : ℤ) = (separatingBase t ℓ : ℤ) ^ (j : ℕ) - 1 := by
  unfold sepRuler
  have : 1 ≤ separatingBase t ℓ ^ (j : ℕ) := Nat.one_le_pow _ _ (sepBase_pos t ℓ)
  push_cast [Nat.cast_sub this]
  ring

lemma sepRuler_isRuler (t ℓ m : ℕ) (hinj : Function.Injective (profile (t := t) (m := m) ℓ)) :
    IsRuler (t := t) ℓ (fun j => ((sepRuler t ℓ m j : ℕ) : ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    simp only [sepRuler_cast]
    have : (1 : ℤ) ≤ separatingBase t ℓ := by exact_mod_cast sepBase_pos t ℓ
    have := pow_le_pow_right₀ this (show (x : ℕ) ≤ y from hxy)
    linarith
  · intro f g hfg
    apply hinj
    rw [weightedSum_eq, weightedSum_eq] at hfg
    simp only [sepRuler_cast, sub_mul, one_mul, Finset.sum_sub_distrib] at hfg
    have htot : ∀ p : Placement t m, ∑ j, profile ℓ p j = ∑ i : Fin (t + 1), weight t ℓ i := by
      intro p
      have := weightedSum_eq ℓ (fun _ => (1 : ℤ)) p
      simp only [one_mul] at this
      rw [← this]; unfold weightedSum; simp
    rw [htot f, htot g] at hfg
    have hsum : ∑ j : Fin m, (separatingBase t ℓ : ℤ) ^ (j : ℕ) * (profile ℓ f j - profile ℓ g j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]; linarith
    have hM : ((separatingBase t ℓ : ℕ) : ℤ) = 2 * ∑ i : Fin (t + 1), |weight t ℓ i| + 2 := by
      unfold separatingBase; push_cast; simp
    have := digits_zero _ m _ (fun j => by
      rw [hM]
      have h1 := abs_profile_le ℓ f j
      have h2 := abs_profile_le ℓ g j
      have := abs_sub (profile ℓ f j) (profile ℓ g j)
      linarith) hsum
    funext j
    linarith [this j]

lemma hasRuler_sep (t ℓ m : ℕ) (hm : 0 < m)
    (hinj : Function.Injective (profile (t := t) (m := m) ℓ)) :
    HasRulerInSpan t ℓ m (separatingBase t ℓ ^ (m - 1) - 1) := by
  have hB := sepBase_pos t ℓ
  have hpos : 1 ≤ separatingBase t ℓ ^ (m - 1) := Nat.one_le_pow _ _ hB
  refine ⟨fun j => ⟨sepRuler t ℓ m j, ?_⟩, ?_⟩
  · unfold sepRuler
    have : separatingBase t ℓ ^ (j : ℕ) ≤ separatingBase t ℓ ^ (m - 1) :=
      Nat.pow_le_pow_right hB (by omega)
    omega
  · exact sepRuler_isRuler t ℓ m hinj

lemma hasRuler_restrict (t ℓ : ℕ) {m q s : ℕ} (hmq : m ≤ q) (h : HasRulerInSpan t ℓ q s) :
    HasRulerInSpan t ℓ m s := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a ∘ Fin.castLE hmq, ruler_restrict ℓ hmq _ ha⟩

end OMA.P_mo_334883

open OMA.S_mo_334883 OMA.P_mo_334883 in
theorem OMA.solution : type_of% @OMA.S_mo_334883.main := by
  intro t ℓ d _hℓ
  refine ⟨card_placement t, ?_⟩
  have hex : ∃ m, 0 < m ∧ d ≤ placementCount t m := by
    refine ⟨d + 2, by omega, ?_⟩
    unfold placementCount
    have : 1 ≤ (d + 2 - 1) ^ t := Nat.one_le_pow _ _ (by omega)
    nlinarith
  classical
  let m := Nat.find hex
  have hm : 0 < m ∧ d ≤ placementCount t m := Nat.find_spec hex
  have hmin : ∀ q, 0 < q → d ≤ placementCount t q → m ≤ q :=
    fun q hq hd => Nat.find_min' hex ⟨hq, hd⟩
  refine ⟨m, ⟨hm.1, hm.2, hmin⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨q, a, hq, hd, ha⟩
      have hmq := hmin q hq hd
      exact profile_inj_of_ruler ℓ _ (ruler_restrict ℓ hmq a ha)
    · intro hinj
      exact ⟨m, _, hm.1, hm.2, sepRuler_isRuler t ℓ m hinj⟩
  · intro hinj
    have hex2 : ∃ s, HasRulerInSpan t ℓ m s := ⟨_, hasRuler_sep t ℓ m hm.1 hinj⟩
    refine ⟨Nat.find hex2, Nat.find_min' hex2 (hasRuler_sep t ℓ m hm.1 hinj),
      Nat.find_spec hex2, ?_⟩
    intro q s' hq hd hs'
    exact Nat.find_min' hex2 (hasRuler_restrict t ℓ (hmin q hq hd) hs')
