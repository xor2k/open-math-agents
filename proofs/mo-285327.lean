import OMAStatements.S_mo_285327

open OMA.S_mo_285327
open scoped BigOperators

private lemma root_smul_le {V A T : Type*} [Fintype V] [AddCommGroup A]
    (ρ : RootActions V A T) (a : A) (k : ℤ) :
    distinctRootActions ρ (k • a) ≤ distinctRootActions ρ a := by
  let f : Set.range (fun v => ρ v a) → Set.range (fun v => ρ v (k • a)) :=
    fun x => ⟨k • x.val, by
      obtain ⟨v, hv⟩ := x.property
      exact ⟨v, (map_zsmul (ρ v) k a).trans (congrArg (fun y => k • y) hv)⟩⟩
  apply Nat.card_le_card_of_surjective f
  rintro ⟨_, v, rfl⟩
  exact ⟨⟨ρ v a, ⟨v, rfl⟩⟩, Subtype.ext (map_zsmul (ρ v) k a).symm⟩

private lemma root_label {V A T : Type*} [AddCommGroup A]
    (ρ : RootActions V A T) (t₀ : T) (label : V → A ≃ T)
    (hlabel : ∀ v a, (Additive.toMul (ρ v a)) t₀ = label v a)
    (u v : V) (a : A) : (ρ u a = ρ v a ↔
      ∀ x : A, (label u).symm (label v (x + a)) = (label u).symm (label v x) + a) := by
  have act (w : V) (x : A) :
      Additive.toMul (ρ w a) (label w x) = label w (x + a) := by
    rw [← hlabel w x, ← hlabel, add_comm x a, map_add]
    rfl
  have act' (x : A) :
      Additive.toMul (ρ u a) (label v x) =
        label u ((label u).symm (label v x) + a) := by
    simpa only [Equiv.apply_symm_apply] using act u ((label u).symm (label v x))
  constructor
  · intro h x
    apply (label u).injective
    rw [Equiv.apply_symm_apply, ← act v, ← act', h]
  · intro h
    change Additive.toMul (ρ u a) = Additive.toMul (ρ v a)
    ext t
    obtain ⟨x, rfl⟩ := (label v).surjective t
    rw [act', act v, ← h, Equiv.apply_symm_apply]

private lemma bundle_card {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (k : ℤ) :
    Nat.card (Set.range (edgeBundleAction σ τ k)) =
      if σ ^ k = τ ^ (-k) then 1 else 2 := by
  classical
  have hr : Set.range (edgeBundleAction σ τ k) = {σ ^ k, τ ^ (-k)} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [edgeBundleAction]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [edgeBundleAction]⟩
      · exact ⟨1, by simp [edgeBundleAction]⟩
  rw [hr]
  split_ifs with h
  · simp [h]
  · have he : ({σ ^ k, τ ^ (-k)} : Set (Equiv.Perm (Fin m))) =
          ↑({σ ^ k, τ ^ (-k)} : Finset (Equiv.Perm (Fin m))) := by simp
    rw [he]
    change Nat.card ↥({σ ^ k, τ ^ (-k)} : Finset (Equiv.Perm (Fin m))) = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_pair h]

private lemma bundle_period {m : ℕ} (σ τ : Equiv.Perm (Fin m))
    (hm : 0 < m) (hs : orderOf σ = m) (ht : orderOf τ = m) :
    ∃ d : ℕ, 0 < d ∧ d ∣ m ∧ ∀ k : ℤ, σ ^ k = τ ^ (-k) ↔ (d : ℤ) ∣ k := by
  let H : AddSubgroup ℤ :=
    { carrier := {k | σ ^ k = τ ^ (-k)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change σ ^ x = τ ^ (-x) at hx
        change σ ^ y = τ ^ (-y) at hy
        change σ ^ (x + y) = τ ^ (-(x + y))
        rw [neg_add, zpow_add, zpow_add, hx, hy]
      neg_mem' := by
        intro x hx
        change σ ^ x = τ ^ (-x) at hx
        change σ ^ (-x) = τ ^ (-(-x))
        simp only [zpow_neg] at *
        exact congrArg Inv.inv hx }
  have hmH : (m : ℤ) ∈ H := by
    change σ ^ (m : ℤ) = τ ^ (-(m : ℤ))
    have hσ : σ ^ m = 1 := by simpa only [hs] using pow_orderOf_eq_one σ
    have hτ : τ ^ m = 1 := by simpa only [ht] using pow_orderOf_eq_one τ
    rw [zpow_neg, zpow_natCast, zpow_natCast, hσ, hτ, inv_one]
  let P (n : ℕ) := 0 < n ∧ (n : ℤ) ∈ H
  have hex : ∃ n, P n := ⟨m, hm, hmH⟩
  classical
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  have hdiv (k : ℤ) : k ∈ H ↔ (d : ℤ) ∣ k := by
    constructor
    · intro hk
      have hrem : k % (d : ℤ) ∈ H := by
        have he : k % (d : ℤ) = k - (k / (d : ℤ)) • (d : ℤ) := by
          rw [Int.emod_def, zsmul_eq_mul, Int.cast_id, mul_comm]
        rw [he]
        exact H.sub_mem hk (H.zsmul_mem hd.2 (k / (d : ℤ)))
      have hd' : (0 : ℤ) < d := by exact_mod_cast hd.1
      have hn := Int.emod_nonneg k (ne_of_gt hd')
      have hl := Int.emod_lt_of_pos k hd'
      have hz : k % (d : ℤ) = 0 := by
        by_contra hne
        let n := (k % (d : ℤ)).toNat
        have hcast : (n : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hn
        have hnP : P n := ⟨by omega, by rwa [hcast]⟩
        have hmin : d ≤ n := Nat.find_min' hex hnP
        omega
      exact Int.dvd_of_emod_eq_zero hz
    · rintro ⟨j, rfl⟩
      have he : (d : ℤ) * j = j • (d : ℤ) := by rw [zsmul_eq_mul, Int.cast_id, mul_comm]
      rw [he]
      exact H.zsmul_mem hd.2 j
  exact ⟨d, hd.1, by exact_mod_cast (hdiv m).mp hmH, hdiv⟩

private lemma bundle_same {m : ℕ} (σ : Equiv.Perm (Fin m)) (hs : orderOf σ = m) (k : ℤ) :
    Nat.card (Set.range (edgeBundleAction σ σ k)) =
      if (m : ℤ) ∣ 2 * k then 1 else 2 := by
  rw [bundle_card]
  have h : σ ^ k = σ ^ (-k) ↔ (m : ℤ) ∣ 2 * k := by
    have hd : (↑(orderOf σ) : ℤ) = m := congrArg (fun n : ℕ => (n : ℤ)) hs
    rw [← hd, orderOf_dvd_iff_zpow_eq_one]
    rw [show (2 : ℤ) * k = k - (-k) by ring, zpow_sub, ← div_eq_mul_inv, div_eq_one]
  rw [if_congr h rfl rfl]

open Classical in
private lemma count_indicator {A : Type*} [Fintype A] (P : A → Prop) :
    (Nat.card {a // P a} : ℤ) = ∑ a : A, if P a then (1 : ℤ) else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  let e : {a // P a} ≃ ↥(Finset.univ.filter P) :=
    { toFun := fun a => ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩
      invFun := fun a => ⟨a.val, (Finset.mem_filter.mp a.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

open Classical in
private lemma alternating_indicator {B : Type*} (s : Finset B) (P : B → Prop) :
    (∑ J ∈ s.powerset, (-1 : ℤ) ^ J.card * (if ∀ j ∈ J, P j then 1 else 0)) =
      if ∀ j ∈ s, ¬ P j then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.sum_powerset_insert hb]
    have hc (J : Finset B) (hJ : J ∈ s.powerset) :
        (insert b J).card = J.card + 1 :=
      Finset.card_insert_of_notMem (fun h => hb ((Finset.mem_powerset.mp hJ) h))
    simp only [Finset.forall_mem_insert]
    by_cases h : P b
    · simp only [h, true_and, not_true_eq_false, false_and, if_false]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro J hJ
      rw [hc J hJ, pow_succ]
      ring
    · simp only [h, not_false_eq_true, true_and, false_and, if_false, mul_zero,
        Finset.sum_const_zero, add_zero]
      exact ih

private lemma exact_count {V A T : Type*} [Fintype V] [AddCommGroup A] [Finite A]
    (ρ : RootActions V A T) (r : Setoid V) :
    exactPatternCount ρ r =
      (Nat.card {a : A // ∀ u v, r.r u v ↔ ρ u a = ρ v a} : ℤ) := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let s := (Finset.univ : Finset (V × V)).filter (fun p => ¬ r.r p.1 p.2)
  let W (a : A) := ∀ u v, r.r u v → ρ u a = ρ v a
  let P (a : A) (p : V × V) := ρ p.1 a = ρ p.2 a
  change (∑ J ∈ s.powerset, (-1 : ℤ) ^ J.card *
    (Nat.card {a : A // W a ∧ ∀ p ∈ J, P a p} : ℤ)) = _
  simp only [count_indicator, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hiff : (∀ u v, r.r u v ↔ ρ u a = ρ v a) ↔ W a ∧ ∀ p ∈ s, ¬ P a p := by
    simp only [s, P, W, Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]
    constructor
    · intro h
      exact ⟨fun u v => (h u v).mp, fun u v hn he => hn ((h u v).mpr he)⟩
    · rintro ⟨h, hn⟩ u v
      exact ⟨h u v, fun he => by_contra (fun hn' => hn u v hn' he)⟩
  rw [hiff]
  by_cases hw : W a
  · simp only [hw, true_and]
    refine Eq.trans ?_ (Eq.trans (alternating_indicator s (P a)) ?_)
    · apply Finset.sum_congr rfl
      intro J _
      congr 1
      exact congrArg (fun dec => @ite ℤ (∀ p ∈ J, P a p) dec 1 0) (Subsingleton.elim _ _)
    · exact congrArg (fun dec => @ite ℤ (∀ p ∈ s, ¬ P a p) dec 1 0) (Subsingleton.elim _ _)
  · simp [hw]

theorem OMA.solution : type_of% @OMA.S_mo_285327.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V A T _ _ _ ρ
    refine ⟨root_smul_le ρ, ?_, root_label ρ, exact_count ρ⟩
    intro a b h
    have ha : a ∈ AddSubgroup.zmultiples b := by
      rw [← h]
      exact ⟨1, one_zsmul _⟩
    have hb : b ∈ AddSubgroup.zmultiples a := by
      rw [h]
      exact ⟨1, one_zsmul _⟩
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact le_antisymm (hi ▸ root_smul_le ρ b i) (hj ▸ root_smul_le ρ a j)
  · intro m σ τ hm hs ht
    obtain ⟨d, hd, hdm, h⟩ := bundle_period σ τ hm hs ht
    refine ⟨d, hd, hdm, fun k => ?_⟩
    rw [bundle_card, if_congr (h k) rfl rfl]
  · intro m σ _ hs k
    exact bundle_same σ hs k
