import OMAStatements.S_mo_492771

open OMA.S_mo_492771

private lemma sum_two_ite {α : Type*} [Fintype α] [DecidableEq α] {β : Type*} [AddCommMonoid β]
    (a b : α) (hab : a ≠ b) (va vb : β) :
    ∑ x : α, (if x = a then va else if x = b then vb else 0) = va + vb := by
  have heq : (fun x : α => if x = a then va else if x = b then vb else 0) =
      fun x : α => (if x = a then va else 0) + (if x = b then vb else 0) := by
    funext x
    by_cases ha : x = a
    · subst ha; simp [hab]
    · by_cases hb : x = b
      · subst hb; simp [hab.symm]
      · simp [ha, hb]
  rw [heq, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

private lemma eulerChar_bumpPair {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) (h : HandleVec n) :
    eulerChar (bumpPair k hk h) = eulerChar h := by
  simp only [eulerChar, bumpPair]
  let i₀ : Fin (n + 1) := ⟨k, by omega⟩
  let i₁ : Fin (n + 1) := ⟨k + 1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro heq
    have hv : i₀.val = i₁.val := congrArg Fin.val heq
    dsimp [i₀, i₁] at hv
    omega
  have hdiff :
      ∑ i : Fin (n + 1),
        ((-1 : ℤ) ^ i.val * ((if i.val = k ∨ i.val = k + 1 then h i + 1 else h i : ℕ) : ℤ) -
          (-1 : ℤ) ^ i.val * (h i : ℤ)) = 0 := by
    have hterm : ∀ i : Fin (n + 1),
        (-1 : ℤ) ^ i.val * ((if i.val = k ∨ i.val = k + 1 then h i + 1 else h i : ℕ) : ℤ) -
          (-1 : ℤ) ^ i.val * (h i : ℤ) =
        if i = i₀ then (-1 : ℤ) ^ k else if i = i₁ then (-1 : ℤ) ^ (k + 1) else 0 := by
      intro i
      by_cases h0 : i = i₀
      · subst h0; simp [i₀, i₁]; ring
      · by_cases h1 : i = i₁
        · subst h1; simp [i₀, i₁, hne.symm]; ring
        · have hv0 : i.val ≠ k := fun hv => h0 (Fin.ext hv)
          have hv1 : i.val ≠ k + 1 := fun hv => h1 (Fin.ext hv)
          simp [hv0, hv1, h0, h1]
    simp_rw [hterm]
    rw [sum_two_ite i₀ i₁ hne ((-1 : ℤ) ^ k) ((-1 : ℤ) ^ (k + 1))]
    ring
  rw [Finset.sum_sub_distrib] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma cerf_symm {n : ℕ} {h₁ h₂ : HandleVec n}
    (hr : Relation.ReflTransGen CerfStep h₁ h₂) :
    Relation.ReflTransGen CerfStep h₂ h₁ := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    apply Relation.ReflTransGen.head ?_ ih
    exact CerfStep.rec (fun h k hk => CerfStep.cancel h k hk)
      (fun h k hk => CerfStep.create h k hk)
      (fun h => CerfStep.slide h) hstep

private def normalForm (n : ℕ) (h : HandleVec n) : HandleVec n :=
  fun i =>
    if i.val = 0 then (eulerChar h).toNat
    else if i.val = 1 then (-eulerChar h).toNat
    else 0

private lemma cerf_bump_add {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) (d : ℕ) (h : HandleVec n) :
    Relation.ReflTransGen CerfStep h
      (fun i => if i.val = k ∨ i.val = k + 1 then h i + d else h i) := by
  induction d with
  | zero =>
    have heq : (fun i : Fin (n + 1) => if i.val = k ∨ i.val = k + 1 then h i + 0 else h i) = h := by
      funext i; simp
    rw [heq]
  | succ d ih =>
    refine ih.tail ?_
    have heq : (fun i : Fin (n + 1) => if i.val = k ∨ i.val = k + 1 then h i + (d + 1) else h i) =
        bumpPair k hk (fun i => if i.val = k ∨ i.val = k + 1 then h i + d else h i) := by
      funext i
      by_cases hi : i.val = k ∨ i.val = k + 1 <;> simp [bumpPair, hi, Nat.add_assoc]
    rw [heq]
    exact CerfStep.create _ k hk

private lemma cerf_euler_eq {n : ℕ} {a b : HandleVec n}
    (hr : Relation.ReflTransGen CerfStep a b) : eulerChar a = eulerChar b := by
  induction hr with
  | refl => rfl
  | tail _ hs ih =>
    exact ih.trans (CerfStep.rec (fun h k hk => (eulerChar_bumpPair k hk h).symm)
      (fun h k hk => eulerChar_bumpPair k hk h)
      (fun _ => rfl) hs)

private lemma cerf_push_down {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∀ h' : HandleVec n,
      (∀ i : Fin (n + 1), m < i.val → h' i = 0) →
      Relation.ReflTransGen CerfStep h' (normalForm n h') := by
  induction m with
  | zero =>
    intro h' hz
    have hchi : eulerChar h' = (h' ⟨0, by omega⟩ : ℤ) := by
      simp only [eulerChar]
      rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
      · simp
      · intro i _ hi
        have : 0 < i.val := Nat.pos_of_ne_zero (fun hv => hi (Fin.ext hv))
        simp [hz i this]
    have heq : h' = normalForm n h' := by
      funext i
      simp only [normalForm, hchi]
      by_cases hi0 : i.val = 0
      · simp only [hi0, if_true]
        have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this]; simp
      · by_cases hi1 : i.val = 1
        · simp only [hi0, hi1, if_false, if_true]
          have : 0 < i.val := by omega
          rw [hz i this]; simp
        · simp only [hi0, hi1, if_false]
          have : 0 < i.val := by omega
          exact hz i this
    rw [← heq]
  | succ m ih =>
    intro h' hz
    by_cases hm0 : m = 0
    · subst hm0
      let a := h' ⟨0, by omega⟩
      let b := h' ⟨1, by omega⟩
      let c := min a b
      let h'' : HandleVec n := fun i =>
        if i.val = 0 then a - c else if i.val = 1 then b - c else 0
      have hred : Relation.ReflTransGen CerfStep h' h'' := by
        apply cerf_symm
        have hb := cerf_bump_add 0 (by omega) c h''
        have heq : (fun i : Fin (n + 1) => if i.val = 0 ∨ i.val = 1 then h'' i + c else h'' i) = h' := by
          funext i
          by_cases h0 : i.val = 0
          · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
            simp only [h0, true_or, if_true, h'', hi, a, c]
            exact Nat.sub_add_cancel (Nat.min_le_left _ _)
          · by_cases h1 : i.val = 1
            · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
              simp only [h0, h1, or_true, if_true, h'', if_false, hi, b, c]
              exact Nat.sub_add_cancel (Nat.min_le_right _ _)
            · simp only [h0, h1, or_self, if_false, h'']
              exact (hz i (by omega)).symm
        rwa [heq] at hb
      have hchi : eulerChar h' = (a : ℤ) - (b : ℤ) := by
        simp only [eulerChar]
        let i0 : Fin (n + 1) := ⟨0, by omega⟩
        let i1 : Fin (n + 1) := ⟨1, by omega⟩
        have hne : i0 ≠ i1 := by
          intro he
          have hv : i0.val = i1.val := congrArg Fin.val he
          dsimp [i0, i1] at hv
          omega
        calc ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val * (h' k : ℤ)
            = ∑ k : Fin (n + 1), (if k = i0 then (h' i0 : ℤ)
                else if k = i1 then -(h' i1 : ℤ) else 0) := by
              apply Finset.sum_congr rfl
              intro k _
              by_cases hk0 : k = i0
              · subst hk0; simp [i0]
              · by_cases hk1 : k = i1
                · subst hk1; simp [i1, hne.symm]
                · have h0 : k.val ≠ 0 := fun hv => hk0 (Fin.ext hv)
                  have h1 : k.val ≠ 1 := fun hv => hk1 (Fin.ext hv)
                  simp [hk0, hk1, hz k (by omega)]
          _ = (h' i0 : ℤ) + -(h' i1 : ℤ) := sum_two_ite i0 i1 hne _ _
          _ = (a : ℤ) - (b : ℤ) := by rfl
      have hnf : h'' = normalForm n h' := by
        funext i
        simp only [normalForm, hchi, h'']
        by_cases h0 : i.val = 0
        · simp only [h0, if_true, c]; by_cases hab : a ≤ b <;> simp [Nat.min_eq_left, Nat.min_eq_right, hab] <;> omega
        · by_cases h1 : i.val = 1
          · simp only [h0, h1, if_false, if_true, c]; by_cases hab : a ≤ b <;> simp [Nat.min_eq_left, Nat.min_eq_right, hab] <;> omega
          · simp only [h0, h1, if_false]
      rwa [hnf] at hred
    · by_cases hmn : m + 1 ≤ n
      · let d := h' ⟨m + 1, by omega⟩
        let h_mid : HandleVec n := fun i =>
          if i.val = m - 1 ∨ i.val = m then h' i + d else h' i
        let h_done : HandleVec n := fun i =>
          if i.val = m - 1 then h' i + d else if i.val = m + 1 then 0 else h' i
        have s1 : Relation.ReflTransGen CerfStep h' h_mid := by
          have hb := cerf_bump_add (m - 1) (show (m - 1) + 1 ≤ n by omega) d h'
          have hm1 : m - 1 + 1 = m := by omega
          simpa only [hm1, h_mid] using hb
        have s2 : Relation.ReflTransGen CerfStep h_mid h_done := by
          apply cerf_symm
          have hb := cerf_bump_add m hmn d h_done
          have heq : (fun i : Fin (n + 1) =>
              if i.val = m ∨ i.val = m + 1 then h_done i + d else h_done i) = h_mid := by
            funext i
            by_cases h1 : i.val = m + 1
            · have hi : i = ⟨m + 1, by omega⟩ := Fin.ext h1
              simp only [or_true, if_true, h_done, h_mid,
                show ¬(m + 1 = m - 1) by omega, show ¬(m + 1 = m) by omega, if_false, or_self,
                zero_add, hi, d]
            · by_cases h0 : i.val = m
              · simp only [h0, true_or, if_true, h_done, h_mid,
                  show ¬(m = m - 1) by omega, show ¬(m = m + 1) by omega, if_false, or_true]
              · by_cases hm1 : i.val = m - 1
                · simp only [hm1, show ¬(m - 1 = m) by omega, show ¬(m - 1 = m + 1) by omega,
                    or_self, if_false, h_done, h_mid, true_or, if_true]
                · simp [h1, h0, hm1, h_done, h_mid]
          rwa [heq] at hb
        have hz_done : ∀ i : Fin (n + 1), m < i.val → h_done i = 0 := by
          intro i hi
          by_cases h1 : i.val = m + 1
          · simp [h_done, h1, show ¬(m + 1 = m - 1) by omega]
          · simp only [h_done, show i.val ≠ m - 1 by omega, show i.val ≠ m + 1 by omega, if_false]
            exact hz i (by omega)
        have s3 : Relation.ReflTransGen CerfStep h_done (normalForm n h_done) :=
          ih h_done hz_done
        have hchi_eq : eulerChar h_done = eulerChar h' :=
          (cerf_euler_eq (s1.trans s2)).symm
        have hnf_eq : normalForm n h_done = normalForm n h' := by
          funext i; simp [normalForm, hchi_eq]
        exact (s1.trans s2).trans (hnf_eq ▸ s3)
      · exact ih h' (fun i hi => hz i (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_492771.main := by
  constructor
  · intro n hn h₁ h₂
    constructor
    · exact cerf_euler_eq
    · intro hchi
      have s1 : Relation.ReflTransGen CerfStep h₁ (normalForm n h₁) :=
        cerf_push_down hn n h₁ (fun i hi => by omega)
      have s2 : Relation.ReflTransGen CerfStep h₂ (normalForm n h₂) :=
        cerf_push_down hn n h₂ (fun i hi => by omega)
      have hnf : normalForm n h₁ = normalForm n h₂ := by
        funext i; simp [normalForm, hchi]
      rw [hnf] at s1
      exact s1.trans (cerf_symm s2)
  · intro a b c d₁ d₂ hcomp i j hij r
    dsimp only
    let S := transvection i j hij r
    let d₁' := S.toLinearMap.comp d₁
    let d₂' := d₂.comp S.symm.toLinearMap
    refine ⟨?_, ?_⟩
    · apply LinearMap.ext
      intro x
      simp only [d₁', d₂', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, LinearMap.zero_apply]
      exact congrArg (fun f => f x) hcomp
    · let K₁ := LinearMap.ker d₂
      let K₂ := LinearMap.ker d₂'
      let B₁ := (LinearMap.range d₁).comap K₁.subtype
      let B₂ := (LinearMap.range d₁').comap K₂.subtype
      let eK : K₁ ≃ₗ[ℤ] K₂ :=
        { toFun := fun x => ⟨S x.1, by
            simp only [K₂, d₂', LinearMap.mem_ker, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
            exact x.2⟩
          invFun := fun y => ⟨S.symm y.1, by
            simp only [K₁, LinearMap.mem_ker]
            exact y.2⟩
          left_inv := fun x => Subtype.ext (S.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (S.apply_symm_apply y.1)
          map_add' := fun x y => Subtype.ext (S.map_add x.1 y.1)
          map_smul' := fun s x => Subtype.ext (S.map_smul s x.1) }
      have hmap : B₁.map eK.toLinearMap = B₂ := by
        ext ⟨y, hy⟩
        simp only [Submodule.mem_map, B₁, B₂, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_range, eK]
        constructor
        · rintro ⟨⟨x, hx⟩, ⟨u, hu⟩, hxy⟩
          have hy_eq : S x = y := congrArg Subtype.val hxy
          exact ⟨u, by simp only [d₁', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hu, hy_eq]⟩
        · rintro ⟨u, hu⟩
          refine ⟨⟨S.symm y, hy⟩, ⟨u, ?_⟩, Subtype.ext (S.apply_symm_apply y)⟩
          apply S.injective
          simpa [d₁'] using hu
      exact ⟨Submodule.Quotient.equiv B₁ B₂ eK hmap⟩
