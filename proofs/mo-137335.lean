import OMAStatements.S_mo_137335

open OMA.S_mo_137335

namespace OMA.P_mo_137335

open Classical

section Helpers

lemma returnTime_pos {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (S : Finset α) (x : S) :
    0 < CombMap.returnTime p S x := by
  unfold CombMap.returnTime
  exact (Nat.find_spec (p := fun k => 0 < k ∧ k ≤ Fintype.card α ∧ p^[k] x.val ∈ S) _).1

lemma returnTime_mem {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (S : Finset α) (x : S) :
    p^[CombMap.returnTime p S x] x.val ∈ S := by
  unfold CombMap.returnTime
  exact (Nat.find_spec (p := fun k => 0 < k ∧ k ≤ Fintype.card α ∧ p^[k] x.val ∈ S) _).2.2

lemma returnTime_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (S : Finset α) (x : S)
    (hcard : 2 ≤ Fintype.card α) (hp1 : p x.val ∉ S) (hp2 : p^[2] x.val ∈ S) :
    CombMap.returnTime p S x = 2 := by
  have hle : CombMap.returnTime p S x ≤ 2 := by
    unfold CombMap.returnTime
    exact Nat.find_min' _ ⟨by omega, hcard, hp2⟩
  have hpos : 0 < CombMap.returnTime p S x := returnTime_pos p S x
  have hne1 : CombMap.returnTime p S x ≠ 1 := by
    intro h1
    have hmem := returnTime_mem p S x
    rw [h1, Function.iterate_one] at hmem
    exact hp1 hmem
  omega

lemma returnTime_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (S : Finset α) (x : S) :
    CombMap.returnTime p S x ≤ Fintype.card α := by
  unfold CombMap.returnTime
  exact (Nat.find_spec (p := fun k => 0 < k ∧ k ≤ Fintype.card α ∧ p^[k] x.val ∈ S) _).2.1

lemma firstReturn_univ {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (x : (Finset.univ : Finset α)) :
    (CombMap.firstReturn p Finset.univ x).val = p x.val := by
  have hcard : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x.val⟩
  have hrt : CombMap.returnTime p Finset.univ x = 1 := by
    apply le_antisymm
    · unfold CombMap.returnTime
      exact Nat.find_min' _ ⟨Nat.one_pos, hcard, Finset.mem_univ _⟩
    · exact returnTime_pos p Finset.univ x
  change p^[CombMap.returnTime p Finset.univ x] x.val = p x.val
  rw [hrt, Function.iterate_one]

lemma two_mul_subEdgeCount {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (S : Finset D) (hS : M.IsEdgeClosed S) :
    2 * M.subEdgeCount S = S.card := by
  have heven : ∀ n : ℕ, ∀ T : Finset D, T.card = n → M.IsEdgeClosed T → T.card % 2 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hT
      rcases T.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
      · simp
      · have had : M.α d ∈ T := (hT d).mp hd
        have hne : M.α d ≠ d := M.α_ne d
        let T' := (T.erase d).erase (M.α d)
        have had_erase : M.α d ∈ T.erase d := Finset.mem_erase.mpr ⟨hne, had⟩
        have hcard1 : (T.erase d).card + 1 = T.card := Finset.card_erase_add_one hd
        have hcard2 : T'.card + 1 = (T.erase d).card := Finset.card_erase_add_one had_erase
        have hT'_lt : T'.card < n := by omega
        have hT'_closed : M.IsEdgeClosed T' := by
          intro x
          simp only [T', Finset.mem_erase]
          constructor
          · rintro ⟨hx1, hx2, hx3⟩
            refine ⟨fun h => hx2 (M.α.injective h),
                    fun h => hx1 (by rw [← h, M.α_inv]),
                    (hT x).mp hx3⟩
          · rintro ⟨hx1, hx2, hx3⟩
            refine ⟨fun h => hx2 (by rw [h, M.α_inv]),
                    fun h => hx1 (congrArg M.α h),
                    (hT x).mpr hx3⟩
        have hmod := ih T'.card hT'_lt T' rfl hT'_closed
        omega
  have h := heven S.card S rfl hS
  unfold CombMap.subEdgeCount
  omega

lemma numOrbits_eq_zero_of_isEmpty {α : Type*} [Fintype α] [IsEmpty α] (p : Equiv.Perm α) :
    numOrbits p = 0 := by
  unfold numOrbits
  have : IsEmpty (Quotient (MulAction.orbitRel (Subgroup.zpowers p) α)) :=
    ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
  exact Fintype.card_eq_zero

lemma numComponents_eq_zero_of_isEmpty {α : Type*} [Fintype α] [IsEmpty α] (r : α → α → Prop) :
    numComponents r = 0 := by
  unfold numComponents
  have : IsEmpty (Quotient (Relation.EqvGen.setoid r)) :=
    ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
  exact Fintype.card_eq_zero

lemma numComponents_eq_card_of_false {α : Type*} [Fintype α]
    (r : α → α → Prop) (hr : ∀ a b, ¬ r a b) :
    numComponents r = Fintype.card α := by
  unfold numComponents
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift id (fun a b h => by
        induction h with
        | rel x y hxy => exact absurd hxy (hr x y)
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun _ => rfl }

lemma numComponents_congr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (r₁ : α → α → Prop) (r₂ : β → β → Prop)
    (hr : ∀ a b, r₁ a b ↔ r₂ (e a) (e b)) :
    numComponents r₁ = numComponents r₂ := by
  have hfwd : ∀ a b, Relation.EqvGen r₁ a b → Relation.EqvGen r₂ (e a) (e b) := by
    intro a b h
    induction h with
    | rel x y hxy => exact Relation.EqvGen.rel _ _ ((hr x y).mp hxy)
    | refl x => exact Relation.EqvGen.refl (e x)
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hbwd : ∀ x y, Relation.EqvGen r₂ x y → Relation.EqvGen r₁ (e.symm x) (e.symm y) := by
    intro x y h
    induction h with
    | rel u v huv =>
      refine Relation.EqvGen.rel _ _ ((hr (e.symm u) (e.symm v)).mpr ?_)
      simpa using huv
    | refl u => exact Relation.EqvGen.refl (e.symm u)
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  unfold numComponents
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift (fun a => Quotient.mk _ (e a))
        (fun a b hab => Quotient.sound (hfwd a b hab))
      invFun := Quotient.lift (fun x => Quotient.mk _ (e.symm x))
        (fun x y hxy => Quotient.sound (hbwd x y hxy))
      left_inv := fun q => Quotient.inductionOn q (fun a => by simp)
      right_inv := fun q => Quotient.inductionOn q (fun x => by simp) }

lemma numOrbits_congr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : Equiv.Perm α) (q : Equiv.Perm β)
    (hpq : ∀ a, e (p a) = q (e a)) :
    numOrbits p = numOrbits q := by
  have hpq_symm : ∀ a, e (p.symm a) = q.symm (e a) := by
    intro a
    apply q.injective
    rw [q.apply_symm_apply, ← hpq, p.apply_symm_apply]
  have hzpow : ∀ (k : ℤ) (a : α), e ((p ^ k) a) = (q ^ k) (e a) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [zpow_add, zpow_one, zpow_add, zpow_one]
      change e ((p ^ (n : ℤ)) (p a)) = (q ^ (n : ℤ)) (q (e a))
      rw [ih (p a), hpq]
    | pred n ih =>
      intro a
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one]
      change e ((p ^ (- (n : ℤ))) (p.symm a)) = (q ^ (- (n : ℤ))) (q.symm (e a))
      rw [ih (p.symm a), hpq_symm]
  have horb_fwd : ∀ a b, MulAction.orbitRel (Subgroup.zpowers p) α a b →
      MulAction.orbitRel (Subgroup.zpowers q) β (e a) (e b) := by
    rintro a b ⟨⟨g, hg⟩, hgab⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨⟨q ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
    change (q ^ k) (e b) = e a
    rw [← hzpow k b]
    exact congrArg e hgab
  have horb_bwd : ∀ x y, MulAction.orbitRel (Subgroup.zpowers q) β x y →
      MulAction.orbitRel (Subgroup.zpowers p) α (e.symm x) (e.symm y) := by
    rintro x y ⟨⟨g, hg⟩, hgxy⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨⟨p ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
    change (p ^ k) (e.symm y) = e.symm x
    apply e.injective
    rw [hzpow k (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
    exact hgxy
  unfold numOrbits
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift (fun a => Quotient.mk _ (e a))
        (fun a b hab => Quotient.sound (horb_fwd a b hab))
      invFun := Quotient.lift (fun x => Quotient.mk _ (e.symm x))
        (fun x y hxy => Quotient.sound (horb_bwd x y hxy))
      left_inv := fun u => Quotient.inductionOn u (fun a => by simp)
      right_inv := fun u => Quotient.inductionOn u (fun x => by simp) }

lemma numOrbits_one {α : Type*} [Fintype α] :
    numOrbits (1 : Equiv.Perm α) = Fintype.card α := by
  unfold numOrbits
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift id (fun a b ⟨⟨g, hg⟩, hgab⟩ => by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hk : (1 : Equiv.Perm α) ^ k = 1 := one_zpow k
        change ((1 : Equiv.Perm α) ^ k) b = a at hgab
        rw [hk, Equiv.Perm.coe_one, id_eq] at hgab
        exact hgab.symm)
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun _ => rfl }

lemma isoVertexCount_empty {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    M.isoVertexCount ∅ = M.vertexCount := by
  unfold CombMap.isoVertexCount CombMap.vertexCount numOrbits
  dsimp only
  have hf : (Finset.univ.filter (fun v : Quotient (MulAction.orbitRel (Subgroup.zpowers M.σ) D) =>
      ∃ d ∈ (∅ : Finset D), Quotient.mk _ d = v)) = ∅ := by
    ext v
    simp
  rw [hf, Finset.sdiff_empty, Finset.card_univ]

lemma isoVertexCount_univ {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    M.isoVertexCount Finset.univ = 0 := by
  unfold CombMap.isoVertexCount
  dsimp only
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  intro v _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Quotient.inductionOn v (fun d => ⟨d, rfl⟩)

lemma subCompComplementCount_empty {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    M.subCompComplementCount ∅ = M.compCount := by
  unfold CombMap.subCompComplementCount CombMap.compCount numComponents
  let fRel := MulAction.orbitRel (Subgroup.zpowers M.φ) D
  let r₁ : Quotient fRel → Quotient fRel → Prop :=
    fun f₁ f₂ => ∃ d : D, d ∉ (∅ : Finset D) ∧ Quotient.mk fRel d = f₁ ∧ Quotient.mk fRel (M.α d) = f₂
  let r₂ : D → D → Prop := fun a b => b = M.α a ∨ b = M.σ a
  have hr₂_φ : ∀ x : D, Relation.EqvGen r₂ x (M.φ x) := by
    intro x
    exact Relation.EqvGen.trans x (M.α x) (M.σ (M.α x))
      (Relation.EqvGen.rel x (M.α x) (Or.inl rfl))
      (Relation.EqvGen.rel (M.α x) (M.σ (M.α x)) (Or.inr rfl))
  have hr₂_φ_symm : ∀ x : D, Relation.EqvGen r₂ x (M.φ.symm x) := by
    intro x
    have h := hr₂_φ (M.φ.symm x)
    rw [M.φ.apply_symm_apply] at h
    exact Relation.EqvGen.symm _ _ h
  have hr₂_zpow : ∀ (k : ℤ) (x : D), Relation.EqvGen r₂ x ((M.φ ^ k) x) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp [Relation.EqvGen.refl]
    | succ n ih =>
      intro x
      rw [zpow_add, zpow_one]
      change Relation.EqvGen r₂ x ((M.φ ^ (n : ℤ)) (M.φ x))
      exact Relation.EqvGen.trans _ _ _ (hr₂_φ x) (ih (M.φ x))
    | pred n ih =>
      intro x
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      change Relation.EqvGen r₂ x ((M.φ ^ (-(n : ℤ))) (M.φ.symm x))
      exact Relation.EqvGen.trans _ _ _ (hr₂_φ_symm x) (ih (M.φ.symm x))
  have hfRel_to_r₂ : ∀ a b : D, fRel a b → Relation.EqvGen r₂ a b := by
    rintro a b ⟨⟨g, hg⟩, hgab⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change (M.φ ^ k) b = a at hgab
    rw [← hgab]
    exact Relation.EqvGen.symm _ _ (hr₂_zpow k b)
  let g₀ : Quotient fRel → Quotient (Relation.EqvGen.setoid r₂) :=
    Quotient.lift (Quotient.mk (Relation.EqvGen.setoid r₂))
      (fun a b hab => Quotient.sound (hfRel_to_r₂ a b hab))
  have hr₁_to_r₂ : ∀ f₁ f₂ : Quotient fRel, Relation.EqvGen r₁ f₁ f₂ → g₀ f₁ = g₀ f₂ := by
    intro f₁ f₂ h
    induction h with
    | rel u v huv =>
      obtain ⟨d, _, rfl, rfl⟩ := huv
      exact Quotient.sound (Relation.EqvGen.rel d (M.α d) (Or.inl rfl))
    | refl u => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hr₂_to_r₁ : ∀ a b : D, Relation.EqvGen r₂ a b →
      Relation.EqvGen r₁ (Quotient.mk fRel a) (Quotient.mk fRel b) := by
    intro a b h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ ⟨x, Finset.notMem_empty x, rfl, rfl⟩
      · have hφ : Quotient.mk fRel (M.σ x) = Quotient.mk fRel (M.α x) := by
          apply Quotient.sound
          refine ⟨⟨M.φ, Subgroup.mem_zpowers M.φ⟩, ?_⟩
          change (M.σ * M.α) (M.α x) = M.σ x
          simp [M.α_inv]
        rw [hφ]
        exact Relation.EqvGen.rel _ _ ⟨x, Finset.notMem_empty x, rfl, rfl⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift g₀ hr₁_to_r₂
      invFun := Quotient.lift (fun a => Quotient.mk _ (Quotient.mk fRel a))
        (fun a b hab => Quotient.sound (hr₂_to_r₁ a b hab))
      left_inv := fun q => Quotient.inductionOn q (fun f =>
        Quotient.inductionOn f (fun _ => rfl))
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }

lemma boundary_empty {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hEmpty : M.IsEdgeClosed ∅) :
    M.subEdgeCount ∅ = 0 ∧
    M.subCompCount ∅ = M.vertexCount ∧
    M.subNullity ∅ = 0 ∧
    M.subBoundaryCount ∅ hEmpty = M.vertexCount ∧
    M.subCompComplementCount ∅ = M.compCount ∧
    M.krushkalS ∅ hEmpty = 0 ∧
    M.krushkalSPerp ∅ hEmpty = 2 * (M.compCount : ℤ) - M.eulerChar := by
  have he : M.subEdgeCount ∅ = 0 := by simp [CombMap.subEdgeCount]
  have hiso : M.isoVertexCount ∅ = M.vertexCount := isoVertexCount_empty M
  have hc0 : numComponents (fun a b : (∅ : Finset D) =>
      b.val = M.α a.val ∨ b.val = (CombMap.firstReturn M.σ ∅ a).val) = 0 :=
    numComponents_eq_zero_of_isEmpty _
  have hcomp : M.subCompCount ∅ = M.vertexCount := by
    rw [CombMap.subCompCount, hc0, hiso, zero_add]
  have hnull : M.subNullity ∅ = 0 := by
    rw [CombMap.subNullity, he, hcomp]
    omega
  have ho0 : numOrbits (M.subMap ∅ hEmpty).φ = 0 :=
    numOrbits_eq_zero_of_isEmpty _
  have hbnd : M.subBoundaryCount ∅ hEmpty = M.vertexCount := by
    rw [CombMap.subBoundaryCount, ho0, hiso, zero_add]
  have hcc : M.subCompComplementCount ∅ = M.compCount := subCompComplementCount_empty M
  have hs : M.krushkalS ∅ hEmpty = 0 := by
    rw [CombMap.krushkalS, hcomp, hnull, hbnd]
    omega
  have hsp : M.krushkalSPerp ∅ hEmpty = 2 * (M.compCount : ℤ) - M.eulerChar := by
    rw [CombMap.krushkalSPerp, hcc, hbnd, he]
    omega
  exact ⟨he, hcomp, hnull, hbnd, hcc, hs, hsp⟩

lemma boundary_univ {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hFull : M.IsEdgeClosed Finset.univ) :
    M.subEdgeCount Finset.univ = M.edgeCount ∧
    M.subCompCount Finset.univ = M.compCount ∧
    M.subBoundaryCount Finset.univ hFull = M.faceCount ∧
    M.subCompComplementCount Finset.univ = M.faceCount ∧
    M.krushkalS Finset.univ hFull = 2 * (M.compCount : ℤ) - M.eulerChar ∧
    M.krushkalSPerp Finset.univ hFull = 0 := by
  let e : (Finset.univ : Finset D) ≃ D :=
    { toFun := Subtype.val
      invFun := fun d => ⟨d, Finset.mem_univ d⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have he : M.subEdgeCount Finset.univ = M.edgeCount := by
    simp [CombMap.subEdgeCount, CombMap.edgeCount]
  have hiso : M.isoVertexCount Finset.univ = 0 := isoVertexCount_univ M
  have hcomp : M.subCompCount Finset.univ = M.compCount := by
    rw [CombMap.subCompCount, hiso, add_zero]
    unfold CombMap.compCount
    refine numComponents_congr e _ _ ?_
    intro a b
    simp [e, firstReturn_univ]
  have hbnd : M.subBoundaryCount Finset.univ hFull = M.faceCount := by
    rw [CombMap.subBoundaryCount, hiso, add_zero]
    unfold CombMap.faceCount
    refine numOrbits_congr e (M.subMap Finset.univ hFull).φ M.φ ?_
    intro a
    change (CombMap.firstReturn M.σ Finset.univ ⟨M.α a.val, _⟩).val = (M.σ * M.α) a.val
    rw [firstReturn_univ]
    rfl
  have hcc : M.subCompComplementCount Finset.univ = M.faceCount := by
    unfold CombMap.subCompComplementCount CombMap.faceCount numOrbits
    exact numComponents_eq_card_of_false _ (fun _ _ ⟨d, hd, _⟩ => hd (Finset.mem_univ d))
  have hs : M.krushkalS Finset.univ hFull = 2 * (M.compCount : ℤ) - M.eulerChar := by
    rw [CombMap.krushkalS, CombMap.subNullity, CombMap.eulerChar, hcomp, he, hbnd]
    omega
  have hsp : M.krushkalSPerp Finset.univ hFull = 0 := by
    rw [CombMap.krushkalSPerp, CombMap.eulerChar, hcc, hbnd, he]
    omega
  exact ⟨he, hcomp, hbnd, hcc, hs, hsp⟩

lemma torus_vertexCount : CombMap.torusBouquet.vertexCount = 1 := by
  unfold CombMap.vertexCount numOrbits
  let vRel := MulAction.orbitRel (Subgroup.zpowers CombMap.torusBouquet.σ) (Fin 4)
  have hsub : Subsingleton (Quotient vRel) := by
    refine ⟨fun a b => Quotient.inductionOn₂ a b fun x y => ?_⟩
    have hx : Quotient.mk vRel x = Quotient.mk vRel 0 := by
      fin_cases x
      · rfl
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.σ, Subgroup.mem_zpowers _⟩, by decide⟩
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.σ ^ 2,
          (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) 2⟩, by decide⟩
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.σ ^ 3,
          (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) 3⟩, by decide⟩
    have hy : Quotient.mk vRel y = Quotient.mk vRel 0 := by
      fin_cases y
      · rfl
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.σ, Subgroup.mem_zpowers _⟩, by decide⟩
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.σ ^ 2,
          (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) 2⟩, by decide⟩
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.σ ^ 3,
          (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) 3⟩, by decide⟩
    exact hx.trans hy.symm
  letI : Unique (Quotient vRel) := uniqueOfSubsingleton (Quotient.mk vRel 0)
  exact Fintype.card_unique

lemma torus_faceCount : CombMap.torusBouquet.faceCount = 1 := by
  unfold CombMap.faceCount numOrbits
  let fRel := MulAction.orbitRel (Subgroup.zpowers CombMap.torusBouquet.φ) (Fin 4)
  have hsub : Subsingleton (Quotient fRel) := by
    refine ⟨fun a b => Quotient.inductionOn₂ a b fun x y => ?_⟩
    have hx : Quotient.mk fRel x = Quotient.mk fRel 0 := by
      fin_cases x
      · rfl
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.φ ^ 3,
          (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) 3⟩, by decide⟩
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.φ ^ 2,
          (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) 2⟩, by decide⟩
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.φ, Subgroup.mem_zpowers _⟩, by decide⟩
    have hy : Quotient.mk fRel y = Quotient.mk fRel 0 := by
      fin_cases y
      · rfl
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.φ ^ 3,
          (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) 3⟩, by decide⟩
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.φ ^ 2,
          (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) 2⟩, by decide⟩
      · exact Quotient.sound ⟨⟨CombMap.torusBouquet.φ, Subgroup.mem_zpowers _⟩, by decide⟩
    exact hx.trans hy.symm
  letI : Unique (Quotient fRel) := uniqueOfSubsingleton (Quotient.mk fRel 0)
  exact Fintype.card_unique

lemma torus_compCount : CombMap.torusBouquet.compCount = 1 := by
  unfold CombMap.compCount numComponents
  let r : Fin 4 → Fin 4 → Prop :=
    fun a b => b = CombMap.torusBouquet.α a ∨ b = CombMap.torusBouquet.σ a
  have h01 : Relation.EqvGen r 0 1 :=
    Relation.EqvGen.rel 0 1 (Or.inr (by decide))
  have h12 : Relation.EqvGen r 1 2 :=
    Relation.EqvGen.rel 1 2 (Or.inr (by decide))
  have h23 : Relation.EqvGen r 2 3 :=
    Relation.EqvGen.rel 2 3 (Or.inr (by decide))
  have hsub : Subsingleton (Quotient (Relation.EqvGen.setoid r)) := by
    refine ⟨fun a b => Quotient.inductionOn₂ a b fun x y => ?_⟩
    have hx : Quotient.mk (Relation.EqvGen.setoid r) x = Quotient.mk (Relation.EqvGen.setoid r) 0 := by
      fin_cases x
      · rfl
      · exact Quotient.sound h01.symm
      · exact Quotient.sound (Relation.EqvGen.trans 0 1 2 h01 h12).symm
      · exact Quotient.sound (Relation.EqvGen.trans 0 2 3 (Relation.EqvGen.trans 0 1 2 h01 h12) h23).symm
    have hy : Quotient.mk (Relation.EqvGen.setoid r) y = Quotient.mk (Relation.EqvGen.setoid r) 0 := by
      fin_cases y
      · rfl
      · exact Quotient.sound h01.symm
      · exact Quotient.sound (Relation.EqvGen.trans 0 1 2 h01 h12).symm
      · exact Quotient.sound (Relation.EqvGen.trans 0 2 3 (Relation.EqvGen.trans 0 1 2 h01 h12) h23).symm
    exact hx.trans hy.symm
  letI : Unique (Quotient (Relation.EqvGen.setoid r)) :=
    uniqueOfSubsingleton (Quotient.mk (Relation.EqvGen.setoid r) 0)
  exact Fintype.card_unique

lemma torus_loop_term (a b : Fin 4)
    (hab : a ≠ b)
    (hαa : CombMap.torusBouquet.α a = b) (hαb : CombMap.torusBouquet.α b = a)
    (hσa1 : CombMap.torusBouquet.σ a ∉ ({a, b} : Finset (Fin 4)))
    (hσa2 : CombMap.torusBouquet.σ^[2] a = b)
    (hσb1 : CombMap.torusBouquet.σ b ∉ ({a, b} : Finset (Fin 4)))
    (hσb2 : CombMap.torusBouquet.σ^[2] b = a) :
    CombMap.torusBouquet.termOf ({a, b} : Finset (Fin 4)) =
      AddMonoidAlgebra.single (CombMap.exp3 1 0 0) (-1) := by
  let S : Finset (Fin 4) := {a, b}
  have hS : CombMap.torusBouquet.IsEdgeClosed S := by
    intro d
    have hcases : d = a ∨ d = b ∨ (d ≠ a ∧ d ≠ b) := by
      by_cases hda : d = a
      · exact Or.inl hda
      · by_cases hdb : d = b
        · exact Or.inr (Or.inl hdb)
        · exact Or.inr (Or.inr ⟨hda, hdb⟩)
    rcases hcases with rfl | rfl | ⟨hda, hdb⟩
    · simp [S, hαa]
    · simp [S, hαb]
    · have hα_ne_a : CombMap.torusBouquet.α d ≠ a := by
        intro h
        apply hdb
        have := congrArg CombMap.torusBouquet.α h
        rw [CombMap.torusBouquet.α_inv, hαa] at this
        exact this
      have hα_ne_b : CombMap.torusBouquet.α d ≠ b := by
        intro h
        apply hda
        have := congrArg CombMap.torusBouquet.α h
        rw [CombMap.torusBouquet.α_inv, hαb] at this
        exact this
      simp [S, hda, hdb, hα_ne_a, hα_ne_b]
  have hcard : S.card = 2 := Finset.card_pair hab
  have he : CombMap.torusBouquet.subEdgeCount S = 1 := by
    rw [CombMap.subEdgeCount, hcard]
  have hiso : CombMap.torusBouquet.isoVertexCount S = 0 := by
    unfold CombMap.isoVertexCount
    dsimp only
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers CombMap.torusBouquet.σ) (Fin 4))) = 1 :=
      torus_vertexCount
    have hsub : Subsingleton (Quotient (MulAction.orbitRel (Subgroup.zpowers CombMap.torusBouquet.σ) (Fin 4))) :=
      Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    exact ⟨a, Finset.mem_insert_self a {b}, Subsingleton.elim _ _⟩
  have hcomp : CombMap.torusBouquet.subCompCount S = 1 := by
    rw [CombMap.subCompCount, hiso, add_zero]
    unfold numComponents
    let rS : S → S → Prop := fun x y =>
      y.val = CombMap.torusBouquet.α x.val ∨
      y.val = (CombMap.firstReturn CombMap.torusBouquet.σ S x).val
    let aS : S := ⟨a, Finset.mem_insert_self a {b}⟩
    let bS : S := ⟨b, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b))⟩
    have habS : Relation.EqvGen rS aS bS :=
      Relation.EqvGen.rel aS bS (Or.inl hαa.symm)
    have hsub : Subsingleton (Quotient (Relation.EqvGen.setoid rS)) := by
      refine ⟨fun u v => Quotient.inductionOn₂ u v fun x y => ?_⟩
      have hx : Quotient.mk (Relation.EqvGen.setoid rS) x = Quotient.mk (Relation.EqvGen.setoid rS) aS := by
        rcases Finset.mem_insert.mp x.property with hxa | hxb
        · have : x = aS := Subtype.ext hxa
          rw [this]
        · have : x = bS := Subtype.ext (Finset.mem_singleton.mp hxb)
          rw [this]
          exact Quotient.sound habS.symm
      have hy : Quotient.mk (Relation.EqvGen.setoid rS) y = Quotient.mk (Relation.EqvGen.setoid rS) aS := by
        rcases Finset.mem_insert.mp y.property with hya | hyb
        · have : y = aS := Subtype.ext hya
          rw [this]
        · have : y = bS := Subtype.ext (Finset.mem_singleton.mp hyb)
          rw [this]
          exact Quotient.sound habS.symm
      exact hx.trans hy.symm
    letI : Unique (Quotient (Relation.EqvGen.setoid rS)) :=
      uniqueOfSubsingleton (Quotient.mk (Relation.EqvGen.setoid rS) aS)
    exact Fintype.card_unique
  have hret_a : (CombMap.firstReturn CombMap.torusBouquet.σ S ⟨a, Finset.mem_insert_self a {b}⟩).val = b := by
    have hrt : CombMap.returnTime CombMap.torusBouquet.σ S ⟨a, Finset.mem_insert_self a {b}⟩ = 2 :=
      returnTime_eq_two CombMap.torusBouquet.σ S ⟨a, Finset.mem_insert_self a {b}⟩
        (by decide) hσa1 (by
          rw [hσa2]
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b)))
    change CombMap.torusBouquet.σ^[CombMap.returnTime CombMap.torusBouquet.σ S ⟨a, _⟩] a = b
    rw [hrt, hσa2]
  have hret_b : (CombMap.firstReturn CombMap.torusBouquet.σ S
      ⟨b, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b))⟩).val = a := by
    have hrt : CombMap.returnTime CombMap.torusBouquet.σ S
        ⟨b, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b))⟩ = 2 :=
      returnTime_eq_two CombMap.torusBouquet.σ S
        ⟨b, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b))⟩
        (by decide) hσb1 (by
          rw [hσb2]
          exact Finset.mem_insert_self a {b})
    change CombMap.torusBouquet.σ^[CombMap.returnTime CombMap.torusBouquet.σ S ⟨b, _⟩] b = a
    rw [hrt, hσb2]
  have hφ_id : (CombMap.torusBouquet.subMap S hS).φ = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change (CombMap.firstReturn CombMap.torusBouquet.σ S
      ⟨CombMap.torusBouquet.α x.val, (hS x.val).mp x.property⟩).val = x.val
    rcases Finset.mem_insert.mp x.property with hxa | hxb
    · have hαx : CombMap.torusBouquet.α x.val = b := by rw [hxa, hαa]
      have hsub : (⟨CombMap.torusBouquet.α x.val, (hS x.val).mp x.property⟩ : S) =
          ⟨b, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b))⟩ := Subtype.ext hαx
      rw [hsub, hret_b, hxa]
    · have hxb' : x.val = b := Finset.mem_singleton.mp hxb
      have hαx : CombMap.torusBouquet.α x.val = a := by rw [hxb', hαb]
      have hsub : (⟨CombMap.torusBouquet.α x.val, (hS x.val).mp x.property⟩ : S) =
          ⟨a, Finset.mem_insert_self a {b}⟩ := Subtype.ext hαx
      rw [hsub, hret_a, hxb']
  have hbnd : CombMap.torusBouquet.subBoundaryCount S hS = 2 := by
    rw [CombMap.subBoundaryCount, hφ_id, numOrbits_one, hiso, add_zero, Fintype.card_coe, hcard]
  have hcc : CombMap.torusBouquet.subCompComplementCount S = 1 := by
    unfold CombMap.subCompComplementCount numComponents
    have hf1 : Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers CombMap.torusBouquet.φ) (Fin 4))) = 1 :=
      torus_faceCount
    have hsub_f : Subsingleton (Quotient (MulAction.orbitRel (Subgroup.zpowers CombMap.torusBouquet.φ) (Fin 4))) :=
      Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hf1)
    have hsub_q : Subsingleton (Quotient (Relation.EqvGen.setoid (fun f₁ f₂ : Quotient (MulAction.orbitRel (Subgroup.zpowers CombMap.torusBouquet.φ) (Fin 4)) =>
        ∃ d : Fin 4, d ∉ S ∧ Quotient.mk _ d = f₁ ∧ Quotient.mk _ (CombMap.torusBouquet.α d) = f₂))) := by
      refine ⟨fun u v => Quotient.inductionOn₂ u v fun f₁ f₂ => ?_⟩
      rw [Subsingleton.elim f₁ f₂]
    letI : Unique (Quotient (Relation.EqvGen.setoid (fun f₁ f₂ : Quotient (MulAction.orbitRel (Subgroup.zpowers CombMap.torusBouquet.φ) (Fin 4)) =>
        ∃ d : Fin 4, d ∉ S ∧ Quotient.mk _ d = f₁ ∧ Quotient.mk _ (CombMap.torusBouquet.α d) = f₂))) :=
      uniqueOfSubsingleton (Quotient.mk _ (Quotient.mk _ 0))
    exact Fintype.card_unique
  have hv : CombMap.torusBouquet.vertexCount = 1 := torus_vertexCount
  have hf : CombMap.torusBouquet.faceCount = 1 := torus_faceCount
  have hed : CombMap.torusBouquet.edgeCount = 2 := by decide
  have hchi : CombMap.torusBouquet.eulerChar = 0 := by
    rw [CombMap.eulerChar, hv, hed, hf]; omega
  have hnull : CombMap.torusBouquet.subNullity S = 1 := by
    rw [CombMap.subNullity, he, hv, hcomp]; omega
  have hs : CombMap.torusBouquet.krushkalS S hS = 0 := by
    rw [CombMap.krushkalS, hcomp, hnull, hbnd]; omega
  have hsp : CombMap.torusBouquet.krushkalSPerp S hS = 0 := by
    rw [CombMap.krushkalSPerp, hcc, hbnd, hchi, hv, he]; omega
  rw [CombMap.termOf, dif_pos hS, hnull, hs, hsp, hed, he]
  norm_num

lemma torus_poly :
    CombMap.torusBouquet.krushkalPoly =
      AddMonoidAlgebra.single (CombMap.exp3 0 0 2) 1 +
      AddMonoidAlgebra.single (CombMap.exp3 1 0 0) (-2) +
      AddMonoidAlgebra.single (CombMap.exp3 2 2 0) 1 := by
  let S02 : Finset (Fin 4) := {0, 2}
  let S13 : Finset (Fin 4) := {1, 3}
  let good : Finset (Finset (Fin 4)) := {∅, S02, S13, Finset.univ}
  have hclosed_mem : ∀ S : Finset (Fin 4), CombMap.torusBouquet.IsEdgeClosed S → S ∈ good := by
    intro S hS
    have h02 : (0 : Fin 4) ∈ S ↔ (2 : Fin 4) ∈ S := by
      have h := hS 0
      have hα0 : CombMap.torusBouquet.α 0 = 2 := by decide
      rwa [hα0] at h
    have h13 : (1 : Fin 4) ∈ S ↔ (3 : Fin 4) ∈ S := by
      have h := hS 1
      have hα1 : CombMap.torusBouquet.α 1 = 3 := by decide
      rwa [hα1] at h
    have h2 : (2 : Fin 4) ∈ S ↔ (0 : Fin 4) ∈ S := h02.symm
    have h3 : (3 : Fin 4) ∈ S ↔ (1 : Fin 4) ∈ S := h13.symm
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S
    · have hS_eq : S = Finset.univ := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      rw [hS_eq]
      simp [good]
    · have hS_eq : S = S02 := by
        ext x
        fin_cases x <;> simp [S02, h0, h1, h2, h3]
      rw [hS_eq]
      simp [good]
    · have hS_eq : S = S13 := by
        ext x
        fin_cases x <;> simp [S13, h0, h1, h2, h3]
      rw [hS_eq]
      simp [good]
    · have hS_eq : S = ∅ := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      rw [hS_eq]
      simp [good]
  have hsum : CombMap.torusBouquet.krushkalPoly = ∑ S ∈ good, CombMap.torusBouquet.termOf S := by
    unfold CombMap.krushkalPoly
    symm
    refine Finset.sum_subset (Finset.subset_univ good) ?_
    intro S _ hSnot
    rw [CombMap.termOf, dif_neg (fun hS => hSnot (hclosed_mem S hS))]
  have h0_not_02 : (∅ : Finset (Fin 4)) ∉ ({S02, S13, Finset.univ} : Finset (Finset (Fin 4))) := by decide
  have h02_not_13 : S02 ∉ ({S13, Finset.univ} : Finset (Finset (Fin 4))) := by decide
  have h13_not_univ : S13 ∉ ({Finset.univ} : Finset (Finset (Fin 4))) := by decide
  have hsum4 : ∑ S ∈ good, CombMap.torusBouquet.termOf S =
      CombMap.torusBouquet.termOf ∅ + CombMap.torusBouquet.termOf S02 +
      CombMap.torusBouquet.termOf S13 + CombMap.torusBouquet.termOf Finset.univ := by
    dsimp [good]
    rw [Finset.sum_insert h0_not_02, Finset.sum_insert h02_not_13,
        Finset.sum_insert h13_not_univ, Finset.sum_singleton]
    simp only [add_assoc]
  have hv : CombMap.torusBouquet.vertexCount = 1 := torus_vertexCount
  have hf : CombMap.torusBouquet.faceCount = 1 := torus_faceCount
  have hk : CombMap.torusBouquet.compCount = 1 := torus_compCount
  have hed : CombMap.torusBouquet.edgeCount = 2 := by decide
  have hchi : CombMap.torusBouquet.eulerChar = 0 := by
    rw [CombMap.eulerChar, hv, hed, hf]; omega
  have hEmpty : CombMap.torusBouquet.IsEdgeClosed ∅ := fun _ => by simp
  have hFull : CombMap.torusBouquet.IsEdgeClosed Finset.univ := fun _ => by simp
  have hBEmpty := boundary_empty CombMap.torusBouquet hEmpty
  have hBFull := boundary_univ CombMap.torusBouquet hFull
  have htEmpty : CombMap.torusBouquet.termOf ∅ = AddMonoidAlgebra.single (CombMap.exp3 0 0 2) 1 := by
    rw [CombMap.termOf, dif_pos hEmpty, hBEmpty.2.2.1, hBEmpty.2.2.2.2.2.1, hBEmpty.2.2.2.2.2.2,
        hk, hchi, hed, hBEmpty.1]
    norm_num
  have htFull : CombMap.torusBouquet.termOf Finset.univ = AddMonoidAlgebra.single (CombMap.exp3 2 2 0) 1 := by
    have hnull_full : CombMap.torusBouquet.subNullity Finset.univ = 2 := by
      rw [CombMap.subNullity, hBFull.1, hed, hv, hBFull.2.1, hk]; omega
    rw [CombMap.termOf, dif_pos hFull, hnull_full, hBFull.2.2.2.2.1, hBFull.2.2.2.2.2,
        hk, hchi, hBFull.1, hed]
    norm_num
  have ht02 : CombMap.torusBouquet.termOf S02 = AddMonoidAlgebra.single (CombMap.exp3 1 0 0) (-1) :=
    torus_loop_term 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht13 : CombMap.torusBouquet.termOf S13 = AddMonoidAlgebra.single (CombMap.exp3 1 0 0) (-1) :=
    torus_loop_term 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum, hsum4, htEmpty, ht02, ht13, htFull]
  have hmid : AddMonoidAlgebra.single (CombMap.exp3 1 0 0) (-1 : ℤ) +
      AddMonoidAlgebra.single (CombMap.exp3 1 0 0) (-1 : ℤ) =
      AddMonoidAlgebra.single (CombMap.exp3 1 0 0) (-2 : ℤ) := by
    rw [← AddMonoidAlgebra.single_add]
    norm_num
  rw [add_assoc (AddMonoidAlgebra.single (CombMap.exp3 0 0 2) 1), hmid]

end Helpers

end OMA.P_mo_137335

theorem OMA.solution : type_of% @OMA.S_mo_137335.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ _ p S x
    exact ⟨OMA.P_mo_137335.returnTime_le p S x,
      (CombMap.firstReturn p S).right_inv x,
      (CombMap.firstReturn p S).left_inv x⟩
  · intro α _ _ p x
    exact OMA.P_mo_137335.firstReturn_univ p x
  · intro D _ _ M S hS
    exact OMA.P_mo_137335.two_mul_subEdgeCount M S hS
  · intro D _ _ M S hS
    unfold CombMap.krushkalS CombMap.krushkalSPerp CombMap.subNullity
    omega
  · intro D _ _ M
    intro hEmpty
    exact OMA.P_mo_137335.boundary_empty M hEmpty
  · intro D _ _ M
    intro hFull
    exact OMA.P_mo_137335.boundary_univ M hFull
  · intro D _ _ M d
    unfold CombMap.krushkalPoly CombMap.krushkalPolyWith CombMap.krushkalPolyWithout
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => d ∈ S) M.termOf).symm
  · have hv : CombMap.torusBouquet.vertexCount = 1 := OMA.P_mo_137335.torus_vertexCount
    have hed : CombMap.torusBouquet.edgeCount = 2 := by decide
    have hf : CombMap.torusBouquet.faceCount = 1 := OMA.P_mo_137335.torus_faceCount
    have hk : CombMap.torusBouquet.compCount = 1 := OMA.P_mo_137335.torus_compCount
    have hchi : CombMap.torusBouquet.eulerChar = 0 := by
      rw [CombMap.eulerChar, hv, hed, hf]; omega
    exact ⟨hv, hed, hf, hk, hchi, OMA.P_mo_137335.torus_poly⟩
