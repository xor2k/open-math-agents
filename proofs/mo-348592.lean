import OMAStatements.S_mo_348592

open OMA.S_mo_348592

namespace OMA.P348592

open Equiv

variable {α β : Type} {R : Type} [CommRing R]

/-! ### Transport of cycles along maps -/

theorem app_inv {γ : Type} (σ : Perm γ) (x : γ) : σ (σ⁻¹ x) = x := by
  rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

theorem semi_zpow {γ δ : Type} (f : γ → δ) (σ : Perm γ) (τ : Perm δ) (h : ∀ x, f (σ x) = τ (f x)) (i : ℤ) :
    ∀ x, f ((σ ^ i) x) = (τ ^ i) (f x) := by
  have h' : ∀ x, f (σ⁻¹ x) = τ⁻¹ (f x) := by
    intro x
    rw [eq_comm, Perm.inv_eq_iff_eq, ← h, app_inv]
  induction i using Int.induction_on with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih, h]
  | pred i ih =>
    intro x
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih, h']

theorem sc_map {γ δ : Type} (f : γ → δ) (σ : Perm γ) (τ : Perm δ) (h : ∀ x, f (σ x) = τ (f x)) {x y : γ}
    (hxy : σ.SameCycle x y) : τ.SameCycle (f x) (f y) := by
  obtain ⟨i, hi⟩ := hxy
  exact ⟨i, by rw [← semi_zpow f σ τ h i x, hi]⟩

theorem sc_inj {γ δ : Type} (f : γ → δ) (hf : Function.Injective f) (σ : Perm γ) (τ : Perm δ)
    (h : ∀ x, f (σ x) = τ (f x)) {x y : γ} (hxy : τ.SameCycle (f x) (f y)) : σ.SameCycle x y := by
  obtain ⟨i, hi⟩ := hxy
  exact ⟨i, hf (by rw [semi_zpow f σ τ h i x, hi])⟩

theorem mk_eq (σ : Perm α) (x y : α) : (Quotient.mk _ x : Orb σ) = Quotient.mk _ y ↔ σ.SameCycle x y := Quotient.eq

/-- the cycles of conjugate permutations -/
def orbEquiv (e : α ≃ β) {σ : Perm α} {τ : Perm β} (h : ∀ x, e (σ x) = τ (e x)) : Orb σ ≃ Orb τ :=
  Quotient.congr e (fun _ _ => ⟨fun h1 => sc_map e σ τ h h1, fun h1 => sc_inj e e.injective σ τ h h1⟩)

theorem mult_equiv [Fintype α] [Fintype β] (f : ℕ → R) (e : α ≃ β) {σ : Perm α} {τ : Perm β}
    (h : ∀ x, e (σ x) = τ (e x)) : mult f σ = mult f τ := by
  classical
  unfold mult
  refine Fintype.prod_equiv (orbEquiv e h) _ _ (fun q => ?_)
  congr 1
  refine Nat.card_congr (e.subtypeEquiv (fun x => ?_))
  exact (orbEquiv e h).injective.eq_iff.symm

theorem len_equiv [Fintype α] [Fintype β] (e : α ≃ β) {σ : Perm α} {τ : Perm β}
    (h : ∀ x, e (σ x) = τ (e x)) : len σ = len τ := by
  unfold len
  rw [Fintype.card_congr e, Nat.card_congr (orbEquiv e h)]

theorem conv_equiv [Fintype α] [Fintype β] (f g : ℕ → R) (e : α ≃ β) {σ : Perm α} {τ : Perm β}
    (h : ∀ x, e (σ x) = τ (e x)) : conv (mult f) (mult g) σ = conv (mult f) (mult g) τ := by
  classical
  unfold conv
  refine Fintype.sum_equiv e.permCongr _ _ (fun π => ?_)
  have h1 : ∀ x, e (π x) = e.permCongr π (e x) := by
    intro x
    simp
  have h2 : ∀ x, e ((π⁻¹ * σ) x) = ((e.permCongr π)⁻¹ * τ) (e x) := by
    intro x
    rw [Perm.mul_apply, Perm.mul_apply, eq_comm, Perm.inv_eq_iff_eq, ← h, ← h1, app_inv]
  rw [len_equiv e h1, len_equiv e h2, len_equiv e h, mult_equiv f e h1, mult_equiv g e h2]

/-! ### The length and the space of invariant functions -/

variable [Fintype α] [Fintype β]

theorem orb_le (σ : Perm α) : Nat.card (Orb σ) ≤ Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk _ : α → Orb σ) Quotient.mk_surjective

theorem len_add (σ : Perm α) : len σ + Nat.card (Orb σ) = Fintype.card α := Nat.sub_add_cancel (orb_le σ)

/-- the functions that are constant on the cycles -/
noncomputable def Fix (σ : Perm α) : Submodule ℚ (α → ℚ) :=
  LinearMap.range (LinearMap.funLeft ℚ ℚ (Quotient.mk _ : α → Orb σ))

omit [Fintype α] in
theorem mem_fix (σ : Perm α) (f : α → ℚ) : f ∈ Fix σ ↔ ∀ x, f (σ x) = f x := by
  constructor
  · rintro ⟨g, rfl⟩ x
    show g (Quotient.mk _ (σ x)) = g (Quotient.mk _ x)
    congr 1
    rw [mk_eq]
    exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ x)
  · intro h
    have h1 : ∀ x y, σ.SameCycle x y → f x = f y := by
      rintro x y ⟨i, rfl⟩
      rw [semi_zpow f σ 1 (fun x => by rw [h, Perm.one_apply]) i x, one_zpow, Perm.one_apply]
    exact ⟨Quotient.lift f h1, rfl⟩

theorem fix_rank (σ : Perm α) : Module.finrank ℚ (Fix σ) = Nat.card (Orb σ) := by
  classical
  unfold Fix
  rw [LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective _ _ _ Quotient.mk_surjective),
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

omit [Fintype α] in
theorem inf_le (π σ : Perm α) : Fix π ⊓ Fix (π⁻¹ * σ) ≤ Fix σ := by
  intro f hf
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  rw [mem_fix] at h1 h2 ⊢
  intro x
  have h3 := h1 ((π⁻¹ * σ) x)
  rw [← Perm.mul_apply, mul_inv_cancel_left, h2] at h3
  exact h3

theorem ranks (π σ : Perm α) : Nat.card (Orb π) + Nat.card (Orb (π⁻¹ * σ)) ≤
    Fintype.card α + Module.finrank ℚ ↥(Fix π ⊓ Fix (π⁻¹ * σ)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Fix π) (Fix (π⁻¹ * σ))
  have h2 := Submodule.finrank_le (Fix π ⊔ Fix (π⁻¹ * σ))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  rw [fix_rank, fix_rank] at h1
  omega

theorem len_tri (π σ : Perm α) : len σ ≤ len π + len (π⁻¹ * σ) := by
  have h1 := ranks π σ
  have h2 := Submodule.finrank_mono (inf_le π σ)
  rw [fix_rank] at h2
  have := len_add π
  have := len_add σ
  have := len_add (π⁻¹ * σ)
  omega

theorem geodesic {π σ : Perm α} (h : len π + len (π⁻¹ * σ) = len σ) : Fix σ ≤ Fix π := by
  have h1 := ranks π σ
  have := len_add π
  have := len_add σ
  have := len_add (π⁻¹ * σ)
  have h3 : Fix π ⊓ Fix (π⁻¹ * σ) = Fix σ :=
    Submodule.eq_of_le_of_finrank_le (inf_le π σ) (by rw [fix_rank]; omega)
  rw [← h3]
  exact inf_le_left

theorem len_one : len (1 : Perm α) = 0 := by
  have h1 : Function.Injective (Quotient.mk _ : α → Orb (1 : Perm α)) := by
    intro x y hxy
    rw [mk_eq] at hxy
    exact Perm.sameCycle_one.1 hxy
  have h2 : Nat.card α = Nat.card (Orb (1 : Perm α)) :=
    Nat.card_congr (Equiv.ofBijective _ ⟨h1, Quotient.mk_surjective⟩)
  unfold len
  rw [← Nat.card_eq_fintype_card, h2]
  exact Nat.sub_self _

theorem eq_one_of_len {π : Perm α} (h : len π = 0) : π = 1 := by
  classical
  have h1 := len_add π
  have h2 : Fix π = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [fix_rank, Module.finrank_fintype_fun_eq_card]
    omega)
  ext x
  have h3 : (Pi.single x 1 : α → ℚ) ∈ Fix π := h2 ▸ Submodule.mem_top
  rw [mem_fix] at h3
  have h4 := h3 x
  rw [Pi.single_eq_same] at h4
  by_contra h6
  have h5 : π x ≠ x := h6
  rw [Pi.single_eq_of_ne h5] at h4
  exact zero_ne_one h4

/-! ### Disjoint sums -/

section sums

variable (σ : Perm α) (τ : Perm β)

omit [Fintype α] [Fintype β] in
theorem inl_semi (x : α) : (Sum.inl (σ x) : α ⊕ β) = Perm.sumCongr σ τ (Sum.inl x) := rfl

omit [Fintype α] [Fintype β] in
theorem inr_semi (x : β) : (Sum.inr (τ x) : α ⊕ β) = Perm.sumCongr σ τ (Sum.inr x) := rfl

/-- the cycles of a disjoint sum -/
def sumMap : Orb σ ⊕ Orb τ → Orb (Perm.sumCongr σ τ) :=
  Sum.elim (Quotient.map Sum.inl (fun _ _ h => sc_map _ σ _ (inl_semi σ τ) h))
    (Quotient.map Sum.inr (fun _ _ h => sc_map _ τ _ (inr_semi σ τ) h))

omit [Fintype α] [Fintype β] in
theorem not_mixed (x : α) (y : β) : ¬ (Perm.sumCongr σ τ).SameCycle (Sum.inl x) (Sum.inr y) := by
  rintro ⟨i, hi⟩
  rw [← semi_zpow _ σ _ (inl_semi σ τ) i x] at hi
  exact absurd hi Sum.inl_ne_inr

omit [Fintype α] [Fintype β] in
theorem sumMap_bij : Function.Bijective (sumMap σ τ) := by
  constructor
  · rintro (p | p) (q | q) h
    · induction p using Quotient.inductionOn with | _ x
      induction q using Quotient.inductionOn with | _ y
      have h1 := (mk_eq _ (Sum.inl x) (Sum.inl y)).1 h
      exact congrArg Sum.inl ((mk_eq _ _ _).2 (sc_inj _ Sum.inl_injective σ _ (inl_semi σ τ) h1))
    · induction p using Quotient.inductionOn with | _ x
      induction q using Quotient.inductionOn with | _ y
      exact absurd ((mk_eq _ (Sum.inl x) (Sum.inr y)).1 h) (not_mixed σ τ x y)
    · induction p using Quotient.inductionOn with | _ x
      induction q using Quotient.inductionOn with | _ y
      exact absurd ((mk_eq _ (Sum.inr x) (Sum.inl y)).1 h).symm (not_mixed σ τ y x)
    · induction p using Quotient.inductionOn with | _ x
      induction q using Quotient.inductionOn with | _ y
      have h1 := (mk_eq _ (Sum.inr x) (Sum.inr y)).1 h
      exact congrArg Sum.inr ((mk_eq _ _ _).2 (sc_inj _ Sum.inr_injective τ _ (inr_semi σ τ) h1))
  · intro q
    induction q using Quotient.inductionOn with | _ x
    rcases x with x | x
    · exact ⟨Sum.inl (Quotient.mk _ x), rfl⟩
    · exact ⟨Sum.inr (Quotient.mk _ x), rfl⟩

theorem card_inl (q : Orb σ) : Nat.card {x : α // (Quotient.mk _ x : Orb σ) = q} =
    Nat.card {x : α ⊕ β // (Quotient.mk _ x : Orb (Perm.sumCongr σ τ)) = sumMap σ τ (Sum.inl q)} := by
  have h0 : ∀ x : α, (Quotient.mk _ (Sum.inl x) : Orb (Perm.sumCongr σ τ)) = sumMap σ τ (Sum.inl (Quotient.mk _ x)) :=
    fun _ => rfl
  have h1 : ∀ x : β, (Quotient.mk _ (Sum.inr x) : Orb (Perm.sumCongr σ τ)) = sumMap σ τ (Sum.inr (Quotient.mk _ x)) :=
    fun _ => rfl
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨Sum.inl x.1, by rw [h0, x.2]⟩) ⟨?_, ?_⟩)
  · intro x y hxy
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val hxy))
  · rintro ⟨x | x, hx⟩
    · rw [h0] at hx
      exact ⟨⟨x, Sum.inl_injective ((sumMap_bij σ τ).1 hx)⟩, rfl⟩
    · rw [h1] at hx
      exact absurd ((sumMap_bij σ τ).1 hx) Sum.inr_ne_inl

theorem card_inr (q : Orb τ) : Nat.card {x : β // (Quotient.mk _ x : Orb τ) = q} =
    Nat.card {x : α ⊕ β // (Quotient.mk _ x : Orb (Perm.sumCongr σ τ)) = sumMap σ τ (Sum.inr q)} := by
  have h0 : ∀ x : α, (Quotient.mk _ (Sum.inl x) : Orb (Perm.sumCongr σ τ)) = sumMap σ τ (Sum.inl (Quotient.mk _ x)) :=
    fun _ => rfl
  have h1 : ∀ x : β, (Quotient.mk _ (Sum.inr x) : Orb (Perm.sumCongr σ τ)) = sumMap σ τ (Sum.inr (Quotient.mk _ x)) :=
    fun _ => rfl
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨Sum.inr x.1, by rw [h1, x.2]⟩) ⟨?_, ?_⟩)
  · intro x y hxy
    exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val hxy))
  · rintro ⟨x | x, hx⟩
    · rw [h0] at hx
      exact absurd ((sumMap_bij σ τ).1 hx) Sum.inl_ne_inr
    · rw [h1] at hx
      exact ⟨⟨x, Sum.inr_injective ((sumMap_bij σ τ).1 hx)⟩, rfl⟩

theorem mult_sum (f : ℕ → R) : mult f (Perm.sumCongr σ τ) = mult f σ * mult f τ := by
  classical
  unfold mult
  rw [← Fintype.prod_equiv (Equiv.ofBijective _ (sumMap_bij σ τ))
    (fun q => f (Nat.card {x : α ⊕ β // (Quotient.mk _ x : Orb (Perm.sumCongr σ τ)) = sumMap σ τ q})) _ (fun q => rfl),
    Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl (fun q _ => by rw [card_inl σ τ q])
  · exact Finset.prod_congr rfl (fun q _ => by rw [card_inr σ τ q])

theorem len_sum : len (Perm.sumCongr σ τ) = len σ + len τ := by
  have h1 := Nat.card_congr (Equiv.ofBijective _ (sumMap_bij σ τ))
  rw [Nat.card_sum] at h1
  have h2 := len_add (Perm.sumCongr σ τ)
  have h3 := len_add σ
  have h4 := len_add τ
  rw [Fintype.card_sum] at h2
  omega

theorem conv_def {γ : Type} [Fintype γ] [I : Fintype (Perm γ)] (F G : Perm γ → R) (ρ : Perm γ) :
    conv F G ρ = ∑ π ∈ @Finset.univ (Perm γ) I, if len π + len (π⁻¹ * ρ) = len ρ then F π * G (π⁻¹ * ρ) else 0 := by
  unfold conv
  exact Finset.sum_congr (Finset.ext (fun x => by simp only [Finset.mem_univ])) (fun π _ => rfl)

theorem conv_sum (f g : ℕ → R) : conv (mult f) (mult g) (Perm.sumCongr σ τ) =
    conv (mult f) (mult g) σ * conv (mult f) (mult g) τ := by
  classical
  rw [conv_def _ _ (Perm.sumCongr σ τ), conv_def _ _ σ, conv_def _ _ τ]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (Perm.sumCongrHom α β) Perm.sumCongrHom_injective _ _ (fun π hπ => ?_) (fun p => ?_)
  · rw [if_neg]
    intro h
    apply hπ
    have h1 := geodesic h
    have h2 : (Sum.elim (fun _ => 1) (fun _ => 0) : α ⊕ β → ℚ) ∈ Fix (Perm.sumCongr σ τ) := by
      rw [mem_fix]
      rintro (x | x) <;> rfl
    have h3 := (mem_fix _ _).1 (h1 h2)
    have h4 : Set.MapsTo π (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨x, rfl⟩
      have h5 := h3 (Sum.inl x)
      rcases h6 : π (Sum.inl x) with y | y
      · exact ⟨y, rfl⟩
      · rw [h6] at h5
        exact absurd h5 (by simp)
    exact Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h4
  · obtain ⟨p, q⟩ := p
    have e : (Perm.sumCongr p q)⁻¹ * Perm.sumCongr σ τ = Perm.sumCongr (p⁻¹ * σ) (q⁻¹ * τ) := by
      rw [Perm.sumCongr_inv, Perm.sumCongr_mul]
    show _ = if len (Perm.sumCongr p q) + len ((Perm.sumCongr p q)⁻¹ * Perm.sumCongr σ τ) = len (Perm.sumCongr σ τ) then
      mult f (Perm.sumCongr p q) * mult g ((Perm.sumCongr p q)⁻¹ * Perm.sumCongr σ τ) else 0
    rw [e, len_sum, len_sum, len_sum, mult_sum, mult_sum]
    have h1 := len_tri p σ
    have h2 := len_tri q τ
    by_cases c1 : len p + len (p⁻¹ * σ) = len σ
    · by_cases c2 : len q + len (q⁻¹ * τ) = len τ
      · have c : len p + len q + (len (p⁻¹ * σ) + len (q⁻¹ * τ)) = len σ + len τ := by omega
        rw [if_pos c1, if_pos c2, if_pos c]
        ring
      · have c : ¬ (len p + len q + (len (p⁻¹ * σ) + len (q⁻¹ * τ)) = len σ + len τ) := by omega
        rw [if_neg c2, if_neg c, mul_zero]
    · have c : ¬ (len p + len q + (len (p⁻¹ * σ) + len (q⁻¹ * τ)) = len σ + len τ) := by omega
      rw [if_neg c1, if_neg c, zero_mul]

end sums

/-! ### Transitive permutations -/

theorem mult_trans (f : ℕ → R) (τ : Perm α) (x : α) (h : ∀ y, τ.SameCycle x y) : mult f τ = f (Fintype.card α) := by
  classical
  have h1 : ∀ q : Orb τ, q = Quotient.mk _ x := by
    intro q
    induction q using Quotient.inductionOn with | _ y
    exact (mk_eq _ _ _).2 (h y).symm
  have hs : Subsingleton (Orb τ) := ⟨fun p q => (h1 p).trans (h1 q).symm⟩
  unfold mult
  rw [Fintype.prod_subsingleton _ (Quotient.mk _ x), Nat.card_congr (Equiv.subtypeUnivEquiv (fun y => h1 _)),
    Nat.card_eq_fintype_card]

theorem rot_trans {n : ℕ} (x y : Fin n) : (finRotate n).SameCycle x y := by
  rcases n with _ | _ | n
  · exact x.elim0
  · have h1 : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Subsingleton.elim x y]
  · have hs : ∀ z : Fin (n + 2), finRotate (n + 2) z ≠ z := by
      intro z
      rw [← Perm.mem_support, support_finRotate]
      exact Finset.mem_univ z
    exact isCycle_finRotate.sameCycle (hs x) (hs y)

theorem mult_rot (f : ℕ → R) {n : ℕ} (hn : 0 < n) : mult f (finRotate n) = f n := by
  rw [mult_trans f _ (⟨0, hn⟩ : Fin n) (rot_trans _), Fintype.card_fin]

theorem rot_conj (n : ℕ) (t : Perm (Fin n)) (ht : ∀ x y, t.SameCycle x y) : IsConj (finRotate n) t := by
  classical
  rcases n with _ | _ | n
  · rw [Subsingleton.elim t (finRotate 0)]
  · have h1 : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have h2 : t = finRotate (0 + 1) := Equiv.ext (fun x => Subsingleton.elim _ _)
    rw [h2]
  · have hs : ∀ z, t z ≠ z := by
      intro z hz
      have h1 : ∀ y, y = z := by
        intro y
        obtain ⟨i, hi⟩ := ht z y
        rw [Perm.zpow_apply_eq_self_of_apply_eq_self hz] at hi
        exact hi.symm
      have h2 := (h1 0).trans (h1 1).symm
      exact absurd h2 (by simp)
    have hcy : t.IsCycle := ⟨0, hs 0, fun y _ => ht 0 y⟩
    have hsu : t.support = Finset.univ := by
      ext z
      simp [hs z]
    rw [Perm.isConj_iff_cycleType_eq, cycleType_finRotate, hcy.cycleType, hsu, Finset.card_univ, Fintype.card_fin]

theorem conj_rot (τ : Perm α) (h : ∀ x y, τ.SameCycle x y) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ x, e (finRotate _ x) = τ (e x) := by
  classical
  obtain ⟨t, h0⟩ : ∃ t : Perm (Fin (Fintype.card α)), ∀ x, (Fintype.equivFin α).symm (t x) =
      τ ((Fintype.equivFin α).symm x) := ⟨(Fintype.equivFin α).permCongr τ, fun x => by simp⟩
  have ht : ∀ x y, t.SameCycle x y :=
    fun x y => sc_inj (Fintype.equivFin α).symm (Fintype.equivFin α).symm.injective t τ h0 (h _ _)
  obtain ⟨c, hc⟩ := isConj_iff.1 (rot_conj _ t ht)
  refine ⟨c.trans (Fintype.equivFin α).symm, fun x => ?_⟩
  have h1 : c * finRotate _ = t * c := by
    rw [← hc, inv_mul_cancel_right]
  have h2 : c (finRotate _ x) = t (c x) := congrArg (fun u : Perm (Fin (Fintype.card α)) => u x) h1
  rw [Equiv.trans_apply, Equiv.trans_apply, ← h0, h2]

/-! ### The convolution is multiplicative -/

theorem conv_pt (F G : Perm α → R) (σ : Perm α) (h : ∀ π : Perm α, π = σ) : conv F G σ = F σ * G 1 := by
  classical
  unfold conv
  rw [Fintype.sum_eq_single σ (fun π hπ => absurd (h π) hπ), inv_mul_cancel, len_one, add_zero, if_pos rfl]

theorem conv_mult (f g : ℕ → R) (N : ℕ) : ∀ (α : Type) [Fintype α] (σ : Perm α), Fintype.card α = N →
    conv (mult f) (mult g) σ = mult (OMA.S_mo_348592.star f g) σ := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro α _ σ hN
    rcases isEmpty_or_nonempty α with he | ⟨⟨a⟩⟩
    · have h1 : ∀ (k : ℕ → R) (π : Perm α), mult k π = 1 := by
        intro k π
        unfold mult
        refine Finset.prod_eq_one (fun q _ => ?_)
        induction q using Quotient.inductionOn with | _ x
        exact isEmptyElim x
      rw [conv_pt _ _ σ (fun π => Equiv.ext (fun x => isEmptyElim x)), h1, h1, h1, mul_one]
    · let p : α → Prop := fun x => σ.SameCycle a x
      have hp : ∀ x, p (σ x) ↔ p x := fun x => Perm.sameCycle_apply_right
      have hp' : ∀ x, ¬ p (σ x) ↔ ¬ p x := fun x => not_congr (hp x)
      let s1 : Perm {x // p x} := σ.subtypePerm hp
      let s2 : Perm {x // ¬ p x} := σ.subtypePerm hp'
      have h1 : ∀ x, Equiv.sumCompl p (Perm.sumCongr s1 s2 x) = σ (Equiv.sumCompl p x) := by
        rintro (x | x) <;> rfl
      rw [← conv_equiv f g (Equiv.sumCompl p) h1, ← mult_equiv (OMA.S_mo_348592.star f g) (Equiv.sumCompl p) h1, conv_sum, mult_sum]
      have hlt : Fintype.card {x // ¬ p x} < N := by
        rw [← hN]
        exact Fintype.card_subtype_lt (x := a) (fun h => h (Perm.SameCycle.refl σ a))
      rw [ih _ hlt _ s2 rfl]
      congr 1
      have h2 : ∀ x y : {x // p x}, s1.SameCycle x y := by
        intro x y
        exact sc_inj Subtype.val Subtype.val_injective s1 σ (fun _ => rfl) (x.2.symm.trans y.2)
      obtain ⟨e, he⟩ := conj_rot s1 h2
      rw [← conv_equiv f g e he, mult_trans (OMA.S_mo_348592.star f g) s1 ⟨a, Perm.SameCycle.refl σ a⟩ (h2 _)]
      rfl

/-! ### The laws -/

theorem conv_assoc (F G H : Perm α → R) (σ : Perm α) : conv (conv F G) H σ = conv F (conv G H) σ := by
  classical
  have e1 : conv (conv F G) H σ = ∑ π : Perm α, ∑ κ : Perm α,
      if len κ + len (κ⁻¹ * π) + len (π⁻¹ * σ) = len σ then F κ * G (κ⁻¹ * π) * H (π⁻¹ * σ) else 0 := by
    unfold conv
    refine Finset.sum_congr rfl (fun π _ => ?_)
    have h1 := len_tri π σ
    split_ifs with h
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun κ _ => ?_)
      have h2 := len_tri κ π
      by_cases h3 : len κ + len (κ⁻¹ * π) = len π
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega), zero_mul]
    · symm
      refine Finset.sum_eq_zero (fun κ _ => ?_)
      have h2 := len_tri κ π
      rw [if_neg (by omega)]
  have e2 : conv F (conv G H) σ = ∑ κ : Perm α, ∑ μ : Perm α,
      if len κ + len μ + len (μ⁻¹ * (κ⁻¹ * σ)) = len σ then F κ * G μ * H (μ⁻¹ * (κ⁻¹ * σ)) else 0 := by
    unfold conv
    refine Finset.sum_congr rfl (fun κ _ => ?_)
    have h1 := len_tri κ σ
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun μ _ => ?_)
      have h2 := len_tri μ (κ⁻¹ * σ)
      by_cases h3 : len μ + len (μ⁻¹ * (κ⁻¹ * σ)) = len (κ⁻¹ * σ)
      · rw [if_pos h3, if_pos (by omega), mul_assoc]
      · rw [if_neg h3, if_neg (by omega), mul_zero]
    · symm
      refine Finset.sum_eq_zero (fun μ _ => ?_)
      have h2 := len_tri μ (κ⁻¹ * σ)
      rw [if_neg (by omega)]
  rw [e1, e2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun κ _ => ?_)
  refine (Fintype.sum_equiv (Equiv.mulLeft κ) _ _ (fun μ => ?_)).symm
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_assoc μ⁻¹ κ⁻¹ σ]

theorem conv_comm (f g : ℕ → R) (σ : Perm α) : conv (mult f) (mult g) σ = conv (mult g) (mult f) σ := by
  classical
  unfold conv
  refine Fintype.sum_equiv (Equiv.divLeft σ) _ _ (fun π => ?_)
  have e1 : (Equiv.divLeft σ π)⁻¹ * σ = π := by
    rw [Equiv.divLeft_apply, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have e2 : ∀ x, π ((π⁻¹ * σ) x) = (Equiv.divLeft σ π) (π x) := by
    intro x
    rw [Equiv.divLeft_apply, div_eq_mul_inv, ← Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel_left,
      inv_mul_cancel_right]
  rw [e1, len_equiv π e2, mult_equiv g π e2, mul_comm (mult f π), add_comm (len π)]

theorem star_zero (f g : ℕ → R) : OMA.S_mo_348592.star f g 0 = 1 := by
  have h := conv_mult f g 0 (Fin 0) (finRotate 0) (Fintype.card_fin 0)
  unfold OMA.S_mo_348592.star
  rw [h]
  unfold mult
  refine Finset.prod_eq_one (fun q _ => ?_)
  induction q using Quotient.inductionOn with | _ x
  exact x.elim0

theorem star_one (f g : ℕ → R) : OMA.S_mo_348592.star f g 1 = f 1 * g 1 := by
  have h3 : ∀ (k : ℕ → R) (π : Perm (Fin 1)), mult k π = k 1 := by
    intro k π
    rw [Subsingleton.elim π (finRotate 1), mult_rot k one_pos]
  unfold OMA.S_mo_348592.star
  rw [conv_pt _ _ _ (fun π => Subsingleton.elim _ _), h3, h3]

theorem mult_zero_pts (f : ℕ → R) (σ : Perm (Fin 0)) : mult f σ = 1 := by
  unfold mult
  refine Finset.prod_eq_one (fun q _ => ?_)
  induction q using Quotient.inductionOn with | _ x
  exact x.elim0

/-- the value of a multiplicative function at the identity -/
theorem mult_one (f : ℕ → R) (hf : f 1 = 1) : mult f (1 : Perm α) = 1 := by
  classical
  unfold mult
  refine Finset.prod_eq_one (fun q _ => ?_)
  induction q using Quotient.inductionOn with | _ x
  have h1 : Nat.card {y : α // (Quotient.mk _ y : Orb (1 : Perm α)) = Quotient.mk _ x} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun y z => ?_⟩, ⟨⟨x, rfl⟩⟩⟩
    have hy := Perm.sameCycle_one.1 ((mk_eq _ _ _).1 y.2)
    have hz := Perm.sameCycle_one.1 ((mk_eq _ _ _).1 z.2)
    exact Subtype.ext (hy.trans hz.symm)
  rw [h1, hf]

theorem mult_unit {ρ : Perm α} (h : ρ ≠ 1) : mult (unit R) ρ = 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, ρ x ≠ x := by
    by_contra h1
    push Not at h1
    exact h (Equiv.ext h1)
  unfold mult
  refine Finset.prod_eq_zero (Finset.mem_univ (Quotient.mk _ x)) ?_
  unfold unit
  rw [if_neg]
  intro h1
  rw [Finite.card_le_one_iff_subsingleton] at h1
  have h2 : (Quotient.mk _ (ρ x) : Orb ρ) = Quotient.mk _ x :=
    (mk_eq _ _ _).2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl ρ x))
  exact hx (congrArg Subtype.val (Subsingleton.elim (⟨ρ x, h2⟩ : {y : α // (Quotient.mk _ y : Orb ρ) = Quotient.mk _ x})
    ⟨x, rfl⟩))

theorem unit_char : IsChar (unit R) := by
  constructor <;> simp [unit]

theorem conv_unit (f : ℕ → R) (σ : Perm α) : conv (mult f) (mult (unit R)) σ = mult f σ := by
  classical
  unfold conv
  rw [Fintype.sum_eq_single σ, inv_mul_cancel, len_one, add_zero, if_pos rfl, mult_one _ unit_char.2, mul_one]
  intro π hπ
  have h1 : π⁻¹ * σ ≠ 1 := by
    intro h2
    exact hπ (inv_mul_eq_one.1 h2)
  rw [mult_unit h1, mul_zero, ite_self]

theorem star_unit (f : ℕ → R) (hf : IsChar f) : OMA.S_mo_348592.star f (unit R) = f := by
  funext n
  unfold OMA.S_mo_348592.star
  rw [conv_unit]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mult_zero_pts, hf.1]
  · exact mult_rot f hn

/-! ### Inverses -/

open Classical in
/-- the part of the convolution without the identity -/
noncomputable def rest (F G : Perm α → R) (σ : Perm α) : R :=
  ∑ π : Perm α, if π ≠ 1 ∧ len π + len (π⁻¹ * σ) = len σ then F π * G (π⁻¹ * σ) else 0

theorem conv_rest (F G : Perm α → R) (σ : Perm α) : conv F G σ = F 1 * G σ + rest F G σ := by
  classical
  have h1 : ∀ π : Perm α, (if len π + len (π⁻¹ * σ) = len σ then F π * G (π⁻¹ * σ) else 0) =
      (if π = 1 then F 1 * G σ else 0) +
      (if π ≠ 1 ∧ len π + len (π⁻¹ * σ) = len σ then F π * G (π⁻¹ * σ) else 0) := by
    intro π
    by_cases hπ : π = 1
    · subst hπ
      rw [inv_one, one_mul, len_one, zero_add, if_pos rfl, if_pos rfl, if_neg (fun h => h.1 rfl), add_zero]
    · rw [if_neg hπ, zero_add]
      by_cases hc : len π + len (π⁻¹ * σ) = len σ
      · rw [if_pos hc, if_pos ⟨hπ, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
  unfold conv rest
  rw [Finset.sum_congr rfl (fun π _ => h1 π), Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem rest_congr (F G G' : Perm α → R) (σ : Perm α)
    (h : ∀ π : Perm α, π ≠ 1 → len π + len (π⁻¹ * σ) = len σ → G (π⁻¹ * σ) = G' (π⁻¹ * σ)) :
    rest F G σ = rest F G' σ := by
  classical
  unfold rest
  refine Finset.sum_congr rfl (fun π _ => ?_)
  split_ifs with h1
  · rw [h π h1.1 h1.2]
  · rfl

theorem rest_sub (F G : Perm α → R) (σ : Perm α) (h : ∀ π : Perm α, π = 1) : rest F G σ = 0 := by
  classical
  unfold rest
  exact Finset.sum_eq_zero (fun π _ => if_neg (fun h1 => h1.1 (h π)))

open Classical in
/-- the inverse sequence, by recursion -/
noncomputable def inv (f : ℕ → R) (n : ℕ) : R :=
  unit R n - rest (mult f) (mult (fun k => if _h : k < n then inv f k else 0)) (finRotate n)
termination_by n

theorem inv_eq (f : ℕ → R) (n : ℕ) : inv f n =
    unit R n - rest (mult f) (mult (fun k => if k < n then inv f k else 0)) (finRotate n) := by
  rw [inv]
  simp only [dite_eq_ite]

theorem size_lt {n : ℕ} {π : Perm (Fin n)} (hπ : π ≠ 1)
    (h : len π + len (π⁻¹ * finRotate n) = len (finRotate n)) (q : Orb (π⁻¹ * finRotate n)) :
    Nat.card {x : Fin n // (Quotient.mk _ x : Orb (π⁻¹ * finRotate n)) = q} < n := by
  classical
  by_contra h1
  have h2 : ∀ x : Fin n, (Quotient.mk _ x : Orb (π⁻¹ * finRotate n)) = q := by
    intro x
    by_contra h3
    have h4 := Fintype.card_subtype_lt (p := fun x : Fin n => (Quotient.mk _ x : Orb (π⁻¹ * finRotate n)) = q) h3
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at h4
    exact h1 h4
  have h3 : Subsingleton (Orb (π⁻¹ * finRotate n)) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | _ x
    induction b using Quotient.inductionOn with | _ y
    exact (h2 x).trans (h2 y).symm
  have h4 : Nat.card (Orb (π⁻¹ * finRotate n)) ≤ 1 := Finite.card_le_one_iff_subsingleton.2 h3
  have h5 : 0 < Nat.card (Orb (finRotate n)) := by
    induction q using Quotient.inductionOn with | _ x
    have : Nonempty (Orb (finRotate n)) := ⟨Quotient.mk _ x⟩
    exact Nat.card_pos
  have h6 := len_add (π⁻¹ * finRotate n)
  have h7 := len_add (finRotate n)
  exact hπ (eq_one_of_len (by omega))

theorem inv_char (f : ℕ → R) : IsChar (inv f) := by
  have h : ∀ n ≤ 1, inv f n = 1 := by
    intro n hn
    have hs : Subsingleton (Fin n) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_fin]
      exact hn
    rw [inv_eq, rest_sub _ _ _ (fun π => Subsingleton.elim _ _), sub_zero, unit, if_pos hn]
  exact ⟨h 0 zero_le_one, h 1 le_rfl⟩

theorem star_inv (f : ℕ → R) (hf : IsChar f) : OMA.S_mo_348592.star f (inv f) = unit R := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [star_zero]
    simp [unit]
  · have h1 : rest (mult f) (mult (inv f)) (finRotate n) =
        rest (mult f) (mult (fun k => if k < n then inv f k else 0)) (finRotate n) := by
      refine rest_congr _ _ _ _ (fun π hπ hc => ?_)
      unfold mult
      refine Finset.prod_congr rfl (fun q _ => ?_)
      beta_reduce
      rw [if_pos (size_lt hπ hc q)]
    unfold OMA.S_mo_348592.star
    rw [conv_rest, mult_one f hf.2, one_mul, mult_rot _ hn, h1]
    linear_combination inv_eq f n

end OMA.P348592

theorem OMA.solution : type_of% @OMA.S_mo_348592.main := by
  intro R _
  have key : ∀ (f g : ℕ → R) (n : ℕ), conv (mult f) (mult g) = (mult (OMA.S_mo_348592.star f g) : Equiv.Perm (Fin n) → R) :=
    fun f g n => funext fun σ => OMA.P348592.conv_mult f g _ (Fin n) σ rfl
  refine ⟨fun f g α _ σ => OMA.P348592.conv_mult f g _ α σ rfl, fun f g h => ?_, fun f g => ?_, fun f g hf hg => ?_,
    ⟨OMA.P348592.unit_char, OMA.P348592.star_unit⟩,
    fun f hf => ⟨OMA.P348592.inv f, OMA.P348592.inv_char f, OMA.P348592.star_inv f hf⟩⟩
  · funext n
    show conv (mult (OMA.S_mo_348592.star f g)) (mult h) (finRotate n) = conv (mult f) (mult (OMA.S_mo_348592.star g h)) (finRotate n)
    rw [← key, ← key, OMA.P348592.conv_assoc]
  · funext n
    exact OMA.P348592.conv_comm f g (finRotate n)
  · exact ⟨OMA.P348592.star_zero f g, by rw [OMA.P348592.star_one, hf.2, hg.2, mul_one]⟩
