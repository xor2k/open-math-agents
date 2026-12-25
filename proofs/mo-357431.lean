import OMAStatements.S_mo_357431
import Mathlib

open CategoryTheory Opposite TopologicalSpace OMA.S_mo_357431

namespace Aux357431

section linalg
variable {k H H' B B' : Type} [Field k] [AddCommGroup H] [AddCommGroup H'] [AddCommGroup B] [AddCommGroup B']
  [Module k H] [Module k H'] [Module k B] [Module k B']

theorem split (f : H →ₗ[k] B) (f' : H' →ₗ[k] B') (b : B ≃ₗ[k] B')
    (hr : ∀ y, y ∈ LinearMap.range f ↔ b y ∈ LinearMap.range f') (κ : LinearMap.ker f ≃ₗ[k] LinearMap.ker f') :
    ∃ e : H ≃ₗ[k] H', ∀ x, f' (e x) = b (f x) := by
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := f'.rangeRestrict.exists_rightInverse_of_surjective f'.range_rangeRestrict
  have h1 : ∀ y : LinearMap.range f, f (g y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hg y)
  have h1' : ∀ y : LinearMap.range f', f' (g' y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hg' y)
  let β : LinearMap.range f →ₗ[k] LinearMap.range f' :=
    LinearMap.codRestrict _ (b.toLinearMap ∘ₗ (LinearMap.range f).subtype) (fun y => (hr y).1 y.2)
  let β' : LinearMap.range f' →ₗ[k] LinearMap.range f :=
    LinearMap.codRestrict _ (b.symm.toLinearMap ∘ₗ (LinearMap.range f').subtype) (fun y => (hr _).2 (by simp))
  let p : H →ₗ[k] LinearMap.ker f := LinearMap.codRestrict _ (LinearMap.id - g ∘ₗ f.rangeRestrict) (fun x => by
    have := h1 (f.rangeRestrict x)
    simp [LinearMap.mem_ker, this])
  let p' : H' →ₗ[k] LinearMap.ker f' := LinearMap.codRestrict _ (LinearMap.id - g' ∘ₗ f'.rangeRestrict) (fun x => by
    have := h1' (f'.rangeRestrict x)
    simp [LinearMap.mem_ker, this])
  let u : H →ₗ[k] H' := (LinearMap.ker f').subtype ∘ₗ κ.toLinearMap ∘ₗ p + g' ∘ₗ β ∘ₗ f.rangeRestrict
  let u' : H' →ₗ[k] H := (LinearMap.ker f).subtype ∘ₗ κ.symm.toLinearMap ∘ₗ p' + g ∘ₗ β' ∘ₗ f'.rangeRestrict
  have fu : ∀ x, f' (u x) = b (f x) := by
    intro x
    have e1 : f' ((κ (p x) : LinearMap.ker f') : H') = 0 := (κ (p x)).2
    have e2 := h1' (β (f.rangeRestrict x))
    change f' (((κ (p x) : LinearMap.ker f') : H') + g' (β (f.rangeRestrict x))) = _
    rw [map_add, e1, e2, zero_add]
    rfl
  have fu' : ∀ x, f (u' x) = b.symm (f' x) := by
    intro x
    have e1 : f ((κ.symm (p' x) : LinearMap.ker f) : H) = 0 := (κ.symm (p' x)).2
    have e2 := h1 (β' (f'.rangeRestrict x))
    change f (((κ.symm (p' x) : LinearMap.ker f) : H) + g (β' (f'.rangeRestrict x))) = _
    rw [map_add, e1, e2, zero_add]
    rfl
  have pu : ∀ x, p' (u x) = κ (p x) := by
    intro x
    apply Subtype.ext
    change u x - g' (f'.rangeRestrict (u x)) = _
    have : f'.rangeRestrict (u x) = β (f.rangeRestrict x) := Subtype.ext (fu x)
    rw [this]
    change (((κ (p x) : LinearMap.ker f') : H') + g' (β (f.rangeRestrict x))) - _ = _
    abel
  have pu' : ∀ x, p (u' x) = κ.symm (p' x) := by
    intro x
    apply Subtype.ext
    change u' x - g (f.rangeRestrict (u' x)) = _
    have : f.rangeRestrict (u' x) = β' (f'.rangeRestrict x) := Subtype.ext (fu' x)
    rw [this]
    change (((κ.symm (p' x) : LinearMap.ker f) : H) + g (β' (f'.rangeRestrict x))) - _ = _
    abel
  refine ⟨LinearEquiv.ofLinear u u' ?_ ?_, fu⟩
  · apply LinearMap.ext
    intro x
    change ((κ (p (u' x)) : LinearMap.ker f') : H') + g' (β (f.rangeRestrict (u' x))) = x
    have : β (f.rangeRestrict (u' x)) = f'.rangeRestrict x := by
      apply Subtype.ext
      change b (f (u' x)) = f' x
      rw [fu', b.apply_symm_apply]
    rw [this, pu', κ.apply_symm_apply]
    change (x - g' (f'.rangeRestrict x)) + _ = x
    abel
  · apply LinearMap.ext
    intro x
    change ((κ.symm (p' (u x)) : LinearMap.ker f) : H) + g (β' (f'.rangeRestrict (u x))) = x
    have : β' (f'.rangeRestrict (u x)) = f.rangeRestrict x := by
      apply Subtype.ext
      change b.symm (f' (u x)) = f x
      rw [fu, b.symm_apply_apply]
    rw [this, pu, κ.symm_apply_apply]
    change (x - g (f.rangeRestrict x)) + _ = x
    abel

theorem kerIso {L L' M M' : Type} [AddCommGroup L] [AddCommGroup L'] [AddCommGroup M] [AddCommGroup M']
    [Module k L] [Module k L'] [Module k M] [Module k M']
    (d : L →ₗ[k] H) (d' : L' →ₗ[k] H') (l : L ≃ₗ[k] L') (h : ∀ y, d y = 0 ↔ d' (l y) = 0)
    (f : H →ₗ[k] B) (f' : H' →ₗ[k] B') (hf : ∀ x, f x = 0 ↔ ∃ y, d y = x) (hf' : ∀ x, f' x = 0 ↔ ∃ y, d' y = x) :
    Nonempty (LinearMap.ker f ≃ₗ[k] LinearMap.ker f') := by
  have e1 : LinearMap.ker f = LinearMap.range d := by ext x; simp [LinearMap.mem_ker, hf]
  have e2 : LinearMap.ker f' = LinearMap.range d' := by ext x; simp [LinearMap.mem_ker, hf']
  refine ⟨(LinearEquiv.ofEq _ _ e1).trans (d.quotKerEquivRange.symm.trans
    ((Submodule.Quotient.equiv _ _ l ?_).trans (d'.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ e2.symm))))⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).1 hx
  · intro hy
    exact ⟨l.symm y, (h _).2 (by simpa using hy), by simp⟩
theorem core {T T' U U' V V' I I' : Type} [AddCommGroup T] [AddCommGroup T'] [AddCommGroup U] [AddCommGroup U']
    [AddCommGroup V] [AddCommGroup V'] [AddCommGroup I] [AddCommGroup I']
    [mT : Module k T] [mT' : Module k T'] [mU : Module k U] [mU' : Module k U'] [mV : Module k V] [mV' : Module k V']
    (rU : T →+ U) (rV : T →+ V) (iU : U →+ I) (iV : V →+ I) (rU' : T' →+ U') (rV' : T' →+ V') (iU' : U' →+ I') (iV' : V' →+ I')
    (a : U ≃+ U') (b : V ≃+ V') (l : I ≃+ I')
    (hrU : ∀ (c : k) x, rU (c • x) = c • rU x) (hrV : ∀ (c : k) x, rV (c • x) = c • rV x)
    (hrU' : ∀ (c : k) x, rU' (c • x) = c • rU' x) (hrV' : ∀ (c : k) x, rV' (c • x) = c • rV' x)
    (ha : ∀ (c : k) x, a (c • x) = c • a x) (hb : ∀ (c : k) x, b (c • x) = c • b x)
    (hla : ∀ x, l (iU x) = iU' (a x)) (hlb : ∀ x, l (iV x) = iV' (b x))
    (h0 : ∀ x, iU (rU x) = iV (rV x)) (h0' : ∀ x, iU' (rU' x) = iV' (rV' x))
    (h1 : ∀ u v, iU u = iV v → ∃ x, rU x = u ∧ rV x = v) (h1' : ∀ u v, iU' u = iV' v → ∃ x, rU' x = u ∧ rV' x = v)
    (hκ : ∀ (f : T →ₗ[k] U × V) (f' : T' →ₗ[k] U' × V'), (∀ x, f x = (rU x, rV x)) → (∀ x, f' x = (rU' x, rV' x)) →
      Nonempty (LinearMap.ker f ≃ₗ[k] LinearMap.ker f')) :
    ∃ e : T ≃+ T', (∀ (c : k) x, e (c • x) = c • e x) ∧ (∀ x, a (rU x) = rU' (e x)) ∧ (∀ x, b (rV x) = rV' (e x)) := by
  let f : T →ₗ[k] U × V :=
    { toFun := fun x => (rU x, rV x)
      map_add' := fun x y => Prod.ext (map_add _ x y) (map_add _ x y)
      map_smul' := fun c x => Prod.ext (hrU c x) (hrV c x) }
  let f' : T' →ₗ[k] U' × V' :=
    { toFun := fun x => (rU' x, rV' x)
      map_add' := fun x y => Prod.ext (map_add _ x y) (map_add _ x y)
      map_smul' := fun c x => Prod.ext (hrU' c x) (hrV' c x) }
  let β : (U × V) ≃ₗ[k] (U' × V') :=
    { a.prodCongr b with map_smul' := fun c x => Prod.ext (ha c x.1) (hb c x.2) }
  obtain ⟨κ⟩ := hκ f f' (fun _ => rfl) (fun _ => rfl)
  have hr : ∀ y, y ∈ LinearMap.range f ↔ β y ∈ LinearMap.range f' := by
    rintro ⟨u, v⟩
    have e1 : (u, v) ∈ LinearMap.range f ↔ iU u = iV v := by
      constructor
      · rintro ⟨x, hx⟩
        rw [← show rU x = u from congrArg Prod.fst hx, ← show rV x = v from congrArg Prod.snd hx, h0]
      · intro h
        obtain ⟨x, h2, h3⟩ := h1 u v h
        exact ⟨x, Prod.ext h2 h3⟩
    have e2 : β (u, v) ∈ LinearMap.range f' ↔ iU' (a u) = iV' (b v) := by
      constructor
      · rintro ⟨x, hx⟩
        rw [← show rU' x = a u from congrArg Prod.fst hx, ← show rV' x = b v from congrArg Prod.snd hx, h0']
      · intro h
        obtain ⟨x, h2, h3⟩ := h1' _ _ h
        exact ⟨x, Prod.ext h2 h3⟩
    rw [e1, e2, ← hla, ← hlb]
    exact l.injective.eq_iff.symm
  obtain ⟨e, he⟩ := split f f' β hr κ
  exact ⟨e.toAddEquiv, fun c x => e.map_smul c x, fun x => (congrArg Prod.fst (he x)).symm, fun x => (congrArg Prod.snd (he x)).symm⟩

theorem ker0 {T T' U U' V V' : Type} [AddCommGroup T] [AddCommGroup T'] [AddCommGroup U] [AddCommGroup U']
    [AddCommGroup V] [AddCommGroup V']
    [mT : Module k T] [mT' : Module k T'] [mU : Module k U] [mU' : Module k U'] [mV : Module k V] [mV' : Module k V']
    (rU : T →+ U) (rV : T →+ V) (rU' : T' →+ U') (rV' : T' →+ V')
    (h : ∀ x, rU x = 0 → rV x = 0 → x = 0) (h' : ∀ x, rU' x = 0 → rV' x = 0 → x = 0)
    (f : T →ₗ[k] U × V) (f' : T' →ₗ[k] U' × V') (hf : ∀ x, f x = (rU x, rV x)) (hf' : ∀ x, f' x = (rU' x, rV' x)) :
      Nonempty (LinearMap.ker f ≃ₗ[k] LinearMap.ker f') := by
  have h1 : LinearMap.ker f = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
    h x (congrArg Prod.fst ((hf x).symm.trans hx)) (congrArg Prod.snd ((hf x).symm.trans hx))
  have h2 : LinearMap.ker f' = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
    h' x (congrArg Prod.fst ((hf' x).symm.trans hx)) (congrArg Prod.snd ((hf' x).symm.trans hx))
  rw [h1, h2]
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

theorem kerS {T T' U U' V V' I I' U0 U0' V0 V0' : Type} [AddCommGroup T] [AddCommGroup T'] [AddCommGroup U] [AddCommGroup U']
    [AddCommGroup V] [AddCommGroup V'] [AddCommGroup I] [AddCommGroup I'] [AddCommGroup U0] [AddCommGroup U0']
    [AddCommGroup V0] [AddCommGroup V0']
    [mT : Module k T] [mT' : Module k T'] [mU : Module k U] [mU' : Module k U'] [mV : Module k V] [mV' : Module k V']
    [mI : Module k I] [mI' : Module k I']
    (rU : T →+ U) (rV : T →+ V) (rU' : T' →+ U') (rV' : T' →+ V')
    (iU : U0 →+ I) (iV : V0 →+ I) (iU' : U0' →+ I') (iV' : V0' →+ I') (a : U0 ≃+ U0') (b : V0 ≃+ V0') (l : I ≃+ I')
    (d : I →+ T) (d' : I' →+ T')
    (hd : ∀ (c : k) x, d (c • x) = c • d x) (hd' : ∀ (c : k) x, d' (c • x) = c • d' x) (hl : ∀ (c : k) x, l (c • x) = c • l x)
    (hla : ∀ x, l (iU x) = iU' (a x)) (hlb : ∀ x, l (iV x) = iV' (b x))
    (h2 : ∀ y, d y = 0 ↔ ∃ u v, iU u - iV v = y) (h2' : ∀ y, d' y = 0 ↔ ∃ u v, iU' u - iV' v = y)
    (h3 : ∀ x, (rU x = 0 ∧ rV x = 0) ↔ ∃ y, d y = x) (h3' : ∀ x, (rU' x = 0 ∧ rV' x = 0) ↔ ∃ y, d' y = x)
    (f : T →ₗ[k] U × V) (f' : T' →ₗ[k] U' × V') (hf : ∀ x, f x = (rU x, rV x)) (hf' : ∀ x, f' x = (rU' x, rV' x)) :
      Nonempty (LinearMap.ker f ≃ₗ[k] LinearMap.ker f') := by
  let δ : I →ₗ[k] T := { d with map_smul' := hd }
  let δ' : I' →ₗ[k] T' := { d' with map_smul' := hd' }
  let lam : I ≃ₗ[k] I' := { l with map_smul' := hl }
  refine kerIso (M := k) (M' := k) δ δ' lam ?_ f f' ?_ ?_
  · intro y
    refine (h2 y).trans (Iff.trans ?_ (h2' (l y)).symm)
    constructor
    · rintro ⟨u, v, rfl⟩
      exact ⟨a u, b v, by rw [← hla, ← hlb, ← map_sub]⟩
    · rintro ⟨u, v, h⟩
      refine ⟨a.symm u, b.symm v, l.injective ?_⟩
      rw [map_sub, hla, hlb, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]
  · intro x
    rw [hf]
    exact Iff.trans Prod.ext_iff (h3 x)
  · intro x
    rw [hf']
    exact Iff.trans Prod.ext_iff (h3' x)
end linalg

section sheaf
variable {k : Type} [Field k] {X : TopCat.{0}} {F : Sh X} (r : k →+* End F) (n : ℕ)

theorem scal_eq (V : Opens X) (c : k) (x : H F n V) :
    scal r n V c x = (show Abelian.Ext _ F n from x).comp (Abelian.Ext.mk₀ (r c)) (add_zero n) := rfl

/-- the vector space structure on cohomology -/
noncomputable abbrev modk (V : Opens X) : Module k (H F n V) where
  smul c x := scal r n V c x
  one_smul x := by
    change scal r n V 1 x = x
    rw [scal_eq, map_one]
    exact Abelian.Ext.comp_mk₀_id _
  mul_smul c d x := by
    change scal r n V (c * d) x = scal r n V c (scal r n V d x)
    rw [scal_eq, scal_eq, scal_eq, map_mul]
    refine Eq.trans ?_ (Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
    rw [Abelian.Ext.mk₀_comp_mk₀]
    rfl
  smul_zero c := map_zero (scal r n V c).hom
  smul_add c x y := map_add (scal r n V c).hom x y
  add_smul c d x := by
    change scal r n V (c + d) x = scal r n V c x + scal r n V d x
    rw [scal_eq, scal_eq, scal_eq, map_add, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
    rfl
  zero_smul x := by
    change scal r n V 0 x = 0
    rw [scal_eq, map_zero, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
    rfl

theorem res_scal {V W : Opens X} (h : V ≤ W) (c : k) (x : H F n W) :
    res F n h (scal r n W c x) = scal r n V c (res F n h x) :=
  (congrArg (fun φ : H F n W ⟶ H F n V => φ x)
    (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n).map (r c)).naturality (homOfLE h).op)).symm

/-- the Mayer-Vietoris square -/
noncomputable def sq (S : TwoStrata X) : (Opens.grothendieckTopology X).MayerVietorisSquare :=
  Opens.mayerVietorisSquare'
    { X₁ := S.U ⊓ S.N
      X₂ := S.U
      X₃ := S.N
      X₄ := ⊤
      f₁₂ := homOfLE inf_le_left
      f₁₃ := homOfLE inf_le_right
      f₂₄ := homOfLE le_top
      f₃₄ := homOfLE le_top
      fac := Subsingleton.elim _ _ } (by
        symm
        rw [eq_top_iff]
        intro x _
        by_cases hx : x ∈ S.Z
        · exact Or.inr (S.subset hx)
        · exact Or.inl hx) rfl

noncomputable def dl (S : TwoStrata X) (F : Sh X) (n : ℕ) : H F n (S.U ⊓ S.N) ⟶ H F (n + 1) ⊤ := (sq S).δ F n (n + 1) rfl

theorem dl_scal (S : TwoStrata X) (c : k) (x : H F n (S.U ⊓ S.N)) :
    dl S F n (scal r n _ c x) = scal r (n + 1) _ c (dl S F n x) := by
  exact (Abelian.Ext.comp_assoc_of_third_deg_zero (sq S).shortComplex_shortExact.extClass
    (show Abelian.Ext _ F n from x) (Abelian.Ext.mk₀ (r c)) (show 1 + n = n + 1 by omega)).symm

theorem ex1 (S : TwoStrata X) (F : Sh X) (n : ℕ) (u : H F n S.U) (v : H F n S.N)
    (h : res F n (inf_le_left : S.U ⊓ S.N ≤ S.U) u = res F n (inf_le_right : S.U ⊓ S.N ≤ S.N) v) :
    ∃ x : H F n ⊤, res F n le_top x = u ∧ res F n le_top x = v := by
  have hs := ((sq S).sequence_exact F n (n + 1) rfl).exact 0
  rw [ShortComplex.ab_exact_iff] at hs
  obtain ⟨x, hx⟩ := hs ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨u, v⟩)
    (((sq S).fromBiprod_biprodIsoProd_inv_apply F u v).trans (sub_eq_zero.2 h))
  have h2 := ((sq S).toBiprod_apply F x).symm.trans hx
  have h3 := (AddCommGrpCat.biprodIsoProd (H F n S.U) (H F n S.N)).symm.addCommGroupIsoToAddEquiv.injective h2
  exact ⟨x, congrArg Prod.fst h3, congrArg Prod.snd h3⟩

theorem ex2 (S : TwoStrata X) (F : Sh X) (n : ℕ) (y : H F n (S.U ⊓ S.N)) :
    dl S F n y = 0 ↔ ∃ (u : H F n S.U) (v : H F n S.N), res F n inf_le_left u - res F n inf_le_right v = y := by
  constructor
  · intro h
    have hs := ((sq S).sequence_exact F n (n + 1) rfl).exact 1
    rw [ShortComplex.ab_exact_iff] at hs
    obtain ⟨x, hx⟩ := hs y h
    obtain ⟨⟨u, v⟩, rfl⟩ := (AddCommGrpCat.biprodIsoProd (H F n S.U) (H F n S.N)).symm.addCommGroupIsoToAddEquiv.surjective x
    exact ⟨u, v, ((sq S).fromBiprod_biprodIsoProd_inv_apply F u v).symm.trans hx⟩
  · rintro ⟨u, v, rfl⟩
    have h1 := (sq S).fromBiprod_biprodIsoProd_inv_apply F (n := n) u v
    have h2 := congrArg (fun φ => φ ((AddCommGrpCat.biprodIsoProd (H F n S.U) (H F n S.N)).inv ⟨u, v⟩))
      ((sq S).fromBiprod_δ F n (n + 1) rfl)
    exact (congrArg (dl S F n) h1).symm.trans h2

theorem ex3 (S : TwoStrata X) (F : Sh X) (n : ℕ) (x : H F (n + 1) ⊤) :
    (res F (n + 1) (le_top : S.U ≤ ⊤) x = 0 ∧ res F (n + 1) (le_top : S.N ≤ ⊤) x = 0) ↔ ∃ y, dl S F n y = x := by
  constructor
  · rintro ⟨h1, h2⟩
    have hs := ((sq S).sequence_exact F n (n + 1) rfl).exact 2
    rw [ShortComplex.ab_exact_iff] at hs
    refine hs x (((sq S).toBiprod_apply F x).trans ?_)
    have : ((res F (n + 1) (le_top : S.U ≤ ⊤) x, res F (n + 1) (le_top : S.N ≤ ⊤) x) : H F (n + 1) S.U × H F (n + 1) S.N) = 0 :=
      Prod.ext h1 h2
    exact (congrArg (AddCommGrpCat.biprodIsoProd (H F (n + 1) S.U) (H F (n + 1) S.N)).inv this).trans (map_zero _)
  · rintro ⟨y, rfl⟩
    have h2 := congrArg (fun φ => φ y) ((sq S).δ_toBiprod F n (n + 1) rfl)
    have h3 := ((sq S).toBiprod_apply F (dl S F n y)).symm.trans h2
    have h4 := (AddCommGrpCat.biprodIsoProd (H F (n + 1) S.U) (H F (n + 1) S.N)).symm.addCommGroupIsoToAddEquiv.injective
      (h3.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩

theorem ex0 (S : TwoStrata X) (F : Sh X) (x : H F 0 ⊤)
    (h1 : res F 0 (le_top : S.U ≤ ⊤) x = 0) (h2 : res F 0 (le_top : S.N ≤ ⊤) x = 0) : x = 0 := by
  have h0 : (sq S).toBiprod F 0 x = 0 := by
    refine ((sq S).toBiprod_apply F x).trans ?_
    have : ((res F 0 (le_top : S.U ≤ ⊤) x, res F 0 (le_top : S.N ≤ ⊤) x) : H F 0 S.U × H F 0 S.N) = 0 := Prod.ext h1 h2
    exact (congrArg (AddCommGrpCat.biprodIsoProd (H F 0 S.U) (H F 0 S.N)).inv this).trans (map_zero _)
  have h3 := (sq S).biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply F x
  rw [h0, map_zero] at h3
  have h4 := h3.symm.trans (map_zero _)
  have hepi := (sq S).shortComplex_shortExact.epi_g
  obtain ⟨f, hf⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
  rw [← hf] at h4 ⊢
  have h5 := (Abelian.Ext.mk₀_bijective _ _).1 (((Abelian.Ext.mk₀_comp_mk₀ _ _).symm.trans h4).trans (Abelian.Ext.mk₀_zero _ _).symm)
  have h6 := Limits.zero_of_epi_comp _ h5
  rw [h6]
  exact Abelian.Ext.mk₀_zero _ _
end sheaf

theorem res_comm {X : TopCat.{0}} (S : TwoStrata X) (F : Sh X) (n : ℕ) (x : H F n ⊤) :
    res F n (inf_le_left : S.U ⊓ S.N ≤ S.U) (res F n le_top x) =
      res F n (inf_le_right : S.U ⊓ S.N ≤ S.N) (res F n le_top x) := by
  simp only [res, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem mainthm (k : Type) [Field k] (X X' : TopCat.{0}) (S : TwoStrata X) (S' : TwoStrata X') (F : Sh X) (F' : Sh X')
      (r : k →+* End F) (r' : k →+* End F') (D : StrataIso S S' r r') (n : ℕ) :
      ∃ e : H F n ⊤ ≃+ H F' n ⊤,
        (∀ c x, e (scal r n ⊤ c x) = scal r' n ⊤ c (e x)) ∧
        (∀ x, D.a n (res F n le_top x) = res F' n le_top (e x)) ∧
        (∀ x, D.b n (res F n le_top x) = res F' n le_top (e x)) := by
  have h0 : ∀ x : H F n ⊤, res F n (inf_le_left : S.U ⊓ S.N ≤ S.U) (res F n le_top x) =
      res F n (inf_le_right : S.U ⊓ S.N ≤ S.N) (res F n le_top x) := res_comm S F n
  have h0' : ∀ x : H F' n ⊤, res F' n (inf_le_left : S'.U ⊓ S'.N ≤ S'.U) (res F' n le_top x) =
      res F' n (inf_le_right : S'.U ⊓ S'.N ≤ S'.N) (res F' n le_top x) := res_comm S' F' n
  refine core (mT := modk r n ⊤) (mT' := modk r' n ⊤) (mU := modk r n S.U) (mU' := modk r' n S'.U)
    (mV := modk r n S.N) (mV' := modk r' n S'.N)
    (res F n (le_top : S.U ≤ ⊤)).hom (res F n (le_top : S.N ≤ ⊤)).hom
    (res F n (inf_le_left : S.U ⊓ S.N ≤ S.U)).hom (res F n (inf_le_right : S.U ⊓ S.N ≤ S.N)).hom
    (res F' n (le_top : S'.U ≤ ⊤)).hom (res F' n (le_top : S'.N ≤ ⊤)).hom
    (res F' n (inf_le_left : S'.U ⊓ S'.N ≤ S'.U)).hom (res F' n (inf_le_right : S'.U ⊓ S'.N ≤ S'.N)).hom
    (D.a n) (D.b n) (D.l n) (res_scal r n _) (res_scal r n _) (res_scal r' n _) (res_scal r' n _)
    (D.a_scal n) (D.b_scal n) (D.a_res n) (D.b_res n) h0 h0' (ex1 S F n) (ex1 S' F' n) ?_
  cases n with
  | zero =>
    exact ker0 (mT := modk r 0 ⊤) (mT' := modk r' 0 ⊤) (mU := modk r 0 S.U) (mU' := modk r' 0 S'.U)
      (mV := modk r 0 S.N) (mV' := modk r' 0 S'.N)
      (res F 0 (le_top : S.U ≤ ⊤)).hom (res F 0 (le_top : S.N ≤ ⊤)).hom
      (res F' 0 (le_top : S'.U ≤ ⊤)).hom (res F' 0 (le_top : S'.N ≤ ⊤)).hom (ex0 S F) (ex0 S' F')
  | succ n =>
    exact kerS (mT := modk r (n + 1) ⊤) (mT' := modk r' (n + 1) ⊤) (mU := modk r (n + 1) S.U) (mU' := modk r' (n + 1) S'.U)
      (mV := modk r (n + 1) S.N) (mV' := modk r' (n + 1) S'.N) (mI := modk r n (S.U ⊓ S.N)) (mI' := modk r' n (S'.U ⊓ S'.N))
      (res F (n + 1) (le_top : S.U ≤ ⊤)).hom (res F (n + 1) (le_top : S.N ≤ ⊤)).hom
      (res F' (n + 1) (le_top : S'.U ≤ ⊤)).hom (res F' (n + 1) (le_top : S'.N ≤ ⊤)).hom
      (res F n (inf_le_left : S.U ⊓ S.N ≤ S.U)).hom (res F n (inf_le_right : S.U ⊓ S.N ≤ S.N)).hom
      (res F' n (inf_le_left : S'.U ⊓ S'.N ≤ S'.U)).hom (res F' n (inf_le_right : S'.U ⊓ S'.N ≤ S'.N)).hom
      (D.a n) (D.b n) (D.l n) (dl S F n).hom (dl S' F' n).hom (dl_scal r n S) (dl_scal r' n S')
      (D.l_scal n) (D.a_res n) (D.b_res n) (ex2 S F n) (ex2 S' F' n) (ex3 S F n) (ex3 S' F' n)

end Aux357431

theorem OMA.solution : type_of% @OMA.S_mo_357431.main := Aux357431.mainthm
