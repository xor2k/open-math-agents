import OMAStatements.S_mo_394465
open OMA.S_mo_394465
open scoped TensorProduct

namespace OMA.Mo394465

abbrev FunAlg (I : Type) := I → ℚ

def ev {I : Type} (i : I) : FunAlg I →ₐ[ℚ] ℚ :=
  Pi.evalAlgHom ℚ (fun _ : I => ℚ) i

@[simp] lemma ev_apply {I : Type} (i : I) (x : FunAlg I) : ev i x = x i := rfl

@[simp] lemma ev_linear {I : Type} (i : I) (x : FunAlg I) :
    (ev i).toLinearMap x = x i := rfl

def pull {I J : Type} (f : I → J) : FunAlg J →ₐ[ℚ] FunAlg I :=
  AlgHom.pi fun i => ev (f i)

def pair {A B : Type} [AddCommMonoid A] [Module ℚ A] [AddCommMonoid B] [Module ℚ B]
    (p : A →ₗ[ℚ] ℚ) (q : B →ₗ[ℚ] ℚ) : A ⊗[ℚ] B →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map p q

@[simp] lemma pair_tmul {A B : Type} [AddCommMonoid A] [Module ℚ A]
    [AddCommMonoid B] [Module ℚ B]
    (p : A →ₗ[ℚ] ℚ) (q : B →ₗ[ℚ] ℚ) (a : A) (b : B) :
    pair p q (a ⊗ₜ[ℚ] b) = p a * q b := by
  simp [pair]

lemma pair_map {A B C D : Type} [AddCommMonoid A] [Module ℚ A]
    [AddCommMonoid B] [Module ℚ B] [AddCommMonoid C] [Module ℚ C]
    [AddCommMonoid D] [Module ℚ D]
    (p : C →ₗ[ℚ] ℚ) (q : D →ₗ[ℚ] ℚ) (f : A →ₗ[ℚ] C) (g : B →ₗ[ℚ] D)
    (z : A ⊗[ℚ] B) :
    pair p q (TensorProduct.map f g z) = pair (p ∘ₗ f) (q ∘ₗ g) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp [ha, hb]

def split {A I : Type} [Semiring A] [Algebra ℚ A] [Fintype I] [DecidableEq I] :
    A ⊗[ℚ] FunAlg I ≃ₐ[ℚ] (I → A) :=
  (Algebra.TensorProduct.piRight ℚ ℚ A (fun _ : I => ℚ)).trans
    (AlgEquiv.piCongrRight fun _ : I => Algebra.TensorProduct.rid ℚ ℚ A)

@[simp] lemma split_tmul {A I : Type} [Semiring A] [Algebra ℚ A]
    [Fintype I] [DecidableEq I] (x : A) (y : FunAlg I) (i : I) :
    split (x ⊗ₜ[ℚ] y) i = y i • x := by
  simp [split, Algebra.TensorProduct.piRight_tmul]

lemma pair_ev {A I : Type} [Semiring A] [Algebra ℚ A] [Fintype I] [DecidableEq I]
    (p : A →ₗ[ℚ] ℚ) (i : I) (z : A ⊗[ℚ] FunAlg I) :
    pair p (ev i).toLinearMap z = p (split z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [mul_comm]
  | add a b ha hb => simp [ha, hb]

lemma pair_assoc {A B C : Type} [AddCommMonoid A] [Module ℚ A]
    [AddCommMonoid B] [Module ℚ B] [AddCommMonoid C] [Module ℚ C]
    (p : A →ₗ[ℚ] ℚ) (q : B →ₗ[ℚ] ℚ) (r : C →ₗ[ℚ] ℚ)
    (z : (A ⊗[ℚ] B) ⊗[ℚ] C) :
    pair p (pair q r) (TensorProduct.assoc ℚ A B C z) = pair (pair p q) r z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul ab c =>
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_assoc]
    | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
  | add a b ha hb => simp [ha, hb]

lemma extPair {I J : Type} [Fintype J] [DecidableEq J]
    {a b : FunAlg I ⊗[ℚ] FunAlg J}
    (h : ∀ i j, pair (ev i).toLinearMap (ev j).toLinearMap a =
        pair (ev i).toLinearMap (ev j).toLinearMap b) : a = b := by
  apply split.injective
  funext j i
  simpa only [pair_ev, ev_linear] using h i j

lemma extTriple {I : Type} [Fintype I] [DecidableEq I]
    {a b : FunAlg I ⊗[ℚ] (FunAlg I ⊗[ℚ] FunAlg I)}
    (h : ∀ i j k, pair (ev i).toLinearMap (pair (ev j).toLinearMap (ev k).toLinearMap) a =
        pair (ev i).toLinearMap (pair (ev j).toLinearMap (ev k).toLinearMap) b) : a = b := by
  let e := TensorProduct.assoc ℚ (FunAlg I) (FunAlg I) (FunAlg I)
  apply e.symm.injective
  apply split.injective
  funext k
  apply extPair
  intro i j
  have ha := pair_assoc (ev i).toLinearMap (ev j).toLinearMap (ev k).toLinearMap (e.symm a)
  have hb := pair_assoc (ev i).toLinearMap (ev j).toLinearMap (ev k).toLinearMap (e.symm b)
  change pair _ _ (e (e.symm a)) = _ at ha
  change pair _ _ (e (e.symm b)) = _ at hb
  rw [e.apply_symm_apply] at ha hb
  simpa only [pair_ev] using ha.symm.trans ((h i j k).trans hb)

def delta {I : Type} [Monoid I] [Fintype I] [DecidableEq I] :
    FunAlg I →ₐ[ℚ] FunAlg I ⊗[ℚ] FunAlg I :=
  split.symm.toAlgHom.comp (AlgHom.pi fun j => pull fun i => i * j)

@[simp] lemma pair_delta {I : Type} [Monoid I] [Fintype I] [DecidableEq I]
    (x : FunAlg I) (i j : I) :
    pair (ev i).toLinearMap (ev j).toLinearMap (delta x) = x (i * j) := by
  rw [pair_ev]
  change (split (A := FunAlg I) (I := I)) (split.symm _) j i = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

instance funBialgebra {I : Type} [Monoid I] [Fintype I] [DecidableEq I] :
    Bialgebra ℚ (FunAlg I) :=
  Bialgebra.ofAlgHom delta (ev 1)
    (by
      apply AlgHom.ext
      intro x
      apply extTriple
      intro i j k
      change pair (ev i).toLinearMap (pair (ev j).toLinearMap (ev k).toLinearMap)
          (TensorProduct.assoc ℚ _ _ _ (TensorProduct.map delta.toLinearMap LinearMap.id (delta x))) =
        pair (ev i).toLinearMap (pair (ev j).toLinearMap (ev k).toLinearMap)
          (TensorProduct.map LinearMap.id delta.toLinearMap (delta x))
      rw [pair_assoc, pair_map, pair_map]
      have hp (a b : I) : pair (ev a).toLinearMap (ev b).toLinearMap ∘ₗ
          delta.toLinearMap = (ev (a * b)).toLinearMap := by
        apply LinearMap.ext
        intro u
        exact pair_delta u a b
      rw [hp, hp, LinearMap.comp_id, LinearMap.comp_id, pair_delta, pair_delta, mul_assoc])
    (by
      apply AlgHom.ext
      intro x
      apply (Algebra.TensorProduct.lid ℚ (FunAlg I)).injective
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      funext i
      change (Algebra.TensorProduct.lid ℚ (FunAlg I))
          (TensorProduct.map (ev (1 : I)).toLinearMap LinearMap.id (delta x)) i = x i
      have aux (z : FunAlg I ⊗[ℚ] FunAlg I) :
          (Algebra.TensorProduct.lid ℚ (FunAlg I))
              (TensorProduct.map (ev (1 : I)).toLinearMap LinearMap.id z) i =
            pair (ev (1 : I)).toLinearMap (ev i).toLinearMap z := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Pi.smul_apply, smul_eq_mul]
        | add a b ha hb => simp [ha, hb]
      rw [aux, pair_delta, one_mul])
    (by
      apply AlgHom.ext
      intro x
      apply (Algebra.TensorProduct.rid ℚ ℚ (FunAlg I)).injective
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      funext i
      change (Algebra.TensorProduct.rid ℚ ℚ (FunAlg I))
          (TensorProduct.map LinearMap.id (ev (1 : I)).toLinearMap (delta x)) i = x i
      have aux (z : FunAlg I ⊗[ℚ] FunAlg I) :
          (Algebra.TensorProduct.rid ℚ ℚ (FunAlg I))
              (TensorProduct.map LinearMap.id (ev (1 : I)).toLinearMap z) i =
            pair (ev i).toLinearMap (ev (1 : I)).toLinearMap z := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Pi.smul_apply, smul_eq_mul, mul_comm]
        | add a b ha hb => simp [ha, hb]
      rw [aux, pair_delta, mul_one])

instance funHopf {I : Type} [Group I] [Fintype I] [DecidableEq I] :
    HopfAlgebra ℚ (FunAlg I) := by
  let inv : FunAlg I →ₗ[ℚ] FunAlg I := (pull fun i : I => i⁻¹).toLinearMap
  have aux (i : I) (f g : FunAlg I →ₗ[ℚ] FunAlg I) (z : FunAlg I ⊗[ℚ] FunAlg I) :
      (LinearMap.mul' ℚ (FunAlg I) (TensorProduct.map f g z)) i =
        pair ((ev i).toLinearMap ∘ₗ f) ((ev i).toLinearMap ∘ₗ g) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp [ha, hb]
  have hi (i : I) : (ev i).toLinearMap ∘ₗ inv = (ev i⁻¹).toLinearMap := rfl
  letI : HopfAlgebraStruct ℚ (FunAlg I) := { funBialgebra with antipode := inv }
  refine HopfAlgebra.mk ?_ ?_
  · apply LinearMap.ext
    intro x
    funext i
    change (LinearMap.mul' ℚ (FunAlg I) (TensorProduct.map inv LinearMap.id (delta x))) i = x 1
    rw [aux, hi, LinearMap.comp_id, pair_delta, inv_mul_cancel]
  · apply LinearMap.ext
    intro x
    funext i
    change (LinearMap.mul' ℚ (FunAlg I) (TensorProduct.map LinearMap.id inv (delta x))) i = x 1
    rw [aux, hi, LinearMap.comp_id, pair_delta, mul_inv_cancel]

instance (priority := high) funCoalgebraStruct {I : Type} [Monoid I] [Fintype I] [DecidableEq I] :
    CoalgebraStruct ℚ (FunAlg I) :=
  (funBialgebra (I := I)).toCoalgebraStruct

abbrev C2 := Multiplicative (ZMod 2)

def c : C2 := Multiplicative.ofAdd 1

lemma c_ne : c ≠ 1 := by decide
lemma c_mul : c * c = 1 := by decide
lemma c_cases (g : C2) : g = 1 ∨ g = c := by
  have h : ∀ n : Fin 2, n = 0 ∨ n = 1 := by decide
  exact h (Multiplicative.toAdd g)

def chi (i : C2) : C2 →* ℚ where
  toFun g := if i = 1 ∨ g = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    rcases c_cases x with rfl | rfl <;> rcases c_cases y with rfl | rfl
    all_goals rcases c_cases i with rfl | rfl <;> simp [c_ne, c_mul]

lemma chi_symm (i g : C2) : chi i g = chi g i := by
  rcases c_cases i with rfl | rfl <;> rcases c_cases g with rfl | rfl <;> rfl

noncomputable def ch (i : C2) : MonoidAlgebra ℚ C2 →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ C2 (chi i)

@[simp] lemma ch_single (i g : C2) (r : ℚ) :
    ch i (MonoidAlgebra.single g r) = r * chi i g := by
  simp [ch, smul_eq_mul]

lemma decomp (z : MonoidAlgebra ℚ C2) :
    z = MonoidAlgebra.single 1 (z.coeff 1) + MonoidAlgebra.single c (z.coeff c) := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rcases c_cases i with rfl | rfl
  · simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply, c_ne]
  · simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply, c_ne]

lemma ch_one (z : MonoidAlgebra ℚ C2) : ch 1 z = z.coeff 1 + z.coeff c := by
  conv_lhs => rw [decomp z]
  simp [chi]

lemma ch_c (z : MonoidAlgebra ℚ C2) : ch c z = z.coeff 1 - z.coeff c := by
  conv_lhs => rw [decomp z]
  simp [chi, c_ne, sub_eq_add_neg]

noncomputable def fourier : MonoidAlgebra ℚ C2 ≃ₐ[ℚ] FunAlg C2 :=
  AlgEquiv.ofBijective (AlgHom.pi ch) (by
    constructor
    · intro a b h
      have h1 : ch 1 a = ch 1 b := congrFun h 1
      have hc : ch c a = ch c b := congrFun h c
      rw [ch_one, ch_one] at h1
      rw [ch_c, ch_c] at hc
      have e1 : a.coeff 1 = b.coeff 1 := by linarith
      have ec : a.coeff c = b.coeff c := by linarith
      calc
        a = MonoidAlgebra.single 1 (a.coeff 1) + MonoidAlgebra.single c (a.coeff c) := decomp a
        _ = b := by rw [e1, ec, ← decomp b]
    · intro u
      refine ⟨MonoidAlgebra.single 1 ((u 1 + u c) / 2) +
        MonoidAlgebra.single c ((u 1 - u c) / 2), ?_⟩
      funext i
      change ch i _ = u i
      rcases c_cases i with rfl | rfl <;> simp [chi, c_ne] <;> ring)

@[simp] lemma fourier_apply (z : MonoidAlgebra ℚ C2) (i : C2) :
    fourier z i = ch i z := rfl

lemma ch_comul (i j : C2) (z : MonoidAlgebra ℚ C2) :
    pair (ch i).toLinearMap (ch j).toLinearMap (Coalgebra.comul z) = ch (i * j) z := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    change pair _ _ (Coalgebra.comul (MonoidAlgebra.single g 1)) = _
    rw [MonoidAlgebra.comul_single]
    simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, pair_tmul]
    change ch i (MonoidAlgebra.single g 1) * ch j (MonoidAlgebra.single g 1) = _
    simp only [ch_single, one_mul, MonoidAlgebra.of_apply]
    rw [chi_symm i g, chi_symm j g, chi_symm (i * j) g, map_mul]
  | add x y hx hy => simp [hx, hy]
  | smul r x hx =>
    change pair _ _ (Coalgebra.comul (r • x)) = (ch (i * j)).toLinearMap (r • x)
    simp [hx]

lemma ch_counit (z : MonoidAlgebra ℚ C2) :
    Coalgebra.counit z = ch 1 z := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    change Coalgebra.counit (MonoidAlgebra.single g 1) = ch 1 (MonoidAlgebra.single g 1)
    simp [chi]
  | add x y hx hy => simp [hx, hy]
  | smul r x hx =>
    change Coalgebra.counit (r • x) = (ch 1).toLinearMap (r • x)
    simp [hx]

noncomputable def restrictAlg {I : Type} [Monoid I] (f : C2 →* I) : FunAlg I →ₐ[ℚ] MonoidAlgebra ℚ C2 :=
  fourier.symm.toAlgHom.comp (pull f)

@[simp] lemma ch_restrict {I : Type} [Monoid I] (f : C2 →* I) (x : FunAlg I) (i : C2) :
    ch i (restrictAlg f x) = x (f i) := by
  change fourier (fourier.symm (pull f x)) i = x (f i)
  rw [AlgEquiv.apply_symm_apply]
  rfl

noncomputable def restrictBialg {I : Type} [Monoid I] [Fintype I] [DecidableEq I] (f : C2 →* I) :
    FunAlg I →ₐc[ℚ] MonoidAlgebra ℚ C2 :=
  BialgHom.ofAlgHom (restrictAlg f)
    (by
      apply AlgHom.ext
      intro x
      change Coalgebra.counit (restrictAlg f x) = x 1
      rw [ch_counit, ch_restrict, map_one])
    (by
      apply AlgHom.ext
      intro x
      let F := fourier.toLinearEquiv
      apply (TensorProduct.congr F F).injective
      apply extPair
      intro i j
      change pair _ _ (TensorProduct.map F.toLinearMap F.toLinearMap
          (TensorProduct.map (restrictAlg f).toLinearMap (restrictAlg f).toLinearMap (delta x))) =
        pair _ _ (TensorProduct.map F.toLinearMap F.toLinearMap
          (Coalgebra.comul (restrictAlg f x)))
      rw [pair_map, pair_map, pair_map]
      have h (a : C2) : (ev a).toLinearMap ∘ₗ F.toLinearMap = (ch a).toLinearMap := rfl
      have h' (a : C2) :
          ((ev a).toLinearMap ∘ₗ F.toLinearMap) ∘ₗ (restrictAlg f).toLinearMap =
            (ev (f a)).toLinearMap := by
        apply LinearMap.ext
        intro u
        exact ch_restrict f u a
      rw [h', h', h, h, pair_delta, ch_comul, ch_restrict, map_mul])

lemma pair_comul_comm {M : Type} [Monoid M]
    (p q : MonoidAlgebra ℚ M →ₗ[ℚ] ℚ) (z : MonoidAlgebra ℚ M) :
    pair p q (Coalgebra.comul z) = pair q p (Coalgebra.comul z) := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    change pair p q (Coalgebra.comul (MonoidAlgebra.single g 1)) =
      pair q p (Coalgebra.comul (MonoidAlgebra.single g 1))
    simp [mul_comm]
  | add x y hx hy => simp [hx, hy]
  | smul r x hx => simp [hx]

lemma counit_injective : Function.Injective
    (Coalgebra.counit : MonoidAlgebra ℚ PUnit →ₗ[ℚ] ℚ) := by
  let e : ℚ →ₗ[ℚ] MonoidAlgebra ℚ PUnit := MonoidAlgebra.lsingle 1
  have aux (z : MonoidAlgebra ℚ PUnit) :
      z = MonoidAlgebra.single 1 (Coalgebra.counit z) := by
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      have hg : g = 1 := Subsingleton.elim _ _
      subst g
      change MonoidAlgebra.single 1 1 =
        MonoidAlgebra.single 1 (Coalgebra.counit (MonoidAlgebra.single 1 1))
      rw [MonoidAlgebra.counit_single, Bialgebra.counit_one]
    | add a b ha hb =>
      rw [map_add]
      change a + b = e (Coalgebra.counit a + Coalgebra.counit b)
      rw [map_add]
      exact congrArg₂ (· + ·) ha hb
    | smul r a ha =>
      rw [map_smul]
      change r • a = e (r • Coalgebra.counit a)
      rw [map_smul]
      exact congrArg (r • ·) ha
  intro a b h
  rw [aux a, aux b, h]

lemma terminal_agree {A : Type} [Semiring A] [Bialgebra ℚ A] (s t : A →ₐc[ℚ] MonoidAlgebra ℚ PUnit) :
    s = t := by
  apply BialgHom.ext
  intro x
  apply counit_injective
  exact (LinearMap.congr_fun s.toCoalgHom.counit_comp x).trans
    (LinearMap.congr_fun t.toCoalgHom.counit_comp x).symm

abbrev S3 := Equiv.Perm (Fin 3)

def a : S3 := Equiv.swap 0 1
def b : S3 := Equiv.swap 1 2

lemma ab_ne_ba : a * b ≠ b * a := by
  intro h
  have he := congrArg (fun p : S3 => p 0) h
  have hh : (1 : Fin 3) ≠ 2 := by decide
  exact hh he

def fromC2 (p : S3) (hp : p * p = 1) : C2 →* S3 where
  toFun g := if g = 1 then 1 else p
  map_one' := by simp
  map_mul' x y := by
    rcases c_cases x with rfl | rfl <;> rcases c_cases y with rfl | rfl <;>
      simp [c_ne, c_mul, hp]

def ia : C2 →* S3 := fromC2 a (Equiv.swap_mul_self _ _)
def ib : C2 →* S3 := fromC2 b (Equiv.swap_mul_self _ _)

lemma ia_c : ia c = a := by
  change (if c = 1 then 1 else a) = a
  simp [c_ne]

lemma ib_c : ib c = b := by
  change (if c = 1 then 1 else b) = b
  simp [c_ne]

end OMA.Mo394465

open OMA.Mo394465

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394465.main) := by
  intro h
  let f : C2 →* PUnit := 1
  let s := restrictBialg ia
  let t := restrictBialg ib
  obtain ⟨l, ⟨hl, hr⟩, _⟩ :=
    h ℚ C2 C2 PUnit f f (FunAlg S3) s t (terminal_agree _ _)
  let p := (ch c).toLinearMap ∘ₗ
    (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.fst C2 C2).comp
      (fiberGroup f f).subtype)).toAlgHom.toLinearMap
  let q := (ch c).toLinearMap ∘ₗ
    (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.snd C2 C2).comp
      (fiberGroup f f).subtype)).toAlgHom.toLinearMap
  let L := l.toCoalgHom.toLinearMap
  have hl' : p ∘ₗ L = (ev a).toLinearMap := by
    apply LinearMap.ext
    intro x
    have e := DFunLike.congr_fun hl x
    change ch c (((MonoidAlgebra.mapDomainBialgHom ℚ
      ((MonoidHom.fst C2 C2).comp (fiberGroup f f).subtype)).comp l) x) = x a
    rw [e]
    change ch c (restrictAlg ia x) = x a
    rw [ch_restrict, ia_c]
  have hr' : q ∘ₗ L = (ev b).toLinearMap := by
    apply LinearMap.ext
    intro x
    have e := DFunLike.congr_fun hr x
    change ch c (((MonoidAlgebra.mapDomainBialgHom ℚ
      ((MonoidHom.snd C2 C2).comp (fiberGroup f f).subtype)).comp l) x) = x b
    rw [e]
    change ch c (restrictAlg ib x) = x b
    rw [ch_restrict, ib_c]
  let x : FunAlg S3 := fun g => if g = a * b then 1 else 0
  have he := pair_comul_comm p q (l x)
  have hc : TensorProduct.map L L (delta x) = Coalgebra.comul (l x) :=
    LinearMap.congr_fun l.toCoalgHom.map_comp_comul x
  rw [← hc, pair_map, pair_map, hl', hr', pair_delta, pair_delta] at he
  have hab : x (a * b) = 1 := if_pos rfl
  have hba : x (b * a) = 0 := if_neg (Ne.symm ab_ne_ba)
  rw [hab, hba] at he
  exact one_ne_zero he
