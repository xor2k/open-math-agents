import OMAStatements.S_mo_38179
open OMA.S_mo_38179
namespace FrobeniusRank

open IsLocalRing

def Tw {R : Type*} [CommRing R] (p : ℕ) (M : Type*) := M

instance {R : Type*} [CommRing R] (p : ℕ) {M : Type*} [AddCommGroup M] :
    AddCommGroup (Tw (R := R) p M) := ‹AddCommGroup M›

instance {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p]
    {M : Type*} [AddCommGroup M] [Module R M] : Module R (Tw (R := R) p M) :=
  Module.compHom M (frobenius R p)

variable {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p]

def twMap {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) : Tw (R := R) p M →ₗ[R] Tw (R := R) p N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := f.map_smul (frobenius R p r) x

lemma twLength [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) :
    Module.length R (Tw (R := R) p M) =
      Module.length R M * Module.length R (Tw (R := R) p (ResidueField R)) := by
  induction h with
  | @of_subsingleton M _ _ hM =>
    have : Subsingleton (Tw (R := R) p M) := hM
    simp
  | @of_simple_quotient M _ _ S hS hs ih =>
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
    have eqI : I = maximalIdeal R := IsLocalRing.eq_maximalIdeal hI
    subst I
    have he := (LinearEquiv.ofBijective (twMap p e.toLinearMap) e.bijective).length_eq
    have hb := Module.length_eq_add_of_exact (twMap p S.subtype) (twMap p S.mkQ)
      S.subtype_injective S.mkQ_surjective (by
        change Function.Exact S.subtype S.mkQ
        exact LinearMap.exact_iff.mpr (by simp))
    rw [hb, ih, he]
    have hlen := Module.length_eq_add_of_exact S.subtype S.mkQ
      S.subtype_injective S.mkQ_surjective (LinearMap.exact_iff.mpr (by simp))
    rw [hlen, add_mul, Module.length_eq_one R (M ⧸ S), one_mul]
    rfl

end FrobeniusRank
namespace FrobeniusRank

open IsLocalRing

section Colength

variable {A : Type*} [CommRing A]
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module A M] [Module A N] [Module A P]

noncomputable def colength (f : M →ₗ[A] N) := Module.length A (N ⧸ f.range)

lemma colength_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) (hg : Function.Injective g) :
    colength (g.comp f) = colength f + colength g := by
  let ig := f.range.mapQ (g.comp f).range g (by rw [LinearMap.range_comp]; exact Submodule.le_comap_map _ _)
  let pg := (g.comp f).range.mapQ g.range LinearMap.id (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩)
  have hi : Function.Injective ig := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := f.range.mkQ_surjective x
    have hh : g y ∈ (g.comp f).range := by simpa [ig] using hx
    obtain ⟨z, hz⟩ := hh
    change Submodule.Quotient.mk y = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨z, hg hz⟩
  have hp : Function.Surjective pg := by
    intro x
    obtain ⟨y, rfl⟩ := g.range.mkQ_surjective x
    exact ⟨(g.comp f).range.mkQ y, rfl⟩
  have he : Function.Exact ig pg := by
    intro x
    obtain ⟨y, rfl⟩ := (g.comp f).range.mkQ_surjective x
    change Submodule.Quotient.mk y = (0 : P ⧸ g.range) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨f.range.mkQ z, rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := f.range.mkQ_surjective z
      have hh : g w - y ∈ (g.comp f).range := by
        change Submodule.Quotient.mk (g w) = Submodule.Quotient.mk y at hz
        rwa [Submodule.Quotient.eq] at hz
      exact sub_sub_cancel (g w) y ▸ g.range.sub_mem ⟨w, rfl⟩ (by
        obtain ⟨v, hv⟩ := hh
        exact ⟨f v, hv⟩)
  exact Module.length_eq_add_of_exact ig pg hi hp he

end Colength

end FrobeniusRank
namespace FrobeniusRank
open IsLocalRing

section One

universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
variable (hA : ∀ I : Ideal A, I.IsPrime → I ≠ ⊥ → I = maximalIdeal A)

include hA in
lemma lengthTorsion {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : Module.IsTorsion A M) : Module.length A M ≠ ⊤ := by
  let I := Module.annihilator A M
  have hn : I ≠ ⊥ := by
    obtain ⟨x, hx, hx'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors h
    have hxI : x ∈ I := by simpa [I, Submodule.annihilator_top] using hx
    intro eq
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hx') (by simpa [eq] using hxI)
  letI : Ring.KrullDimLE 0 (A ⧸ I) :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
      fun J hJ => by
        have hne : J ≠ ⊥ := fun eq => hn (le_bot_iff.mp (eq ▸ hJ.1.2))
        rw [hA J hJ.1.1 hne]
        infer_instance
  letI : IsArtinianRing (A ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  letI : Module (A ⧸ I) M := Module.quotientAnnihilator
  letI : IsScalarTower A (A ⧸ I) M := by infer_instance
  letI : Module.Finite (A ⧸ I) M := Module.Finite.of_restrictScalars_finite A _ _
  rw [Module.length_eq_of_surjective (R := A ⧸ I) (Ideal.Quotient.mk_surjective (I := I))]
  exact Module.length_ne_top

lemma rangeTorsion {M : Type u} [AddCommGroup M] [Module A M]
    (f : M →ₗ[A] M) (x : A) (hx : x ≠ 0) (hf : ∀ y, f y = x • y) :
    Module.IsTorsion A (M ⧸ f.range) := by
  intro z
  obtain ⟨y, rfl⟩ := f.range.mkQ_surjective z
  refine ⟨⟨x, mem_nonZeroDivisors_iff_ne_zero.mpr hx⟩, ?_⟩
  change x • f.range.mkQ y = 0
  rw [← map_smul, ← hf, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨y, rfl⟩

include hA in
lemma colength_smul {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.IsTorsionFree A M] (x : A) (hx : x ≠ 0) :
    colength (x • (LinearMap.id : M →ₗ[A] M)) =
      (Module.finrank A M : ℕ∞) * colength (x • (LinearMap.id : A →ₗ[A] A)) := by
  classical
  obtain ⟨s, hs, hi⟩ := exists_set_linearIndependent_of_isDomain A M
  have ht : Cardinal.mk s < Cardinal.aleph0 := hs.trans_lt (Module.rank_lt_aleph0 A M)
  letI : Fintype s := (Cardinal.lt_aleph0_iff_fintype.mp ht).some
  let f : (s →₀ A) →ₗ[A] M := Finsupp.linearCombination A (Subtype.val : s → M)
  let g : M →ₗ[A] M := x • LinearMap.id
  let g' : (s →₀ A) →ₗ[A] (s →₀ A) := x • LinearMap.id
  have hfi : Function.Injective f := hi
  have hgi : Function.Injective g := fun a b h => (smul_right_injective M hx) h
  have hs' : Module.rank A f.range = Module.rank A M := by
    rw [← (LinearEquiv.ofInjective f hfi).rank_eq, rank_finsupp_self, hs, Cardinal.lift_id]
  have hr : Module.rank A (M ⧸ f.range) = 0 := by
    have h := rank_quotient_add_rank_of_isDomain f.range
    rw [hs'] at h
    exact (Cardinal.add_right_inj_of_lt_aleph0 (Module.rank_lt_aleph0 A M)).mp
      (h.trans (zero_add _).symm)
  have htor : Module.IsTorsion A (M ⧸ f.range) := by
    intro y
    by_contra! h
    have hi' : Function.Injective (LinearMap.toSpanSingleton A _ y) := by
      apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro r hr
      by_contra hne
      exact h ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using hne)⟩ hr
    have hh := LinearMap.rank_le_of_injective (LinearMap.toSpanSingleton A _ y) hi'
    rw [hr, Module.rank_self] at hh
    simpa using hh
  have hfini : colength f ≠ ⊤ := lengthTorsion hA htor
  have heq : g.comp f = f.comp g' := by
    apply LinearMap.ext
    intro a
    change x • f a = f (x • a)
    rw [map_smul]
  have hh := (colength_comp f g hgi).symm.trans (heq ▸ colength_comp g' f hfi)
  have hc : colength g = colength g' := by
    apply ENat.add_left_injective_of_ne_top hfini
    change colength g + colength f = colength g' + colength f
    rw [add_comm (colength g), hh]
  change colength g = _
  rw [hc]
  let q := (x • (LinearMap.id : A →ₗ[A] A)).range.mkQ
  let l : (s →₀ A) →ₗ[A] (s →₀ (A ⧸ (x • (LinearMap.id : A →ₗ[A] A)).range)) :=
    Finsupp.mapRange.linearMap q
  have hl : Function.Surjective l := Finsupp.mapRange_surjective _ (map_zero q) (Submodule.mkQ_surjective _)
  have hker : l.ker = g'.range := by
    ext a
    constructor
    · intro ha
      have hh : ∀ i, ∃ b : A, x * b = a i := by
        intro i
        have eq := congrArg (fun z => z i) (LinearMap.mem_ker.mp ha)
        change q (a i) = 0 at eq
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at eq
      choose b hb using hh
      refine ⟨Finsupp.equivFunOnFinite.symm b, ?_⟩
      ext i
      simpa [g', Finsupp.smul_apply, smul_eq_mul] using hb i
    · rintro ⟨b, rfl⟩
      apply LinearMap.mem_ker.mpr
      ext i
      change q (x * b i) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨b i, rfl⟩
  unfold colength
  rw [← hker, (LinearMap.quotKerEquivOfSurjective l hl).length_eq, Module.length_finsupp,
    ENat.card_eq_coe_fintype_card]
  congr 1
  apply congrArg (Nat.cast : ℕ → ℕ∞)
  simpa [Module.finrank, Cardinal.mk_fintype] using congrArg Cardinal.toNat hs

end One
end FrobeniusRank
namespace FrobeniusRank
open IsLocalRing
universe u

section Change
variable {A B : Type u} [CommRing A] [CommRing B]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP A p] [CharP B p]

def twChange (f : A →+* B) (M : Type*) [AddCommGroup M] [Module B M] :
    Module A (Tw (R := B) p M) := Module.compHom _ f

lemma twSurj (f : A →+* B) (hf : Function.Surjective f)
    [Module.Finite A (Tw (R := A) p A)] : Module.Finite B (Tw (R := B) p B) := by
  letI : Module A (Tw (R := B) p B) := twChange p f B
  let g : Tw (R := A) p A →ₗ[A] Tw (R := B) p B :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a b => by
        change f (a ^ p * (show A from b)) = f a ^ p * f (show A from b)
        rw [map_mul, map_pow] }
  letI : Module.Finite A (Tw (R := B) p B) := Module.Finite.of_surjective g hf
  letI : Algebra A B := f.toAlgebra
  letI : IsScalarTower A B (Tw (R := B) p B) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Finite.of_restrictScalars_finite A B _

lemma twSurjLength {B : Type u} [Field B] [CharP B p] (f : A →+* B) (hf : Function.Surjective f)
    [Module.Finite A (Tw (R := A) p A)] :
    letI : Module A (Tw (R := B) p B) := twChange p f B
    Module.length A (Tw (R := B) p B) = (Module.finrank B (Tw (R := B) p B) : ℕ∞) := by
  letI : Module A (Tw (R := B) p B) := twChange p f B
  letI : Algebra A B := f.toAlgebra
  letI : IsScalarTower A B (Tw (R := B) p B) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := twSurj p f hf
  rw [Module.length_eq_of_surjective hf, Module.length_eq_finrank]

lemma twLoc (S : Submonoid A) (hS : S ≤ nonZeroDivisors A) [Algebra A B] [IsLocalization S B]
    (hinj : Function.Injective (algebraMap A B))
    [Module.Finite A (Tw (R := A) p A)] :
    Module.Finite B (Tw (R := B) p B) ∧
      Module.finrank B (Tw (R := B) p B) = Module.finrank A (Tw (R := A) p A) := by
  letI : Module A (Tw (R := B) p B) := twChange p (algebraMap A B) B
  letI : IsScalarTower A B (Tw (R := B) p B) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : Tw (R := A) p A →ₗ[A] Tw (R := B) p B :=
    { toFun := algebraMap A B
      map_add' := map_add _
      map_smul' := fun a b => by
        change algebraMap A B (a ^ p * (show A from b)) = algebraMap A B a ^ p * algebraMap A B (show A from b)
        rw [map_mul, map_pow] }
  letI : IsLocalizedModule S f := by
    constructor
    · intro s
      apply (Module.End.isUnit_iff _).mpr
      change Function.Bijective (fun z : B => algebraMap A B (s : A) ^ p * z)
      obtain ⟨v, hv⟩ := (IsLocalization.map_units B s).pow p
      rw [← hv]
      exact (Units.mulLeft v).bijective
    · intro z
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj S (show B from z)
      refine ⟨⟨(s : A) ^ (p - 1) * a, s⟩, ?_⟩
      change algebraMap A B (s : A) ^ p * (show B from z) = algebraMap A B ((s : A) ^ (p - 1) * a)
      change (show B from z) * algebraMap A B (s : A) = algebraMap A B a at h
      have hp : algebraMap A B (s : A) ^ p = algebraMap A B (s : A) ^ (p - 1) * algebraMap A B (s : A) := by
        rw [← pow_succ, Nat.sub_add_cancel (Fact.out : Nat.Prime p).pos]
      rw [hp, mul_assoc, mul_comm (algebraMap A B (s : A)) (show B from z), h, map_mul, map_pow]
    · intro a b hab
      have h : a = b := hinj hab
      exact ⟨1, congrArg _ h⟩
  have hfinite : Module.Finite B (Tw (R := B) p B) := Module.Finite.of_isLocalizedModule S f
  refine ⟨hfinite, ?_⟩
  exact (IsLocalization.finrank_eq B S hS).trans
    (IsLocalizedModule.finrank_eq S f hS)

end Change
end FrobeniusRank
namespace FrobeniusRank
open IsLocalRing
universe u

section OneDim
variable {A : Type u} [CommRing A] [IsDomain A]

lemma colength_pow (x : A) (hx : x ≠ 0) (n : ℕ) :
    colength (x ^ n • (LinearMap.id : A →ₗ[A] A)) =
      (n : ℕ∞) * colength (x • (LinearMap.id : A →ₗ[A] A)) := by
  induction n with
  | zero =>
    simp [colength, Submodule.Quotient.subsingleton_iff]
  | succ n ih =>
    let f : A →ₗ[A] A := x ^ n • LinearMap.id
    let g : A →ₗ[A] A := x • LinearMap.id
    have hc : x ^ (n + 1) • (LinearMap.id : A →ₗ[A] A) = g.comp f := by
      apply LinearMap.ext
      intro a
      change x ^ (n + 1) * a = x * (x ^ n * a)
      rw [pow_succ', mul_assoc]
    rw [hc, colength_comp f g (mul_right_injective₀ hx)]
    change colength (x ^ n • (LinearMap.id : A →ₗ[A] A)) + _ = _
    rw [ih, Nat.cast_succ, add_mul, one_mul]

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP A p]

instance : Module.IsTorsionFree A (Tw (R := A) p A) where
  isSMulRegular r hr := by
    change Function.Injective (fun y : A => r ^ p * y)
    exact mul_right_injective₀ (pow_ne_zero _ (by intro e; subst r; exact zero_ne_one (hr.left (show (0 : A) * 0 = 0 * 1 by simp))))

lemma twColength (x : A) :
    colength (x • (LinearMap.id : Tw (R := A) p A →ₗ[A] Tw (R := A) p A)) =
    Module.length A (Tw (R := A) p (A ⧸ (x ^ p • (LinearMap.id : A →ₗ[A] A)).range)) := by
  let S := (x ^ p • (LinearMap.id : A →ₗ[A] A)).range
  let f := twMap p S.mkQ
  have hf : Function.Surjective f := S.mkQ_surjective
  have hh : f.ker = (x • (LinearMap.id : Tw (R := A) p A →ₗ[A] Tw (R := A) p A)).range := by
    ext z
    change S.mkQ (show A from z) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  unfold colength
  rw [← hh]
  exact (LinearMap.quotKerEquivOfSurjective f hf).length_eq

lemma oneDim [IsLocalRing A] [IsNoetherianRing A]
    [Module.Finite A (Tw (R := A) p A)] (hd : ringKrullDim A = 1) :
    letI : CharP (ResidueField A) p :=
      CharP.of_ringHom_of_ne_zero (residue A) p (Fact.out : Nat.Prime p).ne_zero
    Module.finrank A (Tw (R := A) p A) =
      p * Module.finrank (ResidueField A) (Tw (R := ResidueField A) p (ResidueField A)) := by
  letI : CharP (ResidueField A) p :=
    CharP.of_ringHom_of_ne_zero (residue A) p (Fact.out : Nat.Prime p).ne_zero
  have hA : ∀ I : Ideal A, I.IsPrime → I ≠ ⊥ → I = maximalIdeal A := by
    intro I hI hne
    have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by simpa [hd])
    exact IsLocalRing.eq_maximalIdeal (hI.isMaximal_of_ne_bot hne)
  have hne : maximalIdeal A ≠ ⊥ := by
    intro eq
    have h := (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain (R := A)).mp hd
    exact h.1 (IsLocalRing.isField_iff_maximalIdeal_eq.mpr eq)
  rw [Submodule.ne_bot_iff] at hne
  obtain ⟨x, hxm, hx⟩ := hne
  let g : A →ₗ[A] A := x • LinearMap.id
  let gp : A →ₗ[A] A := x ^ p • LinearMap.id
  have hfin : colength g ≠ ⊤ := lengthTorsion hA (rangeTorsion g x hx (fun _ => rfl))
  have hfinp : IsFiniteLength A (A ⧸ gp.range) :=
    Module.length_ne_top_iff.mp (lengthTorsion hA (rangeTorsion gp _ (pow_ne_zero _ hx) (fun _ => rfl)))
  have hpos : colength g ≠ 0 := by
    intro eq
    have h := Module.length_eq_zero_iff.mp eq
    have hm : (1 : A) ∈ g.range := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact h.elim _ _
    obtain ⟨y, hy⟩ := hm
    exact (fun hu => IsLocalRing.notMem_maximalIdeal.mpr hu hxm) (isUnit_iff_dvd_one.mpr ⟨y, hy.symm⟩)
  have he := colength_smul (M := Tw (R := A) p A) hA x hx
  rw [twColength, twLength p hfinp] at he
  change colength gp * _ = _ at he
  rw [colength_pow x hx p] at he
  have hk := twSurjLength p (residue A) (residue_surjective (R := A))
  change Module.length A (Tw (R := A) p (ResidueField A)) = _ at hk
  rw [hk] at he
  have hc := congrArg ENat.toNat he
  rw [ENat.toNat_mul, ENat.toNat_mul, ENat.toNat_mul] at hc
  simp only [ENat.toNat_coe] at hc
  have hz : (colength g).toNat ≠ 0 := by
    intro eq
    exact hpos (by simpa [eq] using (ENat.coe_toNat hfin).symm)
  rw [mul_right_comm] at hc
  exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hz) hc).symm

end OneDim
end FrobeniusRank
namespace FrobeniusRank
open IsLocalRing
universe u

lemma dimStep {A : Type u} [CommRing A] [IsDomain A] (n : ℕ)
    (hd : ringKrullDim A = (n + 1 : ℕ)) :
    ∃ (I : Ideal A), ∃ (_ : I.IsPrime), ringKrullDim (Localization.AtPrime I) = 1 ∧
      ringKrullDim (A ⧸ I) = n := by
  have hc : Order.coheight (⊥ : PrimeSpectrum A) = (n : ℕ∞) + 1 := by
    apply WithBot.coe_injective
    rw [Order.coheight_bot_eq_krullDim, ← Nat.cast_succ]
    exact hd
  obtain ⟨hfin, ⟨q, hq, hqc⟩, hmax⟩ := Order.coheight_eq_coe_add_one_iff.mp hc
  have hmid : ∀ y : PrimeSpectrum A, y < q → y = ⊥ := by
    intro y hy
    by_contra hn
    have hh := Order.coheight_strictAnti hy (lt_of_le_of_lt (Order.coheight_anti bot_le) hfin)
    exact (not_lt_of_ge (hmax y (bot_lt_iff_ne_bot.mpr hn))) (hqc ▸ hh)
  have hhq : Order.height q = 1 := by
    change Order.height q = (0 : ℕ∞) + 1
    apply Order.height_eq_coe_add_one_iff.mpr
    refine ⟨?_, ⟨⊥, hq, by simp⟩, fun y hy => by rw [hmid y hy]; simp⟩
    have hb := Order.height_le_krullDim q
    change (↑(Order.height q) : WithBot ℕ∞) ≤ ringKrullDim A at hb
    rw [hd] at hb
    exact lt_of_le_of_lt (WithBot.coe_le_coe.mp hb) (by simp)
  letI : q.asIdeal.IsPrime := q.isPrime
  refine ⟨q.asIdeal, q.isPrime, ?_, ?_⟩
  · change Order.krullDim (PrimeSpectrum (Localization.AtPrime q.asIdeal)) = _
    rw [Order.krullDim_eq_of_orderIso (IsLocalization.AtPrime.primeSpectrumOrderIso _ q.asIdeal), ← Order.height_eq_krullDim_Iic q]
    exact congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞)) hhq
  · rw [ringKrullDim_quotient]
    change Order.krullDim ↥(Set.Ici q) = _
    rw [← Order.coheight_eq_krullDim_Ici q]
    exact congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞)) hqc

section RingChanges
variable {A B : Type u} [CommRing A] [CommRing B]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP A p] [CharP B p]

lemma twEquiv (e : A ≃+* B) :
    Module.finrank A (Tw (R := A) p A) = Module.finrank B (Tw (R := B) p B) := by
  apply congrArg Cardinal.toNat
  apply rank_eq_of_equiv_equiv e (show Tw (R := A) p A ≃+ Tw (R := B) p B from e.toAddEquiv) e.bijective
  intro a b
  change e (a ^ p * (show A from b)) = e a ^ p * e (show A from b)
  rw [map_mul, map_pow]

end RingChanges

lemma resQuotEquiv {A : Type u} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [I.IsPrime] [IsLocalRing (A ⧸ I)] : Nonempty (ResidueField A ≃+* ResidueField (A ⧸ I)) := by
  let f := Ideal.Quotient.mk I
  letI : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  let g := ResidueField.map f
  refine ⟨RingEquiv.ofBijective g ⟨g.injective, ?_⟩⟩
  intro x
  obtain ⟨y, rfl⟩ := residue_surjective x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨residue A z, by simp [g, f]⟩

end FrobeniusRank
namespace FrobeniusRank
open IsLocalRing
universe u

lemma allDim (p : ℕ) [Fact (Nat.Prime p)] (d : ℕ) (A : Type u)
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [CharP A p]
    [Module.Finite A (Tw (R := A) p A)] (hd : ringKrullDim A = d) :
    letI : CharP (ResidueField A) p :=
      CharP.of_ringHom_of_ne_zero (residue A) p (Fact.out : Nat.Prime p).ne_zero
    Module.finrank A (Tw (R := A) p A) =
      Module.finrank (ResidueField A) (Tw (R := ResidueField A) p (ResidueField A)) * p ^ d := by
  induction d generalizing A with
  | zero =>
    letI : CharP (ResidueField A) p :=
      CharP.of_ringHom_of_ne_zero (residue A) p (Fact.out : Nat.Prime p).ne_zero
    have hdim : Ring.KrullDimLE 0 A := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
    have hmax : maximalIdeal A = ⊥ := (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isPrime (⊥ : Ideal A))).symm
    have hinj : Function.Injective (residue A) := by
      intro a b h
      apply sub_eq_zero.mp
      have hh : residue A (a - b) = 0 := by rw [map_sub, h, sub_self]
      rw [residue_eq_zero_iff, hmax] at hh
      exact hh
    simpa using twEquiv p (RingEquiv.ofBijective (residue A) ⟨hinj, residue_surjective⟩)
  | succ n ih =>
    letI : CharP (ResidueField A) p :=
      CharP.of_ringHom_of_ne_zero (residue A) p (Fact.out : Nat.Prime p).ne_zero
    obtain ⟨I, hI, hl, hq⟩ := dimStep n hd
    let B := Localization.AtPrime I
    let C := A ⧸ I
    let D := ResidueField B
    letI : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    letI : IsLocalRing C := IsLocalRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    letI : CharP C p := CharP.of_ringHom_of_ne_zero (Ideal.Quotient.mk I) p (Fact.out : Nat.Prime p).ne_zero
    letI : CharP B p := CharP.of_ringHom_of_ne_zero (algebraMap A B) p (Fact.out : Nat.Prime p).ne_zero
    letI : CharP D p := CharP.of_ringHom_of_ne_zero (residue B) p (Fact.out : Nat.Prime p).ne_zero
    letI : CharP (ResidueField C) p :=
      CharP.of_ringHom_of_ne_zero (residue C) p (Fact.out : Nat.Prime p).ne_zero
    have hS : I.primeCompl ≤ nonZeroDivisors A := fun x hx =>
      mem_nonZeroDivisors_iff_ne_zero.mpr (fun e => hx (e ▸ I.zero_mem))
    have hB := twLoc (B := B) p I.primeCompl hS (IsLocalization.injective B hS)
    letI : Module.Finite B (Tw (R := B) p B) := hB.1
    letI : Module.Finite C (Tw (R := C) p C) := twSurj p (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hD := twLoc (B := D) p (nonZeroDivisors C) le_rfl (IsFractionRing.injective C D)
    obtain ⟨e⟩ := resQuotEquiv I
    rw [← hB.2, oneDim p hl, hD.2, ih C hq, ← twEquiv p e, pow_succ]
    ac_rfl

end FrobeniusRank
namespace FrobeniusRank
open IsLocalRing

lemma fieldRank (k : Type*) [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p] :
    Module.rank k (Tw (R := k) p k) = Module.rank (frobenius k p).fieldRange k := by
  let f : k → (frobenius k p).fieldRange := fun a => ⟨frobenius k p a, ⟨a, rfl⟩⟩
  apply rank_eq_of_equiv_equiv f (show Tw (R := k) p k ≃+ k from AddEquiv.refl k)
  · constructor
    · intro a b h
      exact (frobenius k p).injective (congrArg Subtype.val h)
    · rintro ⟨x, ⟨a, ha⟩⟩
      exact ⟨a, Subtype.ext ha⟩
  · intro r x
    rfl

lemma tensorFinrank (A : Type*) [CommRing A] [IsDomain A] (M : Type*)
    [AddCommGroup M] [Module A M] :
    Module.finrank (FractionRing A) (TensorProduct A (FractionRing A) M) = Module.finrank A M := by
  let f : M →ₗ[A] TensorProduct A (FractionRing A) M := TensorProduct.mk A _ _ 1
  have hf : IsBaseChange (FractionRing A) f := by
    exact IsBaseChange.of_equiv (LinearEquiv.refl _ _) (fun _ => rfl)
  exact hf.finrank_eq

end FrobeniusRank

open FrobeniusRank IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_38179.main := by
  intro A _ _ _ _ p d _ _ hd
  dsimp only
  intro h
  letI : Module.Finite A (Tw (R := A) p A) := h
  letI : CharP (ResidueField A) p :=
    CharP.of_ringHom_of_ne_zero (residue A) p (Fact.out : Nat.Prime p).ne_zero
  have hk := twSurj p (residue A) residue_surjective
  letI := hk
  let T := TensorProduct A (FractionRing A) (Tw (R := A) p A)
  have he : Module.rank (FractionRing A) T =
      Module.rank (frobenius (ResidueField A) p).fieldRange (ResidueField A) * (↑(p ^ d) : Cardinal) := by
    rw [← fieldRank, ← Module.finrank_eq_rank (FractionRing A) T,
      ← Module.finrank_eq_rank (ResidueField A) (Tw (R := ResidueField A) p (ResidueField A))]
    change (↑(Module.finrank (FractionRing A) (TensorProduct A (FractionRing A) (Tw (R := A) p A))) : Cardinal) = _
    rw [tensorFinrank, allDim p d A hd, Nat.cast_mul]
  exact ⟨he, fun _ => he⟩
