import OMAStatements.S_mo_243973
import Mathlib

namespace OMA.Mo243973
open OMA.S_mo_243973

private theorem unit_of_inv {K : Type*} [Field K] (V : Subring K)
    {x : K} (hx : x ∈ V) (hi : x⁻¹ ∈ V) (hn : x ≠ 0) : IsUnit (⟨x, hx⟩ : V) :=
  isUnit_iff_exists_inv.mpr ⟨⟨x⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩

private theorem inv_mem_of_unit {K : Type*} [Field K] (V : Subring K)
    (x : V) (hu : IsUnit x) : (x : K)⁻¹ ∈ V := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hh : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right hh]
  exact y.property

section Pull
variable {K k : Type*} [Field K] [Field k]
variable (V : Subring K) (f : V →+* k) (W : Subring k)

private def incl : pullbackSubring V f W →+* V where
  toFun x := ⟨x, x.property.choose⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def red : pullbackSubring V f W →+* W where
  toFun x := ⟨f (incl V f W x), x.property.choose_spec⟩
  map_one' := Subtype.ext (map_one (f.comp (incl V f W)))
  map_zero' := Subtype.ext (map_zero (f.comp (incl V f W)))
  map_add' x y := Subtype.ext (map_add (f.comp (incl V f W)) x y)
  map_mul' x y := Subtype.ext (map_mul (f.comp (incl V f W)) x y)

private theorem red_surj (hf : IsResidueMap V f) : Function.Surjective (red V f W) := by
  intro w
  obtain ⟨v,hv⟩ := hf.1 (w : k)
  exact ⟨⟨v, v.property, hv ▸ w.property⟩, Subtype.ext hv⟩

private theorem pull_val (hV : IsValSubring V) (hf : IsResidueMap V f)
    (hW : IsValSubring W) : IsValSubring (pullbackSubring V f W) := by
  have step (x : K) (hx : x ∈ V) :
      x ∈ pullbackSubring V f W ∨ x⁻¹ ∈ pullbackSubring V f W := by
    by_cases hw : f ⟨x,hx⟩ ∈ W
    · exact Or.inl ⟨hx,hw⟩
    have hn : f ⟨x,hx⟩ ≠ 0 := fun h => hw (h ▸ W.zero_mem)
    have hu : IsUnit (⟨x,hx⟩ : V) := not_not.mp (mt (hf.2 _).2 hn)
    have hi := inv_mem_of_unit V ⟨x,hx⟩ hu
    have hmul : (⟨x,hx⟩ : V) * ⟨x⁻¹,hi⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ (fun h => hn (by rw [show (⟨x,hx⟩ : V) = 0 from Subtype.ext h, map_zero])))
    have hh := congrArg f hmul
    rw [map_mul, map_one] at hh
    exact Or.inr ⟨hi, (inv_eq_of_mul_eq_one_right hh) ▸ (hW _).resolve_left hw⟩
  intro x
  rcases hV x with hx | hx
  · exact step x hx
  · simpa only [inv_inv, or_comm] using step x⁻¹ hx

private theorem pull_res (hf : IsResidueMap V f) {l : Type*} [Field l] (g : W →+* l) (hg : IsResidueMap W g) :
    IsResidueMap (pullbackSubring V f W) (g.comp (red V f W)) := by
  refine ⟨hg.1.comp (red_surj V f W hf), fun x => ?_⟩
  change g (red V f W x) = 0 ↔ ¬ IsUnit x
  rw [hg.2]
  apply not_congr
  refine ⟨fun hu => ?_, fun hu => hu.map (red V f W)⟩
  have hfn : f (incl V f W x) ≠ 0 := by
    intro hz
    exact hu.ne_zero (Subtype.ext hz)
  have hv := inv_mem_of_unit V (incl V f W x) (not_not.mp (mt (hf.2 _).2 hfn))
  have hx : (x : K) ≠ 0 := by
    intro h
    exact hfn (show f (incl V f W x) = 0 by
      rw [show incl V f W x = 0 from Subtype.ext h, map_zero])
  have he : f (⟨(x : K)⁻¹,hv⟩ : V) = (f (incl V f W x))⁻¹ := by
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← map_one f]
    exact congrArg f (Subtype.ext (mul_inv_cancel₀ hx))
  exact unit_of_inv _ x.property ⟨hv, he.symm ▸ inv_mem_of_unit W _ hu⟩ hx

private theorem pull_ker_prime : (RingHom.ker (red V f W)).IsPrime :=
  Ideal.comap_isPrime _ ⊥

private theorem pull_class (hf : IsResidueMap V f) (hd : HasDim1 V) :
    (⊥ : Ideal (pullbackSubring V f W)) < RingHom.ker (red V f W) ∧
    ∀ P : Ideal (pullbackSubring V f W), P.IsPrime →
      P = ⊥ ∨ ∃ J : Ideal W, J.IsPrime ∧ P = J.comap (red V f W) := by
  classical
  let R := pullbackSubring V f W
  let g := red V f W
  obtain ⟨M, hM, hMb, hclass⟩ := hd
  have hk : RingHom.ker f = M := by
    have hl : M ≤ RingHom.ker f := by
      intro x hx
      exact (hf.2 x).2 (fun hu => (hM.ne_top (Ideal.eq_top_of_isUnit_mem M hx hu)))
    have hp : (RingHom.ker f).IsPrime := Ideal.comap_isPrime f ⊥
    exact (hclass _ hp).resolve_left (fun h => hMb.not_ge (h ▸ hl))
  constructor
  · obtain ⟨⟨v,hv⟩,hv0⟩ := Submodule.nonzero_mem_of_bot_lt hMb
    have hvk : f v = 0 := (hk.symm ▸ hv : v ∈ RingHom.ker f)
    let x : R := ⟨v,v.property,hvk ▸ W.zero_mem⟩
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have hm : x ∈ RingHom.ker g := (Subtype.ext hvk : g x = 0)
    have hz : x = 0 := Ideal.mem_bot.mp (he ▸ hm)
    exact hv0 (Subtype.ext (Subtype.ext (congrArg (fun y : R => (y : K)) hz)))
  intro P hP
  by_cases hb : P = ⊥
  · exact Or.inl hb
  right
  have hle : RingHom.ker g ≤ P := by
    intro a ha
    obtain ⟨⟨x,hx⟩,hx0⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hb)
    let z := incl V f W x
    have hz : z ≠ 0 := fun h => hx0 (Subtype.ext (Subtype.ext (congrArg (fun y : V => (y : K)) h)))
    have haV : incl V f W a ∈ M := by
      rw [← hk]
      exact congrArg Subtype.val (show g a = 0 from ha)
    have hrad : incl V f W a ∈ (Ideal.span {z}).radical := by
      rw [Ideal.radical_eq_sInf]
      apply (le_sInf ?_ : M ≤ _) haV
      intro J hJ
      rcases hclass J hJ.2 with rfl | rfl
      · exact False.elim (hz (Ideal.mem_bot.mp (hJ.1 (Ideal.subset_span (by simp)))))
      · exact le_rfl
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hrad
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hn
    have hba : f (b * incl V f W a) = 0 := by
      rw [map_mul, show f (incl V f W a) = 0 from (hk.symm ▸ haV : incl V f W a ∈ RingHom.ker f), mul_zero]
    let c : R := ⟨_, (b * incl V f W a).property, hba ▸ W.zero_mem⟩
    have he : a ^ (n + 1) = c * x := by
      apply Subtype.ext
      have hh := congrArg Subtype.val hb
      change (a : K) ^ n = (x : K) * (b : K) at hh
      change (a : K) ^ (n + 1) = ((b : K) * (a : K)) * (x : K)
      rw [pow_succ, hh]
      ac_rfl
    exact hP.mem_of_pow_mem _ (he.symm ▸ P.mul_mem_left c hx)
  let : P.IsPrime := hP
  exact ⟨P.map g, Ideal.map_isPrime_of_surjective (red_surj V f W hf) hle,
    (Ideal.comap_map_of_surjective g (red_surj V f W hf) (I := P)).trans
      (sup_eq_left.mpr hle) |>.symm⟩

private theorem pull_dims (hf : IsResidueMap V f) (hv : HasDim1 V) :
    (HasDim1 W → HasDim2 (pullbackSubring V f W)) ∧
    (HasDim2 W → HasDim3 (pullbackSubring V f W)) := by
  obtain ⟨hn,hc⟩ := pull_class V f W hf hv
  let g := red V f W
  have hg := red_surj V f W hf
  have hlt : ∀ {I J : Ideal W}, I < J → I.comap g < J.comap g :=
    fun {I J} h => lt_of_le_not_ge (Ideal.comap_mono h.le)
      (fun hh => h.not_ge ((Ideal.comap_le_comap_iff_of_surjective g hg J I).mp hh))
  have hp (I : Ideal W) (hi : I.IsPrime) : (I.comap g).IsPrime := by
    let := hi
    exact Ideal.comap_isPrime g I
  have hk : (⊥ : Ideal W).comap g = RingHom.ker g := rfl
  constructor
  · rintro ⟨J,hJ,hb,hs⟩
    refine ⟨RingHom.ker g, J.comap g, pull_ker_prime V f W, hp J hJ, hn,
      hk ▸ hlt hb, ?_⟩
    intro P hP
    rcases hc P hP with h | ⟨I,hI,rfl⟩
    · exact Or.inl h
    rcases hs I hI with rfl | rfl
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr rfl)
  · rintro ⟨J,L,hJ,hL,hb,hl,hs⟩
    refine ⟨RingHom.ker g, J.comap g, L.comap g, pull_ker_prime V f W,
      hp J hJ, hp L hL, hn, hk ▸ hlt hb, hlt hl, ?_⟩
    intro P hP
    rcases hc P hP with h | ⟨I,hI,rfl⟩
    · exact Or.inl h
    rcases hs I hI with rfl | rfl | rfl
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

end Pull

open Polynomial

private def Presents {A K : Type*} [CommRing A] [Field K] (i : A →+* K) : Prop :=
  ∀ x : K, ∃ a b : A, i b ≠ 0 ∧ x = i a / i b

private theorem frac_present (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] : Presents (algebraMap A K) := by
  intro x
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : algebraMap A K (b : A) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective A K) b.property
  exact ⟨a,b,hb,(eq_div_iff_mul_eq hb).2 h⟩

private theorem lift_fraction {A S K : Type*} [CommRing A] [CommRing S] [Field K]
    {M : Submonoid A} [Algebra A S] [IsLocalization M S] {i : A →+* K}
    (hi : ∀ b : M, IsUnit (i b)) (a : A) (b : M) :
    IsLocalization.lift (S := S) hi (IsLocalization.mk' S a b) = i a / i b := by
  apply (IsLocalization.lift_mk'_spec hi a _ b).2
  exact (mul_div_cancel₀ _ (hi b).ne_zero).symm

private theorem dim_of_powers {R k : Type*} [CommRing R] [Field k]
    (f : R →+* k) (t : R) (ht : t ≠ 0) (hft : f t = 0)
    (hu : ∀ x : R, f x = 0 ↔ ¬ IsUnit x)
    (hp : ∀ x : R, x ≠ 0 → ∃ n : ℕ, ∃ u : R, IsUnit u ∧ x = t ^ n * u) :
    HasDim1 R := by
  classical
  have hprime : (RingHom.ker f).IsPrime := Ideal.comap_isPrime f ⊥
  refine ⟨RingHom.ker f,hprime,bot_lt_iff_ne_bot.mpr (fun h => ht (Ideal.mem_bot.mp
    (h ▸ (show t ∈ RingHom.ker f from hft)))), ?_⟩
  intro P hP
  by_cases hb : P = ⊥
  · exact Or.inl hb
  right
  have hle : P ≤ RingHom.ker f := fun x hx =>
    (hu x).2 (fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P hx h))
  obtain ⟨⟨x,hx⟩,hx0⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hb)
  obtain ⟨n,u,huu,he⟩ := hp x (fun h => hx0 (Subtype.ext h))
  let : P.IsPrime := hP
  have htP : t ∈ P := hP.mem_of_pow_mem n <|
    (hP.mem_or_mem (he ▸ hx)).resolve_right (P.notMem_of_isUnit huu)
  apply le_antisymm hle
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨m,v,hv,he'⟩ := hp y hy0
  cases m with
  | zero =>
    simp only [pow_zero, one_mul] at he'
    exact False.elim ((hu y).1 hy (he'.symm ▸ hv))
  | succ m =>
    rw [he', pow_succ, mul_assoc, mul_comm t v, ← mul_assoc]
    exact P.mul_mem_left _ htP

private theorem make_ring {A K k : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A]
    [Field K] [Field k] (i : A →+* K) (j : A →+* k) (t : A)
    (hi : Function.Injective i) (hK : Presents i) (hk : Presents j)
    (ht : t ≠ 0) (hker : ∀ a, j a = 0 ↔ t ∣ a) :
    ∃ V : Subring K, ∃ f : V →+* k,
      IsValSubring V ∧ HasDim1 V ∧ IsResidueMap V f ∧
      (∀ x, x ∈ V ↔ ∃ a b, j b ≠ 0 ∧ x = i a / i b) ∧
      (∀ a b (_hb : j b ≠ 0) (hx : i a / i b ∈ V), f ⟨_,hx⟩ = j a / j b) := by
  classical
  let P := RingHom.ker j
  let : P.IsPrime := Ideal.comap_isPrime j ⊥
  let M := P.primeCompl
  let L := Localization M
  have hjM (b : M) : IsUnit (j b) := isUnit_iff_ne_zero.mpr b.property
  have hiM (b : M) : IsUnit (i b) :=
    isUnit_iff_ne_zero.mpr (fun h => (hjM b).ne_zero (by rw [hi (h.trans (map_zero i).symm), map_zero]))
  let I : L →+* K := IsLocalization.lift hiM
  let J : L →+* k := IsLocalization.lift hjM
  have hI (a : A) (b : M) : I (IsLocalization.mk' L a b) = i a / i b :=
    lift_fraction hiM a b
  have hJ (a : A) (b : M) : J (IsLocalization.mk' L a b) = j a / j b :=
    lift_fraction hjM a b
  have hre (x : L) : ∃ a : A, ∃ b : M, x = IsLocalization.mk' L a b := by
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj M x
    exact ⟨a,b,(IsLocalization.eq_mk'_iff_mul_eq).2 h⟩
  have injI : Function.Injective I := by
    apply (RingHom.injective_iff_ker_eq_bot I).2
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨a,b,rfl⟩ := hre x
    change I (IsLocalization.mk' L a b) = 0 at hx
    rw [hI, div_eq_zero_iff] at hx
    have ha := hi ((hx.resolve_right (hiM b).ne_zero).trans (map_zero i).symm)
    simp [ha]
  let V := I.range
  let e : L ≃+* V := RingEquiv.ofBijective I.rangeRestrict
    ⟨fun _ _ h => injI (congrArg Subtype.val h), RingHom.rangeRestrict_surjective I⟩
  let f := J.comp e.symm.toRingHom
  have hm (x : K) : x ∈ V ↔ ∃ a b, j b ≠ 0 ∧ x = i a / i b := by
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨a,b,rfl⟩ := hre y
      exact ⟨a,b,b.property,hI a b⟩
    · rintro ⟨a,b,hb,rfl⟩
      exact ⟨IsLocalization.mk' L a (⟨b,hb⟩ : M),hI a ⟨b,hb⟩⟩
  have hf (a b : A) (hb : j b ≠ 0) (hx : i a / i b ∈ V) :
      f ⟨_,hx⟩ = j a / j b := by
    have he : (⟨i a / i b,hx⟩ : V) = e (IsLocalization.mk' L a (⟨b,hb⟩ : M)) :=
      Subtype.ext (hI a ⟨b,hb⟩).symm
    rw [he]
    change J (e.symm (e _)) = _
    rw [e.symm_apply_apply, hJ]
  have hres : IsResidueMap V f := by
    constructor
    · intro y
      obtain ⟨a,b,hb,rfl⟩ := hk y
      exact ⟨⟨_,(hm _).2 ⟨a,b,hb,rfl⟩⟩,hf a b hb _⟩
    intro x
    constructor
    · intro hx hu
      exact (hu.map f).ne_zero hx
    · intro hnu
      by_contra hx
      apply hnu
      obtain ⟨a,b,hb,he⟩ := (hm x).1 x.property
      have hh := hf a b hb ((hm _).2 ⟨a,b,hb,rfl⟩)
      have hxa : x = (⟨_,(hm _).2 ⟨a,b,hb,rfl⟩⟩ : V) := Subtype.ext he
      have ha : j a ≠ 0 := by
        intro h
        exact hx (by rw [hxa, hh, h, zero_div])
      apply unit_of_inv V x.property
      · rw [he, inv_div]
        exact (hm _).2 ⟨b,a,ha,rfl⟩
      · rw [he]
        exact div_ne_zero (hiM (⟨a,ha⟩ : M)).ne_zero (hiM (⟨b,hb⟩ : M)).ne_zero
  have htp : Prime t := by
    refine ⟨ht, ?_, ?_⟩
    · intro hu
      exact (hu.map j).ne_zero ((hker t).2 dvd_rfl)
    · intro a b hab
      rw [← hker, map_mul, mul_eq_zero] at hab
      exact hab.imp (hker a).1 (hker b).1
  have factr (a : A) (ha : a ≠ 0) : ∃ n : ℕ, ∃ b : A, a = t ^ n * b ∧ j b ≠ 0 := by
    obtain ⟨b,he,hb⟩ := (FiniteMultiplicity.of_prime_left htp ha).exists_eq_pow_mul_and_not_dvd
    exact ⟨_,b,he,mt (hker b).1 hb⟩
  have onej : j 1 ≠ 0 := by simp
  let T : V := ⟨i t,(hm _).2 ⟨t,1,onej,by simp⟩⟩
  have hT : f T = 0 := by
    have he := hf t 1 onej ((hm _).2 ⟨t,1,onej,rfl⟩)
    simpa [T, (hker t).2 dvd_rfl] using he
  refine ⟨V,f,?_,dim_of_powers f T (fun h => ht (hi ((congrArg Subtype.val h).trans (map_zero i).symm))) hT
    hres.2 ?_,hres,hm,hf⟩
  · intro x
    by_cases hx : x = 0
    · exact Or.inl (hx ▸ V.zero_mem)
    obtain ⟨a,b,hb,hx'⟩ := hK x
    have ha : i a ≠ 0 := fun h => hx (by rw [hx', h, zero_div])
    obtain ⟨m,c,hac,hc⟩ := factr a (fun h => ha (h ▸ map_zero i))
    obtain ⟨n,d,hbd,hd⟩ := factr b (fun h => hb (h ▸ map_zero i))
    have step (a b c d : A) (m n : ℕ) (hcd : j d ≠ 0)
        (hmn : n ≤ m) (hac : a = t ^ m * c) (hbd : b = t ^ n * d) :
        i a / i b ∈ V := by
      apply (hm _).2
      refine ⟨t ^ (m - n) * c,d,hcd,?_⟩
      have ht' : i t ≠ 0 := fun h => ht (hi (h.trans (map_zero i).symm))
      have hd' := (hiM (⟨d,hcd⟩ : M)).ne_zero
      have hpow : i t ^ m = i t ^ (m - n) * i t ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hmn]
      rw [hac,hbd, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hpow]
      field_simp
    rcases le_total n m with h | h
    · exact Or.inl (hx'.symm ▸ step a b c d m n hd h hac hbd)
    · right
      rw [hx', inv_div]
      exact step b a d c n m hc h hbd hac
  · intro x hx
    obtain ⟨a,b,hb,he⟩ := (hm _).1 x.property
    have ha : a ≠ 0 := fun h => hx (Subtype.ext (by rw [he,h,map_zero,zero_div]; rfl))
    obtain ⟨n,c,hac,hc⟩ := factr a ha
    let u : V := ⟨_,(hm _).2 ⟨c,b,hb,rfl⟩⟩
    refine ⟨n,u,not_not.mp (mt (hres.2 u).2 ?_),Subtype.ext ?_⟩
    · rw [show f u = _ from hf c b hb _]
      exact div_ne_zero hc hb
    · change (x : K) = i t ^ n * (i c / i b)
      rw [he,hac,map_mul,map_pow,mul_div_assoc]

private noncomputable def polyLift {A K : Type*} [CommRing A] [Field K]
    (i : A →+* K) : Polynomial A →+* RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.mapRingHom i)

private theorem poly_inj {A K : Type*} [CommRing A] [Field K]
    (i : A →+* K) (hi : Function.Injective i) : Function.Injective (polyLift i) :=
  (IsFractionRing.injective _ _).comp (Polynomial.map_injective i hi)

private theorem poly_const {A K : Type*} [CommRing A] [Field K]
    (i : A →+* K) (a : A) :
    polyLift i (C a) = algebraMap K (RatFunc K) (i a) := by
  rw [polyLift, RingHom.comp_apply, coe_mapRingHom, map_C,
    RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem poly_ker {A K : Type*} [CommRing A] [Field K]
    (i : A →+* K) (t : A) (h : ∀ a, i a = 0 ↔ t ∣ a) (p : Polynomial A) :
    polyLift i p = 0 ↔ C t ∣ p := by
  unfold polyLift
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    C_dvd_iff_dvd_coeff]
  change p.map i = 0 ↔ _
  rw [Polynomial.ext_iff]
  simp [h]

private theorem poly_present {A K : Type*} [CommRing A] [Field K]
    (i : A →+* K) (h : Presents i) : Presents (polyLift i) := by
  let j := algebraMap (Polynomial K) (RatFunc K)
  have hc (p : Polynomial K) :
      ∃ (a : Polynomial A) (b : A), i b ≠ 0 ∧ p * C (i b) = a.map i := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a,b,hb,he⟩ := hp
      obtain ⟨c,d,hd,hf⟩ := hq
      refine ⟨a * C d + c * C b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
      simp only [map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      rw [← he, ← hf]
      ring
    | monomial n x =>
      obtain ⟨a,b,hb,he⟩ := h x
      exact ⟨monomial n a,b,hb,by
        rw [monomial_mul_C, map_monomial, (eq_div_iff_mul_eq hb).mp he]⟩
  intro x
  obtain ⟨p,q,hq,hx⟩ := frac_present (Polynomial K) (RatFunc K) x
  obtain ⟨a,b,hb,ha⟩ := hc p
  obtain ⟨c,d,hd,he⟩ := hc q
  change j q ≠ 0 at hq
  change x = j p / j q at hx
  have hb' : j (C (i b)) ≠ 0 :=
    (map_ne_zero_iff j (IsFractionRing.injective _ _)).2 (C_ne_zero.mpr hb)
  have hd' : j (C (i d)) ≠ 0 :=
    (map_ne_zero_iff j (IsFractionRing.injective _ _)).2 (C_ne_zero.mpr hd)
  have hpa : j (a.map i) = j p * j (C (i b)) := by rw [← ha,map_mul]
  have hqc : j (c.map i) = j q * j (C (i d)) := by rw [← he,map_mul]
  refine ⟨a * C d,c * C b,?_,?_⟩
  · change j ((c * C b).map i) ≠ 0
    rw [Polynomial.map_mul,Polynomial.map_C,map_mul,hqc]
    exact mul_ne_zero (mul_ne_zero hq hd') hb'
  · change x = j ((a * C d).map i) / j ((c * C b).map i)
    simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, hpa,hqc,hx]
    field_simp

private theorem from_surj {A k : Type*} [CommRing A] [Field k]
    (j : A →+* k) (hj : Function.Surjective j) : Presents j := by
  intro x
  obtain ⟨a,rfl⟩ := hj x
  exact ⟨a,1,by simp,by simp⟩

private theorem at_zero (F : Type*) [Field F] :
    IsValSubring (valSubringAtZero F) ∧ HasDim1 (valSubringAtZero F) ∧
    ∃ f : valSubringAtZero F →+* F, IsResidueMap _ f ∧
      ∀ a : F, ∃ h : algebraMap F (RatFunc F) a ∈ valSubringAtZero F,
        f ⟨_,h⟩ = a := by
  let i := algebraMap (Polynomial F) (RatFunc F)
  let j : Polynomial F →+* F := constantCoeff
  have hs : Function.Surjective j := fun a => ⟨C a, by simp [j]⟩
  obtain ⟨V,f,hv,hd,hr,hm,hf⟩ :=
    make_ring i j X (IsFractionRing.injective _ _) (frac_present _ _)
      (from_surj j hs) X_ne_zero (fun a => (X_dvd_iff (f := a)).symm)
  have he : V = valSubringAtZero F := by
    ext x
    exact hm x
  subst V
  refine ⟨hv,hd,f,hr,fun a => ?_⟩
  have h : algebraMap F (RatFunc F) a = i (C a) / i 1 := by
    rw [map_one, div_one]
    exact (RatFunc.algebraMap_C a).symm.trans (by rfl)
  have h1 : j 1 ≠ 0 := by simp
  refine ⟨(hm _).2 ⟨C a,1,h1,h⟩,?_⟩
  have he : (⟨_,(hm _).2 ⟨C a,1,h1,h⟩⟩ : valSubringAtZero F) =
      ⟨_,(hm _).2 ⟨C a,1,h1,rfl⟩⟩ := Subtype.ext h
  rw [he,hf (C a) 1 h1]
  simp [j]

private theorem rat_extension {A K k : Type*} [CommRing A] [Field K] [Field k]
    (p : ℕ) [Fact p.Prime] (i : A →+* K) (j : A →+* k)
    (c : ℤ →+* A) (e : ℚ →+* K) (l : ZMod p →+* k)
    (hi : ∀ a : ℤ, i (c a) = e (a : ℚ))
    (hj : ∀ a : ℤ, j (c a) = l (a : ZMod p))
    (V : Subring K) (f : V →+* k)
    (hm : ∀ x, x ∈ V ↔ ∃ a b, j b ≠ 0 ∧ x = i a / i b)
    (hf : ∀ a b (hb : j b ≠ 0) (hx : i a / i b ∈ V), f ⟨_,hx⟩ = j a / j b) :
    V.comap e = padicSubring p ∧
    ∀ q : ℚ, ∀ _h : q ∈ padicSubring p,
      ∃ (hx : e q ∈ V) (z : ZMod p), f ⟨_,hx⟩ = l z := by
  have den (q : ℚ) :
      j (c (q.den : ℤ)) = 0 ↔ p ∣ q.den := by
    rw [hj, map_eq_zero_iff l l.injective, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_dvd_natCast]
  have conv (q : ℚ) : e q = i (c q.num) / i (c (q.den : ℤ)) := by
    rw [hi,hi, ← map_div₀, Int.cast_natCast, Rat.num_div_den]
  have step (q : ℚ) (hq : q ∈ padicSubring p) :
      ∃ (hx : e q ∈ V) (z : ZMod p), f ⟨_,hx⟩ = l z := by
    have hn : j (c (q.den : ℤ)) ≠ 0 := mt (den q).1 hq
    have hx := (hm (e q)).2 ⟨c q.num,c (q.den : ℤ),hn,conv q⟩
    refine ⟨hx,(q.num : ZMod p) / ((q.den : ℤ) : ZMod p),?_⟩
    have he : (⟨e q,hx⟩ : V) = ⟨_,(hm _).2 ⟨_,_,hn,rfl⟩⟩ :=
      Subtype.ext (conv q)
    rw [he,hf _ _ hn,hj,hj,map_div₀]
  refine ⟨?_, step⟩
  ext q
  change e q ∈ V ↔ q ∈ padicSubring p
  refine ⟨fun hq => ?_, fun h => (step q h).choose⟩
  intro hd
  have hnum : j (c q.num) ≠ 0 := by
    rw [hj, ne_eq, map_eq_zero_iff l l.injective, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    intro hn
    exact (Fact.out : p.Prime).ne_one (Nat.eq_one_of_dvd_coprimes q.reduced hn hd)
  have hc (a : A) : i a ∈ V := (hm _).2 ⟨a,1,by simp,by simp⟩
  have ha (a : A) : f ⟨i a,hc a⟩ = j a := by
    have h1 : j 1 ≠ 0 := by simp
    have he : (⟨i a,hc a⟩ : V) = ⟨_,(hm _).2 ⟨a,1,h1,rfl⟩⟩ :=
      Subtype.ext (by simp)
    rw [he, hf a 1 h1]
    simp
  have he : (⟨e q,hq⟩ : V) * ⟨i (c (q.den : ℤ)),hc _⟩ = ⟨i (c q.num),hc _⟩ := by
    apply Subtype.ext
    change e q * i (c (q.den : ℤ)) = i (c q.num)
    apply (eq_div_iff_mul_eq ?_).mp (conv q)
    rw [hi, Int.cast_natCast]
    exact (map_ne_zero_iff e e.injective).2 (Nat.cast_ne_zero.mpr q.den_nz)
  have he' := congrArg f he
  rw [map_mul,ha,ha,(den q).2 hd,mul_zero] at he'
  exact hnum he'.symm

private theorem padic (p : ℕ) [Fact p.Prime] :
    IsValSubring (padicSubring p) ∧ HasDim1 (padicSubring p) ∧
    ∃ f : padicSubring p →+* ZMod p, IsResidueMap _ f := by
  let i := algebraMap ℤ ℚ
  let j := Int.castRingHom (ZMod p)
  obtain ⟨V,f,hv,hd,hr,hm,hf⟩ :=
    make_ring i j (p : ℤ) (IsFractionRing.injective _ _) (frac_present _ _)
      (from_surj j ZMod.intCast_surjective)
      (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a p)
  have he : V = padicSubring p :=
    (rat_extension p i j (RingHom.id _) (RingHom.id _) (RingHom.id _)
      (fun _ => rfl) (fun _ => rfl) V f hm hf).1
  subst V
  exact ⟨hv,hd,f,hr⟩

private noncomputable def const₂ (F : Type*) [Field F] : F →+* RatFunc (RatFunc F) :=
  (algebraMap (RatFunc F) (RatFunc (RatFunc F))).comp (algebraMap F (RatFunc F))

private theorem gaussian (p : ℕ) [Fact p.Prime] :
    ∃ V : Subring (RatFunc (RatFunc ℚ)), ∃ f : V →+* RatFunc (RatFunc (ZMod p)),
      IsValSubring V ∧ HasDim1 V ∧ V.comap constEmbedQ = padicSubring p ∧
      IsResidueMap V f ∧ ∀ q : ℚ, ∀ h : q ∈ padicSubring p,
        ∃ (hx : constEmbedQ q ∈ V) (z : ZMod p), f ⟨_,hx⟩ = const₂ (ZMod p) z := by
  let i := algebraMap ℤ ℚ
  let j := Int.castRingHom (ZMod p)
  let t : ℤ := p
  have ht : t ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hj : ∀ a, j a = 0 ↔ t ∣ a := fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a p
  obtain ⟨V,f,hv,hd,hr,hm,hf⟩ :=
    make_ring (polyLift (polyLift i)) (polyLift (polyLift j)) (C (C t))
      (poly_inj _ (poly_inj _ (IsFractionRing.injective _ _)))
      (poly_present _ (poly_present _ (frac_present ℤ ℚ)))
      (poly_present _ (poly_present _ (from_surj j ZMod.intCast_surjective)))
      (C_ne_zero.mpr (C_ne_zero.mpr ht))
      (poly_ker _ _ (poly_ker j t hj))
  let c : ℤ →+* Polynomial (Polynomial ℤ) := C.comp C
  have hi (a : ℤ) : polyLift (polyLift i) (c a) = constEmbedQ (a : ℚ) := by
    change polyLift (polyLift i) (C (C a)) = _
    rw [poly_const,poly_const]
    rfl
  have hj' (a : ℤ) : polyLift (polyLift j) (c a) = const₂ (ZMod p) (a : ZMod p) := by
    change polyLift (polyLift j) (C (C a)) = _
    rw [poly_const,poly_const]
    rfl
  obtain ⟨he,hc⟩ := rat_extension p _ _ c constEmbedQ (const₂ _) hi hj' V f hm hf
  exact ⟨V,f,hv,hd,he,hr,hc⟩

private theorem two_vars (F : Type*) [Field F] :
    ∃ V : Subring (RatFunc (RatFunc F)), IsValSubring V ∧ HasDim2 V ∧
      (∃ f : V →+* F, IsResidueMap _ f) ∧ ∀ a : F, const₂ F a ∈ V := by
  obtain ⟨hv,hd,f,hf,hc⟩ := at_zero (RatFunc F)
  obtain ⟨hw,he,g,hg,hk⟩ := at_zero F
  let V := valSubringAtZero (RatFunc F)
  let W := valSubringAtZero F
  refine ⟨pullbackSubring V f W,pull_val V f W hv hf hw,
    (pull_dims V f W hf hd).1 he,⟨_,pull_res V f W hf g hg⟩,?_⟩
  intro a
  obtain ⟨ha,hr⟩ := hc (algebraMap F (RatFunc F) a)
  exact ⟨ha,hr.symm ▸ (hk a).choose⟩

end OMA.Mo243973

open OMA.S_mo_243973 OMA.Mo243973 in
theorem OMA.solution : type_of% @OMA.S_mo_243973.main := by
  refine ⟨⟨pull_val, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro K k _ _ V f W hf _ hv hw
    exact (pull_dims V f W hf hv).1 hw
  · intro K k _ _ V f W hf _ hv hw
    exact (pull_dims V f W hf hv).2 hw
  · intro F _
    obtain ⟨hv,hd,f,hf,_⟩ := at_zero F
    exact ⟨hv,hd,f,hf⟩
  · intro p _
    obtain ⟨hv,hd,f,hf,_⟩ := at_zero (RatFunc (ZMod p))
    obtain ⟨V,hV,hD,hR,_⟩ := two_vars (ZMod p)
    exact ⟨⟨_,hv,hd,f,hf⟩,⟨V,hV,hD,hR⟩⟩
  · intro p _
    obtain ⟨V,f,hV,hD,hE,hR,hC⟩ := gaussian p
    obtain ⟨W,hW,hWD,_,hWC⟩ := two_vars (ZMod p)
    refine ⟨padic p, ⟨V,hV,hD,hE,f,hR⟩, pullbackSubring V f W,
      pull_val V f W hV hR hW, (pull_dims V f W hR hD).2 hWD, ?_⟩
    ext q
    change constEmbedQ q ∈ pullbackSubring V f W ↔ q ∈ padicSubring p
    constructor
    · rintro ⟨hq,_⟩
      exact show q ∈ padicSubring p from hE ▸ (show q ∈ V.comap constEmbedQ from hq)
    · intro hq
      obtain ⟨hx,z,hz⟩ := hC q hq
      exact ⟨hx,hz.symm ▸ hWC z⟩
