import OMAStatements.S_mo_112484

/-!
Use the conductor argument from Keith Conrad's *The conductor ideal of an order*,
Theorems 3.8 and 5.2. Choose a representative prime to the conductor in the
maximal order, then contract it to an invertible ideal of the smaller order.
-/

open scoped nonZeroDivisors NumberField
open Ideal UniqueFactorizationMonoid

namespace OMA.Mo112484

/-- In a Dedekind domain, each ideal class has an integral representative prime to
a prescribed nonzero ideal. -/
private theorem exists_coprime_rep {B : Type*} [CommRing B] [IsDedekindDomain B]
    (C : Ideal B) (hC : C ≠ ⊥) (c : ClassGroup B) :
    ∃ J : (Ideal B)⁰, (J : Ideal B) ⊔ C = ⊤ ∧ ClassGroup.mk0 J = c := by
  classical
  by_cases hCt : C = ⊤
  · obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
    exact ⟨J, by simp [hCt], rfl⟩
  obtain ⟨A, hA⟩ := ClassGroup.mk0_surjective c⁻¹
  have hA0 : (A : Ideal B) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp A.prop
  let s := (normalizedFactors C).toFinset
  have hmem {P : Ideal B} : P ∈ s ↔ P.IsPrime ∧ C ≤ P :=
    Multiset.mem_toFinset.trans (Ideal.mem_normalizedFactors_iff hC)
  have hmax (p : s) : (p : Ideal B).IsMaximal :=
    (hmem.mp p.prop).1.isMaximal (ne_bot_of_le_ne_bot hC (hmem.mp p.prop).2)
  have hpair : Pairwise (fun p q : s => IsCoprime (p : Ideal B) (q : Ideal B)) := by
    intro p q hpq
    exact Ideal.isCoprime_iff_sup_eq.mpr
      ((hmax p).coprime_of_ne (hmax q) (Subtype.coe_injective.ne hpq))
  have hex (p : s) : ∃ x ∈ (A : Ideal B), x ∉ (p : Ideal B) * (A : Ideal B) := by
    apply SetLike.not_le_iff_exists.mp
    intro h
    have he : (p : Ideal B) * (A : Ideal B) = ⊤ * (A : Ideal B) := by
      rw [Ideal.top_mul]
      exact Ideal.mul_le_right.antisymm h
    exact (hmax p).ne_top (mul_right_cancel₀ hA0 he)
  choose x hx hxnot using hex
  have hcoeff (p : s) :
      ∃ e : B, e - 1 ∈ (p : Ideal B) ∧ ∀ q : s, q ≠ p → e ∈ (q : Ideal B) := by
    obtain ⟨e, he⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun q : s => (q : Ideal B))
      hpair (fun q => if q = p then 1 else 0)
    exact ⟨e, by simpa using he p, fun q hqp => by simpa [hqp] using he q⟩
  choose e he using hcoeff
  let a := ∑ p : s, e p * x p
  have ha : a ∈ (A : Ideal B) := sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (hx p)
  have hanot (p : s) : a ∉ (p : Ideal B) * (A : Ideal B) := by
    have hdiff : a - x p ∈ (p : Ideal B) * (A : Ideal B) := by
      have hsum : (∑ q ∈ Finset.univ.erase p, e q * x q) ∈
          (p : Ideal B) * (A : Ideal B) :=
        sum_mem _ fun q hq =>
          Ideal.mul_mem_mul ((he q).2 p (Finset.ne_of_mem_erase hq).symm) (hx q)
      change (∑ q : s, e q * x q) - x p ∈ _
      rw [← Finset.sum_erase_add Finset.univ (fun q : s => e q * x q) (Finset.mem_univ p)]
      have heq : (∑ q ∈ Finset.univ.erase p, e q * x q) + e p * x p - x p =
          (∑ q ∈ Finset.univ.erase p, e q * x q) + (e p - 1) * x p := by ring
      rw [heq]
      exact Ideal.add_mem _ hsum (Ideal.mul_mem_mul (he p).1 (hx p))
    exact fun h => hxnot p (by simpa using Ideal.sub_mem _ h hdiff)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hJC : J ⊔ C = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ h
    have hp : P ∈ s := hmem.mpr ⟨hP.isPrime, le_sup_right.trans hJP⟩
    apply hanot ⟨P, hp⟩
    apply Ideal.mul_mono_left (K := (A : Ideal B)) (show J ≤ P from le_sup_left.trans hJP)
    rw [mul_comm J, ← hJ]
    exact Ideal.mem_span_singleton_self a
  have hJ0 : J ≠ 0 := by
    rintro rfl
    exact hCt (by simpa using hJC)
  have ha0 : a ≠ 0 := by
    intro haz
    apply mul_ne_zero hA0 hJ0
    simpa [haz] using hJ.symm
  let J' : (Ideal B)⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
  refine ⟨J', hJC, ?_⟩
  rw [← inv_inv c, ← hA]
  refine ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨a, ha0, ?_⟩
  change J * (A : Ideal B) = Ideal.span {a}
  exact (mul_comm J (A : Ideal B)).trans hJ.symm

private theorem conductor_ne_bot {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) : conductor ℤ θ ≠ ⊥ := by
  intro hc
  have hd := conductor_mul_differentIdeal ℤ ℚ K θ hθ
  rw [hc, Ideal.bot_mul] at hd
  have hz : Polynomial.aeval θ (Polynomial.derivative (minpoly ℤ θ)) = 0 :=
    Ideal.span_singleton_eq_bot.mp hd.symm
  have hne := (Algebra.IsSeparable.isSeparable ℚ (θ : K)).aeval_derivative_ne_zero
    (minpoly.aeval ℚ (θ : K))
  apply hne
  rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral,
    Polynomial.derivative_map, Polynomial.aeval_map_algebraMap,
    Polynomial.aeval_algebraMap_apply, hz, map_zero]

section Contraction

variable {R B : Type*} [CommRing R] [CommRing B]

/-- A Bézout identity with an ideal contained in the range descends along the ring map. -/
private theorem comap_sup_eq_top (f : R →+* B) {J C : Ideal B}
    (hC : ∀ b ∈ C, ∃ r, f r = b) (h : J ⊔ C = ⊤) :
    J.comap f ⊔ C.comap f = ⊤ := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  obtain ⟨r, rfl⟩ := hC b hb
  have hr : f (1 - r) = a := by rw [map_sub, map_one, ← hab, add_sub_cancel_right]
  exact (Ideal.eq_top_iff_one _).2 (Submodule.mem_sup.mpr
    ⟨1 - r, Ideal.mem_comap.mpr (hr.symm ▸ ha), r, hb, sub_add_cancel _ _⟩)

private theorem map_comap_of_coprime (f : R →+* B) {J C : Ideal B}
    (hC : ∀ b ∈ C, ∃ r, f r = b) (h : J ⊔ C = ⊤) :
    (J.comap f).map f = J := by
  apply le_antisymm Ideal.map_comap_le
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
    ((Ideal.eq_top_iff_one _).mp (comap_sup_eq_top f hC h))
  have hax : f a * x ∈ (J.comap f).map f :=
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f ha)
  obtain ⟨r, hr⟩ := hC _ (C.mul_mem_right x (Ideal.mem_comap.mp hb))
  have hrJ : r ∈ J.comap f := Ideal.mem_comap.mpr (by rw [hr]; exact J.mul_mem_left _ hx)
  have hbx : f b * x ∈ (J.comap f).map f := hr ▸ Ideal.mem_map_of_mem f hrJ
  have he : f a * x + f b * x = x := by rw [← add_mul, ← map_add, hab, map_one, one_mul]
  exact he ▸ Ideal.add_mem _ hax hbx

/-- Multiplication by a conductor element sends the extended ideal into the original ideal. -/
private theorem mul_mem_image (f : R →+* B) {C : Ideal B}
    (hC : ∀ b ∈ C, ∃ r, f r = b) {I : Ideal R} {x : B} (hx : x ∈ I.map f) :
    ∀ b ∈ C, ∃ r ∈ I, f r = b * x := by
  refine Submodule.span_induction (p := fun y _ ↦ ∀ b ∈ C, ∃ r ∈ I, f r = b * y)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩ b hb
    obtain ⟨r, rfl⟩ := hC b hb
    exact ⟨r * a, I.mul_mem_left _ ha, map_mul _ _ _⟩
  · intro b _
    exact ⟨0, I.zero_mem, by simp⟩
  · intro y z _ _ hy hz b hb
    obtain ⟨a, ha, ha'⟩ := hy b hb
    obtain ⟨r, hr, hr'⟩ := hz b hb
    exact ⟨a + r, I.add_mem ha hr, by rw [map_add, ha', hr', mul_add]⟩
  · intro a y _ hy b hb
    simpa only [smul_eq_mul, mul_assoc] using hy (b * a) (C.mul_mem_right _ hb)

private theorem comap_map_of_coprime (f : R →+* B) (hf : Function.Injective f)
    {I : Ideal R} {C : Ideal B} (hC : ∀ b ∈ C, ∃ r, f r = b)
    (h : I ⊔ C.comap f = ⊤) : (I.map f).comap f = I := by
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  obtain ⟨r, hr, hr'⟩ := mul_mem_image f hC (Ideal.mem_comap.mp hx) (f b)
    (Ideal.mem_comap.mp hb)
  have he : a * x + r = x := hf (by
    rw [map_add, map_mul, hr', ← add_mul, ← map_add, hab, map_one, one_mul])
  exact he ▸ I.add_mem (I.mul_mem_right x ha) hr

/-- A nonzero ideal of the larger Dedekind domain that is prime to the conductor
contracts to an invertible ideal. -/
private theorem isUnit_comap_of_coprime [IsDomain R] [IsDedekindDomain B]
    (f : R →+* B) (hf : Function.Injective f) {J C : Ideal B}
    (hC : ∀ b ∈ C, ∃ r, f r = b) (hJ : J ≠ ⊥) (h : J ⊔ C = ⊤) :
    IsUnit (↑(J.comap f) : FractionalIdeal R⁰ (FractionRing R)) := by
  let I := J.comap f
  let D := C.comap f
  have hI : I.map f = J := map_comap_of_coprime f hC h
  have hID : I ⊔ D = ⊤ := comap_sup_eq_top f hC h
  have hex : ∃ a : R, a ∈ I ∧ a ≠ 0 ∧ 1 - a ∈ D := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hID)
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by simpa [ha0] using hab
      have hDt : D = ⊤ := (Ideal.eq_top_iff_one _).2 (hb1 ▸ hb)
      have hI0 : I ≠ ⊥ := fun hi => hJ (by simpa [hi] using hI.symm)
      obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff I).mp hI0
      exact ⟨r, hr, hr0, by simp [hDt]⟩
    · have hba : 1 - a = b := by rw [← hab, add_sub_cancel_left]
      exact ⟨a, ha, ha0, hba.symm ▸ hb⟩
  obtain ⟨a, ha, ha0, hb⟩ := hex
  obtain ⟨J', hJJ'⟩ := Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem J).mpr (Ideal.mem_comap.mp ha))
  let I' := J'.comap f
  have haJ' : f a ∈ J' :=
    Ideal.mul_le_right (hJJ' ▸ Ideal.mem_span_singleton_self (f a))
  have hJ'C : J' ⊔ C = ⊤ := (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr
    ⟨f a, haJ', f (1 - a), Ideal.mem_comap.mp hb,
      by rw [← map_add, add_sub_cancel, map_one]⟩)
  have hI'D : I' ⊔ D = ⊤ := comap_sup_eq_top f hC hJ'C
  have hprodD : I * I' ⊔ D = ⊤ := (Ideal.mul_sup_eq_of_coprime_left hID).trans hI'D
  have hspanD : Ideal.span {a} ⊔ D = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr
      ⟨a, Ideal.mem_span_singleton_self _, 1 - a, hb, add_sub_cancel _ _⟩)
  have hmaps : (I * I').map f = (Ideal.span {a}).map f := by
    rw [Ideal.map_mul, hI, map_comap_of_coprime f hC hJ'C, ← hJJ',
      Ideal.map_span, Set.image_singleton]
  have hprod : I * I' = Ideal.span {a} := by
    rw [← comap_map_of_coprime f hf hC hprodD, hmaps, comap_map_of_coprime f hf hC hspanD]
  have haF : algebraMap R (FractionRing R) a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective R (FractionRing R)).ne ha0
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(I' : FractionalIdeal R⁰ (FractionRing R)) *
    FractionalIdeal.spanSingleton R⁰ (algebraMap R (FractionRing R) a)⁻¹, ?_⟩
  change (I : FractionalIdeal R⁰ (FractionRing R)) * _ = 1
  rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, hprod, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ haF,
    FractionalIdeal.spanSingleton_one]

end Contraction

end OMA.Mo112484

theorem OMA.solution : type_of% @OMA.S_mo_112484.main := by
  intro K _ _ θ hθ c
  obtain ⟨J, hJC, hJc⟩ := OMA.Mo112484.exists_coprime_rep (conductor ℤ θ)
    (OMA.Mo112484.conductor_ne_bot θ hθ) c
  let R := Algebra.adjoin ℤ {θ}
  let f : R →+* 𝓞 K := algebraMap R (𝓞 K)
  have hC (b : 𝓞 K) (hb : b ∈ conductor ℤ θ) : ∃ r, f r = b :=
    ⟨⟨b, conductor_subset_adjoin hb⟩, rfl⟩
  have hJ0 : (J : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp J.prop
  obtain ⟨u, hu⟩ := OMA.Mo112484.isUnit_comap_of_coprime f
    (FaithfulSMul.algebraMap_injective R (𝓞 K)) hC hJ0 hJC
  refine ⟨ClassGroup.mk (FractionRing R) u, ?_⟩
  rw [ClassGroup.extendedHom_mk, ← hJc, ← ClassGroup.mk_mk0 (FractionRing (𝓞 K))]
  congr 1
  apply Units.ext
  rw [Units.coe_map, hu]
  change FractionalIdeal.extendedHom (FractionRing (𝓞 K)) (𝓞 K)
      ((J.val.comap f : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) =
    (J.val : FractionalIdeal (𝓞 K)⁰ (FractionRing (𝓞 K)))
  exact (FractionalIdeal.extendedHom_coeIdeal_eq_map _ _ _).trans
    (congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (𝓞 K)⁰ (FractionRing (𝓞 K))))
      (OMA.Mo112484.map_comap_of_coprime f hC hJC))
