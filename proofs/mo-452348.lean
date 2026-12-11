import OMAStatements.S_mo_452348

namespace OMA.Mo452348

open OMA.S_mo_452348 AlgebraicGeometry CategoryTheory Order
open scoped BigOperators

variable {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]

private lemma ord_one (z : X) : X.ord (1 : X.functionField) z = 0 := by
  have h := X.ord_mul (x := z) (one_ne_zero (α := X.functionField)) one_ne_zero
  simp only [mul_one] at h
  omega

private lemma ord_mul (f g : X.functionFieldˣ) (z : X) :
    X.ord ((f * g : X.functionFieldˣ) : X.functionField) z =
      X.ord (f : X.functionField) z + X.ord (g : X.functionField) z :=
  X.ord_mul f.ne_zero g.ne_zero

private lemma ord_pow (f : X.functionFieldˣ) (n : ℕ) (z : X) :
    X.ord ((f ^ n : X.functionFieldˣ) : X.functionField) z =
      (n : ℤ) * X.ord (f : X.functionField) z := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih =>
    rw [pow_succ, ord_mul, ih]
    push_cast
    ring

omit [IsIntegral X] [IsLocallyNoetherian X] in
private lemma div_nsmul (D : WeilDivisor X) (n : ℕ) (z : PrimeDivisor X) :
    (n • D) z = (n : ℤ) * D z := by
  simp

private lemma cartier_nsmul {D : WeilDivisor X} (hD : IsCartier D) (n : ℕ) :
    IsCartier (n • D) := by
  intro x
  obtain ⟨U, f, hx, hf⟩ := hD x
  exact ⟨U, f ^ n, hx, fun z hz => by rw [div_nsmul, ord_pow, hf z hz]⟩

private def Good {M : Type*} [AddCommMonoid M] (d : M →+ WeilDivisor X)
    (m : M) (f : X.functionFieldˣ) : Prop :=
  ∀ z : PrimeDivisor X, 0 ≤ X.ord (f : X.functionField) z + d m z

private def gens {M : Type*} [AddCommMonoid M] (d : M →+ WeilDivisor X) :
    Submonoid (AddMonoidAlgebra X.functionField M) where
  carrier := {p | ∃ m f, Good d m f ∧ p = AddMonoidAlgebra.single m (f : X.functionField)}
  one_mem' := by
    refine ⟨0, 1, fun z => ?_, ?_⟩
    · simp [ord_one]
    · simp [AddMonoidAlgebra.one_def]
  mul_mem' := by
    rintro _ _ ⟨m, f, hf, rfl⟩ ⟨n, g, hg, rfl⟩
    refine ⟨m + n, f * g, fun z => ?_, by simp [AddMonoidAlgebra.single_mul_single]⟩
    have h₁ := hf z
    have h₂ := hg z
    rw [ord_mul, map_add, Finsupp.coe_add, Pi.add_apply]
    omega

private lemma single_good {M : Type*} [AddCommMonoid M] {d : M →+ WeilDivisor X}
    {m : M} {f : X.functionFieldˣ}
    (h : AddMonoidAlgebra.single m (f : X.functionField) ∈ gens d) : Good d m f := by
  classical
  obtain ⟨n, g, hg, he⟩ := h
  have hfg := congrArg AddMonoidAlgebra.coeff he
  simp only [AddMonoidAlgebra.coeff_single] at hfg
  obtain ⟨hm, hc⟩ | ⟨hf, _⟩ := (Finsupp.single_eq_single_iff _ _ _ _).mp hfg
  · subst n
    have hu : f = g := Units.ext hc
    subst g
    exact hg
  · exact (f.ne_zero hf).elim

variable (s : X ⟶ Spec (CommRingCat.of ℂ))

private lemma section_eq {M : Type} [AddCommMonoid M] (d : M →+ WeilDivisor X) :
    let _inst := functionFieldAlgebra s
    sectionAlgebra s d =
      Algebra.adjoin ℂ (gens (X := X) d : Set (AddMonoidAlgebra X.functionField M)) := by
  rfl

private lemma section_span {M : Type} [AddCommMonoid M] (d : M →+ WeilDivisor X) :
    letI := functionFieldAlgebra s
    (sectionAlgebra s d).toSubmodule = Submodule.span ℂ (gens d : Set _) := by
  letI := functionFieldAlgebra s
  rw [section_eq s d, Algebra.adjoin_eq_span, Submonoid.closure_eq]

private lemma finite_generators {A : Type*} [CommRing A] [Algebra ℂ A]
    (S : Set A) (h : Algebra.FiniteType ℂ (Algebra.adjoin ℂ S)) :
    ∃ T : Finset A, (T : Set A) ⊆ S ∧ Algebra.adjoin ℂ (T : Set A) = Algebra.adjoin ℂ S := by
  classical
  have hex : ∀ x ∈ Algebra.adjoin ℂ S, ∃ T : Finset A,
      (T : Set A) ⊆ S ∧ x ∈ Algebra.adjoin ℂ (T : Set A) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨{x}, by simpa, Algebra.subset_adjoin (by simp)⟩
    | algebraMap c => exact ⟨∅, by simp, algebraMap_mem _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨T, hT, hx⟩ := hx
      obtain ⟨U, hU, hy⟩ := hy
      exact ⟨T ∪ U, by simpa [Set.union_subset_iff] using ⟨hT, hU⟩,
        add_mem (Algebra.adjoin_mono (by simp) hx) (Algebra.adjoin_mono (by simp) hy)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨T, hT, hx⟩ := hx
      obtain ⟨U, hU, hy⟩ := hy
      exact ⟨T ∪ U, by simpa [Set.union_subset_iff] using ⟨hT, hU⟩,
        mul_mem (Algebra.adjoin_mono (by simp) hx) (Algebra.adjoin_mono (by simp) hy)⟩
  obtain ⟨U, hU⟩ := h.out
  choose T hTs hTm using fun x : Algebra.adjoin ℂ S => hex x x.2
  refine ⟨U.biUnion T, ?_, le_antisymm (Algebra.adjoin_mono ?_) ?_⟩
  · intro x hx
    obtain ⟨y, _, hxy⟩ := Finset.mem_biUnion.mp hx
    exact hTs y hxy
  · intro x hx
    obtain ⟨y, _, hxy⟩ := Finset.mem_biUnion.mp hx
    exact hTs y hxy
  · have hle : Algebra.adjoin ℂ (U : Set (Algebra.adjoin ℂ S)) ≤
        (Algebra.adjoin ℂ ((U.biUnion T : Finset A) : Set A)).comap (Algebra.adjoin ℂ S).val := by
      apply Algebra.adjoin_le
      intro x hx
      exact Algebra.adjoin_mono (fun y hy => Finset.mem_biUnion.mpr ⟨x, hx, hy⟩) (hTm x)
    exact fun x hx => hle (hU.symm ▸ (show (⟨x, hx⟩ : Algebra.adjoin ℂ S) ∈ ⊤ from trivial))

private lemma mem_section {M : Type} [AddCommMonoid M] (d : M →+ WeilDivisor X)
    (m : M) (f : X.functionFieldˣ) (hf : Good d m f) :
    letI := functionFieldAlgebra s
    AddMonoidAlgebra.single m (f : X.functionField) ∈ sectionAlgebra s d := by
  letI := functionFieldAlgebra s
  rw [section_eq s d]
  exact Algebra.subset_adjoin ⟨m, f, hf, rfl⟩

set_option maxHeartbeats 1000000 in
private lemma finite_veronese (D : WeilDivisor X) (n : ℕ) (hn : 0 < n)
    (hV : letI := functionFieldAlgebra s
      Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees (n • D)))) :
    letI := functionFieldAlgebra s
    Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees D)) := by
  classical
  letI := functionFieldAlgebra s
  let A := AddMonoidAlgebra X.functionField ℕ
  let R := sectionAlgebra s (sectionDegrees D)
  let V := sectionAlgebra s (sectionDegrees (n • D))
  let p : ℕ →+ ℕ := ⟨⟨fun m => n * m, Nat.mul_zero n⟩, Nat.mul_add n⟩
  let F : A →ₐ[ℂ] A := AddMonoidAlgebra.mapDomainAlgHom ℂ X.functionField p
  have hF (m : ℕ) (a : X.functionField) :
      F (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single (n * m) a := by
    change AddMonoidAlgebra.mapDomain (fun k : ℕ => n * k) (AddMonoidAlgebra.single m a) = _
    rw [AddMonoidAlgebra.mapDomain_single]
  have hgood (m : ℕ) (f : X.functionFieldˣ) :
      Good (sectionDegrees (n • D)) m f ↔ Good (sectionDegrees D) (n * m) f := by
    change (∀ z : PrimeDivisor X, 0 ≤ X.ord (f : X.functionField) z + (m • (n • D)) z) ↔
      (∀ z : PrimeDivisor X, 0 ≤ X.ord (f : X.functionField) z + ((n * m) • D) z)
    rw [smul_smul, Nat.mul_comm m n]
  let B := V.map F
  let e : V →ₐ[ℂ] B := (F.comp V.val).codRestrict B fun x => ⟨x, x.2, rfl⟩
  have : Algebra.FiniteType ℂ V := hV
  have hB : Algebra.FiniteType ℂ B := Algebra.FiniteType.of_surjective e (by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  have heq : B = Algebra.adjoin ℂ (F '' (gens (sectionDegrees (n • D)) : Set A)) := by
    change V.map F = _
    dsimp only [V]
    rw [section_eq s (sectionDegrees (n • D)), AlgHom.map_adjoin]
  have hBR : B ≤ R := by
    rw [heq]
    apply Algebra.adjoin_le
    rintro _ ⟨_, ⟨m, f, hf, rfl⟩, rfl⟩
    rw [hF]
    exact mem_section s _ _ _ ((hgood m f).mp hf)
  have hmem (m : ℕ) (f : X.functionFieldˣ) (hf : Good (sectionDegrees D) m f)
      (hm : n ∣ m) : AddMonoidAlgebra.single m (f : X.functionField) ∈ B := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨AddMonoidAlgebra.single k (f : X.functionField),
      mem_section s _ _ _ ((hgood k f).mpr hf), hF k _⟩
  let ι : B →ₐ[ℂ] R := Subalgebra.inclusion hBR
  let instBR : Algebra B R := ι.toRingHom.toAlgebra
  have : IsScalarTower ℂ B R := IsScalarTower.of_algebraMap_eq' rfl
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  -- Multiplication by a suitable power of one monomial embeds each residue class into B.
  let S (i : Fin n) : Set R := {x | ∃ (m : ℕ) (f : X.functionFieldˣ),
    Good (sectionDegrees D) m f ∧ m % n = i.val ∧
      (x : A) = AddMonoidAlgebra.single m (f : X.functionField)}
  let P (i : Fin n) : Submodule B R := Submodule.span B (S i)
  let j : B →ₗ[B] R := Algebra.linearMap B R
  have : IsNoetherian B (LinearMap.range j) :=
    isNoetherian_of_surjective j.rangeRestrict j.range_rangeRestrict
  have hP (i : Fin n) : IsNoetherian B (P i) := by
    by_cases h : (S i).Nonempty
    · obtain ⟨x₀, m₀, f₀, hf₀, hm₀, hx₀⟩ := h
      let q := x₀ ^ (n - 1)
      have hq : (q : A) = AddMonoidAlgebra.single ((n - 1) * m₀)
          ((f₀ ^ (n - 1) : X.functionFieldˣ) : X.functionField) := by
        dsimp only [q]
        rw [Subalgebra.coe_pow, hx₀, AddMonoidAlgebra.single_pow]
        simp
      have hqg : AddMonoidAlgebra.single ((n - 1) * m₀)
          ((f₀ ^ (n - 1) : X.functionFieldˣ) : X.functionField) ∈ gens (sectionDegrees D) := by
        rw [← hq, Subalgebra.coe_pow, hx₀]
        exact pow_mem (show AddMonoidAlgebra.single m₀ (f₀ : X.functionField) ∈
          gens (sectionDegrees D) from ⟨m₀, f₀, hf₀, rfl⟩) _
      have hq₀ : q ≠ 0 := by
        intro hzero
        have hcoeff := congrArg (fun y : R => (y : A).coeff ((n - 1) * m₀)) hzero
        simp [hq] at hcoeff
      have hprod (x : R) (hx : x ∈ S i) : q * x ∈ LinearMap.range j := by
        obtain ⟨m, f, hf, hm, hx⟩ := hx
        have hd : n ∣ (n - 1) * m₀ + m := by
          have he : (n - 1) * m₀ + m₀ = n * m₀ := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
          apply Nat.dvd_of_mod_eq_zero
          calc
            ((n - 1) * m₀ + m) % n = ((n - 1) * m₀ + m₀) % n := by
              rw [Nat.add_mod ((n - 1) * m₀) m, Nat.add_mod ((n - 1) * m₀) m₀, hm, hm₀]
            _ = 0 := by rw [he, Nat.mul_mod_right]
        have hfx : AddMonoidAlgebra.single m (f : X.functionField) ∈ gens (sectionDegrees D) :=
          ⟨m, f, hf, rfl⟩
        have hg := mul_mem hqg hfx
        rw [AddMonoidAlgebra.single_mul_single] at hg
        have hqb : ((q * x : R) : A) ∈ B := by
          rw [Subalgebra.coe_mul, hq, hx, AddMonoidAlgebra.single_mul_single, ← Units.val_mul]
          exact hmem _ _ (single_good hg) hd
        exact ⟨⟨(q * x : R), hqb⟩, rfl⟩
      have hlin (x : R) (hx : x ∈ P i) : q * x ∈ LinearMap.range j := by
        induction hx using Submodule.span_induction with
        | mem x hx => exact hprod x hx
        | zero => simp
        | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
        | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
      let L : P i →ₗ[B] LinearMap.range j :=
        ((LinearMap.mulLeft B q).comp (P i).subtype).codRestrict _ fun x => hlin x x.2
      refine isNoetherian_of_injective L ?_
      intro x y he
      apply Subtype.ext
      exact mul_left_cancel₀ hq₀ (congrArg Subtype.val he)
    · have hbot : P i = ⊥ := by
        apply le_antisymm (Submodule.span_le.mpr (fun x hx => (h ⟨x, hx⟩).elim)) bot_le
      rw [hbot]
      infer_instance
  let Ptot : Submodule B R := ⨆ i, P i
  have htop : Ptot = ⊤ := by
    have hle : R.toSubmodule ≤ (Ptot.restrictScalars ℂ).map R.val.toLinearMap := by
      change (sectionAlgebra s (sectionDegrees D)).toSubmodule ≤ _
      rw [section_span s (sectionDegrees D)]
      apply Submodule.span_le.mpr
      rintro _ ⟨m, f, hf, rfl⟩
      let x : R := ⟨AddMonoidAlgebra.single m (f : X.functionField), mem_section s _ _ _ hf⟩
      let i : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
      exact ⟨x, le_iSup P i (Submodule.subset_span ⟨m, f, hf, rfl, rfl⟩), rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := hle x.2
    exact (Subtype.ext he : y = x) ▸ hy
  have : IsNoetherian B Ptot := isNoetherian_iSup
  have hfg : Ptot.FG := (Module.Finite.iff_fg (N := Ptot)).mp
    ⟨IsNoetherian.noetherian (⊤ : Submodule B Ptot)⟩
  rw [htop] at hfg
  have : Module.Finite B R := ⟨hfg⟩
  exact Algebra.FiniteType.trans hB (Module.Finite.finiteType R)

set_option maxHeartbeats 1500000 in
private lemma finite_diagonal {k : ℕ} (basis : Fin k → WeilDivisor X)
    (D : WeilDivisor X) (hD : IsCartier D) (n : ℕ) (a : Fin k → ℤ)
    (hcoord : Coordinates basis D n a)
    (hpos : ∀ E l b, IsCartier E → 0 < l → Coordinates basis E l b →
      HasNonzeroSection E → ∀ i, 0 ≤ b i)
    (hC : Algebra.FiniteType ℂ (sectionAlgebra s (coxDegrees basis))) :
    Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees (n • D))) := by
  classical
  letI := functionFieldAlgebra s
  obtain ⟨f, hf⟩ := hcoord
  let d := coxDegrees basis
  let dv := sectionDegrees (n • D)
  let A := AddMonoidAlgebra X.functionField (Fin k → ℕ)
  let B := AddMonoidAlgebra X.functionField ℕ
  let V := sectionAlgebra s dv
  have hscaled (m : ℕ) (z : PrimeDivisor X) :
      dv m z = (∑ i, ((m : ℤ) * a i) * basis i z) +
        X.ord ((f ^ m : X.functionFieldˣ) : X.functionField) z := by
    change (m • (n • D)) z = _
    rw [div_nsmul, div_nsmul, hf z, ord_pow, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  have hcompare (m : ℕ) (v : Fin k → ℕ) (hv : ∀ i, (v i : ℤ) = (m : ℤ) * a i)
      (g : X.functionFieldˣ) : Good dv m g ↔ Good d v (g * f ^ m) := by
    have hc (z : PrimeDivisor X) : d v z = ∑ i, ((m : ℤ) * a i) * basis i z := by
      change (∑ i, v i • basis i) z = _
      simp only [Finsupp.finsetSum_apply, div_nsmul, hv]
    unfold Good
    simp only [hscaled, ord_mul, hc, add_assoc, add_comm]
  have hdegree (m : ℕ) (g : X.functionFieldˣ) (hg : Good dv m g) :
      ∃ v : Fin k → ℕ, ∀ i, (v i : ℤ) = (m : ℤ) * a i := by
    have hc : Coordinates basis (dv m) 1 (fun i => (m : ℤ) * a i) :=
      ⟨f ^ m, fun z => by simpa only [Nat.cast_one, one_mul] using hscaled m z⟩
    have hp := hpos _ 1 _ (cartier_nsmul (cartier_nsmul hD n) m) (by decide) hc ⟨g, hg⟩
    exact ⟨fun i => ((m : ℤ) * a i).toNat, fun i => Int.toNat_of_nonneg (hp i)⟩
  have hfin : Algebra.FiniteType ℂ (Algebra.adjoin ℂ (gens d : Set A)) :=
    section_eq s d ▸ hC
  obtain ⟨T, hT, hT'⟩ := finite_generators (gens d : Set A) hfin
  choose v u hu he using fun i : T =>
    (show ∃ v u, Good d v u ∧ (i : A) = AddMonoidAlgebra.single v (u : X.functionField)
      from hT i.2)
  let degree (e : T → ℕ) : Fin k → ℕ := ∑ i, e i • v i
  let coeff (e : T → ℕ) : X.functionFieldˣ := ∏ i, u i ^ e i
  have hmon (e : T → ℕ) :
      (∏ i : T, (i : A) ^ e i) =
        AddMonoidAlgebra.single (degree e) (coeff e : X.functionField) := by
    calc
      _ = ∏ i : T, AddMonoidAlgebra.single (e i • v i)
          ((u i ^ e i : X.functionFieldˣ) : X.functionField) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [he, AddMonoidAlgebra.single_pow, Units.val_pow_eq_pow_val]
      _ = _ := by rw [AddMonoidAlgebra.prod_single]; simp only [degree, coeff, Units.coe_prod]
  have hdegree_add (e e' : T → ℕ) : degree (e + e') = degree e + degree e' := by
    simp only [degree, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]
  have hgood (e : T → ℕ) : Good d (degree e) (coeff e) := by
    apply single_good
    rw [← hmon]
    exact prod_mem fun i _ => pow_mem (hT i.2) _
  -- Keep the section degree alongside the exponents, including when a is zero.
  let E := (T → ℕ) × ℕ
  let P : AddSubmonoid E :=
    { carrier := {p | ∀ i, (degree p.1 i : ℤ) = (p.2 : ℤ) * a i}
      zero_mem' := by simp [degree]
      add_mem' := by
        intro p q hp hq i
        change ((degree (p.1 + q.1) i : ℕ) : ℤ) = ((p.2 + q.2 : ℕ) : ℤ) * a i
        rw [hdegree_add, Pi.add_apply, Nat.cast_add, Nat.cast_add, hp i, hq i, add_mul] }
  have hP : P.FG := by
    apply AddSubmonoid.fg_of_subtractive
    intro p hp q hpq i
    have h := hpq i
    change ((degree (p.1 + q.1) i : ℕ) : ℤ) = ((p.2 + q.2 : ℕ) : ℤ) * a i at h
    rw [hdegree_add, Pi.add_apply, Nat.cast_add, Nat.cast_add, add_mul, hp i, add_left_cancel_iff] at h
    exact h
  obtain ⟨U, hU⟩ := hP
  let out (p : E) : B :=
    AddMonoidAlgebra.single p.2 ((coeff p.1 * (f ^ p.2)⁻¹ : X.functionFieldˣ) : X.functionField)
  have hout (p : E) (hp : p ∈ P) : out p ∈ V := by
    apply mem_section
    apply (hcompare p.2 (degree p.1) hp _).mpr
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hgood p.1
  let W := Algebra.adjoin ℂ (out '' (U : Set E))
  have hWP : W ≤ V := by
    apply Algebra.adjoin_le
    rintro _ ⟨p, hp, rfl⟩
    exact hout p (hU ▸ AddSubmonoid.subset_closure hp)
  have hW (p : E) (hp : p ∈ P) : out p ∈ W := by
    have hp' : p ∈ AddSubmonoid.closure (U : Set E) := hU.symm ▸ hp
    clear hp
    induction hp' using AddSubmonoid.closure_induction with
    | mem p hp => exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
    | zero =>
      have hz : out 0 = 1 := by
        simp [out, coeff]
        exact AddMonoidAlgebra.one_def.symm
      rw [hz]
      exact one_mem W
    | add p q _ _ hp hq =>
      have he : out (p + q) = out p * out q := by
        have hc : coeff (p.1 + q.1) = coeff p.1 * coeff q.1 := by
          simp [coeff, pow_add, Finset.prod_mul_distrib]
        change AddMonoidAlgebra.single (p.2 + q.2)
          ((coeff (p.1 + q.1) * (f ^ (p.2 + q.2))⁻¹ : X.functionFieldˣ) : X.functionField) =
          AddMonoidAlgebra.single p.2
            ((coeff p.1 * (f ^ p.2)⁻¹ : X.functionFieldˣ) : X.functionField) *
          AddMonoidAlgebra.single q.2
            ((coeff q.1 * (f ^ q.2)⁻¹ : X.functionFieldˣ) : X.functionField)
        rw [AddMonoidAlgebra.single_mul_single, ← Units.val_mul, hc, pow_add, mul_inv_rev]
        apply congrArg (fun w : X.functionFieldˣ =>
          AddMonoidAlgebra.single (p.2 + q.2) (w : X.functionField))
        ac_rfl
      rw [he]
      exact mul_mem hp hq
  have hVW : V ≤ W := by
    change sectionAlgebra s dv ≤ W
    rw [section_eq s dv]
    apply Algebra.adjoin_le
    rintro _ ⟨m, g, hg, rfl⟩
    obtain ⟨v₀, hv₀⟩ := hdegree m g hg
    have hx : AddMonoidAlgebra.single v₀ ((g * f ^ m : X.functionFieldˣ) : X.functionField) ∈
        (Algebra.adjoin ℂ (T : Set A)).toSubmodule := by
      rw [hT', ← section_eq s d]
      exact mem_section s d _ _ ((hcompare m v₀ hv₀ g).mp hg)
    let L : A →ₗ[ℂ] B := (AddMonoidAlgebra.lsingle m).comp
      ((LinearMap.mulLeft ℂ (((f ^ m)⁻¹ : X.functionFieldˣ) : X.functionField)).comp
        ((Finsupp.lapply v₀).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap))
    have hL (x : A) : L x =
        AddMonoidAlgebra.single m
          ((((f ^ m)⁻¹ : X.functionFieldˣ) : X.functionField) * x.coeff v₀) := rfl
    have hproj : (Algebra.adjoin ℂ (T : Set A)).toSubmodule ≤ W.toSubmodule.comap L := by
      rw [Algebra.adjoin_eq_span]
      apply Submodule.span_le.mpr
      intro x hx
      have hr : (T : Set A) = Set.range (fun i : T => (i : A)) := by ext; simp
      rw [hr] at hx
      obtain ⟨e, he⟩ := Submonoid.exists_of_mem_closure_range (fun i : T => (i : A)) x hx
      change L x ∈ W
      rw [he, hmon, hL, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h : degree e = v₀
      · rw [if_pos h]
        have hp : (e, m) ∈ P := fun i => by rw [show degree e = v₀ from h]; exact hv₀ i
        simpa [out, mul_comm] using hW (e, m) hp
      · rw [if_neg h, mul_zero, AddMonoidAlgebra.single_zero]
        exact zero_mem _
    have hy := hproj hx
    change L (AddMonoidAlgebra.single v₀
      ((g * f ^ m : X.functionFieldˣ) : X.functionField)) ∈ W at hy
    rwa [hL, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl, ← Units.val_mul,
      mul_comm ((f ^ m)⁻¹) (g * f ^ m), mul_assoc, mul_inv_cancel, mul_one] at hy
  constructor
  apply (Subalgebra.fg_top V).mpr
  rw [le_antisymm hVW hWP]
  exact Subalgebra.fg_def.mpr ⟨_, U.finite_toSet.image _, rfl⟩

end OMA.Mo452348

theorem OMA.solution : type_of% @OMA.S_mo_452348.main := by
  intro X _ _ s hs D hD
  obtain ⟨_, _, _, k, basis, _, _, hspan, hpos, hC⟩ := hs
  obtain ⟨n, a, hn, ha⟩ := hspan D hD
  exact OMA.Mo452348.finite_veronese s D n hn
    (OMA.Mo452348.finite_diagonal s basis D hD n a ha hpos hC)
