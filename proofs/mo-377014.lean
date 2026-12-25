import OMAStatements.S_mo_377014
import Mathlib

namespace OMA.P_mo_377014

open OMA.S_mo_377014

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma phi0_mk (k : Type u) [Field k] (p : MvPolynomial (Fin 3) k) :
    jouanolouPhi0 k (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval (fun i : Fin 3 =>
        match i with
        | 0 => (1 : MvPolynomial (Fin 2) k) - MvPolynomial.X 0 * MvPolynomial.X 1
        | 1 => MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1)
        | 2 => MvPolynomial.X 1) p :=
  rfl

private lemma phi1_mk (k : Type u) [Field k] (p : MvPolynomial (Fin 3) k) :
    jouanolouPhi1 k (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval (fun i : Fin 3 =>
        match i with
        | 0 => MvPolynomial.X 0 * MvPolynomial.X 1
        | 1 => MvPolynomial.X 1
        | 2 => MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1)) p :=
  rfl

private lemma mem_maximalIdeal_atPrime_iff {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime]
    (a : R) :
    algebraMap R (Localization.AtPrime P) a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) ↔
      a ∈ P := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    by_contra ha
    exact hnu (IsLocalization.map_units (Localization.AtPrime P) ⟨a, (show a ∈ P.primeCompl from ha)⟩)
  · intro ha hu
    obtain ⟨u, hu⟩ := hu
    let uinv : Localization.AtPrime P := ↑(u⁻¹)
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj P.primeCompl uinv
    have hmul : algebraMap R (Localization.AtPrime P) (a * b) =
        algebraMap R (Localization.AtPrime P) (s : R) := by
      calc algebraMap R (Localization.AtPrime P) (a * b)
          = (u : Localization.AtPrime P) * algebraMap R (Localization.AtPrime P) b := by
            rw [map_mul, hu]
        _ = (u : Localization.AtPrime P) *
              (uinv * algebraMap R (Localization.AtPrime P) (s : R)) := by
            rw [← hbs]
        _ = ((u : Localization.AtPrime P) * uinv) *
              algebraMap R (Localization.AtPrime P) (s : R) := by ring
        _ = algebraMap R (Localization.AtPrime P) (s : R) := by
            rw [show (u : Localization.AtPrime P) * uinv = 1 from u.mul_inv, one_mul]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hmul
    have hmem : (c : R) * (s : R) ∈ P := by
      rw [← hc]
      exact P.mul_mem_left _ (P.mul_mem_right _ ha)
    rcases (inferInstance : P.IsPrime).mem_or_mem hmem with hcP | hsP
    · exact c.2 hcP
    · exact s.2 hsP

set_option maxHeartbeats 1200000 in
private lemma gen_prime (k : Type u) [Field k] :
    (Ideal.span ({MvPolynomial.X 0 * (1 - MvPolynomial.X 0) - MvPolynomial.X 1 * MvPolynomial.X 2} :
      Set (MvPolynomial (Fin 3) k))).IsPrime := by
  let f : MvPolynomial (Fin 3) k :=
    MvPolynomial.X 0 * (1 - MvPolynomial.X 0) - MvPolynomial.X 1 * MvPolynomial.X 2
  have hirr : Irreducible f := by
    let e : MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k) :=
      (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 3) 2)).trans (MvPolynomial.finSuccEquiv k 2)
    suffices h : Irreducible (e f) by
      have h' := h.map e.symm.toRingEquiv
      have hEq : e.symm.toRingEquiv (e f) = f := e.symm_apply_apply f
      rwa [hEq] at h'
    have he0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 1) := by
      change MvPolynomial.finSuccEquiv k 2 (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (MvPolynomial.X 0)) = _
      rw [MvPolynomial.rename_X, Equiv.swap_apply_left, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
        MvPolynomial.finSuccEquiv_X_succ]
    have he1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
      change MvPolynomial.finSuccEquiv k 2 (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (MvPolynomial.X 1)) = _
      rw [MvPolynomial.rename_X, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
        show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
    have he2 : e (MvPolynomial.X 2) = Polynomial.X := by
      change MvPolynomial.finSuccEquiv k 2 (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (MvPolynomial.X 2)) = _
      rw [MvPolynomial.rename_X, Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]
    have hef : e f = Polynomial.C (MvPolynomial.X 1 * (1 - MvPolynomial.X 1)) -
        Polynomial.C (MvPolynomial.X 0) * Polynomial.X := by
      dsimp only [f]
      rw [map_sub, map_mul, map_sub, map_one, map_mul, he0, he1, he2,
        map_mul, map_sub, map_one]
    rw [hef]
    have hne : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hlin_eq : Polynomial.C (MvPolynomial.X 1 * (1 - MvPolynomial.X 1)) -
        Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * Polynomial.X =
        Polynomial.C (-MvPolynomial.X 0) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 1 * (1 - MvPolynomial.X 1)) := by
      rw [map_neg]; ring
    have hdeg : (Polynomial.C (MvPolynomial.X 1 * (1 - MvPolynomial.X 1)) -
        Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * Polynomial.X).natDegree = 1 := by
      rw [hlin_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr hne)
      · rw [Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr hne), Polynomial.natDegree_C]
        omega
    refine ⟨?_, ?_⟩
    · intro hu
      have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := fun hz => by rw [hz, zero_mul] at hab; rw [hab] at hdeg; simp at hdeg
      have hb0 : b ≠ 0 := fun hz => by rw [hz, mul_zero] at hab; rw [hab] at hdeg; simp at hdeg
      have hsum : a.natDegree + b.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have hconst_unit : ∀ (c : MvPolynomial (Fin 2) k) (q : Polynomial (MvPolynomial (Fin 2) k)),
          Polynomial.C (MvPolynomial.X 1 * (1 - MvPolynomial.X 1)) -
            Polynomial.C (MvPolynomial.X 0) * Polynomial.X = Polynomial.C c * q → IsUnit c := by
        intro c q hcq
        have hc0 : c ∣ MvPolynomial.X 1 * (1 - MvPolynomial.X 1) :=
          ⟨q.coeff 0, by
            have := congrArg (fun p => p.coeff 0) hcq
            simpa [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_zero] using this⟩
        have hc1 : c ∣ -(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) :=
          ⟨q.coeff 1, by
            have := congrArg (fun p => p.coeff 1) hcq
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_ne_zero (by decide), zero_sub,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul] at this
            exact this⟩
        obtain ⟨u, hu⟩ := hc0
        obtain ⟨v, hv⟩ := hc1
        let ev : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
          MvPolynomial.aeval fun i : Fin 2 => if i = 1 then Polynomial.X else 0
        have hev_u : ev c * ev u = Polynomial.X * (1 - Polynomial.X) := by
          have := congrArg ev hu; simpa [ev] using this.symm
        have hev_v : ev c * ev v = 0 := by
          have := congrArg ev hv; simpa [ev] using this.symm
        have hevc_ne : ev c ≠ 0 := fun hz => by
          rw [hz, zero_mul] at hev_u
          have := congrArg (fun p : Polynomial k => p.coeff 1) hev_u
          simp [mul_sub] at this
        have hevv0 : ev v = 0 := (mul_eq_zero.mp hev_v).resolve_left hevc_ne
        have hdvd_v : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∣ v := by
          let e2 := MvPolynomial.finSuccEquiv k 1
          let φ : MvPolynomial (Fin 1) k →ₐ[k] Polynomial k :=
            MvPolynomial.aeval fun _ : Fin 1 => Polynomial.X
          have hφ_inj : Function.Injective φ := by
            let ψ : Polynomial k →ₐ[k] MvPolynomial (Fin 1) k := Polynomial.aeval (MvPolynomial.X 0)
            have hleft : ψ.comp φ = AlgHom.id k (MvPolynomial (Fin 1) k) := by
              apply MvPolynomial.algHom_ext; intro i; fin_cases i; simp [φ, ψ]
            exact Function.LeftInverse.injective fun x => congrArg (fun g => g x) hleft
          have hcomp : ∀ p : MvPolynomial (Fin 2) k,
              Polynomial.eval₂RingHom φ.toRingHom 0 (e2 p) = ev p := fun p => by
            induction p using MvPolynomial.induction_on with
            | C a =>
              have hC : e2 (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
                dsimp only [e2]
                rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
                rfl
              rw [hC]
              simp [φ, ev]
            | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
            | mul_X p₁ i ih =>
              rw [map_mul, map_mul, map_mul, ih]
              congr 1
              rcases fin2_cases i with rfl | rfl
              · rw [show e2 (MvPolynomial.X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero]
                simp [ev]
              · rw [show e2 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) from
                  MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))]
                simp [φ, ev]
          have hv0 : φ ((e2 v).coeff 0) = 0 := by
            have := hcomp v
            rw [hevv0] at this
            simpa [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_at_zero] using this
          have hcoeff0 : (e2 v).coeff 0 = 0 := hφ_inj (hv0.trans (map_zero φ).symm)
          obtain ⟨w, hw⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
          refine ⟨e2.symm w, ?_⟩
          apply e2.injective
          rw [map_mul, e2.apply_symm_apply,
            show e2 (MvPolynomial.X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero]
          exact hw
        obtain ⟨w, hw⟩ := hdvd_v
        have hneg : c * w = -1 := by
          apply mul_left_cancel₀ hne
          calc MvPolynomial.X 0 * (c * w) = c * (MvPolynomial.X 0 * w) := by ring
            _ = c * v := by rw [← hw]
            _ = -(MvPolynomial.X 0) := hv.symm
            _ = MvPolynomial.X 0 * (-1) := by ring
        exact isUnit_iff_exists_inv.mpr ⟨-w, by linear_combination -hneg⟩
      have lift_unit : ∀ c : MvPolynomial (Fin 2) k, IsUnit c →
          IsUnit (Polynomial.C c : Polynomial (MvPolynomial (Fin 2) k)) := fun c hc => by
        obtain ⟨u, hu⟩ := hc
        exact ⟨⟨Polynomial.C u.val, Polynomial.C u.inv,
          by rw [← map_mul, u.val_inv, map_one],
          by rw [← map_mul, u.inv_val, map_one]⟩, congrArg Polynomial.C hu⟩
      rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha | hb
      · left
        have ha_eq : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha
        rw [ha_eq] at hab ⊢
        exact lift_unit (a.coeff 0) (hconst_unit (a.coeff 0) b hab)
      · right
        have hb_eq : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb
        rw [hb_eq] at hab ⊢
        rw [mul_comm a (Polynomial.C (b.coeff 0))] at hab
        exact lift_unit (b.coeff 0) (hconst_unit (b.coeff 0) a hab)
  rw [Ideal.span_singleton_prime hirr.ne_zero]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

private lemma part_domain (k : Type u) [Field k] : IsDomain (JouanolouRing k) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr (gen_prime k)

private lemma chart_cover (k : Type u) [Field k] (p : PrimeSpectrum (JouanolouRing k)) :
    p ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔
        PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔
        (PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔
         PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k)) := by
  by_contra h
  simp only [TopologicalSpace.Opens.mem_sup, PrimeSpectrum.mem_basicOpen, not_or, not_not] at h
  rcases h with ⟨⟨hx, _⟩, ⟨_, h1x⟩⟩
  have h1 : (1 : JouanolouRing k) ∈ p.asIdeal := by
    have := p.asIdeal.add_mem hx h1x
    simpa [map_sub] using this
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private lemma phi0_pow_mem_range (k : Type u) [Field k] (f : MvPolynomial (Fin 2) k) :
    (∃ n : ℕ, (jouanolouPhi0 k (Ideal.Quotient.mk _ (MvPolynomial.X 0))) ^ n * f ∈ Set.range (jouanolouPhi0 k)) ∧
    (∃ n : ℕ, (jouanolouPhi0 k (Ideal.Quotient.mk _ (MvPolynomial.X 2))) ^ n * f ∈ Set.range (jouanolouPhi0 k)) := by
  let xJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let yJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  let zJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 2)
  have hx0 : jouanolouPhi0 k xJ = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
    dsimp only [xJ]; rw [phi0_mk, MvPolynomial.aeval_X]
  have hy0 : jouanolouPhi0 k yJ = MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
    dsimp only [yJ]; rw [phi0_mk, MvPolynomial.aeval_X]
  have hz0 : jouanolouPhi0 k zJ = MvPolynomial.X 1 := by
    dsimp only [zJ]; rw [phi0_mk, MvPolynomial.aeval_X]
  have hmul0 : ∀ (g : MvPolynomial (Fin 2) k),
      (∃ n : ℕ, jouanolouPhi0 k xJ ^ n * g ∈ Set.range (jouanolouPhi0 k)) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨0, ⟨algebraMap k _ c, by simp⟩⟩
    | add g₁ g₂ ih₁ ih₂ =>
      obtain ⟨n₁, r₁, hr₁⟩ := ih₁
      obtain ⟨n₂, r₂, hr₂⟩ := ih₂
      refine ⟨n₁ + n₂, ⟨xJ ^ n₂ * r₁ + xJ ^ n₁ * r₂, ?_⟩⟩
      simp only [map_add, map_mul, map_pow, hr₁, hr₂]; ring
    | mul_X g i ih =>
      obtain ⟨n, r, hr⟩ := ih
      rcases fin2_cases i with rfl | rfl
      · refine ⟨n + 1, ⟨r * yJ, ?_⟩⟩
        rw [map_mul, hr, hy0, hx0]; ring
      · refine ⟨n, ⟨r * zJ, ?_⟩⟩
        rw [map_mul, hr, hz0]; ring
  have hmul2 : ∀ (g : MvPolynomial (Fin 2) k),
      (∃ n : ℕ, jouanolouPhi0 k zJ ^ n * g ∈ Set.range (jouanolouPhi0 k)) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨0, ⟨algebraMap k _ c, by simp⟩⟩
    | add g₁ g₂ ih₁ ih₂ =>
      obtain ⟨n₁, r₁, hr₁⟩ := ih₁
      obtain ⟨n₂, r₂, hr₂⟩ := ih₂
      refine ⟨n₁ + n₂, ⟨zJ ^ n₂ * r₁ + zJ ^ n₁ * r₂, ?_⟩⟩
      simp only [map_add, map_mul, map_pow, hr₁, hr₂]; ring
    | mul_X g i ih =>
      obtain ⟨n, r, hr⟩ := ih
      rcases fin2_cases i with rfl | rfl
      · refine ⟨n + 1, ⟨r * (1 - xJ), ?_⟩⟩
        rw [map_mul, map_sub, map_one, hr, hx0, hz0]; ring
      · refine ⟨n, ⟨r * zJ, ?_⟩⟩
        rw [map_mul, hr, hz0]; ring
  exact ⟨hmul0 f, hmul2 f⟩

private lemma phi1_pow_mem_range (k : Type u) [Field k] (f : MvPolynomial (Fin 2) k) :
    (∃ n : ℕ, (jouanolouPhi1 k (Ideal.Quotient.mk _ (MvPolynomial.X 1))) ^ n * f ∈ Set.range (jouanolouPhi1 k)) ∧
    (∃ n : ℕ, (jouanolouPhi1 k (Ideal.Quotient.mk _ (1 - MvPolynomial.X 0))) ^ n * f ∈ Set.range (jouanolouPhi1 k)) := by
  let xJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let yJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  let zJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 2)
  have hx1 : jouanolouPhi1 k xJ = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    dsimp only [xJ]; rw [phi1_mk, MvPolynomial.aeval_X]
  have hy1 : jouanolouPhi1 k yJ = MvPolynomial.X 1 := by
    dsimp only [yJ]; rw [phi1_mk, MvPolynomial.aeval_X]
  have hz1 : jouanolouPhi1 k zJ = MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
    dsimp only [zJ]; rw [phi1_mk, MvPolynomial.aeval_X]
  have hmul1 : ∀ (g : MvPolynomial (Fin 2) k),
      (∃ n : ℕ, jouanolouPhi1 k yJ ^ n * g ∈ Set.range (jouanolouPhi1 k)) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨0, ⟨algebraMap k _ c, by simp⟩⟩
    | add g₁ g₂ ih₁ ih₂ =>
      obtain ⟨n₁, r₁, hr₁⟩ := ih₁
      obtain ⟨n₂, r₂, hr₂⟩ := ih₂
      refine ⟨n₁ + n₂, ⟨yJ ^ n₂ * r₁ + yJ ^ n₁ * r₂, ?_⟩⟩
      simp only [map_add, map_mul, map_pow, hr₁, hr₂]; ring
    | mul_X g i ih =>
      obtain ⟨n, r, hr⟩ := ih
      rcases fin2_cases i with rfl | rfl
      · refine ⟨n + 1, ⟨r * xJ, ?_⟩⟩
        rw [map_mul, hr, hx1, hy1]; ring
      · refine ⟨n, ⟨r * yJ, ?_⟩⟩
        rw [map_mul, hr, hy1]; ring
  have hmul1x : ∀ (g : MvPolynomial (Fin 2) k),
      (∃ n : ℕ, jouanolouPhi1 k (1 - xJ) ^ n * g ∈ Set.range (jouanolouPhi1 k)) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨0, ⟨algebraMap k _ c, by simp⟩⟩
    | add g₁ g₂ ih₁ ih₂ =>
      obtain ⟨n₁, r₁, hr₁⟩ := ih₁
      obtain ⟨n₂, r₂, hr₂⟩ := ih₂
      refine ⟨n₁ + n₂, ⟨(1 - xJ) ^ n₂ * r₁ + (1 - xJ) ^ n₁ * r₂, ?_⟩⟩
      simp only [map_add, map_mul, map_pow, hr₁, hr₂]; ring
    | mul_X g i ih =>
      obtain ⟨n, r, hr⟩ := ih
      rcases fin2_cases i with rfl | rfl
      · refine ⟨n + 1, ⟨r * zJ, ?_⟩⟩
        rw [map_mul, hr, hz1, map_sub, map_one, hx1]; ring
      · refine ⟨n, ⟨r * yJ, ?_⟩⟩
        rw [map_mul, hr, hy1]; ring
  exact ⟨hmul1 f, by simpa only [map_sub, map_one] using hmul1x f⟩

set_option maxHeartbeats 600000 in
private lemma part_charts (k : Type u) [Field k] :
    ∃ (h0 : Function.Injective (PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom))
      (h1 : Function.Injective (PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom)),
      Set.range (PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom) =
        ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔
         PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) : JouanolouRing k)) : Set _) ∧
      Set.range (PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom) =
        ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔
         PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k)) : Set _) ∧
      PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom ⁻¹'
        ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔
         PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k)) : Set _) =
        (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) : Set _) ∧
      PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom ⁻¹'
        ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔
         PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) : JouanolouRing k)) : Set _) =
        (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) : Set _) := by
  let xJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let yJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  let zJ : JouanolouRing k := Ideal.Quotient.mk _ (MvPolynomial.X 2)
  have hx0 : jouanolouPhi0 k xJ = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
    dsimp only [xJ]; rw [phi0_mk, MvPolynomial.aeval_X]
  have hy0 : jouanolouPhi0 k yJ = MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
    dsimp only [yJ]; rw [phi0_mk, MvPolynomial.aeval_X]
  have hz0 : jouanolouPhi0 k zJ = MvPolynomial.X 1 := by
    dsimp only [zJ]; rw [phi0_mk, MvPolynomial.aeval_X]
  have hx1 : jouanolouPhi1 k xJ = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    dsimp only [xJ]; rw [phi1_mk, MvPolynomial.aeval_X]
  have hy1 : jouanolouPhi1 k yJ = MvPolynomial.X 1 := by
    dsimp only [yJ]; rw [phi1_mk, MvPolynomial.aeval_X]
  have hz1 : jouanolouPhi1 k zJ = MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
    dsimp only [zJ]; rw [phi1_mk, MvPolynomial.aeval_X]
  have hrel : xJ * (1 - xJ) = yJ * zJ := by
    have h0 : Ideal.Quotient.mk
        (Ideal.span ({MvPolynomial.X 0 * (1 - MvPolynomial.X 0) - MvPolynomial.X 1 * MvPolynomial.X 2} :
          Set (MvPolynomial (Fin 3) k)))
        (MvPolynomial.X 0 * (1 - MvPolynomial.X 0) - MvPolynomial.X 1 * MvPolynomial.X 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact sub_eq_zero.mp (by simpa [xJ, yJ, zJ, map_sub, map_mul] using h0)
  have hunit0 : jouanolouPhi0 k xJ + MvPolynomial.X 0 * jouanolouPhi0 k zJ = 1 := by
    rw [hx0, hz0]; ring
  have hunit1 : MvPolynomial.X 0 * jouanolouPhi1 k yJ + jouanolouPhi1 k (1 - xJ) = 1 := by
    rw [map_sub, map_one, hx1, hy1]; ring
  have hinj0 : Function.Injective (PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom) := by
    intro p q hpq
    have hmem : ∀ r : JouanolouRing k, jouanolouPhi0 k r ∈ p.asIdeal ↔ jouanolouPhi0 k r ∈ q.asIdeal :=
      fun r => by
        have := congrArg (fun x : PrimeSpectrum (JouanolouRing k) => r ∈ x.asIdeal) hpq
        simpa [PrimeSpectrum.comap] using this
    ext f
    by_cases hx : jouanolouPhi0 k xJ ∈ p.asIdeal
    · have hz : jouanolouPhi0 k zJ ∉ p.asIdeal := fun hzp =>
        p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hunit0 ▸ p.asIdeal.add_mem hx (p.asIdeal.mul_mem_left _ hzp)))
      have hzq : jouanolouPhi0 k zJ ∉ q.asIdeal := fun hzq => hz ((hmem zJ).mpr hzq)
      obtain ⟨n, r, hr⟩ := (phi0_pow_mem_range k f).2
      constructor
      · intro hf
        have h1 : jouanolouPhi0 k r ∈ q.asIdeal := (hmem r).mp (hr ▸ p.asIdeal.mul_mem_left _ hf)
        exact (q.isPrime.mem_or_mem (hr ▸ h1)).resolve_left fun hpow => hzq (q.isPrime.mem_of_pow_mem n hpow)
      · intro hf
        have h1 : jouanolouPhi0 k r ∈ p.asIdeal := (hmem r).mpr (hr ▸ q.asIdeal.mul_mem_left _ hf)
        exact (p.isPrime.mem_or_mem (hr ▸ h1)).resolve_left fun hpow => hz (p.isPrime.mem_of_pow_mem n hpow)
    · have hxq : jouanolouPhi0 k xJ ∉ q.asIdeal := fun hxq => hx ((hmem xJ).mpr hxq)
      obtain ⟨n, r, hr⟩ := (phi0_pow_mem_range k f).1
      constructor
      · intro hf
        have h1 : jouanolouPhi0 k r ∈ q.asIdeal := (hmem r).mp (hr ▸ p.asIdeal.mul_mem_left _ hf)
        exact (q.isPrime.mem_or_mem (hr ▸ h1)).resolve_left fun hpow => hxq (q.isPrime.mem_of_pow_mem n hpow)
      · intro hf
        have h1 : jouanolouPhi0 k r ∈ p.asIdeal := (hmem r).mpr (hr ▸ q.asIdeal.mul_mem_left _ hf)
        exact (p.isPrime.mem_or_mem (hr ▸ h1)).resolve_left fun hpow => hx (p.isPrime.mem_of_pow_mem n hpow)
  have hinj1 : Function.Injective (PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom) := by
    intro p q hpq
    have hmem : ∀ r : JouanolouRing k, jouanolouPhi1 k r ∈ p.asIdeal ↔ jouanolouPhi1 k r ∈ q.asIdeal :=
      fun r => by
        have := congrArg (fun x : PrimeSpectrum (JouanolouRing k) => r ∈ x.asIdeal) hpq
        simpa [PrimeSpectrum.comap] using this
    ext f
    by_cases hy : jouanolouPhi1 k yJ ∈ p.asIdeal
    · have h1x : jouanolouPhi1 k (1 - xJ) ∉ p.asIdeal := fun hp =>
        p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hunit1 ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hy) hp))
      have h1xq : jouanolouPhi1 k (1 - xJ) ∉ q.asIdeal := fun hq => h1x ((hmem (1 - xJ)).mpr hq)
      obtain ⟨n, r, hr⟩ := (phi1_pow_mem_range k f).2
      have hr' : jouanolouPhi1 k r = jouanolouPhi1 k (1 - xJ) ^ n * f := by
        simpa only [map_sub, map_one] using hr
      constructor
      · intro hf
        have h1 : jouanolouPhi1 k r ∈ q.asIdeal := (hmem r).mp (hr' ▸ p.asIdeal.mul_mem_left _ hf)
        exact (q.isPrime.mem_or_mem (hr' ▸ h1)).resolve_left fun hpow => h1xq (q.isPrime.mem_of_pow_mem n hpow)
      · intro hf
        have h1 : jouanolouPhi1 k r ∈ p.asIdeal := (hmem r).mpr (hr' ▸ q.asIdeal.mul_mem_left _ hf)
        exact (p.isPrime.mem_or_mem (hr' ▸ h1)).resolve_left fun hpow => h1x (p.isPrime.mem_of_pow_mem n hpow)
    · have hyq : jouanolouPhi1 k yJ ∉ q.asIdeal := fun hq => hy ((hmem yJ).mpr hq)
      obtain ⟨n, r, hr⟩ := (phi1_pow_mem_range k f).1
      constructor
      · intro hf
        have h1 : jouanolouPhi1 k r ∈ q.asIdeal := (hmem r).mp (hr ▸ p.asIdeal.mul_mem_left _ hf)
        exact (q.isPrime.mem_or_mem (hr ▸ h1)).resolve_left fun hpow => hyq (q.isPrime.mem_of_pow_mem n hpow)
      · intro hf
        have h1 : jouanolouPhi1 k r ∈ p.asIdeal := (hmem r).mpr (hr ▸ q.asIdeal.mul_mem_left _ hf)
        exact (p.isPrime.mem_or_mem (hr ▸ h1)).resolve_left fun hpow => hy (p.isPrime.mem_of_pow_mem n hpow)
  have hrange0 : Set.range (PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom) =
      ((PrimeSpectrum.basicOpen xJ ⊔ PrimeSpectrum.basicOpen zJ) : Set _) := by
    ext r
    change (∃ p, PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom p = r) ↔
      (xJ ∉ r.asIdeal ∨ zJ ∉ r.asIdeal)
    constructor
    · rintro ⟨p, rfl⟩
      by_contra h
      push Not at h
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hunit0 ▸ p.asIdeal.add_mem h.1 (p.asIdeal.mul_mem_left _ h.2)))
    · intro h
      let L := Localization.AtPrime r.asIdeal
      let mL := IsLocalRing.maximalIdeal L
      rcases h with hx | hz
      · let xinv : L := IsLocalization.mk' L 1 ⟨xJ, (show xJ ∈ r.asIdeal.primeCompl from hx)⟩
        let ψ : MvPolynomial (Fin 2) k →ₐ[k] L :=
          MvPolynomial.aeval fun i : Fin 2 =>
            match i with
            | 0 => algebraMap _ L yJ * xinv
            | 1 => algebraMap _ L zJ
        have hcomp : ψ.comp (jouanolouPhi0 k) = IsScalarTower.toAlgHom k (JouanolouRing k) L := by
          apply Ideal.Quotient.algHom_ext
          apply MvPolynomial.algHom_ext
          intro i
          have hx_mul : algebraMap (JouanolouRing k) L xJ * xinv = 1 :=
            (IsLocalization.mk'_spec' L 1 ⟨xJ, (show xJ ∈ r.asIdeal.primeCompl from hx)⟩).trans (map_one _)
          have h0_eq : 1 - algebraMap (JouanolouRing k) L yJ * xinv * algebraMap (JouanolouRing k) L zJ =
              algebraMap (JouanolouRing k) L xJ := by
            calc 1 - algebraMap _ L yJ * xinv * algebraMap _ L zJ
                = 1 - algebraMap _ L (yJ * zJ) * xinv := by rw [map_mul]; ring
              _ = 1 - algebraMap _ L (xJ * (1 - xJ)) * xinv := by rw [hrel]
              _ = 1 - (algebraMap _ L xJ * xinv) * algebraMap _ L (1 - xJ) := by rw [map_mul]; ring
              _ = 1 - 1 * (1 - algebraMap _ L xJ) := by rw [hx_mul, map_sub, map_one]
              _ = algebraMap _ L xJ := by ring
          rcases fin3_cases i with rfl | rfl | rfl
          · show ψ (jouanolouPhi0 k xJ) = algebraMap _ L xJ
            rw [hx0, map_sub, map_one, map_mul]
            simp only [ψ, MvPolynomial.aeval_X]
            exact h0_eq
          · show ψ (jouanolouPhi0 k yJ) = algebraMap _ L yJ
            rw [hy0, map_mul, map_sub, map_one, map_mul]
            simp only [ψ, MvPolynomial.aeval_X]
            rw [h0_eq, mul_assoc, mul_comm xinv, hx_mul, mul_one]
          · show ψ (jouanolouPhi0 k zJ) = algebraMap _ L zJ
            rw [hz0]
            simp only [ψ, MvPolynomial.aeval_X]
        refine ⟨⟨Ideal.comap ψ.toRingHom mL, Ideal.IsPrime.comap ψ.toRingHom⟩, ?_⟩
        ext a
        change ψ (jouanolouPhi0 k a) ∈ mL ↔ a ∈ r.asIdeal
        rw [show ψ (jouanolouPhi0 k a) = algebraMap (JouanolouRing k) L a from
          congrArg (fun φ => φ a) hcomp]
        exact mem_maximalIdeal_atPrime_iff r.asIdeal a
      · let zinv : L := IsLocalization.mk' L 1 ⟨zJ, (show zJ ∈ r.asIdeal.primeCompl from hz)⟩
        let ψ : MvPolynomial (Fin 2) k →ₐ[k] L :=
          MvPolynomial.aeval fun i : Fin 2 =>
            match i with
            | 0 => algebraMap _ L (1 - xJ) * zinv
            | 1 => algebraMap _ L zJ
        have hcomp : ψ.comp (jouanolouPhi0 k) = IsScalarTower.toAlgHom k (JouanolouRing k) L := by
          apply Ideal.Quotient.algHom_ext
          apply MvPolynomial.algHom_ext
          intro i
          have hz_mul : algebraMap (JouanolouRing k) L zJ * zinv = 1 :=
            (IsLocalization.mk'_spec' L 1 ⟨zJ, (show zJ ∈ r.asIdeal.primeCompl from hz)⟩).trans (map_one _)
          rcases fin3_cases i with rfl | rfl | rfl
          · show ψ (jouanolouPhi0 k xJ) = algebraMap _ L xJ
            rw [hx0, map_sub, map_one, map_mul]
            simp only [ψ, MvPolynomial.aeval_X]
            rw [mul_assoc, mul_comm zinv, hz_mul, mul_one, map_sub, map_one]; ring
          · show ψ (jouanolouPhi0 k yJ) = algebraMap _ L yJ
            rw [hy0, map_mul, map_sub, map_one, map_mul]
            simp only [ψ, MvPolynomial.aeval_X]
            rw [show algebraMap _ L (1 - xJ) * zinv * algebraMap _ L zJ =
                algebraMap _ L (1 - xJ) * (algebraMap _ L zJ * zinv) by ring,
              hz_mul, mul_one, map_sub, map_one]
            calc (1 - algebraMap _ L xJ) * zinv * (1 - (1 - algebraMap _ L xJ))
                = algebraMap _ L (xJ * (1 - xJ)) * zinv := by rw [map_mul, map_sub, map_one]; ring
              _ = algebraMap _ L (yJ * zJ) * zinv := by rw [hrel]
              _ = algebraMap _ L yJ * (algebraMap _ L zJ * zinv) := by rw [map_mul]; ring
              _ = algebraMap _ L yJ := by rw [hz_mul, mul_one]
          · show ψ (jouanolouPhi0 k zJ) = algebraMap _ L zJ
            rw [hz0]
            simp only [ψ, MvPolynomial.aeval_X]
        refine ⟨⟨Ideal.comap ψ.toRingHom mL, Ideal.IsPrime.comap ψ.toRingHom⟩, ?_⟩
        ext a
        change ψ (jouanolouPhi0 k a) ∈ mL ↔ a ∈ r.asIdeal
        rw [show ψ (jouanolouPhi0 k a) = algebraMap (JouanolouRing k) L a from
          congrArg (fun φ => φ a) hcomp]
        exact mem_maximalIdeal_atPrime_iff r.asIdeal a
  have hrange1 : Set.range (PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom) =
      ((PrimeSpectrum.basicOpen yJ ⊔ PrimeSpectrum.basicOpen (1 - xJ)) : Set _) := by
    ext r
    change (∃ p, PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom p = r) ↔
      (yJ ∉ r.asIdeal ∨ (1 - xJ) ∉ r.asIdeal)
    constructor
    · rintro ⟨p, rfl⟩
      by_contra h
      push Not at h
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hunit1 ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ h.1) h.2))
    · intro h
      let L := Localization.AtPrime r.asIdeal
      let mL := IsLocalRing.maximalIdeal L
      rcases h with hy | h1x
      · let yinv : L := IsLocalization.mk' L 1 ⟨yJ, (show yJ ∈ r.asIdeal.primeCompl from hy)⟩
        let ψ : MvPolynomial (Fin 2) k →ₐ[k] L :=
          MvPolynomial.aeval fun i : Fin 2 =>
            match i with
            | 0 => algebraMap _ L xJ * yinv
            | 1 => algebraMap _ L yJ
        have hcomp : ψ.comp (jouanolouPhi1 k) = IsScalarTower.toAlgHom k (JouanolouRing k) L := by
          apply Ideal.Quotient.algHom_ext
          apply MvPolynomial.algHom_ext
          intro i
          have hy_mul : algebraMap (JouanolouRing k) L yJ * yinv = 1 :=
            (IsLocalization.mk'_spec' L 1 ⟨yJ, (show yJ ∈ r.asIdeal.primeCompl from hy)⟩).trans (map_one _)
          rcases fin3_cases i with rfl | rfl | rfl
          · show ψ (jouanolouPhi1 k xJ) = algebraMap _ L xJ
            rw [hx1, map_mul]
            simp only [ψ, MvPolynomial.aeval_X]
            rw [mul_assoc, mul_comm yinv, hy_mul, mul_one]
          · show ψ (jouanolouPhi1 k yJ) = algebraMap _ L yJ
            rw [hy1]
            simp only [ψ, MvPolynomial.aeval_X]
          · show ψ (jouanolouPhi1 k zJ) = algebraMap _ L zJ
            rw [hz1, map_mul, map_sub, map_one, map_mul]
            simp only [ψ, MvPolynomial.aeval_X]
            rw [show algebraMap _ L xJ * yinv * algebraMap _ L yJ =
                algebraMap _ L xJ * (algebraMap _ L yJ * yinv) by ring,
              hy_mul, mul_one]
            calc algebraMap _ L xJ * yinv * (1 - algebraMap _ L xJ)
                = algebraMap _ L (xJ * (1 - xJ)) * yinv := by rw [map_mul, map_sub, map_one]; ring
              _ = algebraMap _ L (yJ * zJ) * yinv := by rw [hrel]
              _ = algebraMap _ L zJ * (algebraMap _ L yJ * yinv) := by rw [map_mul]; ring
              _ = algebraMap _ L zJ := by rw [hy_mul, mul_one]
        refine ⟨⟨Ideal.comap ψ.toRingHom mL, Ideal.IsPrime.comap ψ.toRingHom⟩, ?_⟩
        ext a
        change ψ (jouanolouPhi1 k a) ∈ mL ↔ a ∈ r.asIdeal
        rw [show ψ (jouanolouPhi1 k a) = algebraMap (JouanolouRing k) L a from
          congrArg (fun φ => φ a) hcomp]
        exact mem_maximalIdeal_atPrime_iff r.asIdeal a
      · let winv : L := IsLocalization.mk' L 1 ⟨1 - xJ, (show (1 - xJ) ∈ r.asIdeal.primeCompl from h1x)⟩
        let ψ : MvPolynomial (Fin 2) k →ₐ[k] L :=
          MvPolynomial.aeval fun i : Fin 2 =>
            match i with
            | 0 => algebraMap _ L zJ * winv
            | 1 => algebraMap _ L yJ
        have hcomp : ψ.comp (jouanolouPhi1 k) = IsScalarTower.toAlgHom k (JouanolouRing k) L := by
          apply Ideal.Quotient.algHom_ext
          apply MvPolynomial.algHom_ext
          intro i
          have hw_mul : algebraMap (JouanolouRing k) L (1 - xJ) * winv = 1 :=
            (IsLocalization.mk'_spec' L 1 ⟨1 - xJ, (show (1 - xJ) ∈ r.asIdeal.primeCompl from h1x)⟩).trans (map_one _)
          have h0_eq : algebraMap (JouanolouRing k) L zJ * winv * algebraMap (JouanolouRing k) L yJ =
              algebraMap (JouanolouRing k) L xJ := by
            calc algebraMap _ L zJ * winv * algebraMap _ L yJ
                = algebraMap _ L (yJ * zJ) * winv := by rw [map_mul]; ring
              _ = algebraMap _ L (xJ * (1 - xJ)) * winv := by rw [hrel]
              _ = algebraMap _ L xJ * (algebraMap _ L (1 - xJ) * winv) := by rw [map_mul]; ring
              _ = algebraMap _ L xJ := by rw [hw_mul, mul_one]
          rcases fin3_cases i with rfl | rfl | rfl
          · show ψ (jouanolouPhi1 k xJ) = algebraMap _ L xJ
            rw [hx1, map_mul]
            simp only [ψ, MvPolynomial.aeval_X]
            exact h0_eq
          · show ψ (jouanolouPhi1 k yJ) = algebraMap _ L yJ
            rw [hy1]
            simp only [ψ, MvPolynomial.aeval_X]
          · show ψ (jouanolouPhi1 k zJ) = algebraMap _ L zJ
            rw [hz1, map_mul, map_sub, map_one, map_mul]
            simp only [ψ, MvPolynomial.aeval_X]
            rw [h0_eq, mul_assoc, mul_comm winv,
              show 1 - algebraMap _ L xJ = algebraMap _ L (1 - xJ) by rw [map_sub, map_one],
              hw_mul, mul_one]
        refine ⟨⟨Ideal.comap ψ.toRingHom mL, Ideal.IsPrime.comap ψ.toRingHom⟩, ?_⟩
        ext a
        change ψ (jouanolouPhi1 k a) ∈ mL ↔ a ∈ r.asIdeal
        rw [show ψ (jouanolouPhi1 k a) = algebraMap (JouanolouRing k) L a from
          congrArg (fun φ => φ a) hcomp]
        exact mem_maximalIdeal_atPrime_iff r.asIdeal a
  have hpre0 : PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom ⁻¹'
      ((PrimeSpectrum.basicOpen yJ ⊔ PrimeSpectrum.basicOpen (1 - xJ)) : Set _) =
      (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) : Set _) := by
    ext p
    change (jouanolouPhi0 k yJ ∉ p.asIdeal ∨ jouanolouPhi0 k (1 - xJ) ∉ p.asIdeal) ↔
      MvPolynomial.X 0 ∉ p.asIdeal
    have h1x : jouanolouPhi0 k (1 - xJ) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
      have hsub := map_sub (jouanolouPhi0 k) 1 xJ
      rw [map_one, hx0] at hsub
      rw [hsub]; ring
    rw [hy0, h1x]
    constructor
    · rintro (h | h) ht
      · exact h (p.asIdeal.mul_mem_right _ ht)
      · exact h (p.asIdeal.mul_mem_right _ ht)
    · intro ht
      by_contra h; push Not at h
      rcases p.isPrime.mem_or_mem h.1 with ht' | h1tz
      · exact ht ht'
      · have h1 : (1 : MvPolynomial (Fin 2) k) ∈ p.asIdeal := by
          have hsum := p.asIdeal.add_mem h1tz h.2
          rwa [sub_add_cancel] at hsum
        exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hpre1 : PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom ⁻¹'
      ((PrimeSpectrum.basicOpen xJ ⊔ PrimeSpectrum.basicOpen zJ) : Set _) =
      (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) : Set _) := by
    ext p
    change (jouanolouPhi1 k xJ ∉ p.asIdeal ∨ jouanolouPhi1 k zJ ∉ p.asIdeal) ↔
      MvPolynomial.X 0 ∉ p.asIdeal
    rw [hx1, hz1]
    constructor
    · rintro (h | h) hs
      · exact h (p.asIdeal.mul_mem_right _ hs)
      · exact h (p.asIdeal.mul_mem_right _ hs)
    · intro hs
      by_contra h; push Not at h
      rcases p.isPrime.mem_or_mem h.2 with hs' | h1sy
      · exact hs hs'
      · have h1 : (1 : MvPolynomial (Fin 2) k) ∈ p.asIdeal := by
          have hsum := p.asIdeal.add_mem h.1 h1sy
          rwa [add_sub_cancel] at hsum
        exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  exact ⟨hinj0, hinj1, by simpa only [map_sub, map_one] using hrange0,
    by simpa only [map_sub, map_one] using hrange1,
    by simpa only [map_sub, map_one] using hpre0,
    by simpa only [map_sub, map_one] using hpre1⟩

private lemma part_trans (k : Type u) [Field k] :
    ∃ e : Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ≃ₐ[k]
        Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
      e (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0)) =
        IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∧
      e (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1)) =
        algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) : MvPolynomial (Fin 2) k) ∧
      (∀ x : JouanolouRing k,
        e (algebraMap (MvPolynomial (Fin 2) k) _ (jouanolouPhi0 k x)) =
          algebraMap (MvPolynomial (Fin 2) k) _ (jouanolouPhi1 k x)) := by
  let S := MvPolynomial (Fin 2) k
  let L := Localization.Away (MvPolynomial.X 0 : S)
  let t : L := algebraMap S L (MvPolynomial.X 0)
  let z : L := algebraMap S L (MvPolynomial.X 1)
  let tinv : L := IsLocalization.Away.invSelf (MvPolynomial.X 0 : S)
  have ht_mul : t * tinv = 1 := IsLocalization.Away.mul_invSelf (MvPolynomial.X 0 : S)
  have htinv_unit : IsUnit tinv := ⟨⟨tinv, t, by rw [mul_comm, ht_mul], ht_mul⟩, rfl⟩
  let g₀ : S →ₐ[k] L :=
    MvPolynomial.aeval fun i : Fin 2 =>
      match i with
      | 0 => tinv
      | 1 => t * (1 - t * z)
  have hg₀_x : IsUnit (g₀ (MvPolynomial.X 0 : S)) := by
    dsimp only [g₀]
    rw [MvPolynomial.aeval_X]
    exact htinv_unit
  let e₀ : L →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (MvPolynomial.X 0 : S) hg₀_x
  have he₀_t : e₀ t = tinv := by
    dsimp only [e₀, t]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    dsimp only [g₀]
    exact MvPolynomial.aeval_X _ 0
  have he₀_z : e₀ z = t * (1 - t * z) := by
    dsimp only [e₀, z]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    dsimp only [g₀]
    exact MvPolynomial.aeval_X _ 1
  have he₀_tinv : e₀ tinv = t := by
    apply (show IsUnit tinv from htinv_unit).mul_left_cancel
    calc tinv * e₀ tinv = e₀ t * e₀ tinv := by rw [he₀_t]
      _ = e₀ (t * tinv) := (map_mul e₀ t tinv).symm
      _ = 1 := by rw [ht_mul, map_one]
      _ = tinv * t := by rw [mul_comm, ht_mul]
  have hinv : e₀.comp e₀ = AlgHom.id k L := by
    apply IsLocalization.algHom_ext (Submonoid.powers (MvPolynomial.X 0 : S))
    apply MvPolynomial.algHom_ext
    intro i
    rcases fin2_cases i with rfl | rfl
    · change e₀ (e₀ t) = t; rw [he₀_t, he₀_tinv]
    · change e₀ (e₀ z) = z
      rw [he₀_z, map_mul, map_sub, map_one, map_mul, he₀_t, he₀_z]
      calc tinv * (1 - tinv * (t * (1 - t * z)))
          = tinv * (1 - (tinv * t) * (1 - t * z)) := by ring
        _ = tinv * (1 - 1 * (1 - t * z)) := by rw [mul_comm tinv t, ht_mul]
        _ = (tinv * t) * z := by ring
        _ = z := by rw [mul_comm tinv t, ht_mul, one_mul]
  refine ⟨AlgEquiv.ofAlgHom e₀ e₀ hinv hinv, he₀_t, ?_, ?_⟩
  · simpa [t, z, map_mul, map_sub, map_one] using he₀_z
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc0 : jouanolouPhi0 k (Ideal.Quotient.mk _ (MvPolynomial.C c)) = MvPolynomial.C c := by
        rw [phi0_mk, MvPolynomial.aeval_C]; rfl
      have hc1 : jouanolouPhi1 k (Ideal.Quotient.mk _ (MvPolynomial.C c)) = MvPolynomial.C c := by
        rw [phi1_mk, MvPolynomial.aeval_C]; rfl
      change e₀ (algebraMap S L (jouanolouPhi0 k (Ideal.Quotient.mk _ (MvPolynomial.C c)))) =
        algebraMap S L (jouanolouPhi1 k (Ideal.Quotient.mk _ (MvPolynomial.C c)))
      rw [hc0, hc1]
      change e₀ (algebraMap k L c) = algebraMap k L c
      exact e₀.commutes c
    | add p₁ p₂ ih₁ ih₂ =>
      change e₀ (algebraMap S L (jouanolouPhi0 k (Ideal.Quotient.mk _ (p₁ + p₂)))) =
        algebraMap S L (jouanolouPhi1 k (Ideal.Quotient.mk _ (p₁ + p₂)))
      rw [map_add, map_add, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | mul_X p₁ i ih =>
      change e₀ (algebraMap S L (jouanolouPhi0 k (Ideal.Quotient.mk _ (p₁ * MvPolynomial.X i)))) =
        algebraMap S L (jouanolouPhi1 k (Ideal.Quotient.mk _ (p₁ * MvPolynomial.X i)))
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      refine congrArg₂ (· * ·) ih ?_
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [phi0_mk, phi1_mk, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        change e₀ (algebraMap S L (1 - MvPolynomial.X 0 * MvPolynomial.X 1)) =
          algebraMap S L (MvPolynomial.X 0 * MvPolynomial.X 1)
        rw [map_sub, map_one, map_mul]
        change e₀ (1 - t * z) = t * z
        rw [map_sub, map_one, map_mul, he₀_t, he₀_z]
        calc 1 - tinv * (t * (1 - t * z)) = 1 - (tinv * t) * (1 - t * z) := by ring
          _ = 1 - 1 * (1 - t * z) := by rw [mul_comm tinv t, ht_mul]
          _ = t * z := by ring
      · rw [phi0_mk, phi1_mk, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        change e₀ (algebraMap S L (MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1))) = z
        rw [map_mul (algebraMap S L), map_sub (algebraMap S L), map_one (algebraMap S L),
          map_mul (algebraMap S L)]
        change e₀ (t * (1 - t * z)) = z
        rw [map_mul e₀, map_sub e₀, map_one e₀, map_mul e₀, he₀_t, he₀_z]
        calc tinv * (1 - tinv * (t * (1 - t * z)))
            = tinv * (1 - (tinv * t) * (1 - t * z)) := by ring
          _ = tinv * (1 - 1 * (1 - t * z)) := by rw [mul_comm tinv t, ht_mul]
          _ = (tinv * t) * z := by ring
          _ = z := by rw [mul_comm tinv t, ht_mul, one_mul]
      · rw [phi0_mk, phi1_mk, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        change e₀ z = algebraMap S L (MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1))
        rw [map_mul, map_sub, map_one, map_mul]
        exact he₀_z

private lemma part_proj (k : Type u) [Field k]
    [Algebra (Polynomial k) (MvPolynomial (Fin 2) k)]
    (hι : algebraMap (Polynomial k) (MvPolynomial (Fin 2) k) =
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)).toRingHom) :
    Module.Free (Polynomial k) (MvPolynomial (Fin 2) k) ∧
    Module.Flat (Polynomial k) (MvPolynomial (Fin 2) k) ∧
    Function.Surjective (PrimeSpectrum.comap (algebraMap (Polynomial k) (MvPolynomial (Fin 2) k))) := by
  let S := MvPolynomial (Fin 2) k
  let toF : S →+* Polynomial (Polynomial k) :=
    MvPolynomial.eval₂Hom
      (Polynomial.C.comp Polynomial.C)
      (fun i : Fin 2 => match i with | 0 => Polynomial.C Polynomial.X | 1 => Polynomial.X)
  let invF : Polynomial (Polynomial k) →+* S :=
    Polynomial.eval₂RingHom (algebraMap (Polynomial k) S) (MvPolynomial.X 1)
  have htoC : ∀ c : k, toF (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := fun c =>
    MvPolynomial.eval₂Hom_C _ _ c
  have htoX0 : toF (MvPolynomial.X 0) = Polynomial.C Polynomial.X :=
    MvPolynomial.eval₂Hom_X' _ _ 0
  have htoX1 : toF (MvPolynomial.X 1) = Polynomial.X :=
    MvPolynomial.eval₂Hom_X' _ _ 1
  have hinvC : ∀ q : Polynomial k, invF (Polynomial.C q) = algebraMap (Polynomial k) S q := fun q =>
    Polynomial.eval₂_C _ _
  have hinvX : invF Polynomial.X = MvPolynomial.X 1 :=
    Polynomial.eval₂_X _ _
  have hcomm : ∀ q : Polynomial k, toF (algebraMap (Polynomial k) S q) = Polynomial.C q := fun q => by
    rw [hι]
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow]
      change toF (Polynomial.aeval (MvPolynomial.X 0) (Polynomial.C a)) *
        toF (Polynomial.aeval (MvPolynomial.X 0) Polynomial.X) ^ n =
        Polynomial.C (Polynomial.C a) * Polynomial.C Polynomial.X ^ n
      rw [Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq, htoC, htoX0]
  have hleft : ∀ p : S, invF (toF p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [htoC, hinvC, hι]
      change Polynomial.aeval (MvPolynomial.X 0) (Polynomial.C c) = MvPolynomial.C c
      rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf]
      congr 1
      rcases fin2_cases i with rfl | rfl
      · rw [htoX0, hinvC, hι]
        change Polynomial.aeval (MvPolynomial.X 0) Polynomial.X = MvPolynomial.X 0
        exact Polynomial.aeval_X _
      · rw [htoX1, hinvX]
  have hright : ∀ q : Polynomial (Polynomial k), toF (invF q) = q := fun q => by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        hinvC, hinvX, hcomm, htoX1]
  let e : S ≃ₐ[Polynomial k] Polynomial (Polynomial k) :=
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_mul' := toF.map_mul
      map_add' := toF.map_add
      commutes' := hcomm }
  have hfree : Module.Free (Polynomial k) S := Module.Free.of_equiv e.symm.toLinearEquiv
  have hflat : Module.Flat (Polynomial k) S := by
    letI : Module.Free (Polynomial k) S := hfree
    exact Module.Flat.of_free
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap (Polynomial k) S)) := by
    intro p
    let σ : S →+* Polynomial k :=
      (Polynomial.evalRingHom 0).comp e.toRingHom
    have hcomp : σ.comp (algebraMap (Polynomial k) S) = RingHom.id (Polynomial k) :=
      RingHom.ext fun q => by
        change Polynomial.eval 0 (e (algebraMap (Polynomial k) S q)) = q
        rw [e.commutes]
        exact Polynomial.eval_C
    refine ⟨⟨Ideal.comap σ p.asIdeal, Ideal.IsPrime.comap σ⟩, ?_⟩
    ext q
    change σ (algebraMap (Polynomial k) S q) ∈ p.asIdeal ↔ q ∈ p.asIdeal
    rw [show σ (algebraMap (Polynomial k) S q) = q from congrArg (fun f => f q) hcomp]
  exact ⟨hfree, hflat, hsurj⟩

end OMA.P_mo_377014

theorem OMA.solution : type_of% @OMA.S_mo_377014.main := by
  intro k _
  have hdom : IsDomain (OMA.S_mo_377014.JouanolouRing k) := OMA.P_mo_377014.part_domain k
  have hconn : ConnectedSpace (PrimeSpectrum (OMA.S_mo_377014.JouanolouRing k)) := by
    letI : IsDomain (OMA.S_mo_377014.JouanolouRing k) := hdom
    infer_instance
  exact ⟨hdom, hconn, OMA.P_mo_377014.chart_cover k,
    OMA.P_mo_377014.part_charts k, OMA.P_mo_377014.part_trans k,
    fun hι => OMA.P_mo_377014.part_proj k hι⟩
