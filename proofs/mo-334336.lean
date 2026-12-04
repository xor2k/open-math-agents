import OMAStatements.S_mo_334336
open OMA.S_mo_334336
open Polynomial Cardinal

universe u

noncomputable def omaPoint {K : Type u} [Field K] (a : K) :
    PrimeSpectrum K[X] :=
  PrimeSpectrum.comap (Polynomial.evalRingHom a) ⟨⊥, Ideal.isPrime_bot⟩

lemma omaPoint_mem {K : Type u} [Field K] (a : K) (p : K[X]) :
    p ∈ (omaPoint a).asIdeal ↔ p.eval a = 0 := by
  rfl

lemma omaPoint_inj {K : Type u} [Field K] :
    Function.Injective (omaPoint (K := K)) := by
  intro a b hab
  have ha : X - C a ∈ (omaPoint a).asIdeal := by
    rw [omaPoint_mem]
    simp
  rw [hab, omaPoint_mem] at ha
  exact (sub_eq_zero.mp (show b - a = 0 by simpa using ha)).symm

lemma omaPoint_closed {K : Type u} [Field K] (a : K) :
    IsClosed ({omaPoint a} : Set (PrimeSpectrum K[X])) := by
  have h : (omaPoint a).asIdeal.IsMaximal := by
    change (Ideal.comap (Polynomial.evalRingHom a) ⊥).IsMaximal
    have hs : Function.Surjective (Polynomial.evalRingHom a) := by
      intro b
      exact ⟨C b, eval_C⟩
    exact Ideal.comap_isMaximal_of_surjective (Polynomial.evalRingHom a) hs
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (omaPoint a)).mpr h

lemma omaPoint_dense {K : Type u} [Field K] [Infinite K] :
    Dense (Set.range (omaPoint (K := K))) := by
  rw [dense_iff_closure_eq]
  have h : PrimeSpectrum.vanishingIdeal (Set.range (omaPoint (K := K))) = ⊥ := by
    apply bot_unique
    intro p hp
    rw [Ideal.mem_bot]
    have he (a : K) : p.eval a = 0 := by
      apply (omaPoint_mem a p).mp
      have hm : ∀ b : K, p ∈ (omaPoint b).asIdeal := by
        simpa [PrimeSpectrum.vanishingIdeal] using hp
      exact hm a
    exact zero_of_eval_zero p he
  calc
    closure (Set.range (omaPoint (K := K))) =
        PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal (Set.range (omaPoint (K := K))) : Set K[X]) := by
      exact (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure (Set.range omaPoint)).symm
    _ = Set.univ := by
      rw [h]
      exact PrimeSpectrum.zeroLocus_bot

lemma omaComplexBound : #(PrimeSpectrum ℂ[X]) ≤ 𝔠 := by
  have h : #(ℂ[X]) ≤ 𝔠 := by
    calc
      #(ℂ[X]) ≤ #(ℕ → ℂ) := by
        apply Cardinal.mk_le_of_injective (f := fun p : ℂ[X] => p.coeff)
        intro p q hpq
        exact Polynomial.ext (fun n => congrFun hpq n)
      _ = 𝔠 := by
        have hc : #ℂ = 𝔠 := mk_complex
        rw [Cardinal.mk_arrow, Cardinal.mk_nat, hc]
        simp only [Cardinal.lift_id]
        change ((2 : Cardinal) ^ ℵ₀) ^ ℵ₀ = 2 ^ ℵ₀
        rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  apply le_trans _ h
  have hs : Function.Surjective (fun p : ℂ[X] => Ideal.span ({p} : Set (ℂ[X]))) := by
    intro I
    obtain ⟨p, hp⟩ := (inferInstance : I.IsPrincipal).principal
    exact ⟨p, by first | exact hp | exact hp.symm⟩
  exact (Cardinal.mk_le_of_injective (f := PrimeSpectrum.asIdeal) (fun _ _ h => PrimeSpectrum.ext h)).trans
    (Cardinal.mk_le_of_surjective hs)

theorem OMA.solution : type_of% @OMA.S_mo_334336.main := by
  constructor
  · intro K _ _ _ hK
    exact ⟨K, ⟨omaPoint, omaPoint_inj⟩, hK, omaPoint_dense, omaPoint_closed⟩
  · rintro ⟨I, f, hI, _, _⟩
    have h := Cardinal.lift_mk_le_lift_mk_of_injective f.injective
    have hc := Cardinal.lift_le.mpr omaComplexBound
    exact (not_le_of_gt hI) (by simpa using h.trans hc)
