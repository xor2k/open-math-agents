import OMAStatements.S_mo_95153
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.RingTheory.Ideal.Maps

open scoped BigOperators

namespace FontaineMessingProof

open OMA.S_mo_95153

private theorem power_dvd {p : ℕ} (hp : p.Prime) {B : Type*} [CommRing B]
    {x y : B} (h : (p : B) ∣ (x - y) ^ p) (k : ℕ) :
    (p : B) ^ (k + 1) ∣ x ^ (p ^ (k + 1)) - y ^ (p ^ (k + 1)) := by
  have h₁ : (p : B) ∣ x ^ p - y ^ p := by
    simpa only [sub_add_cancel] using
      hp.dvd_add_pow_sub_pow_of_dvd (x - y) y h (dvd_mul_right (p : B) (x - y))
  let I : Ideal B := Ideal.span {(p : B)}
  have h₂ : x ^ p ≡ y ^ p [SMOD I] :=
    SModEq.sub_mem.mpr (Ideal.mem_span_singleton.mpr h₁)
  have h₃ := SModEq.sub_mem.mp
    (SModEq.pow_pow_add_one (I := I) (Ideal.mem_span_singleton_self (p : B)) h₂ k)
  rw [show I = Ideal.span {(p : B)} from rfl, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h₃
  simpa only [pow_succ' p k, pow_mul] using h₃

private theorem ghost_sum {p n : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    (hn : (p : B) ^ n = 0) (x : WittVector p B) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range n, (p : B) ^ i * x.coeff i ^ (p ^ (n - i)) := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ,
    hn, zero_mul, add_zero]

private theorem ghost_lifts {p n : ℕ} [Fact p.Prime] {B A : Type*}
    [CommRing B] [CommRing A] {π : B →+* A} (hπ : IsPDThickeningMod p n π)
    (x : WittVector p B) (b : ℕ → B) (hb : ∀ i < n, π (x.coeff i) = π (b i)) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i)) := by
  rw [ghost_sum hπ.2.1]
  apply Finset.sum_congr rfl
  intro i hi
  have hin := Finset.mem_range.mp hi
  obtain ⟨z, _, hz⟩ := hπ.2.2 (x.coeff i - b i) (by rw [map_sub, hb i hin, sub_self])
  obtain ⟨c, hc⟩ := power_dvd (Fact.out : p.Prime) ⟨z, hz⟩ (n - i - 1)
  have he : n - i - 1 + 1 = n - i := by omega
  rw [he] at hc
  apply sub_eq_zero.mp
  rw [← mul_sub, hc, ← mul_assoc, ← pow_add,
    show i + (n - i) = n by omega, hπ.2.1, zero_mul]

private theorem map_surjective {p : ℕ} [Fact p.Prime] {B A : Type*}
    [CommRing B] [CommRing A] {π : B →+* A} (h : Function.Surjective π) :
    Function.Surjective (WittVector.map (p := p) π) :=
  WittVector.mapFun.surjective π h

private theorem quotient_thickening (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n)
    (R : Type*) [CommRing R] :
    ∃ π : R ⧸ Ideal.span {(p : R) ^ n} →+* R ⧸ Ideal.span {(p : R)},
      (∀ r : R, π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r) ∧
      IsPDThickeningMod p n π := by
  let I : Ideal R := Ideal.span {(p : R) ^ n}
  let J : Ideal R := Ideal.span {(p : R)}
  have hIJ : I ≤ J :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr (dvd_pow_self _ (by omega))))
  let π := Ideal.Quotient.factor hIJ
  refine ⟨π, fun r => Ideal.Quotient.factor_mk hIJ r, Ideal.Quotient.factor_surjective hIJ,
    ?_, ?_⟩
  · rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  · intro y hy
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y
    have hrJ : r ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [← Ideal.Quotient.factor_mk hIJ r, hr]
      exact hy)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hrJ
    have hy' : y = (p : R ⧸ I) * Ideal.Quotient.mk I s := by
      rw [← hr, hs, map_mul, map_natCast]
    have hp' : p - 1 ≠ 0 := by have := hp.two_le; omega
    refine ⟨y ^ (p - 1) * Ideal.Quotient.mk I s, ?_, ?_⟩
    · simp [map_mul, map_pow, hy, zero_pow hp']
    · calc
        y ^ p = y ^ (p - 1) * y := by
          rw [← pow_succ, show p - 1 + 1 = p by omega]
        _ = (p : R ⧸ I) * (y ^ (p - 1) * Ideal.Quotient.mk I s) := by
          rw [hy', mul_left_comm]

end FontaineMessingProof

open FontaineMessingProof

theorem OMA.solution : type_of% @OMA.S_mo_95153.main := by
  intro p n inst hn
  refine ⟨?_, ?_, quotient_thickening p n (Fact.out : p.Prime) hn⟩
  · intro B A _ _ π hπ
    let m : WittVector p B →+* WittVector p A := WittVector.map π
    let g : WittVector p B →+* B := WittVector.ghostComponent n
    have hm : Function.Surjective m := map_surjective hπ.1
    have hker : RingHom.ker m ≤ RingHom.ker g := by
      intro x hx
      change m x = 0 at hx
      have he : ∀ i < n, π (x.coeff i) = π ((0 : WittVector p B).coeff i) := by
        intro i _
        rw [← map_zero m] at hx
        exact congrArg (fun w : WittVector p A => w.coeff i) hx
      change g x = 0
      calc
        g x = ∑ i ∈ Finset.range n, (p : B) ^ i *
            (0 : WittVector p B).coeff i ^ (p ^ (n - i)) :=
          ghost_lifts hπ x _ he
        _ = g 0 := (ghost_sum hπ.2.1 _).symm
        _ = 0 := map_zero g
    let θ : WittVector p A →+* B := m.liftOfSurjective hm ⟨g, hker⟩
    have hθ : θ.comp m = g :=
      RingHom.liftOfRightInverse_comp m _ (Function.rightInverse_surjInv hm) ⟨g, hker⟩
    have eval : ∀ (a : WittVector p A) (b : ℕ → B),
        (∀ i < n, π (b i) = a.coeff i) →
        θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i)) := by
      intro a b hb
      obtain ⟨x, rfl⟩ := hm a
      calc
        θ (m x) = g x := DFunLike.congr_fun hθ x
        _ = _ := ghost_lifts hπ x b (fun i hi => (hb i hi).symm)
    refine ⟨θ, ⟨hθ, eval, ?_, ?_⟩, ?_⟩
    · intro a₁ a₂ ha
      obtain ⟨x, rfl⟩ := hm a₁
      rw [eval (m x) x.coeff (fun _ _ => rfl),
        eval a₂ x.coeff (fun i hi => ha i hi)]
    · intro hpA a
      obtain ⟨x, rfl⟩ := hm a
      rw [eval (m x) x.coeff (fun _ _ => rfl), map_sum,
        Finset.sum_eq_single 0]
      · simp [m, WittVector.map_coeff]
      · intro i _ hi
        simp [map_mul, map_pow, hpA, zero_pow hi]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    · intro θ' hθ'
      ext a
      obtain ⟨x, rfl⟩ := hm a
      exact (DFunLike.congr_fun hθ'.1 x).trans (DFunLike.congr_fun hθ x).symm
  · intro B₁ B₂ A _ _ _ π₁ π₂ f θ₁ θ₂ h₁ h₂ hf he₁ he₂
    have hm : Function.Surjective (WittVector.map (p := p) π₁) := map_surjective h₁.1
    ext a
    obtain ⟨x, rfl⟩ := hm a
    have hx : WittVector.map π₁ x = WittVector.map π₂ (WittVector.map f x) := by
      ext i
      simpa only [WittVector.map_coeff, RingHom.comp_apply] using (DFunLike.congr_fun hf (x.coeff i)).symm
    change f (θ₁ (WittVector.map π₁ x)) = θ₂ (WittVector.map π₁ x)
    rw [show θ₁ (WittVector.map π₁ x) = WittVector.ghostComponent n x from
      DFunLike.congr_fun he₁ x, hx,
      show θ₂ (WittVector.map π₂ (WittVector.map f x)) =
        WittVector.ghostComponent n (WittVector.map f x) from
        DFunLike.congr_fun he₂ (WittVector.map f x),
      ghost_sum h₁.2.1, ghost_sum h₂.2.1, map_sum]
    simp only [map_mul, map_pow, map_natCast, WittVector.map_coeff]
