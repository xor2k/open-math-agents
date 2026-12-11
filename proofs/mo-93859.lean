import OMAStatements.S_mo_93859
import Mathlib.Tactic.LinearCombination

namespace OMA.Mo93859Helper

open OMA.S_mo_93859

private theorem part1 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (M : Sym3 K) :
    sym3Det M ≠ 0 ↔
      ∀ x0 x1 x2 : K, gradQuad M x0 x1 x2 = (0, 0, 0) → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
  have grad_iff (x0 x1 x2 : K) : gradQuad M x0 x1 x2 = (0, 0, 0) ↔
      (M.a00 * x0 + M.a01 * x1 + M.a02 * x2 = 0 ∧
       M.a01 * x0 + M.a11 * x1 + M.a12 * x2 = 0 ∧
       M.a02 * x0 + M.a12 * x1 + M.a22 * x2 = 0) := by
    simp only [gradQuad, Prod.mk.injEq, mul_eq_zero, h2, false_or]
  constructor
  · intro hdet x0 x1 x2 hg
    rcases (grad_iff x0 x1 x2).mp hg with ⟨r0, r1, r2⟩
    have hx0 : sym3Det M * x0 = 0 := by
      unfold sym3Det
      linear_combination
        (M.a11 * M.a22 - M.a12 ^ 2) * r0 +
        (M.a02 * M.a12 - M.a01 * M.a22) * r1 +
        (M.a01 * M.a12 - M.a02 * M.a11) * r2
    have hx1 : sym3Det M * x1 = 0 := by
      unfold sym3Det
      linear_combination
        (M.a02 * M.a12 - M.a01 * M.a22) * r0 +
        (M.a00 * M.a22 - M.a02 ^ 2) * r1 +
        (M.a01 * M.a02 - M.a00 * M.a12) * r2
    have hx2 : sym3Det M * x2 = 0 := by
      unfold sym3Det
      linear_combination
        (M.a01 * M.a12 - M.a02 * M.a11) * r0 +
        (M.a01 * M.a02 - M.a00 * M.a12) * r1 +
        (M.a00 * M.a11 - M.a01 ^ 2) * r2
    exact ⟨(mul_eq_zero.mp hx0).resolve_left hdet,
      (mul_eq_zero.mp hx1).resolve_left hdet, (mul_eq_zero.mp hx2).resolve_left hdet⟩
  · intro hker hdet
    unfold sym3Det at hdet
    have hker' (x0 x1 x2 : K)
        (r0 : M.a00 * x0 + M.a01 * x1 + M.a02 * x2 = 0)
        (r1 : M.a01 * x0 + M.a11 * x1 + M.a12 * x2 = 0)
        (r2 : M.a02 * x0 + M.a12 * x1 + M.a22 * x2 = 0) :
        x0 = 0 ∧ x1 = 0 ∧ x2 = 0 :=
      hker x0 x1 x2 ((grad_iff x0 x1 x2).mpr ⟨r0, r1, r2⟩)
    have hc1 : M.a02 * M.a12 - M.a01 * M.a22 = 0 ∧
        M.a00 * M.a22 - M.a02 ^ 2 = 0 ∧ M.a01 * M.a02 - M.a00 * M.a12 = 0 := by
      apply hker'
      · ring
      · linear_combination hdet
      · ring
    have hc2 : M.a01 * M.a12 - M.a02 * M.a11 = 0 ∧
        M.a01 * M.a02 - M.a00 * M.a12 = 0 ∧ M.a00 * M.a11 - M.a01 ^ 2 = 0 := by
      apply hker'
      · ring
      · ring
      · linear_combination hdet
    have ha0100 : M.a01 = 0 ∧ -M.a00 = 0 ∧ (0 : K) = 0 := by
      apply hker'
      · ring
      · linear_combination -hc2.2.2
      · linear_combination hc1.2.2
    have ha00 : M.a00 = 0 := neg_eq_zero.mp ha0100.2.1
    have ha02 : M.a02 = 0 ∧ (0 : K) = 0 ∧ -M.a00 = 0 := by
      apply hker'
      · ring
      · linear_combination hc1.2.2
      · linear_combination -hc1.2.1
    have h100 : (1 : K) = 0 ∧ (0 : K) = 0 ∧ (0 : K) = 0 := by
      apply hker' <;> simp [ha00, ha0100.1, ha02.1]
    exact one_ne_zero h100.1

private theorem part2 {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) (a0 a1 a2 : Jet2 K)
    (ha0 : a0.c0 ≠ 0) (ha1 : a1.c0 ≠ 0) (ha2 : a2.c0 = 0) :
    jet2IsSmooth a2 ↔ jet2IsSmooth (sym3DetJet2 (sym3DiagJet2 a0 a1 a2)) := by
  simp [jet2IsSmooth, sym3DetJet2, sym3DiagJet2, jet2Sub, jet2Add, jet2Mul, jet2Two,
    jet2Zero, ha2, mul_eq_zero, ha0, ha1]

private theorem trivial_of_res_ne_zero {K : Type*} [Field K]
    (b1 m1 d1 b2 m2 d2 : K) (hres : binQuadRes b1 m1 d1 b2 m2 d2 ≠ 0)
    (x y : K) (h1 : binQuadEval b1 m1 d1 x y = 0) (h2 : binQuadEval b2 m2 d2 x y = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · refine ⟨hx, ?_⟩
    by_contra hy
    have hd1 : d1 = 0 := by
      have h : d1 * y ^ 2 = 0 := by simpa [binQuadEval, hx] using h1
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hy)
    have hd2 : d2 = 0 := by
      have h : d2 * y ^ 2 = 0 := by simpa [binQuadEval, hx] using h2
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hy)
    exact hres (by simp [binQuadRes, hd1, hd2])
  · exfalso
    apply hres
    by_cases hy : y = 0
    · have hb1 : b1 = 0 := by
        have h : b1 * x ^ 2 = 0 := by simpa [binQuadEval, hy] using h1
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hx)
      have hb2 : b2 = 0 := by
        have h : b2 * x ^ 2 = 0 := by simpa [binQuadEval, hy] using h2
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hx)
      simp [binQuadRes, hb1, hb2]
    · have hmul : x ^ 2 * y ^ 2 * binQuadRes b1 m1 d1 b2 m2 d2 = 0 := by
        unfold binQuadRes
        unfold binQuadEval at h1 h2
        linear_combination
          (d2 * h1 - d1 * h2) * ((b1 * d2 - b2 * d1) * y ^ 2) -
          (b1 * h2 - b2 * h1) * ((m1 * d2 - m2 * d1) * x * y)
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hy))

private theorem common_root_of_res_eq_zero {K : Type*} [Field K]
    (hsplit : ∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0)
    (b1 m1 d1 b2 m2 d2 : K) (hres : binQuadRes b1 m1 d1 b2 m2 d2 = 0) :
    ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval b1 m1 d1 x y = 0 ∧
      binQuadEval b2 m2 d2 x y = 0 := by
  let p := b1 * d2 - b2 * d1
  let q := b1 * m2 - b2 * m1
  let r := m1 * d2 - m2 * d1
  change p ^ 2 - q * r = 0 at hres
  by_cases hq : q = 0
  · by_cases hr : r = 0
    · have hp : p = 0 := sq_eq_zero_iff.mp (by simpa [hq] using hres)
      by_cases hcoeff : b1 = 0 ∧ m1 = 0 ∧ d1 = 0
      · obtain ⟨x, y, hxy, h2⟩ := hsplit b2 m2 d2
        exact ⟨x, y, hxy, by simp [binQuadEval, hcoeff.1, hcoeff.2.1, hcoeff.2.2], h2⟩
      · obtain ⟨x, y, hxy, h1⟩ := hsplit b1 m1 d1
        refine ⟨x, y, hxy, h1, ?_⟩
        dsimp [p] at hp
        dsimp [q] at hq
        dsimp [r] at hr
        have hb : b1 * binQuadEval b2 m2 d2 x y = 0 := by
          unfold binQuadEval at h1 ⊢
          linear_combination b2 * h1 + (x * y) * hq + y ^ 2 * hp
        have hm : m1 * binQuadEval b2 m2 d2 x y = 0 := by
          unfold binQuadEval at h1 ⊢
          linear_combination m2 * h1 - x ^ 2 * hq + y ^ 2 * hr
        have hd : d1 * binQuadEval b2 m2 d2 x y = 0 := by
          unfold binQuadEval at h1 ⊢
          linear_combination d2 * h1 - x ^ 2 * hp - (x * y) * hr
        by_contra h2
        exact hcoeff ⟨(mul_eq_zero.mp hb).resolve_right h2,
          (mul_eq_zero.mp hm).resolve_right h2, (mul_eq_zero.mp hd).resolve_right h2⟩
    · refine ⟨-r, p, Or.inl (neg_ne_zero.mpr hr), ?_, ?_⟩
      · dsimp [binQuadEval, p, q, r] at hres ⊢
        linear_combination d1 * hres
      · dsimp [binQuadEval, p, q, r] at hres ⊢
        linear_combination d2 * hres
  · refine ⟨p, -q, Or.inr (neg_ne_zero.mpr hq), ?_, ?_⟩
    · dsimp [binQuadEval, p, q, r] at hres ⊢
      linear_combination b1 * hres
    · dsimp [binQuadEval, p, q, r] at hres ⊢
      linear_combination b2 * hres

private theorem part3 {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) (M : Sym3 (Jet2 K))
    (ha00 : M.a00.c0 ≠ 0) (ha01 : M.a01 = jet2Zero) (ha02 : M.a02 = jet2Zero)
    (ha11 : M.a11.c0 = 0) (ha12 : M.a12.c0 = 0) (ha22 : M.a22.c0 = 0) :
    let Δ := sym3DetJet2 M
    Δ.c0 = 0 ∧ Δ.cu = 0 ∧ Δ.cv = 0 ∧
    Δ.cuv ^ 2 - 4 * Δ.cuu * Δ.cvv =
      M.a00.c0 ^ 2 *
        binQuadRes M.a11.cu (2 * M.a12.cu) M.a22.cu M.a11.cv (2 * M.a12.cv) M.a22.cv ∧
    (jet2IsODP Δ →
      ∀ x1 x2 : K,
        binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
        binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
        x1 = 0 ∧ x2 = 0) ∧
    ((∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0) →
      (jet2IsODP Δ ↔
        ∀ x1 x2 : K,
          binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
          binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
          x1 = 0 ∧ x2 = 0)) := by
  intro Δ
  have hc0 : Δ.c0 = 0 := by
    simp [Δ, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero,
      ha01, ha02, ha11, ha12, ha22]
  have hcu : Δ.cu = 0 := by
    simp [Δ, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero,
      ha01, ha02, ha11, ha12, ha22]
  have hcv : Δ.cv = 0 := by
    simp [Δ, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero,
      ha01, ha02, ha11, ha12, ha22]
  have hdisc : Δ.cuv ^ 2 - 4 * Δ.cuu * Δ.cvv =
      M.a00.c0 ^ 2 *
        binQuadRes M.a11.cu (2 * M.a12.cu) M.a22.cu M.a11.cv (2 * M.a12.cv) M.a22.cv := by
    simp [Δ, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero,
      ha01, ha02, ha11, ha12, ha22, binQuadRes] <;> ring
  have hodp : jet2IsODP Δ ↔
      binQuadRes M.a11.cu (2 * M.a12.cu) M.a22.cu M.a11.cv (2 * M.a12.cv) M.a22.cv ≠ 0 := by
    simp only [jet2IsODP, hc0, hcu, hcv, hdisc, true_and, ne_eq, mul_eq_zero,
      pow_ne_zero 2 ha00, false_or]
  refine ⟨hc0, hcu, hcv, hdisc, ?_, ?_⟩
  · intro h
    exact trivial_of_res_ne_zero _ _ _ _ _ _ (hodp.mp h)
  · intro hsplit
    constructor
    · intro h
      exact trivial_of_res_ne_zero _ _ _ _ _ _ (hodp.mp h)
    · intro hno
      apply hodp.mpr
      intro hres
      obtain ⟨x, y, hne, h1, h2⟩ := common_root_of_res_eq_zero hsplit _ _ _ _ _ _ hres
      obtain ⟨hx, hy⟩ := hno x y h1 h2
      exact hne.elim (fun h => h hx) (fun h => h hy)

private theorem part4 :
    (∀ {R : Type*} [CommRing R] (t s x0 x1 x2 : R),
      t * s = 1 → arithConicEq t x0 x1 x2 = arithConicEq s x0 (t * x1) x2) ∧
    (∀ t : ℚ, t ≠ 0 → sym3Det (arithConicMat t) ≠ 0) ∧
    (∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ x y t : K,
      arithConicEq t x y 1 = 0 → (2 * x ≠ 0 ∨ 2 * t * y ≠ 0 ∨ y ^ 2 ≠ 0)) ∧
    (∀ {K : Type*} [Field K], (2 : K) = 0 → ∀ x y t : K,
      arithConicEq t x y 1 = 0 → (y ^ 2 ≠ 0 ∨ (y = 0 ∧ x = 1))) ∧
    (∀ u y t : ℤ, arithConicEq t (1 + u) y 1 = 2 + 2 * u + u ^ 2 + t * y ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ t s x0 x1 x2 hts
    unfold arithConicEq
    linear_combination -(t * x1 ^ 2) * hts
  · intro t ht
    simpa [sym3Det, arithConicMat] using ht
  · intro K _ h2 x y t hxy
    by_cases hx : x = 0
    · right
      right
      intro hy
      have hy0 : y = 0 := sq_eq_zero_iff.mp hy
      simpa [arithConicEq, hx, hy0] using hxy
    · exact Or.inl (mul_ne_zero h2 hx)
  · intro K _ h2 x y t hxy
    by_cases hy2 : y ^ 2 = 0
    · have hy : y = 0 := sq_eq_zero_iff.mp hy2
      refine Or.inr ⟨hy, sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
      have h : x ^ 2 + 1 = 0 := by simpa [arithConicEq, hy] using hxy
      linear_combination h - x * h2
    · exact Or.inl hy2
  · intro u y t
    unfold arithConicEq
    ring

private theorem part5 {K : Type*} [Field K] (h2 : (2 : K) = 0) (t r : K) (hr : r ^ 2 = t) :
    (∀ x0 x1 x2 : K, arithConicEq t x0 x1 x2 = (x0 + r * x1 + x2) ^ 2) ∧
    4 * sym3Det (arithConicMat t) = 0 := by
  constructor
  · intro x0 x1 x2
    unfold arithConicEq
    linear_combination -(x0 * r * x1 + x0 * x2 + r * x1 * x2) * h2 - x1 ^ 2 * hr
  · linear_combination (2 * sym3Det (arithConicMat t)) * h2

end OMA.Mo93859Helper

theorem OMA.solution : type_of% @OMA.S_mo_93859.main :=
  ⟨fun h2 M => OMA.Mo93859Helper.part1 h2 M,
   fun h2 a0 a1 a2 ha0 ha1 ha2 => OMA.Mo93859Helper.part2 h2 a0 a1 a2 ha0 ha1 ha2,
   fun h2 M ha00 ha01 ha02 ha11 ha12 ha22 =>
     OMA.Mo93859Helper.part3 h2 M ha00 ha01 ha02 ha11 ha12 ha22,
   OMA.Mo93859Helper.part4,
   fun h2 t r hr => OMA.Mo93859Helper.part5 h2 t r hr⟩
