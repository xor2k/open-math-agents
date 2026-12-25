import OMAStatements.S_mo_225707
import Mathlib

open OMA.S_mo_225707

theorem OMA.solution : type_of% @OMA.S_mo_225707.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N _ _ q hsym
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v w; simp only [mukaiPair, hsym v.2.1 w.2.1]; ring
    · intro u v w
      simp only [mukaiPair, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring
    · intro a v w
      simp only [mukaiPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul,
        LinearMap.smul_apply]; ring
    · intro v; simp only [mukaiPair]; ring
    · simp [mukaiPair]
    · intro hnd v hv
      have hr : v.1 = 0 := by
        have := hv (0, 0, 1)
        simp only [mukaiPair, map_zero, zero_mul, sub_zero] at this
        linarith
      have hs : v.2.2 = 0 := by
        have := hv (1, 0, 0)
        simp only [mukaiPair, map_zero, zero_sub, mul_zero, sub_zero,
          one_mul, neg_eq_zero] at this
        exact this
      have hc : v.2.1 = 0 := by
        apply hnd
        intro y
        have := hv (0, y, 0)
        simp only [mukaiPair, zero_mul, mul_zero, sub_zero] at this
        exact this
      exact Prod.ext hr (Prod.ext hc hs)
    · intro l v
      refine ⟨?_, ?_⟩
      · ext <;> simp [twistL]
      · intro l'
        ext
        · simp [twistL]
        · simp only [twistL, smul_add]; abel
        · simp only [twistL, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            smul_eq_mul, hsym l' l]
          ring
    · intro l v w
      simp only [mukaiPair, twistL, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hsym l w.2.1]
      ring
    · intro v
      exact ⟨by ext <;> simp [fmOp], by ext <;> simp [fmOp]⟩
    · intro v w
      simp only [mukaiPair, fmOp, map_neg, LinearMap.neg_apply, neg_neg]
      ring
  · intro d v
    rcases v with ⟨r, c, s⟩
    set g1 := Int.gcd (2 * d * c) s
    set g := Int.gcd r g1
    constructor
    · rintro ⟨⟨r', c', s'⟩, h⟩
      have hdvd : (g : ℤ) ∣ intMukaiPair d (r, c, s) (r', c', s') := by
        have hgr : (g : ℤ) ∣ r := Int.gcd_dvd_left r (g1 : ℤ)
        have hgg1 : (g : ℤ) ∣ (g1 : ℤ) := Int.gcd_dvd_right r (g1 : ℤ)
        have hgc : (g : ℤ) ∣ 2 * d * c := hgg1.trans (Int.gcd_dvd_left (2 * d * c) s)
        have hgs : (g : ℤ) ∣ s := hgg1.trans (Int.gcd_dvd_right (2 * d * c) s)
        dsimp only [intMukaiPair]
        have h1 : (g : ℤ) ∣ 2 * d * c * c' := hgc.mul_right c'
        have h2 : (g : ℤ) ∣ r * s' := hgr.mul_right s'
        have h3 : (g : ℤ) ∣ r' * s := hgs.mul_left r'
        exact (h1.sub h2).sub h3
      rw [h] at hdvd
      exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) |>.elim
        (fun h1 => by exact_mod_cast h1)
        (fun hm => by omega)
    · intro hg1
      have hbez1 : (g1 : ℤ) = (2 * d * c) * Int.gcdA (2 * d * c) s + s * Int.gcdB (2 * d * c) s :=
        Int.gcd_eq_gcd_ab (2 * d * c) s
      have hbez2 : (g : ℤ) = r * Int.gcdA r (g1 : ℤ) + (g1 : ℤ) * Int.gcdB r (g1 : ℤ) :=
        Int.gcd_eq_gcd_ab r (g1 : ℤ)
      have h1 : (1 : ℤ) = r * Int.gcdA r (g1 : ℤ) +
          (2 * d * c) * (Int.gcdA (2 * d * c) s * Int.gcdB r (g1 : ℤ)) +
          s * (Int.gcdB (2 * d * c) s * Int.gcdB r (g1 : ℤ)) := by
        have hcast : (g : ℤ) = 1 := by exact_mod_cast hg1
        rw [hcast] at hbez2
        linear_combination hbez2 + Int.gcdB r (g1 : ℤ) * hbez1
      refine ⟨(-(Int.gcdB (2 * d * c) s * Int.gcdB r (g1 : ℤ)),
        Int.gcdA (2 * d * c) s * Int.gcdB r (g1 : ℤ),
        -Int.gcdA r (g1 : ℤ)), ?_⟩
      dsimp only [intMukaiPair]
      linarith
  · rintro ⟨⟨r', c', s'⟩, h⟩
    dsimp only [intMukaiPair] at h
    omega
