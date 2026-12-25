import OMAStatements.S_mo_103620
import Mathlib

open OMA.S_mo_103620

private lemma cocycle_sub_proj {R A H : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup H] [Module R H] (S : HodgeSDR R A H) {a : A} (ha : S.d a = 0) :
    a - S.h (S.f a) = S.d (S.G a) := by
  have hs := S.hsdr a
  rw [ha, map_zero, add_zero] at hs
  exact hs

private lemma prod_harm_closed {R A H : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup H] [Module R H] (S : HodgeSDR R A H) (x y : H) :
    S.d (S.h x * S.h y) = 0 := by
  rw [S.hleib, S.hdh x, S.hdh y, zero_mul, mul_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_103620.main := by
  intro R A H H' _ _ _ _ _ _ _ S
  have h1 : ∀ a : A, S.h (S.f (S.h (S.f a))) = S.h (S.f a) ∧ S.d (S.h (S.f a)) = 0 ∧
      S.h (S.f (S.d a)) = 0 ∧ (S.d a = 0 → a - S.h (S.f a) = S.d (S.G a)) := by
    intro a
    refine ⟨by rw [S.hfh], S.hdh _, by rw [S.hfd, map_zero], fun ha => cocycle_sub_proj S ha⟩
  have h2 : ∀ x y : H, S.d (S.h x * S.h y) = 0 ∧
      S.h y * S.h x - S.h (m2 S y x) = S.d (S.G (S.h y * S.h x)) := fun x y =>
    ⟨prod_harm_closed S x y, cocycle_sub_proj S (prod_harm_closed S y x)⟩
  have h3 : ∀ u : H, S.h u = 1 → ∀ x : H, m2 S u x = x ∧ m2 S x u = x := fun u hu x => by
    unfold m2
    rw [hu, one_mul, mul_one, S.hfh]
    exact ⟨rfl, rfl⟩
  have h4 : ∀ (x y : H) (s : R), S.h x * S.h y = s • (S.h y * S.h x) →
      m2 S x y = s • m2 S y x := fun x y s hxy => by
    unfold m2
    rw [hxy, map_smul]
  have h5 : ∀ x y z : H, m2 S (m2 S x y) z - m2 S x (m2 S y z) =
      S.f (S.h x * S.d (S.G (S.h y * S.h z)) - S.d (S.G (S.h x * S.h y)) * S.h z) := by
    intro x y z
    have hxy := cocycle_sub_proj S (prod_harm_closed S x y)
    have hyz := cocycle_sub_proj S (prod_harm_closed S y z)
    have hL : S.h (S.f (S.h x * S.h y)) = S.h x * S.h y - S.d (S.G (S.h x * S.h y)) :=
      eq_sub_of_add_eq (by rw [← hxy]; abel)
    have hR : S.h (S.f (S.h y * S.h z)) = S.h y * S.h z - S.d (S.G (S.h y * S.h z)) :=
      eq_sub_of_add_eq (by rw [← hyz]; abel)
    unfold m2
    rw [← map_sub]
    congr 1
    rw [hL, hR, sub_mul, mul_sub, mul_assoc]
    abel
  have h6 : ∀ (x y z : H) (s : R), isHomogSign S x s →
      m2 S (m2 S x y) z = m2 S x (m2 S y z) := by
    intro x y z s ⟨hs, heps⟩
    apply sub_eq_zero.mp
    rw [h5 x y z, map_sub]
    have hA : S.f (S.h x * S.d (S.G (S.h y * S.h z))) = 0 := by
      have hd : S.d (S.h x * S.G (S.h y * S.h z)) =
          s • (S.h x * S.d (S.G (S.h y * S.h z))) := by
        rw [S.hleib, S.hdh x, zero_mul, zero_add, heps, smul_mul_assoc]
      have hfd := S.hfd (S.h x * S.G (S.h y * S.h z))
      rw [hd, map_smul] at hfd
      rcases hs with rfl | rfl
      · simpa using hfd
      · simpa using congrArg Neg.neg hfd
    have hB : S.f (S.d (S.G (S.h x * S.h y)) * S.h z) = 0 := by
      have hd : S.d (S.G (S.h x * S.h y) * S.h z) =
          S.d (S.G (S.h x * S.h y)) * S.h z := by
        rw [S.hleib, S.hdh z, mul_zero, add_zero]
      rw [← hd, S.hfd]
    rw [hA, hB, sub_self]
  have h7 : ∀ (S' : HodgeSDR R A H'), S'.d = S.d → S'.eps = S.eps →
      (∀ x : H, S.f (S'.h (S'.f (S.h x))) = x) ∧
      (∀ y : H', S'.f (S.h (S.f (S'.h y))) = y) ∧
      (∀ (x y : H) (s : R), isHomogSign S x s →
        S'.f (S.h (m2 S x y)) = m2 S' (S'.f (S.h x)) (S'.f (S.h y))) := by
    intro S' hd hε
    have hc1 : ∀ a : A, S.d a = 0 → a - S'.h (S'.f a) = S.d (S'.G a) := fun a ha => by
      have := cocycle_sub_proj S' (hd ▸ ha)
      rw [hd] at this; exact this
    have hc2 : ∀ a : A, S.d a = 0 → a - S.h (S.f a) = S.d (S.G a) := fun a ha =>
      cocycle_sub_proj S ha
    have hf'd : ∀ a : A, S'.f (S.d a) = 0 := fun a => by rw [← hd, S'.hfd]
    have hdh' : ∀ y : H', S.d (S'.h y) = 0 := fun y => by rw [← hd, S'.hdh]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hx := hc1 (S.h x) (S.hdh x)
      have := congrArg S.f hx
      rw [map_sub, S.hfh, S.hfd] at this
      exact (sub_eq_zero.mp this).symm
    · intro y
      have hy := hc2 (S'.h y) (hdh' y)
      have := congrArg S'.f hy
      rw [map_sub, S'.hfh, hf'd] at this
      exact (sub_eq_zero.mp this).symm
    · intro x y s ⟨hs, heps⟩
      have hxy := hc2 (S.h x * S.h y) (prod_harm_closed S x y)
      have hstep1 : S'.f (S.h (m2 S x y)) = S'.f (S.h x * S.h y) := by
        unfold m2
        have := congrArg S'.f hxy
        rw [map_sub, hf'd] at this
        exact (sub_eq_zero.mp this).symm
      rw [hstep1]
      unfold m2
      apply sub_eq_zero.mp
      rw [← map_sub]
      have hx_diff := hc1 (S.h x) (S.hdh x)
      have hy_diff := hc1 (S.h y) (S.hdh y)
      have halg : S.h x * S.h y - S'.h (S'.f (S.h x)) * S'.h (S'.f (S.h y)) =
          S.d (S'.G (S.h x)) * S'.h (S'.f (S.h y)) + S.h x * S.d (S'.G (S.h y)) := by
        rw [← hx_diff, ← hy_diff, sub_mul, mul_sub]
        abel
      rw [halg, map_add]
      have hA : S'.f (S.d (S'.G (S.h x)) * S'.h (S'.f (S.h y))) = 0 := by
        have hdA : S.d (S'.G (S.h x) * S'.h (S'.f (S.h y))) =
            S.d (S'.G (S.h x)) * S'.h (S'.f (S.h y)) := by
          rw [S.hleib, hdh', mul_zero, add_zero]
        rw [← hdA, hf'd]
      have hB : S'.f (S.h x * S.d (S'.G (S.h y))) = 0 := by
        have hdB : S.d (S.h x * S'.G (S.h y)) = s • (S.h x * S.d (S'.G (S.h y))) := by
          rw [S.hleib, S.hdh x, zero_mul, zero_add, heps, smul_mul_assoc]
        have hfB := hf'd (S.h x * S'.G (S.h y))
        rw [hdB, map_smul] at hfB
        rcases hs with rfl | rfl
        · simpa using hfB
        · simpa using congrArg Neg.neg hfB
      rw [hA, hB, add_zero]
  have h8 : ∀ (x y z : H) (s : R), isHomogSign S x s → m2 S x y = 0 → m2 S y z = 0 →
      S.d (S.h x * S.G (S.h y * S.h z) - s • (S.G (S.h x * S.h y) * S.h z)) = 0 ∧
      ∀ (u v : A), S.d u = 0 → S.d v = 0 →
        S.f (S.h x * (S.G (S.h y * S.h z) + v) - s • ((S.G (S.h x * S.h y) + u) * S.h z)) -
        S.f (S.h x * S.G (S.h y * S.h z) - s • (S.G (S.h x * S.h y) * S.h z)) =
        m2 S x (S.f v) - s • m2 S (S.f u) z := by
    intro x y z s ⟨hs, heps⟩ hxy0 hyz0
    have hdxy : S.d (S.G (S.h x * S.h y)) = S.h x * S.h y := by
      have := cocycle_sub_proj S (prod_harm_closed S x y)
      change S.h x * S.h y - S.h (m2 S x y) = _ at this
      rw [hxy0, map_zero, sub_zero] at this
      exact this.symm
    have hdyz : S.d (S.G (S.h y * S.h z)) = S.h y * S.h z := by
      have := cocycle_sub_proj S (prod_harm_closed S y z)
      change S.h y * S.h z - S.h (m2 S y z) = _ at this
      rw [hyz0, map_zero, sub_zero] at this
      exact this.symm
    refine ⟨?_, ?_⟩
    · rw [map_sub, map_smul, S.hleib, S.hleib, S.hdh x, S.hdh z, zero_mul, mul_zero,
        zero_add, add_zero, heps, hdxy, hdyz, smul_mul_assoc, mul_assoc, sub_self]
    · intro u v hu hv
      have halg : S.h x * (S.G (S.h y * S.h z) + v) - s • ((S.G (S.h x * S.h y) + u) * S.h z) -
          (S.h x * S.G (S.h y * S.h z) - s • (S.G (S.h x * S.h y) * S.h z)) =
          S.h x * v - s • (u * S.h z) := by
        rw [mul_add, add_mul, smul_add]
        abel
      rw [← map_sub, halg, map_sub, map_smul]
      have hv_diff := cocycle_sub_proj S hv
      have hu_diff := cocycle_sub_proj S hu
      have hv_eq : S.f (S.h x * v) = m2 S x (S.f v) := by
        unfold m2
        have hsub : S.h x * v - S.h x * S.h (S.f v) = S.h x * S.d (S.G v) := by
          rw [← mul_sub, hv_diff]
        have hd : S.d (S.h x * S.G v) = s • (S.h x * S.d (S.G v)) := by
          rw [S.hleib, S.hdh x, zero_mul, zero_add, heps, smul_mul_assoc]
        have hfd := S.hfd (S.h x * S.G v)
        rw [hd, map_smul] at hfd
        have h0 : S.f (S.h x * S.d (S.G v)) = 0 := by
          rcases hs with rfl | rfl
          · simpa using hfd
          · simpa using congrArg Neg.neg hfd
        have := congrArg S.f hsub
        rw [map_sub, h0] at this
        exact sub_eq_zero.mp this
      have hu_eq : S.f (u * S.h z) = m2 S (S.f u) z := by
        unfold m2
        have hsub : u * S.h z - S.h (S.f u) * S.h z = S.d (S.G u) * S.h z := by
          rw [← sub_mul, hu_diff]
        have hd : S.d (S.G u * S.h z) = S.d (S.G u) * S.h z := by
          rw [S.hleib, S.hdh z, mul_zero, add_zero]
        have := congrArg S.f hsub
        rw [map_sub, ← hd, S.hfd] at this
        exact sub_eq_zero.mp this
      rw [hv_eq, hu_eq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
