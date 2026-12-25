import OMAStatements.S_mo_458607
import Mathlib

namespace OMA_Helpers

variable {k V : Type} [Field k] [NeZero (2 : k)] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (B : LinearMap.BilinForm k V)

lemma refl (hs : ∀ x y, B x y = B y x) (a : V) (ha : B a a ≠ 0) :
    ∃ s : V ≃ₗ[k] V, (∀ x, s x = x - (2 * B a x / B a a) • a) ∧ LinearEquiv.det s = -1 ∧
      ∀ x y, B (s x) (s y) = B x y := by
  have h : ((2 / B a a) • B a) a = 2 := by
    simp [ha]
  have happ : ∀ x, Module.reflection h x = x - (2 * B a x / B a a) • a := by
    intro x
    rw [Module.reflection_apply]
    congr 2
    simp only [LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨Module.reflection h, happ, ?_, ?_⟩
  · ext
    rw [LinearEquiv.coe_det]
    have : ((Module.reflection h : V ≃ₗ[k] V) : V →ₗ[k] V)
        = LinearMap.transvection ((2 / B a a) • B a) (-a) := by
      ext x
      rw [LinearEquiv.coe_coe, Module.reflection_apply, LinearMap.transvection.apply]
      simp [sub_eq_add_neg]
    rw [this, LinearMap.transvection.det, map_neg, h]
    push_cast
    ring
  · intro x y
    rw [happ, happ]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hs x a]
    field_simp
    ring

lemma two_refl (hs : ∀ x y, B x y = B y x) (v u a b : V)
    (H : ∀ g : V ≃ₗ[k] V, (∀ x y, B (g x) (g y) = B x y) → LinearEquiv.det g = 1 →
      g v = v → g u = u)
    (ha : B a a ≠ 0) (hb : B b b ≠ 0) (hav : B a v = 0) (hbv : B b v = 0) :
    (B a u / B a a) • a = (B b u / B b b) • b := by
  obtain ⟨s, s1, s2, s3⟩ := refl B hs a ha
  obtain ⟨t, t1, t2, t3⟩ := refl B hs b hb
  have h1 := H (t.trans s) (fun x y => by simp [s3, t3])
    (by rw [LinearEquiv.det_trans, s2, t2]; simp) (by simp [s1, t1, hav, hbv])
  have hinv : s (s u) = u := by
    rw [s1 (s u), s1 u]
    simp only [map_sub, map_smul, smul_eq_mul]
    have : 2 * (B a u - 2 * B a u / B a a * B a a) / B a a = - (2 * B a u / B a a) := by
      field_simp
      ring
    rw [this]
    module
  have h2 : t u = s u := by
    apply s.injective
    rw [hinv]
    exact h1
  rw [s1, t1] at h2
  have h3 := sub_right_injective h2
  have h2' : (2 : k) ≠ 0 := NeZero.ne 2
  have h4 : (2 : k) • ((B a u / B a a) • a) = (2 : k) • ((B b u / B b b) • b) := by
    rw [smul_smul, smul_smul, ← mul_div_assoc, ← mul_div_assoc]
    exact h3.symm
  exact smul_right_injective V h2' h4

lemma exists_perp (hs : ∀ x y, B x y = B y x) (hn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hd : 3 ≤ Module.finrank k V) (v u : V) (hv : B v v ≠ 0) (hu : B u u ≠ 0)
    (huv : B u v = 0) : ∃ b, B b v = 0 ∧ B b u = 0 ∧ B b b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h2' : (2 : k) ≠ 0 := NeZero.ne 2
  have hvu : B v u = 0 := by rw [hs, huv]
  have hspan : ∀ x, x - (B x v / B v v) • v - (B x u / B u u) • u = 0 := by
    have pv : ∀ x, B (x - (B x v / B v v) • v - (B x u / B u u) • u) v = 0 := by
      intro x; simp [huv, hv]
    have pu : ∀ x, B (x - (B x v / B v v) • v - (B x u / B u u) • u) u = 0 := by
      intro x; simp [hvu, hu]
    intro x
    apply hn
    intro y
    have e : B (x - (B x v / B v v) • v - (B x u / B u u) • u) y =
        B (x - (B x v / B v v) • v - (B x u / B u u) • u)
          (y - (B y v / B v v) • v - (B y u / B u u) • u) := by
      rw [map_sub (B _), map_sub (B _), map_smul (B _), map_smul (B _), pv x, pu x]
      simp
    rw [e]
    have px := pv x
    have px' := pu x
    have py := pv y
    have py' := pu y
    generalize x - (B x v / B v v) • v - (B x u / B u u) • u = x' at *
    generalize y - (B y v / B v v) • v - (B y u / B u u) • u = y' at *
    have q1 := hcon x' px px'
    have q2 := hcon y' py py'
    have q3 := hcon (x' + y') (by simp [px, py]) (by simp [px', py'])
    simp only [map_add, LinearMap.add_apply, q1, q2, hs y' x'] at q3
    have : 2 * B x' y' = 0 := by linear_combination q3
    exact (mul_eq_zero.mp this).resolve_left h2'
  classical
  have htop : Submodule.span k (({v, u} : Finset V) : Set V) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (B x v / B v v) • v + (B x u / B u u) • u := by
      have := hspan x
      rw [sub_sub, sub_eq_zero] at this
      exact this
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have h3 := finrank_span_finset_le_card (R := k) ({v, u} : Finset V)
  rw [Set.finrank, htop, finrank_top] at h3
  have := Finset.card_le_two (a := v) (b := u)
  omega

lemma fixed (hs : ∀ x y, B x y = B y x) (hn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hd : 3 ≤ Module.finrank k V) (v u : V) (hv : B v v ≠ 0) (huv : B u v = 0)
    (H : ∀ g : V ≃ₗ[k] V, (∀ x y, B (g x) (g y) = B x y) → LinearEquiv.det g = 1 →
      g v = v → g u = u) : u = 0 := by
  have h2' : (2 : k) ≠ 0 := NeZero.ne 2
  by_cases hu : B u u = 0
  · by_contra hne
    have : ∃ y, B u y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (hn u hc)
    obtain ⟨y0, hy0⟩ := this
    obtain ⟨y, hy, hyv⟩ : ∃ y, B u y = 1 ∧ B y v = 0 := by
      refine ⟨(B u y0)⁻¹ • (y0 - (B y0 v / B v v) • v), ?_, ?_⟩
      · simp [huv, hy0]
      · simp [hv]
    obtain ⟨z, hz, hzv, hzz⟩ : ∃ z, B u z = 1 ∧ B z v = 0 ∧ B z z = 0 := by
      refine ⟨y - (B y y / 2) • u, ?_, ?_, ?_⟩
      · simp [hy, hu]
      · simp [hyv, huv]
      · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hs y u, hy, hu]
        field_simp
        ring
    have hz' : B z u = 1 := by rw [hs, hz]
    have ha : B (u + z) (u + z) = 2 := by
      simp only [map_add, LinearMap.add_apply, hu, hz, hz', hzz]; ring
    have hb : B (u - z) (u - z) = -2 := by
      simp only [map_sub, LinearMap.sub_apply, hu, hz, hz', hzz]; ring
    have h := two_refl B hs v u (u + z) (u - z) H (by rw [ha]; exact h2')
      (by rw [hb]; exact neg_ne_zero.mpr h2') (by simp [huv, hzv]) (by simp [huv, hzv])
    have h5 := congrArg (B u) h
    have h6 := congrArg (B z) h
    rw [ha, hb] at h5 h6
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul,
      hu, hz, hz', hzz] at h5 h6
    field_simp at h5 h6
    exact h2' (by linear_combination h5)
  · obtain ⟨b, b1, b2, b3⟩ := exists_perp B hs hn hd v u hv hu huv
    have h := two_refl B hs v u u b H hu b3 huv b1
    rw [b2, div_self hu] at h
    simpa using h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_458607.main := by
  refine ⟨?_, ?_⟩
  · intro k V _ _ _ _ _ B hsym hnd hd c c2 hc hc2 ⟨v, hv⟩
    have hs : ∀ x y, B x y = B y x := fun x y => hsym.eq x y
    have hn : ∀ x, (∀ y, B x y = 0) → x = 0 := hnd.1
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨w, hw⟩ : ∃ w, w = e ⟨v, hv⟩ := ⟨_, rfl⟩
      have hvv : B v v ≠ 0 := by rw [hv]; exact hc
      have h0 := OMA_Helpers.fixed B hs hn hd v ((w : V) - (B w v / B v v) • v) hvv
        (by simp [hvv]) (by
          intro g g1 g2 g3
          have := he g g1 g2 ⟨v, hv⟩ ⟨v, hv⟩ g3.symm
          rw [← hw] at this
          rw [map_sub, map_smul, g3, ← this])
      refine ⟨B w v / B v v, ?_⟩
      have h1 := w.2
      rw [sub_eq_zero] at h0
      generalize B w v / B v v = t at h0
      rw [h0] at h1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hv] at h1
      rw [← h1]; ring
    · rintro ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        apply hc2; rw [ht]; ring
      refine ⟨⟨fun v => ⟨t • v.1, ?_⟩, fun v => ⟨t⁻¹ • v.1, ?_⟩, ?_, ?_⟩, ?_⟩
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, v.2, ht]; ring
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, v.2, ht]; field_simp
      · intro x; simp [smul_smul, ht0]
      · intro x; simp [smul_smul, ht0]
      · intro g _ _ x y hxy
        simp [hxy]
  · intro k _ _ c
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, y, z, h, rfl⟩
      exact ⟨z, by rw [← h]; ring⟩
    · rintro ⟨z, rfl⟩
      exact ⟨0, 0, z, by ring, rfl⟩
    · intro d hd hc
      have h2' : (2 : k) ≠ 0 := NeZero.ne 2
      refine ⟨?_, ?_⟩
      · intro h
        have : 2 * d = 0 := by linear_combination h
        exact (mul_ne_zero h2' hd) this
      · intro x y z
        subst hc
        constructor
        · rintro ⟨h, rfl⟩
          exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination h)⟩
        · rintro ⟨rfl, rfl | rfl⟩
          · exact ⟨by ring, rfl⟩
          · exact ⟨by ring, rfl⟩
