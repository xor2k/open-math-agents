import OMAStatements.S_mo_363103
import Mathlib

open OMA.S_mo_363103

private lemma wmodel_map_invs {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (W : WModel R) :
    (W.map f).c₄ = f W.c₄ ∧ (W.map f).c₆ = f W.c₆ ∧ (W.map f).disc = f W.disc := by
  have hb2 : (W.map f).b₂ = f W.b₂ := by
    simp [WModel.map, WModel.b₂, map_add, map_mul, map_pow, map_ofNat]
  have hb4 : (W.map f).b₄ = f W.b₄ := by
    simp [WModel.map, WModel.b₄, map_add, map_mul, map_ofNat]
  have hb6 : (W.map f).b₆ = f W.b₆ := by
    simp [WModel.map, WModel.b₆, map_add, map_mul, map_pow, map_ofNat]
  have hb8 : (W.map f).b₈ = f W.b₈ := by
    simp [WModel.map, WModel.b₈, map_add, map_sub, map_mul, map_pow, map_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · simp [WModel.c₄, hb2, hb4, map_sub, map_mul, map_pow, map_ofNat]
  · simp [WModel.c₆, hb2, hb4, hb6, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  · simp [WModel.disc, hb2, hb4, hb6, hb8, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

theorem OMA.solution : type_of% @OMA.S_mo_363103.main := by
  refine ⟨?_, fun R S _ _ f W => wmodel_map_invs f W, ?_⟩
  · intro R _ W
    simp only [WModel.c₄, WModel.c₆, WModel.disc, WModel.b₂, WModel.b₄, WModel.b₆, WModel.b₈]
    ring
  · intro I _ _ _ D
    letI := D.instCR
    letI := D.instCRL
    have hι : ∀ {a b : I} (hab : a ≤ b) (x : D.A a), D.ι b (D.tr hab x) = D.ι a x :=
      fun hab x => RingHom.congr_fun (D.ι_comm hab) x
    have htr_comp : ∀ {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) (x : D.A a),
        D.tr hbc (D.tr hab x) = D.tr (hab.trans hbc) x :=
      fun hab hbc x => RingHom.congr_fun (D.tr_comp hab hbc) x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro W
      obtain ⟨i1, x1, hx1⟩ := D.surj W.a₁
      obtain ⟨i2, x2, hx2⟩ := D.surj W.a₂
      obtain ⟨i3, x3, hx3⟩ := D.surj W.a₃
      obtain ⟨i4, x4, hx4⟩ := D.surj W.a₄
      obtain ⟨i6, x6, hx6⟩ := D.surj W.a₆
      obtain ⟨j12, h1, h2⟩ := directed_of (· ≤ ·) i1 i2
      obtain ⟨j34, h3, h4⟩ := directed_of (· ≤ ·) i3 i4
      obtain ⟨j1234, h12, h34⟩ := directed_of (· ≤ ·) j12 j34
      obtain ⟨k, h1234, h6⟩ := directed_of (· ≤ ·) j1234 i6
      let Wi : WModel (D.A k) :=
        ⟨D.tr ((h1.trans h12).trans h1234) x1,
         D.tr ((h2.trans h12).trans h1234) x2,
         D.tr ((h3.trans h34).trans h1234) x3,
         D.tr ((h4.trans h34).trans h1234) x4,
         D.tr h6 x6⟩
      refine ⟨k, Wi, ?_⟩
      cases W
      simp only [WModel.map, Wi]
      congr 1
      · exact (RingHom.congr_fun (D.ι_comm _) x1).trans hx1
      · exact (RingHom.congr_fun (D.ι_comm _) x2).trans hx2
      · exact (RingHom.congr_fun (D.ι_comm _) x3).trans hx3
      · exact (RingHom.congr_fun (D.ι_comm _) x4).trans hx4
      · exact (RingHom.congr_fun (D.ι_comm _) x6).trans hx6
    · intro i Wi hunit
      obtain ⟨u, hu⟩ := hunit
      obtain ⟨j1, y, hy⟩ := D.surj (u⁻¹ : D.Lˣ)
      obtain ⟨k1, hk1i, hk1j⟩ := directed_of (· ≤ ·) i j1
      have hzero : D.ι k1 (D.tr hk1i Wi.disc * D.tr hk1j y - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hι hk1i Wi.disc, hι hk1j y, hy, ← hu]
        exact sub_eq_zero.mpr u.mul_inv
      obtain ⟨k2, hk12, hk2⟩ := D.ker_eq k1 _ hzero
      rw [map_sub, map_mul, map_one, sub_eq_zero] at hk2
      have htr : D.tr hk12 (D.tr hk1i Wi.disc) = (Wi.map (D.tr (hk1i.trans hk12))).disc := by
        rw [(wmodel_map_invs (D.tr (hk1i.trans hk12)) Wi).2.2]
        exact htr_comp hk1i hk12 Wi.disc
      rw [htr] at hk2
      exact ⟨k2, hk1i.trans hk12,
        ⟨⟨(Wi.map (D.tr (hk1i.trans hk12))).disc, D.tr hk12 (D.tr hk1j y),
          hk2, by rw [mul_comm]; exact hk2⟩, rfl⟩⟩
    · rintro i Wi ⟨u, v, huv⟩
      obtain ⟨ju, u0, hu0⟩ := D.surj u
      obtain ⟨jv, v0, hv0⟩ := D.surj v
      obtain ⟨k0, hku, hkv⟩ := directed_of (· ≤ ·) ju jv
      obtain ⟨k1, hk1i, hk10⟩ := directed_of (· ≤ ·) i k0
      have hzero : D.ι k1 (D.tr (hku.trans hk10) u0 * D.tr hk1i Wi.disc +
          D.tr (hkv.trans hk10) v0 * D.tr hk1i Wi.c₄ - 1) = 0 := by
        rw [map_sub, map_add, map_mul, map_mul, map_one,
          hι _ u0, hu0, hι _ v0, hv0, hι _ Wi.disc, hι _ Wi.c₄, huv, sub_self]
      obtain ⟨k2, hk12, hk2⟩ := D.ker_eq k1 _ hzero
      rw [map_sub, map_add, map_mul, map_mul, map_one, sub_eq_zero] at hk2
      refine ⟨k2, hk1i.trans hk12,
        D.tr hk12 (D.tr (hku.trans hk10) u0), D.tr hk12 (D.tr (hkv.trans hk10) v0), ?_⟩
      have hd : (Wi.map (D.tr (hk1i.trans hk12))).disc = D.tr hk12 (D.tr hk1i Wi.disc) := by
        rw [(wmodel_map_invs (D.tr (hk1i.trans hk12)) Wi).2.2]
        exact (htr_comp hk1i hk12 Wi.disc).symm
      have hc : (Wi.map (D.tr (hk1i.trans hk12))).c₄ = D.tr hk12 (D.tr hk1i Wi.c₄) := by
        rw [(wmodel_map_invs (D.tr (hk1i.trans hk12)) Wi).1]
        exact (htr_comp hk1i hk12 Wi.c₄).symm
      rw [hd, hc]; exact hk2
    · intro n hunit
      obtain ⟨u, hu⟩ := hunit
      obtain ⟨i, y, hy⟩ := D.surj (u⁻¹ : D.Lˣ)
      have hzero : D.ι i ((n : D.A i) * y - 1) = 0 := by
        rw [map_sub, map_mul, map_natCast, map_one, hy, ← hu]
        exact sub_eq_zero.mpr u.mul_inv
      obtain ⟨j, hij, hj⟩ := D.ker_eq i _ hzero
      rw [map_sub, map_mul, map_natCast, map_one, sub_eq_zero] at hj
      exact ⟨j, ⟨⟨(n : D.A j), D.tr hij y, hj, by rw [mul_comm]; exact hj⟩, rfl⟩⟩
