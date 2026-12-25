import OMAStatements.S_mo_91650

open OMA.S_mo_91650

namespace OMA.P91650

variable {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]

theorem proj_mem (k : ℕ) (a : A) : GradedRing.proj 𝒜 k a ∈ 𝒜 k := by
  rw [GradedRing.proj_apply]
  exact SetLike.coe_mem _

theorem proj_same {p : ℕ} {a : A} (ha : a ∈ 𝒜 p) : GradedRing.proj 𝒜 p a = a := by
  rw [GradedRing.proj_apply]
  exact DirectSum.decompose_of_mem_same 𝒜 ha

theorem proj_ne {p i : ℕ} {a : A} (ha : a ∈ 𝒜 p) (h : p ≠ i) : GradedRing.proj 𝒜 i a = 0 := by
  rw [GradedRing.proj_apply]
  exact DirectSum.decompose_of_mem_ne 𝒜 ha h

/-- The degree of a product with a homogeneous element only sees the complementary component. -/
theorem deg_mul (d : ℕ) (deg : A →+ ℚ) (hdeg : ∀ i, i ≠ d → ∀ a ∈ 𝒜 i, deg a = 0) {i : ℕ} {x : A}
    (hx : x ∈ 𝒜 i) (y : A) :
    deg (x * y) = if i ≤ d then deg (x * GradedRing.proj 𝒜 (d - i) y) else 0 := by
  classical
  have hterm : ∀ j, i + j ≠ d → deg (x * GradedRing.proj 𝒜 j y) = 0 := fun j hj =>
    hdeg (i + j) hj _ (SetLike.mul_mem_graded hx (proj_mem 𝒜 j y))
  have hsum : ∑ k ∈ (DirectSum.decompose 𝒜 y).support, GradedRing.proj 𝒜 k y = y := by
    simp only [GradedRing.proj_apply]
    exact DirectSum.sum_support_decompose 𝒜 y
  have hy : deg (x * y)
      = ∑ k ∈ (DirectSum.decompose 𝒜 y).support, deg (x * GradedRing.proj 𝒜 k y) := by
    conv_lhs => rw [← hsum]
    rw [Finset.mul_sum, map_sum]
  rw [hy]
  split_ifs with h
  · apply Finset.sum_eq_single
    · intro j _ hj
      exact hterm j (by omega)
    · intro hn
      have h0 : GradedRing.proj 𝒜 (d - i) y = 0 := by
        rw [GradedRing.proj_apply]
        have h1 : (DirectSum.decompose 𝒜 y) (d - i) = 0 := by simpa using hn
        rw [h1]
        rfl
      rw [h0, mul_zero, map_zero]
  · apply Finset.sum_eq_zero
    intro j _
    exact hterm j (by omega)

theorem mem_num {R G : Type} [CommRing R] [AddCommGroup G] (φ : R →+ G) (x : R) :
    x ∈ numIdeal φ ↔ ∀ y, φ (x * y) = 0 :=
  Iff.rfl

theorem chi_num {K : Type} [CommRing K] (χ : K →+ ℤ) {n : K} (hn : n ∈ numIdeal χ) : χ n = 0 := by
  have h := (mem_num χ n).1 hn 1
  rw [mul_one] at h
  exact h

theorem tors_free {K : Type} [CommRing K] (χ : K →+ ℤ) (m : ℤ) (x : K) (hm : m ≠ 0)
    (h : m • x ∈ numIdeal χ) : x ∈ numIdeal χ := by
  rw [mem_num] at h ⊢
  intro y
  have h1 := h y
  rw [smul_mul_assoc, map_zsmul, smul_eq_mul] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 hm
  · exact h2

theorem top_sat {K : Type} [CommRing K] (χ : K →+ ℤ) (F : AddSubgroup K) (pt : K) (hpt : pt ∈ F)
    (h3 : ∀ y ∈ F, y - χ y • pt ∈ numIdeal χ) (m : ℤ) (x : K) (hm : m ≠ 0)
    (h : ∃ f ∈ F, m • x - f ∈ numIdeal χ) : ∃ f ∈ F, x - f ∈ numIdeal χ := by
  obtain ⟨f, hf, hn⟩ := h
  have h1 : χ (m • x - f) = 0 := chi_num χ hn
  rw [map_sub, map_zsmul, smul_eq_mul] at h1
  have h2 : m * χ x = χ f := by linarith
  refine ⟨χ x • pt, F.zsmul_mem hpt _, tors_free χ m _ hm ?_⟩
  have h4 : m • (x - χ x • pt) = (m • x - f) + (f - χ f • pt) := by
    rw [smul_sub, smul_smul, h2]
    abel
  rw [h4]
  exact (numIdeal χ).add_mem hn (h3 f hf)

theorem top_unique {K : Type} [CommRing K] (χ : K →+ ℤ) (F : AddSubgroup K) (pt : K) (h2 : χ pt = 1)
    (h3 : ∀ y ∈ F, y - χ y • pt ∈ numIdeal χ) (y : K) (hy : y ∈ F) :
    ∃! k : ℤ, y - k • pt ∈ numIdeal χ := by
  refine ⟨χ y, h3 y hy, ?_⟩
  intro k hk
  have h5 : (χ y - k) • pt ∈ numIdeal χ := by
    have h6 : (χ y - k) • pt = (y - k • pt) - (y - χ y • pt) := by
      rw [sub_smul]
      abel
    rw [h6]
    exact (numIdeal χ).sub_mem hk (h3 y hy)
  have h7 := chi_num χ h5
  rw [map_zsmul, h2, smul_eq_mul, mul_one] at h7
  linarith

theorem hom_num_iff (d : ℕ) (deg : A →+ ℚ) (hdeg : ∀ i, i ≠ d → ∀ a ∈ 𝒜 i, deg a = 0) {p : ℕ} {a : A}
    (ha : a ∈ 𝒜 p) (hp : p ≤ d) : a ∈ numIdeal deg ↔ ∀ b ∈ 𝒜 (d - p), deg (a * b) = 0 := by
  rw [mem_num]
  constructor
  · intro h b _
    exact h b
  · intro h y
    rw [deg_mul 𝒜 d deg hdeg ha y, if_pos hp]
    exact h _ (proj_mem 𝒜 _ y)

theorem hom_num_big (d : ℕ) (deg : A →+ ℚ) (hdeg : ∀ i, i ≠ d → ∀ a ∈ 𝒜 i, deg a = 0) {p : ℕ} {a : A}
    (ha : a ∈ 𝒜 p) (hp : d < p) : a ∈ numIdeal deg := by
  rw [mem_num]
  intro y
  rw [deg_mul 𝒜 d deg hdeg ha y, if_neg (by omega)]

theorem num_homogeneous (d : ℕ) (deg : A →+ ℚ) (hdeg : ∀ i, i ≠ d → ∀ a ∈ 𝒜 i, deg a = 0) {a : A}
    (ha : a ∈ numIdeal deg) (i : ℕ) : GradedRing.proj 𝒜 i a ∈ numIdeal deg := by
  by_cases hi : i ≤ d
  · rw [hom_num_iff 𝒜 d deg hdeg (proj_mem 𝒜 i a) hi]
    intro b hb
    have h0 : deg (a * b) = 0 := (mem_num deg a).1 ha b
    rw [mul_comm a b, deg_mul 𝒜 d deg hdeg hb a, if_pos (Nat.sub_le d i)] at h0
    have h1 : d - (d - i) = i := by omega
    rw [h1] at h0
    rw [mul_comm]
    exact h0
  · exact hom_num_big 𝒜 d deg hdeg (proj_mem 𝒜 i a) (by omega)

theorem num_iff {K : Type} [CommRing K] (deg : A →+ ℚ) (ch : K ≃+* A) (td : A) (htd : IsUnit td)
    (χ : K →+ ℚ) (hrr : ∀ x, χ x = deg (ch x * td)) (x : K) :
    x ∈ numIdeal χ ↔ ch x ∈ numIdeal deg := by
  rw [mem_num, mem_num]
  constructor
  · intro h b
    obtain ⟨u, rfl⟩ := htd
    have h1 := h (ch.symm (b * ↑u⁻¹))
    rw [hrr, map_mul ch, RingEquiv.apply_symm_apply, mul_assoc, mul_assoc, Units.inv_mul, mul_one] at h1
    exact h1
  · intro h y
    rw [hrr, map_mul ch, mul_assoc]
    exact h _

end OMA.P91650

theorem OMA.solution : type_of% @OMA.S_mo_91650.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ 𝒜 _ d deg ch td χ hdeg htd hrr
    have h1 : ∀ x, x ∈ numIdeal χ ↔ ch x ∈ numIdeal deg := OMA.P91650.num_iff deg ch td htd χ hrr
    have hmap : numIdeal deg = (numIdeal χ).map (ch : K →+* A) := by
      apply le_antisymm
      · intro b hb
        have h2 : (ch : K →+* A) (ch.symm b) ∈ (numIdeal χ).map (ch : K →+* A) :=
          Ideal.mem_map_of_mem _ ((h1 _).2 (by rw [RingEquiv.apply_symm_apply]; exact hb))
        have h3 : (ch : K →+* A) (ch.symm b) = b := ch.apply_symm_apply b
        rw [h3] at h2
        exact h2
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        exact (h1 x).1 hx
    refine ⟨h1, ⟨Ideal.quotientEquiv _ _ ch hmap⟩, ?_, ?_, ?_, ?_⟩
    · intro a ha i
      exact OMA.P91650.num_homogeneous 𝒜 d deg hdeg ha i
    · intro p a ha
      exact ⟨fun hp => OMA.P91650.hom_num_iff 𝒜 d deg hdeg ha hp,
        fun hp => OMA.P91650.hom_num_big 𝒜 d deg hdeg ha hp⟩
    · intro p x hx
      have hx2 : ∀ i, i < p → GradedRing.proj 𝒜 i (ch x) = 0 := hx
      constructor
      · intro h
        refine ⟨ch.symm (GradedRing.proj 𝒜 p (ch x)), (h1 _).2 (by rw [RingEquiv.apply_symm_apply]; exact h), ?_⟩
        show ∀ i, i < p + 1 → GradedRing.proj 𝒜 i (ch (x - ch.symm (GradedRing.proj 𝒜 p (ch x)))) = 0
        intro i hi
        rw [map_sub, RingEquiv.apply_symm_apply, map_sub]
        by_cases hip : i = p
        · rw [hip, OMA.P91650.proj_same 𝒜 (OMA.P91650.proj_mem 𝒜 p (ch x)), sub_self]
        · rw [hx2 i (by omega), OMA.P91650.proj_ne 𝒜 (OMA.P91650.proj_mem 𝒜 p (ch x)) (fun h => hip h.symm),
            sub_self]
      · rintro ⟨n, hn, hxn⟩
        have hxn2 : ∀ i, i < p + 1 → GradedRing.proj 𝒜 i (ch (x - n)) = 0 := hxn
        have e : ch x = ch (x - n) + ch n := by rw [← map_add, sub_add_cancel]
        rw [e, map_add, hxn2 p (Nat.lt_succ_self p), zero_add]
        exact OMA.P91650.num_homogeneous 𝒜 d deg hdeg ((h1 n).1 hn) p
    · intro p a ha
      refine ⟨ch.symm a, ?_, ?_⟩
      · show ∀ i, i < p → GradedRing.proj 𝒜 i (ch (ch.symm a)) = 0
        intro i hi
        rw [RingEquiv.apply_symm_apply]
        exact OMA.P91650.proj_ne 𝒜 ha (by omega)
      · rw [RingEquiv.apply_symm_apply]
        exact OMA.P91650.proj_same 𝒜 ha
  · intro K _ χ F pt hpt h2 h3
    exact ⟨fun m x hm h => OMA.P91650.tors_free χ m x hm h,
      fun m x hm h => OMA.P91650.top_sat χ F pt hpt h3 m x hm h,
      fun y hy => OMA.P91650.top_unique χ F pt h2 h3 y hy⟩
