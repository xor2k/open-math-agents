import OMAStatements.S_mo_229245

open OMA.S_mo_229245
open scoped ComplexConjugate InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_229245.main := by
  intro V _ _ _ J hJ2 hJu K hre hJK s t hst
  have skew : ∀ x y : V, ⟪J x, y⟫_ℂ = -⟪J y, x⟫_ℂ := by
    intro x y
    have h := hJu x (J y)
    rw [hJ2, inner_neg_right] at h
    linear_combination -h
  have sym : ∀ k ∈ K, ∀ l ∈ K, ⟪k, l⟫_ℂ = ⟪l, k⟫_ℂ := by
    intro k hk l hl
    rw [← inner_conj_symm k l]
    exact Complex.conj_eq_iff_im.2 (hre l hl k hk)
  have hJK' : ∀ k ∈ K, ∀ l ∈ K, ⟪k, J l⟫_ℂ = 0 := by
    intro k hk l hl
    rw [← inner_conj_symm, hJK l hl k hk, map_zero]
  have Jgen : ∀ k : V, J (gen J s t k) = conj s • J k - conj t • k := by
    intro k
    simp only [gen, map_add, LinearMap.map_smulₛₗ, hJ2, smul_neg, sub_eq_add_neg]
  have pair : ∀ k w : V, ⟪J (gen J s t k), w⟫_ℂ = s * ⟪J k, w⟫_ℂ - t * ⟪k, w⟫_ℂ := by
    intro k w
    rw [Jgen, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_conj, Complex.conj_conj]
  -- orbit inside level set
  have horb : ∀ w ∈ orbitTangent J (K : Set V) s t, w ∈ levelTangent J (K : Set V) s t := by
    intro w hw k hk
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [pair]
      simp only [gen, inner_add_right, inner_smul_right]
      rw [hJK k hk l hl, hJu k l, hJK' k hk l hl, sym l hl k hk]
      ring
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hHJ : ∀ a ∈ harmonic J (K : Set V), J a ∈ harmonic J (K : Set V) := by
    intro a ha k hk
    obtain ⟨h1, h2⟩ := ha k hk
    constructor
    · rw [← inner_conj_symm, skew, h2, neg_zero, map_zero]
    · rw [hJu, ← inner_conj_symm, h1, map_zero]
  have hHgen : ∀ a ∈ harmonic J (K : Set V), gen J s t a ∈ harmonic J (K : Set V) := by
    intro a ha k hk
    obtain ⟨h1, h2⟩ := ha k hk
    obtain ⟨h3, h4⟩ := hHJ a ha k hk
    simp only [gen, inner_add_right, inner_smul_right, h1, h2, h3, h4, mul_zero, add_zero, and_self]
  have hHlev : ∀ a ∈ harmonic J (K : Set V), a ∈ levelTangent J (K : Set V) s t := by
    intro a ha k hk
    rw [pair, (ha k hk).1, (ha k hk).2]
    ring
  refine ⟨horb, fun a ha => hHlev _ (hHgen a ha), ?_⟩
  -- the complex span of K and JK
  set P : Submodule ℂ V := Submodule.span ℂ (K : Set V) with hP
  set W : Submodule ℂ V := Submodule.span ℂ ((K : Set V) ∪ J '' (K : Set V)) with hW
  have decompP : ∀ x ∈ P, ∃ k1 ∈ K, ∃ k2 ∈ K, x = k1 + Complex.I • k2 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨x, hx, 0, K.zero_mem, by simp⟩
    | zero => exact ⟨0, K.zero_mem, 0, K.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      exact ⟨a + c, K.add_mem ha hc, b + d, K.add_mem hb hd, by rw [smul_add]; abel⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      refine ⟨c.re • a - c.im • b, K.sub_mem (K.smul_mem _ ha) (K.smul_mem _ hb),
        c.im • a + c.re • b, K.add_mem (K.smul_mem _ ha) (K.smul_mem _ hb), ?_⟩
      have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
      simp only [← Complex.coe_smul]
      conv_lhs => rw [hc]
      match_scalars
      · ring
      · linear_combination (c.im : ℂ) * Complex.I_mul_I
  have mkP : ∀ k1 ∈ K, ∀ k2 ∈ K, ∀ c : ℂ, k1 + c • k2 ∈ P := fun k1 h1 k2 h2 c =>
    P.add_mem (Submodule.subset_span h1) (P.smul_mem _ (Submodule.subset_span h2))
  have JPW : ∀ x ∈ P, J x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [LinearMap.map_smulₛₗ]; exact W.smul_mem _ hx
  have PW : P ≤ W := Submodule.span_mono Set.subset_union_left
  have decompW : ∀ u ∈ W, ∃ p ∈ P, ∃ q ∈ P, u = p + J q := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | ⟨k, hk, rfl⟩
      · exact ⟨x, Submodule.subset_span hx, 0, P.zero_mem, by simp⟩
      · exact ⟨0, P.zero_mem, k, Submodule.subset_span hk, by simp⟩
    | zero => exact ⟨0, P.zero_mem, 0, P.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      exact ⟨a + c, P.add_mem ha hc, b + d, P.add_mem hb hd, by rw [map_add]; abel⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      refine ⟨c • a, P.smul_mem _ ha, conj c • b, P.smul_mem _ hb, ?_⟩
      rw [smul_add, LinearMap.map_smulₛₗ, Complex.conj_conj]
  -- H is the orthogonal complement of W
  have Wperp : ∀ a ∈ harmonic J (K : Set V), ∀ u ∈ W, ⟪u, a⟫_ℂ = 0 := by
    intro a ha u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | ⟨k, hk, rfl⟩
      · exact (ha x hx).1
      · exact (ha k hk).2
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have orbW : orbitTangent J (K : Set V) s t ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact W.add_mem (W.smul_mem _ (PW (Submodule.subset_span hk)))
      (W.smul_mem _ (JPW _ (Submodule.subset_span hk)))
  -- the norm of (s, t)
  set N : ℂ := s * conj s + t * conj t with hN
  have hN0 : N ≠ 0 := by
    have : N = ((Complex.normSq s + Complex.normSq t : ℝ) : ℂ) := by
      rw [hN, Complex.mul_conj, Complex.mul_conj, Complex.ofReal_add]
    rw [this, Ne, Complex.ofReal_eq_zero]
    intro h
    have h1 := Complex.normSq_nonneg s
    have h2 := Complex.normSq_nonneg t
    rcases hst with hs | ht
    · exact hs (Complex.normSq_eq_zero.1 (by linarith))
    · exact ht (Complex.normSq_eq_zero.1 (by linarith))
  have inj : ∀ a ∈ harmonic J (K : Set V), gen J s t a ∈ W → a = 0 := by
    intro a ha hW'
    have h0 : gen J s t a = 0 := inner_self_eq_zero.1 (Wperp _ (hHgen a ha) _ hW')
    have h1 : conj s • J a - conj t • a = 0 := by
      rw [← Jgen, h0, map_zero]
    have h2 : N • a = 0 := by
      have : N • a = conj s • gen J s t a - t • (conj s • J a - conj t • a) := by
        simp only [gen, hN]
        module
      rw [this, h0, h1, smul_zero, smul_zero, sub_zero]
    exact (smul_eq_zero.1 h2).resolve_left hN0
  -- gauge directions
  have orbit_mk : ∀ x1 ∈ K, ∀ x2 ∈ K,
      s • (x1 + Complex.I • x2) + t • J (x1 + (-Complex.I) • x2) ∈ orbitTangent J (K : Set V) s t := by
    intro x1 h1 x2 h2
    have : s • (x1 + Complex.I • x2) + t • J (x1 + (-Complex.I) • x2)
        = gen J s t x1 + Complex.I • gen J s t x2 := by
      simp only [gen, map_add, LinearMap.map_smulₛₗ, map_neg, Complex.conj_I, neg_neg]
      module
    rw [this]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨x1, h1, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x2, h2, rfl⟩))
  -- level set directions inside W are gauge directions
  have key : ∀ u ∈ W, u ∈ levelTangent J (K : Set V) s t → u ∈ orbitTangent J (K : Set V) s t := by
    intro u hu hlev
    obtain ⟨p, hp, q, hq, rfl⟩ := decompW u hu
    obtain ⟨p1, hp1, p2, hp2, rfl⟩ := decompP p hp
    obtain ⟨q1, hq1, q2, hq2, rfl⟩ := decompP q hq
    set p := p1 + Complex.I • p2 with hpdef
    set q := q1 + Complex.I • q2 with hqdef
    set qs := q1 + (-Complex.I) • q2 with hqs
    have hqsP : qs ∈ P := mkP q1 hq1 q2 hq2 _
    have hd : s • qs - t • p ∈ P := P.sub_mem (P.smul_mem _ hqsP) (P.smul_mem _ hp)
    have horth : ∀ k ∈ K, ⟪k, s • qs - t • p⟫_ℂ = 0 := by
      intro k hk
      have h := hlev k hk
      rw [pair] at h
      have a1 : ⟪J k, p⟫_ℂ = 0 := by
        rw [hpdef, inner_add_right, inner_smul_right, hJK k hk p1 hp1, hJK k hk p2 hp2]
        ring
      have a2 : ⟪k, J q⟫_ℂ = 0 := by
        rw [hqdef, map_add, LinearMap.map_smulₛₗ, inner_add_right, inner_smul_right,
          hJK' k hk q1 hq1, hJK' k hk q2 hq2]
        ring
      have a3 : ⟪J k, J q⟫_ℂ = ⟪k, qs⟫_ℂ := by
        rw [hJu, hqdef, hqs, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.conj_I, sym q1 hq1 k hk, sym q2 hq2 k hk]
      rw [inner_add_right (J k) p (J q), inner_add_right k p (J q), a1, a2, a3, zero_add, add_zero] at h
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      exact h
    have hzero : s • qs - t • p = 0 := by
      have : ∀ y ∈ P, ⟪y, s • qs - t • p⟫_ℂ = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx => exact horth x hx
        | zero => exact inner_zero_left _
        | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
        | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
      exact inner_self_eq_zero.1 (this _ hd)
    have hrel : s • qs = t • p := sub_eq_zero.1 hzero
    set x1 := N⁻¹ • (conj s • p + conj t • qs) with hx1
    have hx1P : x1 ∈ P := P.smul_mem _ (P.add_mem (P.smul_mem _ hp) (P.smul_mem _ hqsP))
    obtain ⟨y1, hy1, y2, hy2, hx⟩ := decompP x1 hx1P
    have hsx : s • x1 = p := by
      have : s • (conj s • p + conj t • qs) = N • p := by
        rw [smul_add, smul_smul, smul_comm s (conj t), hrel, smul_smul, ← add_smul, hN,
          mul_comm (conj t)]
      rw [hx1, smul_comm, this, smul_smul, inv_mul_cancel₀ hN0, one_smul]
    -- conjugate the relation
    set ps := p1 + (-Complex.I) • p2 with hps
    have JofP : ∀ a1 ∈ K, ∀ a2 ∈ K, J (a1 + Complex.I • a2) = J a1 + (-Complex.I) • J a2 := by
      intro a1 _ a2 _
      rw [map_add, LinearMap.map_smulₛₗ, Complex.conj_I]
    have cancelP : ∀ a ∈ P, ∀ b ∈ P, J a = J b → a = b := by
      intro a _ b _ h
      have := congrArg J h
      rwa [hJ2, hJ2, neg_inj] at this
    have star_eq : ∀ a1 a2 b1 b2 : V, a1 ∈ K → a2 ∈ K → b1 ∈ K → b2 ∈ K → ∀ c d : ℂ,
        c • (a1 + Complex.I • a2) = d • (b1 + Complex.I • b2) →
        conj c • (a1 + (-Complex.I) • a2) = conj d • (b1 + (-Complex.I) • b2) := by
      intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 c d h
      set e := conj c • (a1 + (-Complex.I) • a2) - conj d • (b1 + (-Complex.I) • b2) with he
      have heP : e ∈ P :=
        P.sub_mem (P.smul_mem _ (mkP _ ha1 _ ha2 _)) (P.smul_mem _ (mkP _ hb1 _ hb2 _))
      have hk : ∀ k ∈ K, ⟪k, e⟫_ℂ = 0 := by
        intro k hk
        have h' := congrArg (fun z => conj ⟪k, z⟫_ℂ) h
        simp only [inner_smul_right, inner_add_right, map_mul, map_add, Complex.conj_I] at h'
        rw [inner_conj_symm, inner_conj_symm, inner_conj_symm, inner_conj_symm,
          sym a1 ha1 k hk, sym a2 ha2 k hk, sym b1 hb1 k hk, sym b2 hb2 k hk] at h'
        rw [he, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right,
          inner_add_right, inner_smul_right, inner_smul_right, h', sub_self]
      have : ∀ y ∈ P, ⟪y, e⟫_ℂ = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx => exact hk x hx
        | zero => exact inner_zero_left _
        | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
        | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
      exact sub_eq_zero.1 (inner_self_eq_zero.1 (this _ heP))
    have hrel' : conj s • q = conj t • ps :=
      star_eq q1 (-q2) p1 p2 hq1 (K.neg_mem hq2) hp1 hp2 s t (by
        have : q1 + Complex.I • (-q2) = qs := by rw [hqs]; module
        rw [this]; exact hrel) |>.trans rfl |> fun h => by
          have e : q1 + (-Complex.I) • (-q2) = q := by rw [hqdef]; module
          rwa [e] at h
    set xs := y1 + (-Complex.I) • y2 with hxs
    have hxs' : conj N⁻¹ = N⁻¹ := by
      rw [map_inv₀, hN, map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj,
        mul_comm (conj s), mul_comm (conj t)]
    have htx : conj t • xs = q := by
      have hx1s : xs = N⁻¹ • (s • ps + t • q) := by
        have e : x1 = (N⁻¹ * conj s) • p + (N⁻¹ * conj t) • qs := by
          rw [hx1, smul_add, smul_smul, smul_smul]
        have h1 : conj (1 : ℂ) • xs = (N⁻¹ * s) • ps + (N⁻¹ * t) • q := by
          have hk : ∀ k ∈ K, ⟪k, xs⟫_ℂ = ⟪k, (N⁻¹ * s) • ps + (N⁻¹ * t) • q⟫_ℂ := by
            intro k hk
            have h' := congrArg (fun z => conj ⟪k, z⟫_ℂ) (hx.symm.trans e)
            simp only [hpdef, hqs, inner_smul_right, inner_add_right, map_mul, map_add,
              Complex.conj_I, Complex.conj_conj, map_neg, neg_neg, hxs'] at h'
            rw [inner_conj_symm, inner_conj_symm, inner_conj_symm, inner_conj_symm,
              inner_conj_symm, inner_conj_symm, sym y1 hy1 k hk, sym y2 hy2 k hk,
              sym p1 hp1 k hk, sym p2 hp2 k hk, sym q1 hq1 k hk, sym q2 hq2 k hk] at h'
            simp only [hxs, hps, hqdef, inner_smul_right, inner_add_right]
            rw [h']
          have hmem : xs - ((N⁻¹ * s) • ps + (N⁻¹ * t) • q) ∈ P :=
            P.sub_mem (mkP _ hy1 _ hy2 _) (P.add_mem (P.smul_mem _ (mkP _ hp1 _ hp2 _))
              (P.smul_mem _ hq))
          have : ∀ y ∈ P, ⟪y, xs - ((N⁻¹ * s) • ps + (N⁻¹ * t) • q)⟫_ℂ = 0 := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem x hx => rw [inner_sub_right, hk x hx, sub_self]
            | zero => exact inner_zero_left _
            | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
            | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
          rw [map_one, one_smul]
          exact sub_eq_zero.1 (inner_self_eq_zero.1 (this _ hmem))
        rw [map_one, one_smul] at h1
        rw [h1, hps]
        module
      have : conj t • (s • ps + t • q) = N • q := by
        rw [smul_add, smul_comm (conj t) s, ← hrel', smul_smul, smul_smul, ← add_smul, hN,
          mul_comm (conj t)]
      rw [hx1s, smul_comm, this, smul_smul, inv_mul_cancel₀ hN0, one_smul]
    have hJx : t • J xs = J q := by
      rw [← htx, LinearMap.map_smulₛₗ, Complex.conj_conj]
    have := orbit_mk y1 hy1 y2 hy2
    rwa [← hx, ← hxs, hsx, hJx] at this
  intro w hw
  obtain ⟨u, hu, h, hh, hwuh⟩ := W.exists_add_mem_mem_orthogonal w
  have hhH : h ∈ harmonic J (K : Set V) := fun k hk =>
    ⟨hh k (PW (Submodule.subset_span hk)), hh (J k) (JPW _ (Submodule.subset_span hk))⟩
  set a := N⁻¹ • (conj s • h - t • J h) with ha
  have haH : a ∈ harmonic J (K : Set V) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hhH k hk
    obtain ⟨h3, h4⟩ := hHJ h hhH k hk
    simp only [ha, inner_smul_right, inner_sub_right, h1, h2, h3, h4, mul_zero, sub_zero,
      and_self]
  have hga : gen J s t a = h := by
    have hNc : conj N⁻¹ = N⁻¹ := by
      rw [map_inv₀, hN, map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj,
        mul_comm (conj s), mul_comm (conj t)]
    have hJa : J a = N⁻¹ • (s • J h + conj t • h) := by
      rw [ha, LinearMap.map_smulₛₗ, hNc, map_sub, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
        Complex.conj_conj, hJ2, smul_neg, sub_neg_eq_add]
    have : s • (conj s • h - t • J h) + t • (s • J h + conj t • h) = N • h := by
      rw [hN]; module
    rw [gen, hJa, ha, smul_comm s, smul_comm t, ← smul_add, this, smul_smul,
      inv_mul_cancel₀ hN0, one_smul]
  have hwa : w - gen J s t a = u := by rw [hga, hwuh]; abel
  have huo : u ∈ orbitTangent J (K : Set V) s t := by
    refine key u hu fun k hk => ?_
    have e : u = w - h := by rw [hwuh]; abel
    rw [e, inner_sub_right, hw k hk, hHlev h hhH k hk, sub_zero]
  refine ⟨a, ⟨haH, hwa ▸ huo⟩, ?_⟩
  rintro b ⟨hbH, hbo⟩
  have hmem : gen J s t (b - a) ∈ W := by
    have e : gen J s t (b - a) = (w - gen J s t a) - (w - gen J s t b) := by
      simp only [gen, map_sub]
      module
    rw [e]
    exact orbW (Submodule.sub_mem _ (hwa ▸ huo) hbo)
  refine sub_eq_zero.1 (inj _ (fun k hk => ?_) hmem)
  obtain ⟨h1, h2⟩ := hbH k hk
  obtain ⟨h3, h4⟩ := haH k hk
  simp only [inner_sub_right, h1, h2, h3, h4, sub_self, and_self]
