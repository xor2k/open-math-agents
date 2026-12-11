import OMAStatements.S_mo_306923

open Set Topology unitInterval

namespace OMA.S_mo_306923.Sol

lemma radialCoord_zero (x : I) : radialCoord 0 x = x := by
  ext; simp [radialCoord]

lemma radialCoord_one (x : I) : radialCoord 1 x = midpoint := by
  ext; simp [radialCoord, midpoint]

lemma radial_zero (n : ℕ) (z : Cylinder n) : radial n 0 z = z := by
  ext <;> simp [radial, radialCoord_zero]

lemma radial_one (n : ℕ) (z : Cylinder n) : radial n 1 z = center n := by
  ext <;> simp [radial, radialCoord_one, center]

lemma continuous_radialCoord : Continuous (fun p : I × I => radialCoord p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : I × I => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : I × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  change Continuous (fun p : I × I => (1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ) / 2)
  fun_prop

lemma continuous_radial (n : ℕ) : Continuous (fun p : I × Cylinder n => radial n p.1 p.2) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_radialCoord.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · refine continuous_pi fun i => ?_
    exact continuous_radialCoord.comp
      (continuous_fst.prodMk ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))

lemma isClosed_rim (n : ℕ) : IsClosed (rim n) := by
  have h : rim n = ⋃ i : Fin n, {x : Cube n | x i = 0} ∪ {x : Cube n | x i = 1} := by
    ext x; simp [rim]
  rw [h]
  refine isClosed_iUnion_of_finite fun i => IsClosed.union ?_ ?_
  · exact isClosed_eq (continuous_apply i) continuous_const
  · exact isClosed_eq (continuous_apply i) continuous_const

lemma isClosed_horn (n : ℕ) : IsClosed (horn n) := by
  have h : horn n = {z : Cylinder n | z.1 = 0} ∪ {z : Cylinder n | z.2 ∈ rim n} := rfl
  rw [h]
  exact IsClosed.union (isClosed_eq continuous_fst continuous_const)
    ((isClosed_rim n).preimage continuous_snd)

def top (n : ℕ) : Set (Cylinder n) := {z | z.1 = 1}

lemma isClosed_top (n : ℕ) : IsClosed (top n) :=
  isClosed_eq continuous_fst continuous_const

noncomputable def glueClosed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A B : Set α} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (f : C(A, β)) (g : C(B, β))
    (hfg : ∀ x (hxA : x ∈ A) (hxB : x ∈ B), f ⟨x, hxA⟩ = g ⟨x, hxB⟩) : C(α, β) := by
  classical
  have hU : ∀ x, x ∈ A ∨ x ∈ B := fun x => (Set.ext_iff.mp hAB x).mpr (mem_univ x)
  refine ⟨fun x => if hx : x ∈ A then f ⟨x, hx⟩ else g ⟨x, (hU x).resolve_left hx⟩, ?_⟩
  have key : ContinuousOn (fun x => if hx : x ∈ A then f ⟨x, hx⟩ else g ⟨x, (hU x).resolve_left hx⟩) (A ∪ B) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · rw [continuousOn_iff_continuous_domRestrict]
      convert f.continuous using 1
      funext ⟨x, hx⟩
      simp [hx]
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      funext ⟨x, hxB⟩
      by_cases hxA : x ∈ A
      · simp [hxA, hfg x hxA hxB]
      · simp [hxA]
  exact continuousOn_univ.mp (key.mono (fun x _ => hU x))

lemma glueClosed_left {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A B : Set α} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (f : C(A, β)) (g : C(B, β))
    (hfg : ∀ x (hxA : x ∈ A) (hxB : x ∈ B), f ⟨x, hxA⟩ = g ⟨x, hxB⟩)
    {x : α} (hxA : x ∈ A) :
    glueClosed hA hB hAB f g hfg x = f ⟨x, hxA⟩ := by
  classical
  simp [glueClosed, hxA]

lemma glueClosed_right {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A B : Set α} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (f : C(A, β)) (g : C(B, β))
    (hfg : ∀ x (hxA : x ∈ A) (hxB : x ∈ B), f ⟨x, hxA⟩ = g ⟨x, hxB⟩)
    {x : α} (hxB : x ∈ B) :
    glueClosed hA hB hAB f g hfg x = g ⟨x, hxB⟩ := by
  classical
  simp only [glueClosed, ContinuousMap.coe_mk]
  split_ifs with hxA
  · exact hfg x hxA hxB
  · rfl

noncomputable def cubeDist (n : ℕ) (x : Cube n) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i => |2 * (x i : ℝ) - 1|)
  else 0

lemma cubeDist_le_one (n : ℕ) (x : Cube n) : cubeDist n x ≤ 1 := by
  unfold cubeDist
  split_ifs with h
  · refine Finset.sup'_le _ _ fun i _ => ?_
    rw [abs_le]
    constructor <;> linarith [(x i).2.1, (x i).2.2]
  · exact zero_le_one

lemma abs_two_mul_sub_one_le_cubeDist (n : ℕ) (x : Cube n) (i : Fin n) :
    |2 * (x i : ℝ) - 1| ≤ cubeDist n x := by
  have h : 0 < n := Fin.pos i
  unfold cubeDist
  rw [dif_pos h]
  exact Finset.le_sup' (fun j => |2 * (x j : ℝ) - 1|) (Finset.mem_univ i)

lemma cubeDist_eq_one_iff (n : ℕ) (x : Cube n) : cubeDist n x = 1 ↔ x ∈ rim n := by
  constructor
  · intro hd
    by_cases h : 0 < n
    · unfold cubeDist at hd
      rw [dif_pos h] at hd
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        (fun j => |2 * (x j : ℝ) - 1|)
      rw [hd] at hi
      refine ⟨i, ?_⟩
      rcases abs_eq zero_le_one |>.mp hi.symm with h1 | h0
      · right; apply Subtype.ext; show (x i : ℝ) = 1; linarith
      · left; apply Subtype.ext; show (x i : ℝ) = 0; linarith
    · unfold cubeDist at hd
      rw [dif_neg h] at hd
      norm_num at hd
  · rintro ⟨i, hi | hi⟩
    · refine le_antisymm (cubeDist_le_one n x) ?_
      have h1 := abs_two_mul_sub_one_le_cubeDist n x i
      rw [hi] at h1; norm_num at h1; exact h1
    · refine le_antisymm (cubeDist_le_one n x) ?_
      have h1 := abs_two_mul_sub_one_le_cubeDist n x i
      rw [hi] at h1; norm_num at h1; exact h1

lemma continuous_cubeDist (n : ℕ) : Continuous (cubeDist n) := by
  unfold cubeDist
  split_ifs with h
  · refine Continuous.finset_sup'_apply ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i _ => ?_
    have hi : Continuous (fun x : Cube n => (x i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    fun_prop
  · exact continuous_const

lemma exists_hornLift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hp : Serre p) (n : ℕ) (φ : C(Cylinder n, X))
    (s : C(horn n, E)) (hs : ∀ z : horn n, p (s z) = φ z.1) :
    Nonempty (HornLift p φ s) := by
  obtain ⟨F, hF1, hF2⟩ := hp.1 n φ s hs
  let base : C(I × Cylinder n, X) :=
    ⟨fun tz => φ (radial n tz.1 tz.2), φ.continuous.comp (continuous_radial n)⟩
  obtain ⟨G, hG1, hG2⟩ := hp.2 n base F (by
    intro z
    rw [hF1 z]
    show φ z = φ (radial n 0 z)
    rw [radial_zero])
  exact ⟨⟨⟨fun tz => G (tz.1, tz.2.1),
    G.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩,
    fun t z => hG1 (t, z.1), fun z => by
      show G (0, z.1) = s z
      rw [hG2, hF2]⟩⟩

noncomputable def mRetr (n : ℕ) (s : I) (x : Cube n) : ℝ := max (1 - (s : ℝ) / 2) (cubeDist n x)

lemma half_le_mRetr (n : ℕ) (s : I) (x : Cube n) : (1 / 2 : ℝ) ≤ mRetr n s x :=
  le_trans (by linarith [s.2.2]) (le_max_left _ _)

lemma mRetr_le_one (n : ℕ) (s : I) (x : Cube n) : mRetr n s x ≤ 1 :=
  max_le (by linarith [s.2.1]) (cubeDist_le_one n x)

lemma continuous_mRetr (n : ℕ) : Continuous (fun sx : I × Cube n => mRetr n sx.1 sx.2) :=
  (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).max
    ((continuous_cubeDist n).comp continuous_snd)

noncomputable def retractHorn (n : ℕ) : C(I × Cube n, horn n) := by
  refine ⟨fun sx => ⟨(⟨2 - (2 - (sx.1 : ℝ)) / mRetr n sx.1 sx.2, ?_⟩,
    fun i => ⟨1 / 2 + ((sx.2 i : ℝ) - 1 / 2) / mRetr n sx.1 sx.2, ?_⟩), ?_⟩, ?_⟩
  · have h1 : 1 - (sx.1 : ℝ) / 2 ≤ mRetr n sx.1 sx.2 := le_max_left _ _
    have h2 : mRetr n sx.1 sx.2 ≤ 1 := mRetr_le_one n sx.1 sx.2
    have hpos : 0 < mRetr n sx.1 sx.2 := by linarith [half_le_mRetr n sx.1 sx.2]
    constructor
    · have : (2 - (sx.1 : ℝ)) / mRetr n sx.1 sx.2 ≤ 2 :=
        (div_le_iff₀ hpos).mpr (by linarith)
      linarith
    · have : 2 - (sx.1 : ℝ) ≤ (2 - (sx.1 : ℝ)) / mRetr n sx.1 sx.2 :=
        (le_div_iff₀ hpos).mpr (by
          have hnonneg : 0 ≤ 2 - (sx.1 : ℝ) := by linarith [sx.1.2.2]
          nlinarith)
      linarith [sx.1.2.2]
  · have hpos : 0 < mRetr n sx.1 sx.2 := by linarith [half_le_mRetr n sx.1 sx.2]
    have h2 : |2 * (sx.2 i : ℝ) - 1| ≤ mRetr n sx.1 sx.2 :=
      le_trans (abs_two_mul_sub_one_le_cubeDist n sx.2 i) (le_max_right _ _)
    have h3 : |(sx.2 i : ℝ) - 1 / 2| ≤ mRetr n sx.1 sx.2 / 2 := by
      have : |2 * (sx.2 i : ℝ) - 1| = 2 * |(sx.2 i : ℝ) - 1 / 2| := by
        rw [show 2 * (sx.2 i : ℝ) - 1 = 2 * ((sx.2 i : ℝ) - 1 / 2) by ring, abs_mul, abs_of_pos two_pos]
      linarith
    have h4 : |(sx.2 i : ℝ) - 1 / 2| / mRetr n sx.1 sx.2 ≤ 1 / 2 :=
      (div_le_iff₀ hpos).mpr (by linarith)
    have h5 : |((sx.2 i : ℝ) - 1 / 2) / mRetr n sx.1 sx.2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hpos]; exact h4
    have h6 := abs_le.mp h5
    rw [Set.mem_Icc]
    constructor <;> linarith [h6.1, h6.2]
  · by_cases hm : mRetr n sx.1 sx.2 = 1 - (sx.1 : ℝ) / 2
    · left
      have hpos : 0 < 1 - (sx.1 : ℝ) / 2 := by linarith [sx.1.2.2]
      apply Subtype.ext
      show 2 - (2 - (sx.1 : ℝ)) / mRetr n sx.1 sx.2 = 0
      rw [hm, show (2 - (sx.1 : ℝ)) = 2 * (1 - (sx.1 : ℝ) / 2) by ring, mul_div_assoc,
        div_self hpos.ne']
      ring
    · right
      have hd : cubeDist n sx.2 = mRetr n sx.1 sx.2 := by
        unfold mRetr at hm ⊢
        rcases max_choice (1 - (sx.1 : ℝ) / 2) (cubeDist n sx.2) with h | h
        · exact absurd h hm
        · exact h.symm
      have hpos : 0 < cubeDist n sx.2 := by linarith [half_le_mRetr n sx.1 sx.2, hd]
      have hn : 0 < n := by
        by_contra h0
        unfold cubeDist at hpos
        rw [dif_neg h0] at hpos
        linarith
      unfold cubeDist at hd
      rw [dif_pos hn] at hd
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j => |2 * (sx.2 j : ℝ) - 1|)
      have hieq : |2 * (sx.2 i : ℝ) - 1| = mRetr n sx.1 sx.2 := (hd.symm.trans hi).symm
      have hmpos : 0 < mRetr n sx.1 sx.2 := by linarith [half_le_mRetr n sx.1 sx.2]
      refine ⟨i, ?_⟩
      have habs : |2 * (1 / 2 + ((sx.2 i : ℝ) - 1 / 2) / mRetr n sx.1 sx.2) - 1| = 1 := by
        rw [show 2 * (1 / 2 + ((sx.2 i : ℝ) - 1 / 2) / mRetr n sx.1 sx.2) - 1 =
          (2 * (sx.2 i : ℝ) - 1) / mRetr n sx.1 sx.2 by ring]
        rw [abs_div, abs_of_pos hmpos, hieq, div_self hmpos.ne']
      rcases abs_eq zero_le_one |>.mp habs with h1 | h0
      · right; apply Subtype.ext
        show 1 / 2 + ((sx.2 i : ℝ) - 1 / 2) / mRetr n sx.1 sx.2 = 1
        linarith
      · left; apply Subtype.ext
        show 1 / 2 + ((sx.2 i : ℝ) - 1 / 2) / mRetr n sx.1 sx.2 = 0
        linarith
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Continuous.subtype_mk ?_ _
      have hm : ∀ sx : I × Cube n, mRetr n sx.1 sx.2 ≠ 0 :=
        fun sx => by linarith [half_le_mRetr n sx.1 sx.2]
      have hs : Continuous (fun sx : I × Cube n => (sx.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact continuous_const.sub ((continuous_const.sub hs).div (continuous_mRetr n) hm)
    · refine continuous_pi fun i => Continuous.subtype_mk ?_ _
      have hm : ∀ sx : I × Cube n, mRetr n sx.1 sx.2 ≠ 0 :=
        fun sx => by linarith [half_le_mRetr n sx.1 sx.2]
      have hxi : Continuous (fun sx : I × Cube n => (sx.2 i : ℝ)) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
      exact continuous_const.add ((hxi.sub continuous_const).div (continuous_mRetr n) hm)

lemma retractHorn_zero (n : ℕ) (x : Cube n) :
    retractHorn n (0, x) = ⟨(0, x), Or.inl rfl⟩ := by
  have hm : mRetr n 0 x = 1 := by
    unfold mRetr
    have : 1 - ((0 : I) : ℝ) / 2 = 1 := by norm_num
    rw [this]
    exact max_eq_left (cubeDist_le_one n x)
  ext <;> simp [retractHorn, hm]

lemma retractHorn_rim (n : ℕ) (s : I) {x : Cube n} (hx : x ∈ rim n) :
    retractHorn n (s, x) = ⟨(s, x), Or.inr hx⟩ := by
  have hd : cubeDist n x = 1 := (cubeDist_eq_one_iff n x).mpr hx
  have hm : mRetr n s x = 1 := by
    unfold mRetr
    rw [hd]
    exact max_eq_right (by linarith [s.2.1])
  ext <;> simp [retractHorn, hm]

noncomputable def hornContract₀ (n : ℕ) : C(I × horn n, horn n) := by
  refine ⟨fun sz => ⟨(⟨(1 - (sz.1 : ℝ)) * (sz.2.1.1 : ℝ), ?_⟩, sz.2.1.2), ?_⟩, ?_⟩
  · have h1 : 0 ≤ 1 - (sz.1 : ℝ) := sub_nonneg.mpr sz.1.2.2
    have h2 : 1 - (sz.1 : ℝ) ≤ 1 := by linarith [sz.1.2.1]
    constructor
    · exact mul_nonneg h1 sz.2.1.1.2.1
    · exact mul_le_one₀ h2 sz.2.1.1.2.1 sz.2.1.1.2.2
  · rcases sz.2.2 with ht | hrim
    · left; ext; simp [ht]
    · right; exact hrim
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Continuous.subtype_mk ?_ _
      have hs : Continuous (fun sz : I × horn n => (sz.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have ht : Continuous (fun sz : I × horn n => (sz.2.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      fun_prop
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)

noncomputable def hornContract₁ (n : ℕ) : C(I × horn n, horn n) := by
  refine ⟨fun sz => ⟨(0, fun i => ⟨(1 - (sz.1 : ℝ)) * (sz.2.1.2 i : ℝ), ?_⟩), Or.inl rfl⟩, ?_⟩
  · have h1 : 0 ≤ 1 - (sz.1 : ℝ) := sub_nonneg.mpr sz.1.2.2
    have h2 : 1 - (sz.1 : ℝ) ≤ 1 := by linarith [sz.1.2.1]
    constructor
    · exact mul_nonneg h1 (sz.2.1.2 i).2.1
    · exact mul_le_one₀ h2 (sz.2.1.2 i).2.1 (sz.2.1.2 i).2.2
  · refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    have hs : Continuous (fun sz : I × horn n => (sz.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun sz : I × horn n => (sz.2.1.2 i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    fun_prop

lemma horn_map_homotopic_const {Y : Type*} [TopologicalSpace Y] (n : ℕ) (k : C(horn n, Y)) :
    k.Homotopic (ContinuousMap.const (horn n) (k (hornCorner n))) := by
  let proj : C(horn n, horn n) :=
    ⟨fun z => ⟨(0, z.1.2), Or.inl rfl⟩,
      Continuous.subtype_mk (Continuous.prodMk continuous_const
        (continuous_snd.comp continuous_subtype_val)) _⟩
  have h1 : k.Homotopic (k.comp proj) := by
    refine ⟨⟨⟨fun sz => k (hornContract₀ n sz), k.continuous.comp (hornContract₀ n).continuous⟩, ?_, ?_⟩⟩
    · intro z
      have hz : hornContract₀ n (0, z) = z := by
        ext <;> simp [hornContract₀]
      simp [hz]
    · intro z
      have hz : hornContract₀ n (1, z) = proj z := by
        ext <;> simp [hornContract₀, proj]
      simp [hz]
  have h2 : (k.comp proj).Homotopic (ContinuousMap.const (horn n) (k (hornCorner n))) := by
    refine ⟨⟨⟨fun sz => k (hornContract₁ n sz), k.continuous.comp (hornContract₁ n).continuous⟩, ?_, ?_⟩⟩
    · intro z
      have hz : hornContract₁ n (0, z) = proj z := by
        ext <;> simp [hornContract₁, proj]
      simp [hz]
    · intro z
      have hz : hornContract₁ n (1, z) = hornCorner n := by
        ext <;> simp [hornContract₁, hornCorner, corner]
      simp [hz]
  exact h1.trans h2

lemma prescribes_of_hornLift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hp : Serre p) (n : ℕ) (φ : C(Cylinder n, X))
    (s : C(horn n, E)) (hs : ∀ z : horn n, p (s z) = φ z.1)
    (f : C(boundary n, Fiber p (φ (center n))))
    (L : HornLift p φ s) (h : p (L.lift (1, hornCorner n)) = φ (center n))
    (hj : Joined (f (boundaryCorner n)) ⟨L.lift (1, hornCorner n), h⟩) :
    Prescribes p φ s f := by
  let F := Fiber p (φ (center n))
  let L₁ : C(horn n, F) :=
    ⟨fun z => ⟨L.lift (1, z), by rw [L.projects 1 z, radial_one]⟩,
      (L.lift.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk
        (fun z => by show p (L.lift (1, z)) = _; rw [L.projects 1 z, radial_one])⟩
  have hL1c : L₁ (hornCorner n) = ⟨L.lift (1, hornCorner n), h⟩ := rfl
  have hconst : (ContinuousMap.const (horn n) (f (boundaryCorner n))).Homotopic
      (ContinuousMap.const (horn n) (L₁ (hornCorner n))) := by
    rw [hL1c]
    exact ⟨⟨⟨fun sz => hj.somePath sz.1, hj.somePath.continuous.comp continuous_fst⟩,
      fun _ => hj.somePath.source, fun _ => hj.somePath.target⟩⟩
  have hhom : (f.comp (hornInclusion n)).Homotopic L₁ :=
    (horn_map_homotopic_const n (f.comp (hornInclusion n))).trans
      (hconst.trans (horn_map_homotopic_const n L₁).symm)
  obtain ⟨H_horn⟩ := hhom
  let hA : IsClosed ({z : horn n | z.1.1 = 0}) :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  let hB : IsClosed ({z : horn n | z.1.2 ∈ rim n}) :=
    (isClosed_rim n).preimage (continuous_snd.comp continuous_subtype_val)
  have hAB : {z : horn n | z.1.1 = 0} ∪ {z : horn n | z.1.2 ∈ rim n} = univ := by
    ext z
    simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
    exact z.2
  let f_top : C({z : horn n | z.1.1 = 0}, F) :=
    ⟨fun z => f ⟨(1, z.1.1.2), Or.inr rfl⟩,
      f.continuous.comp (Continuous.subtype_mk
        (continuous_const.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _)⟩
  let H_rim : C({z : horn n | z.1.2 ∈ rim n}, F) :=
    ⟨fun z => H_horn (z.1.1.1, ⟨(1, z.1.1.2), Or.inr z.2⟩),
      H_horn.continuous.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_const.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _))⟩
  let G : C(horn n, F) := glueClosed hA hB hAB f_top H_rim (by
    intro z hzA hzB
    have hz0 : z.1.1 = 0 := hzA
    simp only [f_top, H_rim, ContinuousMap.coe_mk, hz0]
    rw [H_horn.apply_zero]
    rfl)
  let H_top : C(I × Cube n, F) := G.comp (retractHorn n)
  have hHtop0 : ∀ x : Cube n, H_top (0, x) = f ⟨(1, x), Or.inr rfl⟩ := by
    intro x
    simp only [H_top, ContinuousMap.comp_apply, retractHorn_zero]
    rw [glueClosed_left hA hB hAB f_top H_rim _ (by simp)]
    rfl
  have hHtopRim : ∀ (s0 : I) {x : Cube n} (hx : x ∈ rim n),
      H_top (s0, x) = H_horn (s0, ⟨(1, x), Or.inr hx⟩) := by
    intro s0 x hx
    simp only [H_top, ContinuousMap.comp_apply, retractHorn_rim n s0 hx]
    rw [glueClosed_right hA hB hAB f_top H_rim _ hx]
    rfl
  let HA : IsClosed ({sb : I × boundary n | sb.2.1 ∈ horn n}) :=
    (isClosed_horn n).preimage (continuous_subtype_val.comp continuous_snd)
  let HB : IsClosed ({sb : I × boundary n | sb.2.1 ∈ top n}) :=
    (isClosed_top n).preimage (continuous_subtype_val.comp continuous_snd)
  have hHAB : {sb : I × boundary n | sb.2.1 ∈ horn n} ∪ {sb : I × boundary n | sb.2.1 ∈ top n} = univ := by
    ext ⟨_, b⟩
    simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
    exact b.2
  let H_bdry_A : C({sb : I × boundary n | sb.2.1 ∈ horn n}, F) :=
    ⟨fun sb => H_horn (sb.1.1, ⟨sb.1.2.1, sb.2⟩),
      H_horn.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _))⟩
  let H_bdry_B : C({sb : I × boundary n | sb.2.1 ∈ top n}, F) :=
    ⟨fun sb => H_top (sb.1.1, sb.1.2.1.2),
      H_top.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))⟩
  let H_bdry : C(I × boundary n, F) := glueClosed HA HB hHAB H_bdry_A H_bdry_B (by
    intro sb hsbA hsbB
    have ht1 : sb.2.1.1 = 1 := hsbB
    have hrim : sb.2.1.2 ∈ rim n := by
      rcases hsbA with ht0 | hrim
      · exfalso
        have : (1 : I) = 0 := ht1.symm.trans ht0
        exact one_ne_zero (congrArg Subtype.val this)
      · exact hrim
    simp only [H_bdry_A, H_bdry_B, ContinuousMap.coe_mk]
    rw [hHtopRim sb.1 hrim]
    congr 2
    ext <;> simp [ht1])
  let g : C(boundary n, F) :=
    ⟨fun b => H_bdry (1, b), H_bdry.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hgf : g.Homotopic f := by
    refine ContinuousMap.Homotopic.symm ⟨⟨H_bdry, ?_, fun _ => rfl⟩⟩
    intro b
    show H_bdry (0, b) = f b
    rcases b.2 with hbA | hbB
    · have hmem : ((0 : I), b) ∈ {sb : I × boundary n | sb.2.1 ∈ horn n} := hbA
      rw [glueClosed_left HA HB hHAB H_bdry_A H_bdry_B _ hmem]
      simp only [H_bdry_A, ContinuousMap.coe_mk]
      rw [H_horn.apply_zero]
      rfl
    · have hmem : ((0 : I), b) ∈ {sb : I × boundary n | sb.2.1 ∈ top n} := hbB
      rw [glueClosed_right HA HB hHAB H_bdry_A H_bdry_B _ hmem]
      simp only [H_bdry_B, ContinuousMap.coe_mk]
      rw [hHtop0]
      congr 1; ext <;> simp [hbB]
  have hg_horn : ∀ z : horn n, g (hornInclusion n z) = L₁ z := by
    intro z
    have hmem : ((1 : I), hornInclusion n z) ∈ {sb : I × boundary n | sb.2.1 ∈ horn n} := z.2
    change H_bdry (1, hornInclusion n z) = L₁ z
    rw [glueClosed_left HA HB hHAB H_bdry_A H_bdry_B _ hmem]
    simp only [H_bdry_A, ContinuousMap.coe_mk]
    rw [H_horn.apply_one]
    rfl
  let baseTop : C(Cylinder n, X) :=
    ⟨fun ux => φ (radial n (σ ux.1) (1, ux.2)),
      φ.continuous.comp ((continuous_radial n).comp
        ((continuous_symm.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)))⟩
  let partTopA : C({z : horn n | z.1.1 = 0}, E) :=
    ⟨fun z => (g ⟨(1, z.1.1.2), Or.inr rfl⟩).1,
      continuous_subtype_val.comp (g.continuous.comp (Continuous.subtype_mk
        (continuous_const.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _))⟩
  let partTopB : C({z : horn n | z.1.2 ∈ rim n}, E) :=
    ⟨fun z => L.lift (σ z.1.1.1, ⟨(1, z.1.1.2), Or.inr z.2⟩),
      L.lift.continuous.comp ((continuous_symm.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
        (Continuous.subtype_mk (continuous_const.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _))⟩
  let partialTop : C(horn n, E) := glueClosed hA hB hAB partTopA partTopB (by
    intro z hzA hzB
    have hz0 : z.1.1 = 0 := hzA
    simp only [partTopA, partTopB, ContinuousMap.coe_mk, hz0, symm_zero]
    have h1 := hg_horn ⟨(1, z.1.2), Or.inr hzB⟩
    have h2 : hornInclusion n ⟨(1, z.1.2), Or.inr hzB⟩ = ⟨(1, z.1.2), Or.inr rfl⟩ := rfl
    rw [h2] at h1
    exact congrArg Subtype.val h1)
  have hpartTop : ∀ z : horn n, p (partialTop z) = baseTop z.1 := by
    intro z
    rcases z.2 with hzA | hzB
    · rw [glueClosed_left hA hB hAB partTopA partTopB _ hzA]
      simp only [partTopA, baseTop, ContinuousMap.coe_mk]
      have hz0 : z.1.1 = 0 := hzA
      rw [hz0, symm_zero, radial_one]
      exact (g ⟨(1, z.1.2), Or.inr rfl⟩).2
    · rw [glueClosed_right hA hB hAB partTopA partTopB _ hzB]
      simp only [partTopB, baseTop, ContinuousMap.coe_mk]
      exact L.projects (σ z.1.1) ⟨(1, z.1.2), Or.inr hzB⟩
  obtain ⟨fullTop, hfullTop1, hfullTop2⟩ := hp.1 n baseTop partialTop hpartTop
  let Tlift : C(I × Cube n, E) :=
    ⟨fun tx => fullTop (σ tx.1, tx.2),
      fullTop.continuous.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  have hTlift_proj : ∀ (t : I) (x : Cube n), p (Tlift (t, x)) = φ (radial n t (1, x)) := by
    intro t x
    simp only [Tlift, ContinuousMap.coe_mk]
    rw [hfullTop1 (σ t, x)]
    simp [baseTop, symm_symm]
  have hTlift_one : ∀ x : Cube n, Tlift (1, x) = (g ⟨(1, x), Or.inr rfl⟩).1 := by
    intro x
    simp only [Tlift, ContinuousMap.coe_mk, symm_one]
    have hmem : (0, x) ∈ horn n := Or.inl rfl
    rw [hfullTop2 ⟨(0, x), hmem⟩]
    rw [glueClosed_left hA hB hAB partTopA partTopB _ rfl]
    rfl
  have hTlift_rim : ∀ (t : I) {x : Cube n} (hx : x ∈ rim n),
      Tlift (t, x) = L.lift (t, ⟨(1, x), Or.inr hx⟩) := by
    intro t x hx
    simp only [Tlift, ContinuousMap.coe_mk]
    have hmem : (σ t, x) ∈ horn n := Or.inr hx
    rw [hfullTop2 ⟨(σ t, x), hmem⟩]
    rw [glueClosed_right hA hB hAB partTopA partTopB _ hx]
    simp [partTopB, symm_symm]
  let bA : IsClosed ({b : boundary n | b.1 ∈ horn n}) :=
    (isClosed_horn n).preimage continuous_subtype_val
  let bB : IsClosed ({b : boundary n | b.1 ∈ top n}) :=
    (isClosed_top n).preimage continuous_subtype_val
  have hbAB : {b : boundary n | b.1 ∈ horn n} ∪ {b : boundary n | b.1 ∈ top n} = univ := by
    ext b; exact ⟨fun _ => mem_univ _, fun _ => b.2⟩
  let extA : C({b : boundary n | b.1 ∈ horn n}, E) :=
    ⟨fun b => s ⟨b.1.1, b.2⟩,
      s.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)⟩
  let extB : C({b : boundary n | b.1 ∈ top n}, E) :=
    ⟨fun b => Tlift (0, b.1.1.2),
      Tlift.continuous.comp (continuous_const.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))⟩
  let extended : C(boundary n, E) := glueClosed bA bB hbAB extA extB (by
    intro b hbA hbB
    have ht1 : b.1.1 = 1 := hbB
    have hrim : b.1.2 ∈ rim n := by
      rcases hbA with ht0 | hrim
      · exfalso
        have : (1 : I) = 0 := ht1.symm.trans ht0
        exact one_ne_zero (congrArg Subtype.val this)
      · exact hrim
    simp only [extA, extB, ContinuousMap.coe_mk]
    rw [hTlift_rim 0 hrim, L.initial]
    congr 1; ext <;> simp [ht1])
  let liftA : C({sb : I × boundary n | sb.2.1 ∈ horn n}, E) :=
    ⟨fun sb => L.lift (sb.1.1, ⟨sb.1.2.1, sb.2⟩),
      L.lift.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _))⟩
  let liftB : C({sb : I × boundary n | sb.2.1 ∈ top n}, E) :=
    ⟨fun sb => Tlift (sb.1.1, sb.1.2.1.2),
      Tlift.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))⟩
  let lift : C(I × boundary n, E) := glueClosed HA HB hHAB liftA liftB (by
    intro sb hsbA hsbB
    have ht1 : sb.2.1.1 = 1 := hsbB
    have hrim : sb.2.1.2 ∈ rim n := by
      rcases hsbA with ht0 | hrim
      · exfalso
        have : (1 : I) = 0 := ht1.symm.trans ht0
        exact one_ne_zero (congrArg Subtype.val this)
      · exact hrim
    simp only [liftA, liftB, ContinuousMap.coe_mk]
    rw [hTlift_rim sb.1 hrim]
    congr 2; ext <;> simp [ht1])
  refine ⟨extended, lift, g, ?_, ?_, ?_, ?_, ?_, hgf⟩
  · intro b
    rcases b.2 with hbA | hbB
    · rw [glueClosed_left bA bB hbAB extA extB _ hbA]
      exact hs ⟨b.1, hbA⟩
    · rw [glueClosed_right bA bB hbAB extA extB _ hbB]
      simp only [extB, ContinuousMap.coe_mk]
      rw [hTlift_proj 0 b.1.2, radial_zero]
      congr 1; ext <;> simp [hbB]
  · intro z
    rw [glueClosed_left bA bB hbAB extA extB _ z.2]
    rfl
  · intro t b
    rcases b.2 with hbA | hbB
    · have hmem : (t, b) ∈ {sb : I × boundary n | sb.2.1 ∈ horn n} := hbA
      rw [glueClosed_left HA HB hHAB liftA liftB _ hmem]
      exact L.projects t ⟨b.1, hbA⟩
    · have hmem : (t, b) ∈ {sb : I × boundary n | sb.2.1 ∈ top n} := hbB
      rw [glueClosed_right HA HB hHAB liftA liftB _ hmem]
      simp only [liftB, ContinuousMap.coe_mk]
      rw [hTlift_proj t b.1.2]
      congr 2; ext <;> simp [hbB]
  · intro b
    rcases b.2 with hbA | hbB
    · have hmem : ((0 : I), b) ∈ {sb : I × boundary n | sb.2.1 ∈ horn n} := hbA
      rw [glueClosed_left HA HB hHAB liftA liftB _ hmem]
      rw [glueClosed_left bA bB hbAB extA extB _ hbA]
      exact L.initial ⟨b.1, hbA⟩
    · have hmem : ((0 : I), b) ∈ {sb : I × boundary n | sb.2.1 ∈ top n} := hbB
      rw [glueClosed_right HA HB hHAB liftA liftB _ hmem]
      rw [glueClosed_right bA bB hbAB extA extB _ hbB]
      rfl
  · intro b
    rcases b.2 with hbA | hbB
    · have hmem : ((1 : I), b) ∈ {sb : I × boundary n | sb.2.1 ∈ horn n} := hbA
      rw [glueClosed_left HA HB hHAB liftA liftB _ hmem]
      have hg1 := hg_horn ⟨b.1, hbA⟩
      have hinc : hornInclusion n ⟨b.1, hbA⟩ = b := by ext <;> rfl
      rw [hinc] at hg1
      exact congrArg Subtype.val hg1.symm
    · have hmem : ((1 : I), b) ∈ {sb : I × boundary n | sb.2.1 ∈ top n} := hbB
      rw [glueClosed_right HA HB hHAB liftA liftB _ hmem]
      simp only [liftB, ContinuousMap.coe_mk]
      rw [hTlift_one b.1.2]
      congr 2; ext <;> simp [hbB]

end OMA.S_mo_306923.Sol

theorem OMA.solution : type_of% @OMA.S_mo_306923.main := by
  intro E X _ _ p hp n φ s hs f
  constructor
  · constructor
    · rintro ⟨extended, lift, g, _, hext2, hproj, hl0, h1, hgf⟩
      refine ⟨⟨⟨fun tz => lift (tz.1, OMA.S_mo_306923.hornInclusion n tz.2),
        lift.continuous.comp (continuous_fst.prodMk
          ((OMA.S_mo_306923.hornInclusion n).continuous.comp continuous_snd))⟩,
        fun t z => hproj t (OMA.S_mo_306923.hornInclusion n z),
        fun z => by
          show lift (0, OMA.S_mo_306923.hornInclusion n z) = s z
          rw [hl0]
          exact hext2 z⟩, ?_, ?_⟩
      · show p (lift (1, OMA.S_mo_306923.boundaryCorner n)) = _
        rw [h1]
        exact (g _).2
      · obtain ⟨H⟩ := hgf
        refine Joined.symm ⟨⟨⟨fun t => H (t, OMA.S_mo_306923.boundaryCorner n),
          H.continuous.comp (continuous_id.prodMk continuous_const)⟩, ?_, ?_⟩⟩
        · show H (0, _) = _
          rw [H.apply_zero]
          apply Subtype.ext
          exact (h1 _).symm
        · show H (1, _) = _
          exact H.apply_one _
    · rintro ⟨L, h, hj⟩
      exact OMA.S_mo_306923.Sol.prescribes_of_hornLift p hp n φ s hs f L h hj
  · intro hconn
    obtain ⟨L⟩ := OMA.S_mo_306923.Sol.exists_hornLift p hp n φ s hs
    have h : p (L.lift (1, OMA.S_mo_306923.hornCorner n)) = φ (OMA.S_mo_306923.center n) := by
      rw [L.projects 1 (OMA.S_mo_306923.hornCorner n), OMA.S_mo_306923.Sol.radial_one]
    exact OMA.S_mo_306923.Sol.prescribes_of_hornLift p hp n φ s hs f L h
      (hconn (f (OMA.S_mo_306923.boundaryCorner n)) ⟨L.lift (1, OMA.S_mo_306923.hornCorner n), h⟩)
