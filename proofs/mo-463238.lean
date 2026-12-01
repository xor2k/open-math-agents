import OMAStatements.S_mo_463238

/-!
# A descent polynomial that cannot be an Ehrhart numerator

The interval below the permutation 23541 has descent polynomial
\(1+13t+9t^2+t^3\). For a lattice polytope with this numerator and denominator
\((1-t)^r\), reciprocity gives one interior lattice point at height \(r-3\)
and \(r+9\) at the next height. Translation by the first of these points
would send the \(r+13\) closed lattice points at height one into that next
interior slice.

A generic linear cost on nonnegative representations of a point in the
homogenized cone gives an optimal representation with linearly independent
support. A generic direction partitions the cone into half-open simplicial
cones. Using the opposite direction partitions the interior, with the
strict and weak inequalities on each simplicial cone interchanged.
-/

section

open Set Filter
open scoped BigOperators Topology

namespace OMA.BruhatEhrhart

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (v : ι → E)

abbrev Comb := Fintype.linearCombination ℝ v

def Supported (s : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {a | ∀ i ∉ s, a i = 0}
  zero_mem' := by simp
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' r a ha i hi := by simp [ha i hi]

def Supp (a : ι → ℝ) : Finset ι := Finset.univ.filter (fun i => a i ≠ 0)

theorem mem_supported (s : Finset ι) (a : ι → ℝ) :
    a ∈ Supported s ↔ Supp a ⊆ s := by
  classical
  simp only [Supported, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    mem_ofPred_eq, Supp, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i hi => by by_contra hn; exact hi (h i hn),
    fun h i hi => by by_contra hn; exact hi (h hn)⟩

theorem exists_avoiding {I V : Type*} [Finite I] [AddCommGroup V] [Module ℝ V]
    (S : I → Submodule ℝ V) (hS : ∀ i, S i ≠ ⊤) : ∃ x, ∀ i, x ∉ S i := by
  by_contra! h
  have hc : (⋃ i, (S i : Set V)) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (h x)
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
  exact hS i hi

def GoodCost (c : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ s : Finset ι, (Supported s ⊓ LinearMap.ker (Comb v) : Submodule ℝ (ι → ℝ)) ≠ ⊥ →
    ∃ b ∈ Supported s, Comb v b = 0 ∧ c b ≠ 0

omit [DecidableEq ι] in
theorem exists_cost : ∃ c, GoodCost v c := by
  classical
  let I := {s : Finset ι // (Supported s ⊓ LinearMap.ker (Comb v) :
    Submodule ℝ (ι → ℝ)) ≠ ⊥}
  have hb (s : I) : ∃ b ∈ (Supported s.val ⊓ LinearMap.ker (Comb v) :
      Submodule ℝ (ι → ℝ)), b ≠ 0 := by
    obtain ⟨b, hb, hcb, hb0⟩ : ∃ b ∈ Supported s.val, Comb v b = 0 ∧ b ≠ 0 := by
      simpa [Submodule.eq_bot_iff, not_forall] using s.property
    exact ⟨b, ⟨hb, hcb⟩, hb0⟩
  choose b hb hb0 using hb
  let m (s : I) : ((ι → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.applyₗ (R := ℝ) (b s)
  have hm (s : I) : LinearMap.ker (m s) ≠ ⊤ := by
    have H : ∃ i, b s i ≠ 0 := by
      by_contra! H
      exact hb0 s (funext H)
    obtain ⟨i, hi⟩ := H
    intro ht
    have hn : (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) ∈ LinearMap.ker (m s) := ht ▸ trivial
    exact hi hn
  obtain ⟨c, hc⟩ := exists_avoiding (fun s => LinearMap.ker (m s)) hm
  exact ⟨c, fun s hs => ⟨b ⟨s, hs⟩, (hb ⟨s, hs⟩).1, (hb ⟨s, hs⟩).2, hc ⟨s, hs⟩⟩⟩

def Nonneg (a : ι → ℝ) : Prop := ∀ i, 0 ≤ a i

def Optimal (c : (ι → ℝ) →ₗ[ℝ] ℝ) (a : ι → ℝ) : Prop :=
  Nonneg a ∧ ∀ b, Nonneg b → Comb v b = Comb v a → c a ≤ c b

omit [DecidableEq ι] in
theorem eventual_nonneg {a b : ι → ℝ} (ha : Nonneg a) (hb : b ∈ Supported (Supp a)) :
    ∀ᶠ t : ℝ in 𝓝 0, Nonneg (a + t • b) := by
  classical
  change ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ (a + t • b) i
  rw [Filter.eventually_all]
  intro i
  by_cases hi : a i = 0
  · have hb' : b i = 0 := hb i (by simp [Supp, hi])
    simp [Pi.add_apply, Pi.smul_apply, hi, hb']
  · have hcont : Continuous fun t : ℝ => a i + t * b i := by fun_prop
    have hpos : 0 < (fun t : ℝ => a i + t * b i) 0 := by
      simpa using lt_of_le_of_ne (ha i) (Ne.symm hi)
    exact (ContinuousAt.eventually_lt continuousAt_const hcont.continuousAt hpos).mono fun _ ht => ht.le

theorem optimal_independent {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c)
    {a : ι → ℝ} (ha : Optimal v c a) :
    (Supported (Supp a) ⊓ LinearMap.ker (Comb v) : Submodule ℝ (ι → ℝ)) = ⊥ := by
  by_contra he
  obtain ⟨b, hb, hvb, hcb⟩ := hc _ he
  have h : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t * c b := (eventual_nonneg ha.1 hb).mono fun t ht => by
    have H := ha.2 (a + t • b) ht (by simp [hvb])
    simp only [map_add, map_smul, smul_eq_mul] at H
    linarith
  by_cases hh : 0 < c b
  · have hs : ∀ᶠ t : ℝ in 𝓝[Set.Iio 0] 0, t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, ht'⟩ := (hs.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact (not_le_of_gt (mul_neg_of_neg_of_pos ht hh)) ht'
  · have hs : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, ht'⟩ := (hs.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact (not_le_of_gt (mul_neg_of_pos_of_neg ht (lt_of_le_of_ne (le_of_not_gt hh) hcb))) ht'

theorem optimal_unique {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c)
    {a b : ι → ℝ} (ha : Optimal v c a) (hb : Optimal v c b)
    (he : Comb v a = Comb v b) : a = b := by
  let m := (1/2 : ℝ) • (a+b)
  have he' : Comb v m = Comb v a := by
    simp [m, ← he, ← add_smul]
    module
  have hcost : c a = c b := le_antisymm (ha.2 b hb.1 he.symm) (hb.2 a ha.1 he)
  have hcost' : c m = c a := by simp [m, ← hcost]; ring
  have hm : Optimal v c m := by
    refine ⟨fun i => ?_, fun f hf hf' => ?_⟩
    · change 0 ≤ (1/2 : ℝ) * (a i + b i)
      positivity [ha.1 i, hb.1 i]
    · rw [hcost']
      exact ha.2 f hf (hf'.trans he')
  have hz : a - b ∈ Supported (Supp m) ⊓ LinearMap.ker (Comb v) := by
    refine ⟨fun i hi => ?_, by simp [he]⟩
    classical
    have hmi : m i = 0 := by simpa [Supp] using hi
    change (1/2 : ℝ) * (a i + b i) = 0 at hmi
    change a i - b i = 0
    linarith [ha.1 i, hb.1 i]
  rw [optimal_independent v hc hm] at hz
  exact sub_eq_zero.mp hz

theorem optimal_of_supported {c : (ι → ℝ) →ₗ[ℝ] ℝ} {a b : ι → ℝ}
    (ha : Optimal v c a) (hb : Nonneg b) (hs : b ∈ Supported (Supp a)) :
    Optimal v c b := by
  refine ⟨hb, fun f hf he => ?_⟩
  have hev := eventual_nonneg ha.1 ((Supported (Supp a)).neg_mem hs)
  have hp : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht'⟩ := (hp.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hn : Nonneg ((a + t • (-b)) + t • f) :=
    fun i => add_nonneg (ht' i) (mul_nonneg ht.le (hf i))
  have hv : Comb v ((a + t • (-b)) + t • f) = Comb v a := by
    simp [he]
  have hw := ha.2 _ hn hv
  simp only [map_add, map_smul, smul_eq_mul, map_neg] at hw
  apply le_of_not_gt
  intro hh
  have := mul_pos ht (sub_pos.mpr hh)
  nlinarith

def Cone (x : E) : Prop := ∃ a : ι → ℝ, Nonneg a ∧ Comb v a = x

omit [DecidableEq ι] in
theorem cone_add {x y : E} (hx : Cone v x) (hy : Cone v y) : Cone v (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a+b, fun i => add_nonneg (ha i) (hb i), by simp⟩

omit [DecidableEq ι] in
theorem cone_smul {x : E} {t : ℝ} (ht : 0 ≤ t) (hx : Cone v x) : Cone v (t • x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨t • a, fun i => mul_nonneg ht (ha i), by simp⟩

section
variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable (grade : E →ₗ[ℝ] ℝ) (hg : ∀ i, grade (v i) = 1)

include hg in
omit [DecidableEq ι] [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem grade_comb (a : ι → ℝ) : grade (Comb v a) = ∑ i, a i := by
  simp [Fintype.linearCombination_apply, hg]

include hg in
theorem exists_optimal (c : (ι → ℝ) →ₗ[ℝ] ℝ) {x : E} (hx : Cone v x) :
    ∃ a, Optimal v c a ∧ Comb v a = x := by
  have bound (a : ι → ℝ) (ha : Nonneg a) (he : Comb v a = x) :
      a ∈ Set.Icc (0 : ι → ℝ) (fun _ => grade x) := by
    refine ⟨ha, fun i => ?_⟩
    rw [← he, grade_comb v grade hg]
    exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  let S := Set.Icc (0 : ι → ℝ) (fun _ => grade x) ∩ {a | Comb v a = x}
  have hSc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (Comb v).continuous_of_finiteDimensional continuous_const)
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hmin⟩ := hSc.exists_isMinOn ⟨a, bound a ha hax, hax⟩
    c.continuous_of_finiteDimensional.continuousOn
  exact ⟨b, ⟨hb.1.1, fun f hf hfb => hmin ⟨bound f hf (hfb.trans hb.2), hfb.trans hb.2⟩⟩, hb.2⟩

end
def FaceSpan (s : Finset ι) : Submodule ℝ E :=
  LinearMap.range ((Comb v).comp (Supported s).subtype)

omit [DecidableEq ι] in
theorem mem_faceSpan (s : Finset ι) (x : E) :
    x ∈ FaceSpan v s ↔ ∃ a ∈ Supported s, Comb v a = x :=
  ⟨fun ⟨a, ha⟩ => ⟨a, a.property, ha⟩, fun ⟨a, ha, hx⟩ => ⟨⟨a, ha⟩, hx⟩⟩

theorem faceSpan_le (s : Finset ι) : FaceSpan v s ≤ LinearMap.range (Comb v) :=
  fun _ hx => let ⟨a, _, ha⟩ := (mem_faceSpan v s _).mp hx; ⟨a, ha⟩

def Generic (g : E) : Prop :=
  g ∈ LinearMap.range (Comb v) ∧
  ∀ s : Finset ι, g ∈ FaceSpan v s → FaceSpan v s = LinearMap.range (Comb v)

abbrev RightZero := 𝓝[Set.Ioi (0 : ℝ)] 0

theorem eventually_pos : ∀ᶠ t in RightZero, 0 < t := self_mem_nhdsWithin

theorem eventually_avoid {x g : E} (s : Submodule ℝ E) (hg : g ∉ s) :
    ∀ᶠ t : ℝ in RightZero, x + t • g ∉ s := by
  by_cases h : ∃ t : ℝ, 0 < t ∧ x + t • g ∈ s
  · obtain ⟨u, hu, hus⟩ := h
    have hu0 : ∀ᶠ t : ℝ in 𝓝 0, t < u := Iio_mem_nhds hu
    have hu' := hu0.filter_mono (show RightZero ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    filter_upwards [hu'] with t ht ht'
    have hsub : (u - t) • g ∈ s := by
      convert s.sub_mem hus ht' using 1
      module
    exact hg ((s.smul_mem_iff (sub_ne_zero.mpr ht.ne')).mp hsub)
  · filter_upwards [eventually_pos] with t ht ht'
    exact h ⟨t, ht, ht'⟩

theorem exists_direction : ∃ g, Generic v g ∧ Cone v g := by
  let W := LinearMap.range (Comb v)
  let I := {s : Finset ι // FaceSpan v s ≠ W}
  let S (s : I) := (FaceSpan v s.val).comap W.subtype
  have hS (s : I) : S s ≠ ⊤ := by
    intro he
    apply s.property
    apply le_antisymm (faceSpan_le v _)
    intro x hx
    have : (⟨x, hx⟩ : W) ∈ S s := he ▸ trivial
    exact this
  obtain ⟨g, hg⟩ := exists_avoiding S hS
  obtain ⟨b, hb⟩ := g.property
  have wall : ∀ᶠ t : ℝ in RightZero,
      ∀ s : I, Comb v (fun _ => 1) + t • g.val ∉ FaceSpan v s.val := by
    rw [Filter.eventually_all]
    exact fun s => eventually_avoid _ (hg s)
  have hc : ∀ᶠ t : ℝ in RightZero, Nonneg ((fun _ => 1) + t • b) :=
    (eventual_nonneg (show Nonneg (fun _ : ι => 1) by intro; norm_num)
      (show b ∈ Supported (Supp (fun _ : ι => 1)) by intro i hi; simp [Supp] at hi))
      |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, htc⟩ := (wall.and hc).exists
  refine ⟨Comb v ((fun _ => 1) + t • b), ⟨⟨_, rfl⟩, ?_⟩, ⟨_, htc, rfl⟩⟩
  intro s hs
  by_contra h'
  apply ht ⟨s, h'⟩
  simpa [map_add, map_smul, hb] using hs

omit [DecidableEq ι] in
theorem generic_neg {g : E} (h : Generic v g) : Generic v (-g) :=
  ⟨(LinearMap.range (Comb v)).neg_mem h.1, fun s hs => h.2 s (by
    have hh := (FaceSpan v s).neg_mem hs
    rwa [neg_neg] at hh)⟩

def Faces (c : (ι → ℝ) →ₗ[ℝ] ℝ) :=
  {s : Finset ι // FaceSpan v s = LinearMap.range (Comb v) ∧
    ∃ a, Optimal v c a ∧ Supp a = s}

instance (c : (ι → ℝ) →ₗ[ℝ] ℝ) : Finite (Faces v c) := inferInstanceAs (Finite {_s : Finset ι // _})

theorem face_injective {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c) (s : Faces v c)
    {a b : ι → ℝ} (ha : a ∈ Supported s.val) (hb : b ∈ Supported s.val)
    (he : Comb v a = Comb v b) : a = b := by
  obtain ⟨f, hf, he'⟩ := s.property.2
  have hz : a - b ∈ Supported (Supp f) ⊓ LinearMap.ker (Comb v) := by
    rw [he']
    exact ⟨(Supported s.val).sub_mem ha hb, by simp [he]⟩
  rw [optimal_independent v hc hf] at hz
  exact sub_eq_zero.mp hz

def Half {c : (ι → ℝ) →ₗ[ℝ] ℝ} (s : Faces v c) (g x : E) : Prop :=
  ∃ a ∈ Supported s.val, ∃ b ∈ Supported s.val, Comb v a = x ∧ Comb v b = g ∧
    ∀ i ∈ s.val, 0 < a i ∨ (a i = 0 ∧ 0 < b i)

theorem scalar_sign (a b : ℝ) :
    ∀ᶠ t : ℝ in RightZero, (0 < a + t * b ↔ 0 < a ∨ (a = 0 ∧ 0 < b)) := by
  have hcont : Continuous fun t : ℝ => a + t * b := by fun_prop
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have H : ∀ᶠ t : ℝ in 𝓝 0, a + t * b < 0 :=
      ContinuousAt.eventually_lt hcont.continuousAt continuousAt_const (by simpa using ha)
    filter_upwards [H.filter_mono nhdsWithin_le_nhds] with t ht
    simp [not_lt_of_gt ht, not_lt_of_gt ha, ha.ne]
  · filter_upwards [eventually_pos] with t ht
    simp [ht]
  · have H : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + t * b :=
      ContinuousAt.eventually_lt continuousAt_const hcont.continuousAt (by simpa using ha)
    filter_upwards [H.filter_mono nhdsWithin_le_nhds] with t ht
    simp [ht, ha]

theorem half_iff_eventual {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c)
    (s : Faces v c) {g x : E} (hg : g ∈ LinearMap.range (Comb v))
    (hx : x ∈ LinearMap.range (Comb v)) :
    ∀ᶠ t : ℝ in RightZero,
      ((∃ a, Optimal v c a ∧ Supp a = s.val ∧ Comb v a = x + t • g) ↔ Half v s g x) := by
  classical
  obtain ⟨a, ha, hax⟩ := (mem_faceSpan v s.val x).mp (s.property.1.symm ▸ hx)
  obtain ⟨b, hb, hbg⟩ := (mem_faceSpan v s.val g).mp (s.property.1.symm ▸ hg)
  have hh : ∀ᶠ t : ℝ in RightZero, ∀ i, (0 < a i + t * b i ↔ 0 < a i ∨ (a i = 0 ∧ 0 < b i)) :=
    Filter.eventually_all.mpr fun i => scalar_sign (a i) (b i)
  filter_upwards [hh] with t ht
  have hs : a + t • b ∈ Supported s.val :=
    (Supported s.val).add_mem ha ((Supported s.val).smul_mem _ hb)
  have he : Comb v (a + t • b) = x + t • g := by simp [hax, hbg]
  constructor
  · rintro ⟨f, hf, hfs, hfx⟩
    have hf' : f ∈ Supported s.val := (mem_supported _ _).mpr hfs.le
    have E : f = a + t • b := face_injective v hc s hf' hs (hfx.trans he.symm)
    refine ⟨a, ha, b, hb, hax, hbg, fun i hi => (ht i).mp ?_⟩
    have hn : f i ≠ 0 := by
      have : i ∈ Supp f := hfs ▸ hi
      simpa [Supp] using this
    have hp := lt_of_le_of_ne (hf.1 i) hn.symm
    rw [E] at hp
    exact hp
  · rintro ⟨a', ha', b', hb', hax', hbg', hp⟩
    have E1 : a' = a := face_injective v hc s ha' ha (hax'.trans hax.symm)
    have E2 : b' = b := face_injective v hc s hb' hb (hbg'.trans hbg.symm)
    subst a'
    subst b'
    obtain ⟨f, hf, hfs⟩ := s.property.2
    have H (i : ι) (hi : i ∈ s.val) : 0 < (a + t • b) i := (ht i).mpr (hp i hi)
    have hn : Nonneg (a + t • b) := fun i => if hi : i ∈ s.val then (H i hi).le
      else (show (a + t • b) i = 0 from hs i hi).ge
    have heq : Supp (a + t • b) = s.val := Finset.Subset.antisymm
      ((mem_supported _ _).mp hs) (fun i hi => by simpa [Supp] using (H i hi).ne')
    exact ⟨a + t • b, optimal_of_supported v hf hn (hfs.symm ▸ hs), heq, he⟩

theorem half_partition [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (grade : E →ₗ[ℝ] ℝ) (hg : ∀ i, grade (v i) = 1)
    {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c) {g x : E} (hd : Generic v g)
    (hx : x ∈ LinearMap.range (Comb v)) (h : ∀ᶠ t : ℝ in RightZero, Cone v (x + t • g)) :
    ∃! s : Faces v c, Half v s g x := by
  classical
  have havoid : ∀ᶠ t : ℝ in RightZero, ∀ s : Finset ι,
      FaceSpan v s ≠ LinearMap.range (Comb v) → x + t • g ∉ FaceSpan v s := by
    rw [Filter.eventually_all]
    intro s
    by_cases hn : FaceSpan v s = LinearMap.range (Comb v)
    · simp [hn]
    · exact (eventually_avoid _ (fun h => hn (hd.2 s h))).mono fun _ ht _ => ht
  have hv := Filter.eventually_all.mpr (fun s : Faces v c => half_iff_eventual v hc s hd.1 hx)
  obtain ⟨t, ha, ht, hv⟩ := (h.and (havoid.and hv)).exists
  obtain ⟨a, ha', he⟩ := exists_optimal v grade hg c ha
  have E : FaceSpan v (Supp a) = LinearMap.range (Comb v) := by
    by_contra hn
    exact ht _ hn ((mem_faceSpan v _ _).mpr ⟨a, (mem_supported _ _).mpr le_rfl, he⟩)
  let s : Faces v c := ⟨Supp a, E, a, ha', rfl⟩
  refine ⟨s, (hv s).mp ⟨a, ha', rfl, he⟩, fun s' hs' => ?_⟩
  obtain ⟨b, hb, hb', hb''⟩ := (hv s').mpr hs'
  have := optimal_unique v hc hb ha' (hb''.trans he.symm)
  exact Subtype.ext (hb'.symm.trans (congrArg Supp this))

def Inner (g x : E) : Prop := ∃ t : ℝ, 0 < t ∧ Cone v (x - t • g)

theorem inner_add {g x y : E} (hx : Inner v g x) (hy : Cone v y) :
    Inner v g (x+y) := by
  obtain ⟨t, ht, h⟩ := hx
  refine ⟨t, ht, ?_⟩
  convert cone_add v h hy using 1
  abel

theorem inner_subset {g x : E} (hg : Cone v g) (hx : Inner v g x) : Cone v x := by
  obtain ⟨t, ht, h⟩ := hx
  simpa using cone_add v h (cone_smul v ht.le hg)

theorem half_cone {c : (ι → ℝ) →ₗ[ℝ] ℝ} {s : Faces v c} {g x : E}
    (h : Half v s g x) : Cone v x := by
  obtain ⟨a, ha, b, hb, he, hg, hp⟩ := h
  exact ⟨a, fun i => by
    by_cases hi : i ∈ s.val
    · exact (hp i hi).elim le_of_lt (fun h => h.1.ge)
    · exact (ha i hi).ge, he⟩

theorem cone_partition [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (grade : E →ₗ[ℝ] ℝ) (hg : ∀ i, grade (v i) = 1)
    {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c) {g x : E} (hd : Generic v g)
    (hgc : Cone v g) (hx : Cone v x) : ∃! s : Faces v c, Half v s g x := by
  have hx' := hx
  obtain ⟨a, _, ha⟩ := hx'
  exact half_partition v grade hg hc hd ⟨a, ha⟩
    (eventually_pos.mono fun t ht => cone_add v hx (cone_smul v ht.le hgc))

theorem inner_partition [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (grade : E →ₗ[ℝ] ℝ) (hg : ∀ i, grade (v i) = 1)
    {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c) {g x : E} (hd : Generic v g)
    (hgc : Cone v g) (hx : Inner v g x) : ∃! s : Faces v c, Half v s (-g) x := by
  obtain ⟨a, _, ha⟩ := inner_subset v hgc hx
  apply half_partition v grade hg hc (generic_neg v hd) ⟨a, ha⟩
  obtain ⟨u, hu, hx'⟩ := hx
  have ht0 : ∀ᶠ t : ℝ in 𝓝 0, t < u := Iio_mem_nhds hu
  filter_upwards [ht0.filter_mono (show RightZero ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)]
    with t ht
  convert cone_add v hx' (cone_smul v (sub_nonneg.mpr ht.le) hgc) using 1
  module

theorem half_inner {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c)
    {s : Faces v c} {g x : E} (h : Half v s (-g) x) : Inner v g x := by
  have h' := h
  obtain ⟨a, _, b, _, ha, hb, _⟩ := h'
  have hev := half_iff_eventual v hc s ⟨b, hb⟩ ⟨a, ha⟩
  obtain ⟨t, ht, ht'⟩ := (eventually_pos.and hev).exists
  obtain ⟨f, hf, _, hfx⟩ := ht'.mpr h
  exact ⟨t, ht, f, hf.1, by simpa [sub_eq_add_neg] using hfx⟩

def DirectionCoeffs {c : (ι → ℝ) →ₗ[ℝ] ℝ} (s : Faces v c) {g : E} (hg : Generic v g) :
    {a : ι → ℝ // a ∈ Supported s.val ∧ Comb v a = g} := by
  have h : g ∈ FaceSpan v s.val := s.property.1.symm ▸ hg.1
  exact ⟨Classical.choose ((mem_faceSpan v s.val g).mp h),
    Classical.choose_spec ((mem_faceSpan v s.val g).mp h)⟩

theorem direction_ne_zero {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c)
    (s : Faces v c) {g : E} (hg : Generic v g) {i : ι} (hi : i ∈ s.val) :
    (DirectionCoeffs v s hg).val i ≠ 0 := by
  classical
  intro hi0
  let a := DirectionCoeffs v s hg
  have ha : a.val ∈ Supported (s.val.erase i) := by
    intro j hj
    by_cases he : j = i
    · simpa [he] using hi0
    · exact a.property.1 j (fun h => hj (Finset.mem_erase.mpr ⟨he,h⟩))
  have hs := hg.2 (s.val.erase i) ((mem_faceSpan v _ _).mpr ⟨_, ha, a.property.2⟩)
  let e : ι → ℝ := Pi.single i 1
  obtain ⟨b, hb, he⟩ := (mem_faceSpan v _ (Comb v e)).mp
    (hs.symm ▸ (show Comb v e ∈ LinearMap.range (Comb v) from ⟨e, rfl⟩))
  have hb' : b ∈ Supported s.val := fun j hj => hb j (fun hm => hj (Finset.mem_of_mem_erase hm))
  have he' : e ∈ Supported s.val := fun j hj => Pi.single_eq_of_ne (show j ≠ i from fun he => hj (he.symm ▸ hi)) 1
  have heq := congrFun (face_injective v hc s hb' he' he) i
  have hb0 := hb i (Finset.notMem_erase i s.val)
  simp [e, hb0] at heq

def Extend (s : Finset ι) : (s → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun a i := if hi : i ∈ s then a ⟨i,hi⟩ else 0
  map_add' a b := by ext i; by_cases hi : i ∈ s <;> simp [hi]
  map_smul' t a := by ext i; by_cases hi : i ∈ s <;> simp [hi]

omit [Fintype ι] in
theorem extend_mem (s : Finset ι) (a : s → ℝ) : Extend s a ∈ Supported s :=
  fun i hi => by change (if h : i ∈ s then a ⟨i,h⟩ else 0) = 0; simp [hi]

omit [Fintype ι] in
@[simp] theorem extend_at (s : Finset ι) (a : s → ℝ) (i : s) : Extend s a i = a i := by
  change (if h : i.val ∈ s then a ⟨i.val,h⟩ else 0) = a i
  simp [i.property]

theorem extend_restrict {s : Finset ι} {a : ι → ℝ} (ha : a ∈ Supported s) :
    Extend s (fun i : s => a i) = a := by
  ext i
  by_cases hi : i ∈ s
  · exact extend_at s _ ⟨i,hi⟩
  · change (if h : i ∈ s then a i else 0) = a i
    simp [hi, ha i hi]

theorem card_face {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : GoodCost v c) (s : Faces v c) :
    Fintype.card s.val = Module.finrank ℝ (LinearMap.range (Comb v)) := by
  let f : (s.val → ℝ) →ₗ[ℝ] LinearMap.range (Comb v) :=
    ((Comb v).comp (Extend s.val)).codRestrict _ (fun a => ⟨_, rfl⟩)
  have hfi : Function.Injective f := by
    intro a b he
    have H := face_injective v hc s (extend_mem _ a) (extend_mem _ b) (congrArg Subtype.val he)
    ext i
    simpa using congrFun H i.val
  have hfs : Function.Surjective f := by
    intro ⟨x, hx⟩
    obtain ⟨a, ha, he⟩ := (mem_faceSpan v s.val x).mp (s.property.1.symm ▸ hx)
    exact ⟨fun i => a i, Subtype.ext (by change Comb v (Extend s.val _) = x; rw [extend_restrict ha, he])⟩
  simpa using (LinearEquiv.ofBijective f ⟨hfi,hfs⟩).finrank_eq

end
end OMA.BruhatEhrhart

end

/-! Bounding one coordinate removes a translate of the original region by a
basis ray. Bounding all the coordinates therefore multiplies the generating
function by one factor of \(1-t\) per ray. Reflection in the unit box
interchanges the two choices of half-open endpoints. -/

section

open Set
open scoped BigOperators

namespace OMA.BruhatEhrhart
noncomputable section

abbrev X : PowerSeries ℤ := PowerSeries.X

def series {A : Type*} (S : ℕ → Set A) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (S n).ncard

@[simp] theorem coeff_series {A : Type*} (S : ℕ → Set A) (n : ℕ) :
    PowerSeries.coeff n (series S) = ((S n).ncard : ℤ) := PowerSeries.coeff_mk _ _

section coordinates
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (L : AddSubgroup (I → ℝ)) (strict : I → Prop)

def Region (s : Finset I) (m : ℕ) : Set (I → ℝ) :=
  {a | a ∈ L ∧ (∑ i, a i) = m ∧
    (∀ i, 0 ≤ a i ∧ (strict i → 0 < a i)) ∧
    (∀ i ∈ s, a i ≤ 1 ∧ (¬ strict i → a i < 1))}

variable (hL : ∀ i : I, Pi.single i 1 ∈ L)
variable (hfin : ∀ m : ℕ, {a : I → ℝ | a ∈ L ∧ (∑ i, a i) = m ∧ ∀ i, 0 ≤ a i}.Finite)

include hfin in
omit [DecidableEq I] in
theorem region_finite (s : Finset I) (m : ℕ) : (Region L strict s m).Finite :=
  (hfin m).subset fun _ h => ⟨h.1, h.2.1, fun i => (h.2.2.1 i).1⟩

include hL hfin in
theorem region_insert {s : Finset I} {i : I} (hi : i ∉ s) :
    series (Region L strict (insert i s)) = series (Region L strict s) * (1-X) := by
  classical
  have sub (n : ℕ) : Region L strict (insert i s) n ⊆ Region L strict s n :=
    fun a h => ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (Finset.mem_insert_of_mem hj)⟩
  let e : I → ℝ := Pi.single i 1
  have he : e ∈ L := hL i
  have hes : ∑ j, e j = 1 := by simp [e]
  have hei : e i = 1 := by simp [e]
  have heo {j : I} (hj : j ≠ i) : e j = 0 := by simp [e, Pi.single_eq_of_ne hj]
  have dim (a : I → ℝ) (n : ℕ) (ha : a ∈ Region L strict s n) :
      a ∉ Region L strict (insert i s) n ↔ ¬ (a i ≤ 1 ∧ (¬ strict i → a i < 1)) := by
    constructor
    · intro hn hp
      apply hn
      refine ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp
      · exact ha.2.2.2 j hj
    · exact fun hn hp => hn (hp.2.2.2 i (Finset.mem_insert_self i s))
  have translate (a : I → ℝ) (n : ℕ) :
      a ∈ Region L strict s n ↔
      a + e ∈ Region L strict s (n+1) \ Region L strict (insert i s) (n+1) := by
    constructor
    · intro ha
      have ha' : a + e ∈ Region L strict s (n+1) := by
        refine ⟨L.add_mem ha.1 he, ?_, ?_, ?_⟩
        · simp only [Pi.add_apply, Finset.sum_add_distrib, ha.2.1, hes, Nat.cast_add, Nat.cast_one]
        · intro j
          by_cases hj : j = i
          · subst j
            change 0 ≤ a i + e i ∧ (strict i → 0 < a i + e i)
            rw [hei]
            have := (ha.2.2.1 i).1
            constructor <;> (try intro) <;> linarith
          · simpa only [Pi.add_apply, heo hj, add_zero] using ha.2.2.1 j
        · intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simpa only [Pi.add_apply, heo hji, add_zero] using ha.2.2.2 j hj
      refine ⟨ha', (dim _ _ ha').mpr ?_⟩
      change ¬ (a i + e i ≤ 1 ∧ (¬ strict i → a i + e i < 1))
      rw [hei]
      by_cases h : strict i
      · have := (ha.2.2.1 i).2 h
        rintro ⟨h', _⟩
        linarith
      · have := (ha.2.2.1 i).1
        rintro ⟨_, h'⟩
        have := h' h
        linarith
    · rintro ⟨ha, han⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using L.sub_mem ha.1 he
      · have hs := ha.2.1
        simp only [Pi.add_apply, Finset.sum_add_distrib, hes, Nat.cast_add, Nat.cast_one] at hs
        linarith
      · intro j
        by_cases hj : j = i
        · subst j
          have nh := (dim _ _ ha).mp han
          change ¬ (a i + e i ≤ 1 ∧ (¬ strict i → a i + e i < 1)) at nh
          rw [hei] at nh
          by_cases h : strict i
          · have hn : 0 < a i := by
              by_contra! hle
              exact nh ⟨by linarith, fun h' => (h' h).elim⟩
            exact ⟨hn.le, fun _ => hn⟩
          · refine ⟨?_, fun h' => (h h').elim⟩
            by_contra! hlt
            exact nh ⟨by linarith, fun _ => by linarith⟩
        · simpa only [Pi.add_apply, heo hj, add_zero] using ha.2.2.1 j
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simpa only [Pi.add_apply, heo hji, add_zero] using ha.2.2.2 j hj
  have hcard (n : ℕ) : (Region L strict s n).ncard =
      (Region L strict s (n+1) \ Region L strict (insert i s) (n+1)).ncard :=
    Set.ncard_congr (fun a _ => a + e) (fun _ ha => (translate _ _).mp ha)
      (fun a b _ _ h => add_right_cancel h)
      (fun b hb => ⟨b-e, (translate (b-e) n).mpr (by simpa using hb), sub_add_cancel _ _⟩)
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_series, coeff_series]
  cases n with
  | zero =>
    have H : PowerSeries.coeff 0 (series (Region L strict s) * X) = 0 := by
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [H, sub_zero, Nat.cast_inj]
    congr 1
    apply Subset.antisymm (sub 0)
    intro a ha
    refine ⟨ha.1, ha.2.1, ha.2.2.1, fun j _ => ?_⟩
    have H := Finset.single_le_sum (fun k _ => (ha.2.2.1 k).1) (Finset.mem_univ j)
    have hsum : (∑ k, a k) = (0 : ℝ) := by simpa using ha.2.1
    rw [hsum] at H
    exact ⟨by linarith, fun _ => by linarith⟩
  | succ n =>
    have H := Set.ncard_sdiff_add_ncard_of_subset (sub (n+1)) (region_finite L strict hfin s (n+1))
    rw [← hcard n] at H
    rw [← pow_one X, PowerSeries.coeff_mul_X_pow]
    rw [coeff_series]
    exact_mod_cast (show ((Region L strict (insert i s) (n+1)).ncard : ℤ) =
      (Region L strict s (n+1)).ncard - (Region L strict s n).ncard by omega)

include hL hfin in
theorem region_bounded (s : Finset I) :
    series (Region L strict s) = series (Region L strict ∅) * (1-X)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [region_insert L strict hL hfin hi, ih, Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]

omit [DecidableEq I] in
theorem region_bound {m : ℕ} (h : (Region L strict Finset.univ m).Nonempty) :
    m ≤ Fintype.card I := by
  obtain ⟨a, ha⟩ := h
  have hb : (∑ i, a i) ≤ ∑ _ : I, (1 : ℝ) :=
    Finset.sum_le_sum fun i hi => (ha.2.2.2 i hi).1
  rwa [ha.2.1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.cast_le] at hb

include hL in
theorem box_reflect (m : ℕ) (hm : m ≤ Fintype.card I) :
    (Region L strict Finset.univ m).ncard =
      (Region L (fun i => ¬strict i) Finset.univ (Fintype.card I - m)).ncard := by
  classical
  let e : I → ℝ := fun _ => 1
  have he' : (∑ i, Pi.single i (1 : ℝ)) = e := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have he : e ∈ L := he' ▸ L.sum_mem (fun i _ => hL i)
  have heinv (a : I → ℝ) : e - (e - a) = a := by abel
  have refl {s : I → Prop} {n : ℕ} (hn : n ≤ Fintype.card I) {a : I → ℝ}
      (ha : a ∈ Region L s Finset.univ n) :
      e-a ∈ Region L (fun i => ¬s i) Finset.univ (Fintype.card I-n) := by
    refine ⟨L.sub_mem he ha.1, ?_, ?_, ?_⟩
    · simp [Pi.sub_apply, Finset.sum_sub_distrib, e, ha.2.1, Nat.cast_sub hn]
    · intro i
      have hb := ha.2.2.2 i (Finset.mem_univ i)
      change 0 ≤ 1 - a i ∧ (¬ s i → 0 < 1 - a i)
      exact ⟨sub_nonneg.mpr hb.1, fun hp => sub_pos.mpr (hb.2 hp)⟩
    · intro i _
      have hb := ha.2.2.1 i
      change 1 - a i ≤ 1 ∧ (¬ ¬ s i → 1 - a i < 1)
      exact ⟨sub_le_self _ hb.1, fun hp => sub_lt_self _ (hb.2 (not_not.mp hp))⟩
  refine Set.ncard_congr (fun a _ => e-a) (fun _ ha => refl hm ha) (fun a b _ _ h => by calc
      a = e - (e - a) := (heinv a).symm
      _ = e - (e - b) := congrArg (e - ·) h
      _ = b := heinv b) ?_
  intro a ha
  have h := refl (Nat.sub_le (Fintype.card I) m) ha
  rw [Nat.sub_sub_self hm] at h
  exact ⟨e-a, by simpa only [not_not] using h, heinv a⟩

end coordinates
end
end OMA.BruhatEhrhart

end

/-! The integer points at height \(m\) of the homogenized cone are the lattice
points of the \(m\)-th dilation of the polytope. -/

section

open Set
open scoped BigOperators Pointwise

namespace OMA.BruhatEhrhart
noncomputable section

open OMA.S_mo_463238 (realPoint ehrhartSeries)

abbrev E (d : ℕ) := ℝ × (Fin d → ℝ)
abbrev Z (d : ℕ) := ℤ × (Fin d → ℤ)

def castZ (d : ℕ) : Z d →+ E d where
  toFun x := ((x.1 : ℝ), realPoint x.2)
  map_zero' := by ext <;> simp [realPoint]
  map_add' x y := by ext <;> simp [realPoint]

theorem castZ_injective (d : ℕ) : Function.Injective (castZ d) := by
  intro x y he
  apply Prod.ext
  · have H := congrArg Prod.fst he
    change (x.1 : ℝ) = y.1 at H
    exact_mod_cast H
  · funext i
    have H := congrFun (congrArg Prod.snd he) i
    change (x.2 i : ℝ) = y.2 i at H
    exact_mod_cast H

section cone
variable {d : ℕ} (V : Finset (Fin d → ℤ))

abbrev ray (i : V) : E d := (1, realPoint i.val)
abbrev grade : E d →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (Fin d → ℝ)

theorem comb_ray (a : V → ℝ) :
    Comb (ray V) a = (∑ i, a i, ∑ i : V, a i • realPoint i.val) := by
  rw [Fintype.linearCombination_apply]
  apply Prod.ext
  · change (AddMonoidHom.fst ℝ (Fin d → ℝ)) (∑ i, a i • ray V i) = _
    rw [map_sum]
    simp [ray]
  · change (AddMonoidHom.snd ℝ (Fin d → ℝ)) (∑ i, a i • ray V i) = _
    rw [map_sum]
    rfl

theorem cone_dilate (hne : V.Nonempty) (m : ℕ) (z : Fin d → ℤ) :
    Cone (ray V) (castZ d ((m : ℤ), z)) ↔
      realPoint z ∈ (m : ℝ) • convexHull ℝ (realPoint '' (V : Set (Fin d → ℤ))) := by
  classical
  have hj : Function.Injective (realPoint (d := d)) := by
    intro x y he
    funext j
    have H := congrFun he j
    change (x j : ℝ) = y j at H
    exact_mod_cast H
  let T := V.map ⟨realPoint, hj⟩
  have hT : (T : Set (Fin d → ℝ)) = realPoint '' (V : Set (Fin d → ℤ)) := Finset.coe_map _ _
  have sT (a : (Fin d → ℝ) → ℝ) :
      ∑ i ∈ T, a i = ∑ i : V, a (realPoint i.val) := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach V _).symm
  have sTc (a : (Fin d → ℝ) → ℝ) :
      ∑ i ∈ T, a i • i = ∑ i : V, a (realPoint i.val) • realPoint i.val := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach V _).symm
  have hmem (x : Fin d → ℝ) : x ∈ convexHull ℝ (realPoint '' (V : Set (Fin d → ℤ))) ↔
      ∃ a : V → ℝ, Nonneg a ∧ ∑ i, a i = 1 ∧ ∑ i : V, a i • realPoint i.val = x := by
    rw [← hT, Finset.mem_convexHull']
    constructor
    · rintro ⟨a, ha, hs, hx⟩
      exact ⟨fun i => a (realPoint i.val), fun i => ha _ (Finset.mem_map.mpr ⟨_,i.property,rfl⟩),
        (sT a).symm.trans hs, (sTc a).symm.trans hx⟩
    · rintro ⟨a, ha, hs, hx⟩
      let f : V → Fin d → ℝ := fun i => realPoint i.val
      have hf : Function.Injective f := fun _ _ he => Subtype.ext (hj he)
      let b := Function.extend f a (fun _ => 0)
      have hb (i : V) : b (realPoint i.val) = a i := hf.extend_apply _ _ _
      refine ⟨b, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
        change 0 ≤ b (realPoint i)
        rw [hb ⟨i,hi⟩]
        exact ha ⟨i,hi⟩
      · simpa only [sT, hb] using hs
      · simpa only [sTc, hb] using hx
  have hcast : castZ d ((m : ℤ), z) = ((m : ℝ), realPoint z) := by simp [castZ]
  rw [hcast]
  constructor
  · rintro ⟨a, ha, he⟩
    rw [comb_ray] at he
    have hs := congrArg Prod.fst he
    have hz := congrArg Prod.snd he
    change (∑ i : V, a i • realPoint i.val) = realPoint z at hz
    by_cases hm : m = 0
    · obtain ⟨i, hi⟩ := hne
      refine ⟨realPoint i, subset_convexHull ℝ _ ⟨i,hi,rfl⟩, ?_⟩
      have ha0 (j : V) : a j = 0 := by
        have hle := Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ j)
        have hsum : ∑ k, a k = 0 := by simpa [hm] using hs
        exact le_antisymm (hsum ▸ hle) (ha j)
      simpa [hm, ha0] using hz
    · have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      let b : V → ℝ := (m : ℝ)⁻¹ • a
      refine ⟨∑ i : V, b i • realPoint i.val, hmem _ |>.mpr ⟨b, ?_, ?_, rfl⟩, ?_⟩
      · intro i
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (ha i)
      · change ∑ i, (m : ℝ)⁻¹ * a i = 1
        rw [← Finset.mul_sum]
        exact (congrArg ((m : ℝ)⁻¹ * ·) hs).trans (inv_mul_cancel₀ hmr)
      · change (m : ℝ) • (∑ i : V, b i • realPoint i.val) = realPoint z
        rw [Finset.smul_sum]
        rw [← hz]
        change (∑ i : V, (m : ℝ) • (b i • realPoint i.val)) = ∑ i : V, a i • realPoint i.val
        apply Finset.sum_congr rfl
        intro i _
        change (m : ℝ) • (((m : ℝ)⁻¹ • a i) • realPoint i.val) = a i • realPoint i.val
        rw [smul_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hm), one_mul]
  · rintro ⟨p, hp, he⟩
    obtain ⟨a, ha, hs, hit⟩ := (hmem _).mp hp
    refine ⟨(m : ℝ) • a, fun i => mul_nonneg (Nat.cast_nonneg _) (ha i), ?_⟩
    rw [comb_ray]
    apply Prod.ext
    · change ∑ i : V, (m : ℝ) * a i = (m : ℝ)
      rw [← Finset.mul_sum, hs, mul_one]
    · change ∑ i : V, ((m : ℝ) • a i) • realPoint i.val = realPoint z
      change (m : ℝ) • p = realPoint z at he
      rw [← hit, Finset.smul_sum] at he
      simpa only [smul_smul, smul_eq_mul] using he

def level (P : E d → Prop) (n : ℕ) : Set (Fin d → ℤ) :=
  {z | P (castZ d ((n : ℤ), z))}

theorem finite_cone_level (n : ℕ) : (level (Cone (ray V)) n).Finite := by
  classical
  let M : ℤ := ∑ i : V, ∑ j : Fin d, |i.val j|
  let T : Set (Fin d → ℤ) := {z | ∀ j, z j ∈ Set.Icc (-(n : ℤ)*M) ((n : ℤ)*M)}
  have hT : T.Finite := Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply hT.subset
  rintro z ⟨a, ha, he⟩ j
  have hsum := congrArg (grade (d := d)) he
  rw [grade_comb _ _ (fun _ => rfl)] at hsum
  change (∑ i, a i) = (n : ℝ) at hsum
  have he' := he
  rw [comb_ray] at he'
  have hj := congrFun (congrArg Prod.snd he') j
  have hz : (∑ i : V, a i * (i.val j : ℝ)) = (z j : ℝ) := by
    simpa [castZ, realPoint, Finset.sum_apply] using hj
  have hab (i : V) : |i.val j| ≤ M := by
    apply (Finset.single_le_sum (fun k _ => abs_nonneg (i.val k)) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg (k.val l))
      (Finset.mem_univ i)
  have hz' : |(z j : ℝ)| ≤ (n : ℝ) * (M : ℝ) := by
    rw [← hz, ← hsum, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (ha i)]
    apply mul_le_mul_of_nonneg_left _ (ha i)
    exact_mod_cast hab i
  have hz'' : |z j| ≤ (n : ℤ) * M := by exact_mod_cast hz'
  simpa only [Set.mem_Icc, neg_mul] using abs_le.mp hz''

theorem series_cone (hne : V.Nonempty) :
    series (level (Cone (ray V))) =
      ehrhartSeries (convexHull ℝ (realPoint '' (V : Set (Fin d → ℤ)))) := by
  ext n
  rw [coeff_series, ehrhartSeries, PowerSeries.coeff_mk]
  congr 2
  exact Set.ext fun z => cone_dilate V hne n z

end cone
end
end OMA.BruhatEhrhart

end

section

open Set
open scoped BigOperators

namespace OMA.BruhatEhrhart
noncomputable section

variable {d : ℕ} (V : Finset (Fin d → ℤ))
variable {c : (V → ℝ) →ₗ[ℝ] ℝ}

abbrev Rk := Module.finrank ℝ (LinearMap.range (Comb (ray V)))

abbrev Face := Faces (ray V) c

abbrev Form (s : Face V (c := c)) := (Comb (ray V)).comp (Extend s.val)

abbrev Lat (s : Face V (c := c)) := (castZ d).range.comap (Form V s).toAddMonoidHom

def Strict (s : Face V (c := c)) {g : E d} (hg : Generic (ray V) g) (i : s.val) : Prop :=
  (DirectionCoeffs (ray V) s hg).val i < 0

theorem form_grade (s : Face V (c := c)) (a : s.val → ℝ) :
    (Form V s a).1 = ∑ i, a i := by
  change grade (Comb (ray V) (Extend s.val a)) = _
  rw [grade_comb _ _ (fun _ => rfl)]
  classical
  calc
    ∑ i : V, Extend s.val a i = ∑ i ∈ s.val, Extend s.val a i := by
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => extend_mem s.val a i hi).symm
    _ = ∑ i : s.val, a i := by
      rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun i _ => extend_at _ _ i

theorem form_injective (hc : GoodCost (ray V) c) (s : Face V (c := c)) :
    Function.Injective (Form V s) := by
  intro a b h
  have H := face_injective (ray V) hc s (extend_mem _ a) (extend_mem _ b) h
  funext i
  simpa using congrFun H i.val

theorem lat_basis (s : Face V (c := c)) (i : s.val) :
    Pi.single i 1 ∈ Lat V s := by
  classical
  change ∃ z, castZ d z = Form V s (Pi.single i 1)
  refine ⟨(1, i.val.val), ?_⟩
  have H : Extend s.val (Pi.single i (1 : ℝ)) = Pi.single i.val 1 := by
    funext j
    by_cases hj : j = i.val
    · subst j
      simp only [extend_at, Pi.single_eq_same]
    · have hJ : ∀ hj' : j ∈ s.val, (⟨j,hj'⟩ : s.val) ≠ i := fun _ h => hj (congrArg Subtype.val h)
      change (if hj' : j ∈ s.val then (Pi.single i 1 : s.val → ℝ) ⟨j,hj'⟩ else 0) =
        (Pi.single i.val 1 : V → ℝ) j
      rw [Pi.single_eq_of_ne hj]
      split
      · rename_i h
        exact Pi.single_eq_of_ne (M := fun _ : s.val => ℝ) (hJ h) 1
      · rfl
  change castZ d (1, i.val.val) = Comb (ray V) (Extend s.val _)
  rw [H, Fintype.linearCombination_apply_single, one_smul]
  simp [ray, castZ]

theorem strict_neg (hc : GoodCost (ray V) c) (s : Face V (c := c))
    {g : E d} (hg : Generic (ray V) g) :
    Strict V s (generic_neg (ray V) hg) = fun i => ¬ Strict V s hg i := by
  let b := DirectionCoeffs (ray V) s hg
  let a := DirectionCoeffs (ray V) s (generic_neg (ray V) hg)
  have he : a.val = -b.val := face_injective (ray V) hc s a.property.1
    ((Supported s.val).neg_mem b.property.1) (by simp [a.property.2, b.property.2])
  funext i
  apply propext
  change a.val i < 0 ↔ ¬ (b.val i < 0)
  rw [he, Pi.neg_apply, neg_lt_zero, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm (direction_ne_zero _ hc s hg i.property))⟩

theorem half_form (hc : GoodCost (ray V) c) (s : Face V (c := c))
    {g x : E d} (hg : Generic (ray V) g) :
    Half (ray V) s g x ↔ ∃ a : s.val → ℝ, Form V s a = x ∧
      ∀ i, 0 ≤ a i ∧ (Strict V s hg i → 0 < a i) := by
  let b := DirectionCoeffs (ray V) s hg
  constructor
  · rintro ⟨a, ha, b', hb', he, he', h⟩
    have H := face_injective (ray V) hc s hb' b.property.1 (he'.trans b.property.2.symm)
    refine ⟨fun i => a i.val, ?_, ?_⟩
    · change Comb (ray V) (Extend s.val _) = x
      rw [extend_restrict ha, he]
    · intro i
      have hh := h i.val i.property
      rw [H] at hh
      rcases hh with hp | ⟨ha', hb''⟩
      · exact ⟨hp.le, fun _ => hp⟩
      · exact ⟨ha'.ge, fun h' => (not_lt_of_gt hb'' h').elim⟩
  · rintro ⟨a, he, h⟩
    refine ⟨Extend s.val a, extend_mem _ _, b.val, b.property.1, he, b.property.2, ?_⟩
    intro i hi
    rw [show Extend s.val a i = a ⟨i,hi⟩ from extend_at _ _ ⟨i,hi⟩]
    rcases (h ⟨i,hi⟩).1.lt_or_eq with hp | h0
    · exact Or.inl hp
    · refine Or.inr ⟨h0.symm, ?_⟩
      have hb : ¬ b.val i < 0 := fun h' => by
        have hp := (h ⟨i,hi⟩).2 h'
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm (direction_ne_zero _ hc s hg hi))

theorem lattice_lift (s : Face V (c := c)) {a : s.val → ℝ} (ha : a ∈ Lat V s)
    {n : ℕ} (hs : ∑ i, a i = n) :
    ∃ z : Fin d → ℤ, Form V s a = castZ d ((n : ℤ), z) := by
  obtain ⟨⟨k,z⟩, he⟩ : ∃ z : Z d, castZ d z = Form V s a := ha
  have h := congrArg Prod.fst he
  rw [form_grade, hs] at h
  have hk : k = (n : ℤ) := by
    change (k : ℝ) = (n : ℝ) at h
    exact_mod_cast h
  exact ⟨z, hk ▸ he.symm⟩

theorem coord_finite (hc : GoodCost (ray V) c) (s : Face V (c := c)) (n : ℕ) :
    {a : s.val → ℝ | a ∈ Lat V s ∧ (∑ i, a i) = n ∧ ∀ i, 0 ≤ a i}.Finite := by
  classical
  let T : Set (s.val → ℝ) := {a | a ∈ Lat V s ∧ (∑ i, a i) = n ∧ ∀ i, 0 ≤ a i}
  have ex (a : T) : ∃ z ∈ level (Cone (ray V)) n, Form V s a.val = castZ d ((n : ℤ), z) := by
    obtain ⟨z,hz⟩ := lattice_lift V s a.property.1 a.property.2.1
    refine ⟨z, ⟨Extend s.val a, ?_, hz⟩, hz⟩
    intro i
    by_cases hi : i ∈ s.val
    · exact (extend_at _ _ ⟨i,hi⟩).symm ▸ a.property.2.2 ⟨i,hi⟩
    · exact (extend_mem _ a.val i hi).ge
  let f (a : T) : level (Cone (ray V)) n := ⟨(ex a).choose, (ex a).choose_spec.1⟩
  let : Finite (level (Cone (ray V)) n) := (finite_cone_level V n).to_subtype
  have hf : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    apply form_injective V hc s
    exact (ex a).choose_spec.2.trans ((congrArg (fun z : level (Cone (ray V)) n =>
      castZ d ((n : ℤ), z.val)) eq).trans (ex b).choose_spec.2.symm)
  exact Finite.of_injective f hf

theorem region_card_eq (hc : GoodCost (ray V) c) (s : Face V (c := c))
    {g : E d} (hg : Generic (ray V) g) (n : ℕ) :
    (Region (Lat V s) (Strict V s hg) ∅ n).ncard = (level (Half (ray V) s g) n).ncard := by
  classical
  let T := Region (Lat V s) (Strict V s hg) ∅ n
  have ex (a : T) : ∃ z ∈ level (Half (ray V) s g) n,
      Form V s a.val = castZ d ((n : ℤ), z) := by
    obtain ⟨z, hz⟩ := lattice_lift V s a.property.1 a.property.2.1
    exact ⟨z, (half_form V hc s hg).mpr ⟨a.val, hz, a.property.2.2.1⟩, hz⟩
  refine Set.ncard_congr (fun a ha => (ex ⟨a,ha⟩).choose)
    (fun a ha => (ex ⟨a,ha⟩).choose_spec.1) ?_ ?_
  · intro a b ha hb he
    apply form_injective V hc s
    rw [(ex ⟨a,ha⟩).choose_spec.2, (ex ⟨b,hb⟩).choose_spec.2, he]
  · intro z hz
    obtain ⟨a, he, ha⟩ := (half_form V hc s hg).mp hz
    have hsum : ∑ i, a i = n := by
      rw [← form_grade V s, he]
      exact Int.cast_natCast n
    have ht : a ∈ T := ⟨⟨_, he.symm⟩, hsum, ha, by simp⟩
    refine ⟨a,ht,?_⟩
    have heq := castZ_injective d ((ex ⟨a,ht⟩).choose_spec.2.symm.trans he)
    exact congrArg Prod.snd heq

theorem partition_ncard {A I : Type*} [Fintype I] (S : Set A) (B : I → Set A)
    (hS : S.Finite) (hsub : ∀ i, B i ⊆ S) (h : ∀ a ∈ S, ∃! i, a ∈ B i) :
    S.ncard = ∑ i, (B i).ncard := by
  classical
  have := hS.fintype
  let (i : I) : Fintype (B i) := (hS.subset (hsub i)).fintype
  let f : (Σ i, B i) → S := fun p => ⟨p.2.val, hsub p.1 p.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro ⟨i,a⟩ ⟨j,b⟩ he
      have hab : a.val = b.val := congrArg Subtype.val he
      have hi : i = j := (h a.val (hsub i a.property)).unique a.property (hab ▸ b.property)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hab)
    · intro a
      obtain ⟨i, hi, _⟩ := h a.val a.property
      exact ⟨⟨i, a.val, hi⟩, rfl⟩
  have H := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [Fintype.card_sigma, Set.fintypeCard_eq_ncard] using H.symm

def Box (s : Face V (c := c)) {g : E d} (hg : Generic (ray V) g) :=
  series (Region (Lat V s) (Strict V s hg) Finset.univ)

theorem half_numerator (hc : GoodCost (ray V) c) (s : Face V (c := c))
    {g : E d} (hg : Generic (ray V) g) :
    series (level (Half (ray V) s g)) * (1-X)^Rk V = Box V s hg := by
  classical
  have hs : series (level (Half (ray V) s g)) = series (Region (Lat V s) (Strict V s hg) ∅) := by
    ext n
    simp only [coeff_series, region_card_eq V hc s hg n]
  have hcard : Fintype.card s.val = Rk V := card_face _ hc s
  rw [hs, ← hcard, ← Finset.card_univ]
  exact (region_bounded _ _ (lat_basis V s) (coord_finite V hc s) _).symm

end
end OMA.BruhatEhrhart

end

/-! The reflected boxes pair numerator coefficients at heights \(n\) and
\(r-n\). The sum of an interior point and a point of the closed cone stays
in the interior. -/

section

open Set
open scoped BigOperators

namespace OMA.BruhatEhrhart
noncomputable section

variable {d : ℕ} (V : Finset (Fin d → ℤ))
variable {c : (V → ℝ) →ₗ[ℝ] ℝ}
variable {g : E d} (hd : Generic (ray V) g)

theorem series_partition {P : E d → Prop} (hq : ∀ x, P x → Cone (ray V) x)
    (hs : ∀ s : Face V (c := c), ∀ x, Half (ray V) s g x → P x)
    (hp : ∀ x, P x → ∃! s : Face V (c := c), Half (ray V) s g x)
    (hc : GoodCost (ray V) c) :
    let := Fintype.ofFinite (Face V (c := c))
    series (level P) * (1 - X)^Rk V = ∑ s : Face V (c := c), Box V s hd := by
  classical
  let := Fintype.ofFinite (Face V (c := c))
  have H : series (level P) = ∑ s : Face V (c := c), series (level (Half (ray V) s g)) := by
    ext n
    simp only [map_sum, coeff_series]
    exact_mod_cast partition_ncard (level P n) (fun s : Face V (c := c) => level (Half (ray V) s g) n)
      ((finite_cone_level V n).subset fun z hz => hq _ hz)
      (fun s z hz => hs s _ hz) (fun z hz => hp _ hz)
  rw [H, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => half_numerator V hc s hd

theorem box_coeff_bound (s : Face V (c := c)) (n : ℕ) (hn : Rk V < n)
    (hc : GoodCost (ray V) c) : PowerSeries.coeff n (Box V s hd) = 0 := by
  rw [Box, coeff_series]
  have hs : Region (Lat V s) (Strict V s hd) Finset.univ n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have H := region_bound _ _ ⟨a, ha⟩
    rw [card_face _ hc s] at H
    exact (not_le_of_gt hn) H
  rw [hs, Set.ncard_empty, Nat.cast_zero]

theorem reciprocity (hd : Generic (ray V) g) (hc : GoodCost (ray V) c) (hg : Cone (ray V) g) :
    let r := Rk V
    let A := series (level (Cone (ray V))) * (1 - X)^r
    let B := series (level (Inner (ray V) g)) * (1 - X)^r
    (∀ n, r < n → PowerSeries.coeff n A = 0) ∧
    (∀ n, 0 ≤ PowerSeries.coeff n A) ∧
    (∀ n, r < n → PowerSeries.coeff n B = 0) ∧
    (∀ n, n ≤ r → PowerSeries.coeff n B = PowerSeries.coeff (r-n) A) := by
  classical
  let := Fintype.ofFinite (Face V (c := c))
  have hA := series_partition V hd (fun _ hx => hx)
    (fun _ _ => half_cone (ray V)) (fun _ hx => cone_partition _ grade (fun _ => rfl) hc hd hg hx) hc
  have hB := series_partition V (generic_neg _ hd) (fun _ => inner_subset _ hg)
    (fun _ _ => half_inner _ hc) (fun _ hx => inner_partition _ grade (fun _ => rfl) hc hd hg hx) hc
  dsimp only at hA hB ⊢
  rw [hA, hB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [map_sum, box_coeff_bound V hd _ n hn hc, Finset.sum_const_zero]
  · intro n
    simp only [map_sum, Box, coeff_series]
    exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  · intro n hn
    simp only [map_sum, box_coeff_bound V (generic_neg _ hd) _ n hn hc, Finset.sum_const_zero]
  · intro n hn
    simp only [map_sum, Box, coeff_series]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcard : Fintype.card s.val = Rk V := card_face _ hc s
    have h := box_reflect (Lat V s) (Strict V s hd) (lat_basis V s) (Rk V - n)
      (by rw [hcard]; omega)
    rw [strict_neg V hc s hd]
    rw [hcard, Nat.sub_sub_self hn] at h
    exact_mod_cast h.symm

theorem inner_count_mono {g : E d} (hgc : Cone (ray V) g) {n : ℕ}
    (hn : (level (Inner (ray V) g) n).Nonempty) :
    (level (Cone (ray V)) 1).ncard ≤ (level (Inner (ray V) g) (n+1)).ncard := by
  obtain ⟨z,hz⟩ := hn
  let f (x : Fin d → ℤ) := z+x
  have hmap : Set.MapsTo f (level (Cone (ray V)) 1) (level (Inner (ray V) g) (n+1)) := by
    intro x hx
    have H := inner_add (ray V) hz hx
    change Inner (ray V) g (castZ d ((n : ℤ), z) + castZ d (1,x)) at H
    change Inner (ray V) g (castZ d (((n+1 : ℕ) : ℤ), z+x))
    rw [← map_add] at H
    simpa using H
  have hfin : (level (Inner (ray V) g) (n+1)).Finite :=
    (finite_cone_level V _).subset fun _ hy => inner_subset _ hgc hy
  exact Set.ncard_le_ncard_of_injOn f hmap (fun _ _ _ _ he => add_left_cancel he) hfin

end
end OMA.BruhatEhrhart

end

/-! The nonnegative box numerator has positive value at \(1\), so its
denominator exponent is uniquely determined by the series. -/

section

open scoped BigOperators

namespace OMA.BruhatEhrhart
noncomputable section


open PowerSeries (coeff constantCoeff)

def P (a b : ℤ) : PowerSeries ℤ := 1 + PowerSeries.C a * X + PowerSeries.C b * X^2 + X^3

theorem coeff_P (a b : ℤ) (n : ℕ) :
    coeff n (P a b) = if n = 0 then 1 else if n = 1 then a else if n = 2 then b else if n = 3 then 1 else 0 := by
  unfold P
  have hX : PowerSeries.C a * X = PowerSeries.C a * X^1 := by rw [pow_one]
  rw [hX]
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  all_goals simp

theorem const_den (r : ℕ) : constantCoeff ((1 - X)^r) = (1 : ℤ) := by simp

theorem coeff_one_den (r : ℕ) : coeff 1 ((1 - X)^r) = -(r : ℤ) := by
  induction r with
  | zero => simp [PowerSeries.coeff_one]
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_one_mul, const_den, ih]
    simp [PowerSeries.coeff_one, PowerSeries.coeff_one_X]
    ring

theorem numerator_degree_agrees (S A : PowerSeries ℤ) (r e : ℕ)
    (hA : S * (1 - X)^r = A) (he : S * (1 - X)^e = P 13 9)
    (hbound : ∀ n, r < n → coeff n A = 0) (hpos : ∀ n, 0 ≤ coeff n A) :
    r = e := by
  let Q : Polynomial ℤ := PowerSeries.trunc (r+1) A
  have hQ : (Q : PowerSeries ℤ) = A := by
    ext n
    by_cases hn : n < r+1
    · simp [Q, PowerSeries.coeff_trunc, hn]
    · simp [Q, PowerSeries.coeff_trunc, hn, hbound n (by omega)]
  let H : Polynomial ℤ := 1 + Polynomial.C 13 * Polynomial.X +
    Polynomial.C 9 * Polynomial.X^2 + Polynomial.X^3
  let F : Polynomial ℤ := 1 - Polynomial.X
  let φ : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  have hH : φ H = P 13 9 := by
    simp only [H, P, map_add, map_one, map_mul, map_pow, φ,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, X]
  have hF : φ F = (1 - X) := by
    change Polynomial.coeToPowerSeries.ringHom F = (1 - X)
    unfold F
    simp only [map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hH1 : H.eval 1 = 24 := by norm_num [H]
  have hF1 : F.eval 1 = 0 := by simp [F]
  have hQ0 : coeff 0 A = 1 := by
    have H0 := congrArg (constantCoeff (R := ℤ)) he
    have A0 := congrArg (constantCoeff (R := ℤ)) hA
    rw [map_mul, const_den, mul_one] at H0 A0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← A0, H0]
    simp [P]
  have hQ1 : 0 < Q.eval 1 := by
    rw [show Q = PowerSeries.trunc (r+1) A from rfl, ← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range]
    simp only [RingHom.id_apply, one_pow, mul_one]
    have h := Finset.single_le_sum (s := Finset.range (r+1)) (fun n _ => hpos n)
      (a := 0) (by simp)
    rw [hQ0] at h
    exact lt_of_lt_of_le Int.zero_lt_one h
  rcases lt_trichotomy r e with hr | hr | hr
  · have hh : H = Q * F^(e-r) := by
      apply Polynomial.coe_injective ℤ
      change φ H = φ (Q * F^(e-r))
      rw [hH, map_mul, map_pow, hF]
      change P 13 9 = (Q : PowerSeries ℤ) * (1 - X)^(e-r)
      rw [hQ, ← hA, mul_assoc, ← pow_add, Nat.add_sub_of_le hr.le, he]
    have E := congrArg (Polynomial.eval (1 : ℤ)) hh
    simp [hH1, hF1, Nat.sub_ne_zero_of_lt hr] at E
  · exact hr
  · have hh : Q = H * F^(r-e) := by
      apply Polynomial.coe_injective ℤ
      change φ Q = φ (H * F^(r-e))
      rw [map_mul, map_pow, hH, hF]
      change (Q : PowerSeries ℤ) = P 13 9 * (1 - X)^(r-e)
      rw [hQ, ← he, mul_assoc, ← pow_add, Nat.add_sub_of_le hr.le, hA]
    have E := congrArg (Polynomial.eval (1 : ℤ)) hh
    simp [hF1, Nat.sub_ne_zero_of_lt hr] at E
    omega

theorem reverse_P (A B : PowerSeries ℤ) (r : ℕ) (hA : A = P 13 9)
    (hbound : ∀ n, r < n → coeff n A = 0) (hBbound : ∀ n, r < n → coeff n B = 0)
    (hrev : ∀ n, n ≤ r → coeff n B = coeff (r-n) A) :
    3 ≤ r ∧ B = X^(r-3) * P 9 13 := by
  have hr : 3 ≤ r := by
    by_contra! h
    have H := hbound 3 h
    simp [hA, coeff_P] at H
  refine ⟨hr, ?_⟩
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hn : r < n
  · rw [hBbound _ hn, if_pos (by omega), coeff_P]
    have h : 3 < n - (r-3) := by omega
    simp [show n - (r-3) ≠ 0 by omega, show n - (r-3) ≠ 1 by omega,
      show n - (r-3) ≠ 2 by omega, show n - (r-3) ≠ 3 by omega]
  · rw [hrev _ (by omega), hA, coeff_P]
    by_cases hm : r-3 ≤ n
    · rw [if_pos hm, coeff_P]
      by_cases h0 : r-n = 0
      · simp [h0, show n - (r-3) = 3 by omega]
      by_cases h1 : r-n = 1
      · simp [h1, show n - (r-3) = 2 by omega]
      by_cases h2 : r-n = 2
      · simp [h2, show n - (r-3) = 1 by omega]
      · simp [show r-n = 3 by omega, show n - (r-3) = 0 by omega]
    · rw [if_neg hm]
      simp [show r-n ≠ 0 by omega, show r-n ≠ 1 by omega, show r-n ≠ 2 by omega,
        show r-n ≠ 3 by omega]

theorem low_coeff (a b : ℤ) (S : PowerSeries ℤ) (r : ℕ) (h : S * (1 - X)^r = P a b) :
    coeff 0 S = 1 ∧ coeff 1 S = (r : ℤ) + a := by
  have h0 := congrArg (constantCoeff (R := ℤ)) h
  have hc : constantCoeff (P a b) = 1 := by simp [P]
  rw [map_mul, const_den, mul_one, hc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
  have h1 := congrArg (coeff (R := ℤ) 1) h
  rw [PowerSeries.coeff_one_mul, const_den, coeff_one_den,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, coeff_P] at h1
  norm_num at h1
  exact ⟨h0, by linarith⟩

theorem inner_low_coeff (I : PowerSeries ℤ) (r : ℕ)
    (h : I * (1 - X)^r = X^(r-3) * P 9 13) :
    coeff (r-3) I = 1 ∧ coeff ((r-3)+1) I = (r : ℤ) + 9 := by
  obtain ⟨u, hu⟩ : IsUnit ((1 - X)^r) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [const_den])
  let J := P 9 13 * (↑u⁻¹ : PowerSeries ℤ)
  have hj : J * (1 - X)^r = P 9 13 := by rw [← hu]; simp [J, mul_assoc]
  have hi : I = X^(r-3) * J := by
    apply (Units.mul_left_inj u).mp
    rw [hu, h, mul_assoc, hj]
  have ⟨h0,h1⟩ := low_coeff 9 13 J r hj
  rw [hi]
  constructor
  · simpa only [zero_add] using (PowerSeries.coeff_X_pow_mul J (r-3) 0).trans h0
  · simpa only [Nat.add_comm] using (PowerSeries.coeff_X_pow_mul J (r-3) 1).trans h1

end
end OMA.BruhatEhrhart

end

/-! The rank-matrix test on the 120 permutations of five letters gives
descent multiplicities \(1,13,9,1,0\) for the interval below 23541. -/

section

open OMA.S_mo_463238

namespace OMA.BruhatEhrhart

private def w : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 4, 3, 0]
  invFun := ![4, 0, 1, 3, 2]
  left_inv := by decide
  right_inv := by decide

private def rankC (v : Equiv.Perm (Fin 5)) (p q : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 => i.val < p ∧ (v i).val < q).card

private def leC (v : Equiv.Perm (Fin 5)) : Bool :=
  decide (∀ p q : Fin 6, rankC w p.val q.val ≤ rankC v p.val q.val)

private def descC (v : Equiv.Perm (Fin 5)) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 =>
    ∃ j : Fin 5, j.val = i.val + 1 ∧ v j < v i).card

private theorem leC_iff (v : Equiv.Perm (Fin 5)) : leC v = true ↔ bruhatLE v w := by
  unfold leC bruhatLE
  exact decide_eq_true_iff

private theorem descC_eq (v : Equiv.Perm (Fin 5)) : descC v = descents v := by
  unfold descC descents
  congr 1

private def intervalC : Finset (Equiv.Perm (Fin 5)) :=
  (fintypePerm (α := Fin 5)).elems.filter fun v => leC v = true

private theorem countsC :
    ((intervalC.filter fun v => descC v = 0).card,
     (intervalC.filter fun v => descC v = 1).card,
     (intervalC.filter fun v => descC v = 2).card,
     (intervalC.filter fun v => descC v = 3).card,
     (intervalC.filter fun v => 4 ≤ descC v).card) = (1, 13, 9, 1, 0) := by
  decide +kernel


private theorem descent_coeff (m : ℕ) :
    PowerSeries.coeff m (descentPolynomial w) = ((intervalC.filter fun v => descC v = m).card : ℤ) := by
  classical
  have H : Finset.univ.filter (fun v => bruhatLE v w) = intervalC := by
    ext v
    change v ∈ Finset.univ.filter _ ↔ v ∈
      (@Finset.univ _ (fintypePerm (α := Fin 5))).filter _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, leC_iff]
  unfold descentPolynomial
  rw [H, map_sum]
  simp only [PowerSeries.coeff_X_pow, ← descC_eq]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro v _
  exact if_congr eq_comm rfl rfl

theorem bruhat_counterexample :
    ∃ w : Equiv.Perm (Fin 5), descentPolynomial w = P 13 9 := by
  refine ⟨w, ?_⟩
  ext n
  have c0 := congrArg Prod.fst countsC
  have c1 := congrArg (fun p => p.2.1) countsC
  have c2 := congrArg (fun p => p.2.2.1) countsC
  have c3 := congrArg (fun p => p.2.2.2.1) countsC
  have c4 := congrArg (fun p => p.2.2.2.2) countsC
  dsimp only at c0 c1 c2 c3 c4
  have hlarge (k : ℕ) (hk : 4 ≤ k) : (intervalC.filter fun v => descC v = k).card = 0 := by
    have H := Finset.card_le_card (show intervalC.filter (fun v => descC v = k) ⊆
        intervalC.filter (fun v => 4 ≤ descC v) from by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv,he⟩
      exact Finset.mem_filter.mpr ⟨hv, he.symm ▸ hk⟩)
    omega
  rw [descent_coeff, coeff_P]
  rcases n with _ | _ | _ | _ | n
  · norm_num [c0]
  · norm_num [c1]
  · norm_num [c2]
  · norm_num [c3]
  · have H := hlarge (n+4) (by omega)
    simp [H, show n+4 ≠ 3 by omega]

end OMA.BruhatEhrhart

end

open OMA.S_mo_463238 (realPoint ehrhartSeries)
open OMA.BruhatEhrhart
open PowerSeries (coeff)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463238.main) := by
  intro h
  obtain ⟨w, hw⟩ := bruhat_counterexample
  obtain ⟨d,V,hV,hE⟩ := h 5 w
  dsimp only at hE
  rw [hw] at hE
  obtain ⟨c,hc⟩ := exists_cost (ray V)
  obtain ⟨g,hd,hg⟩ := exists_direction (ray V)
  let r := Rk V
  let e := Module.finrank ℝ (affineSpan ℝ
    (convexHull ℝ (realPoint '' (V : Set (Fin d → ℤ))))).direction + 1
  let S := series (level (Cone (ray V)))
  let I := series (level (Inner (ray V) g))
  let A := S * (1-X)^r
  let B := I * (1-X)^r
  have he : S * (1-X)^e = P 13 9 := by
    rw [show S = ehrhartSeries (convexHull ℝ (realPoint '' (V : Set (Fin d → ℤ)))) from series_cone V hV]
    exact hE
  have ⟨ha,hapos,hb,hrev⟩ : (∀ n, r < n → coeff n A = 0) ∧
      (∀ n, 0 ≤ coeff n A) ∧ (∀ n, r < n → coeff n B = 0) ∧
      (∀ n, n ≤ r → coeff n B = coeff (r-n) A) := reciprocity V hd hc hg
  have hre : r = e := numerator_degree_agrees S A r e rfl he ha hapos
  have hA : A = P 13 9 := by simpa only [A, hre] using he
  have ⟨_,hB⟩ := reverse_P A B r hA ha hb hrev
  have hS1 := (low_coeff 13 9 S r hA).2
  have ⟨hI0,hI1⟩ := inner_low_coeff I r hB
  change coeff 1 (series (level (Cone (ray V)))) = _ at hS1
  change coeff (r-3) (series (level (Inner (ray V) g))) = _ at hI0
  change coeff ((r-3)+1) (series (level (Inner (ray V) g))) = _ at hI1
  simp only [coeff_series] at hS1 hI0 hI1
  have hn : (level (Inner (ray V) g) (r-3)).Nonempty := by
    have H : 0 < (level (Inner (ray V) g) (r-3)).ncard := by exact_mod_cast (show
      (0 : ℤ) < ((level (Inner (ray V) g) (r-3)).ncard : ℤ) by omega)
    exact (Set.ncard_pos (Set.finite_of_ncard_pos H)).mp H
  have hs := inner_count_mono V hg hn
  omega
