import OMAStatements.S_mo_444945
import Mathlib

/-!
Plan. In dimension 1 take a Vitali set `N` (one representative of
each class of `ℝ / ℚ` in `[0, 1)`): every Borel subset of `N` is null, and `N + 1/2` is not
contained in `A ∪ N` for any null Borel `A`. Extend Lebesgue measure to the sigma-algebra of
sets `T` with `T ∩ S = A ∩ S` for a Lebesgue set `A` (`S` the complement of `N`), by
`μ T = λ A` (trace of Lebesgue outer measure on `S`, pushed forward to `ℝ`). This `μ` satisfies
the three properties of the post, `N` is `μ`-null, but `N + 1/2` is not a `μ`-null set.
-/

namespace OMA.P444945

open MeasureTheory

/-- The line, as in the statement with `m = 1`. -/
abbrev E := Fin 1 → ℝ

/-- The three properties of the post, for a sigma-algebra `σ` and a measure `μ` on it, copied
from the statement. -/
def Good (σ : MeasurableSpace E) (μ : @Measure E σ) : Prop :=
  letI : MeasurableSpace E := σ
  (∀ f : E → ℝ, Continuous f → HasCompactSupport f →
      Integrable f μ ∧ (∫ x, f x ∂μ) = OMA.S_mo_444945.standardIntegral f) ∧
    (∀ f : E → ℝ, Integrable f μ → ∀ ε : ℝ, 0 < ε →
      ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∫ x, |f x - g x| ∂μ) < ε) ∧
    (∀ A B : Set E, A ⊆ B → MeasurableSet B → μ B = 0 → MeasurableSet A)

/-- The rationals as an additive subgroup of the reals. -/
noncomputable def Qs : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

theorem mem_Qs (q : ℚ) : (q : ℝ) ∈ Qs := ⟨q, rfl⟩

theorem mem_Qs_iff (x : ℝ) : x ∈ Qs ↔ ∃ q : ℚ, (q : ℝ) = x := by
  simp [Qs]

noncomputable def N : Set ℝ := Set.range (fun c : ℝ ⧸ Qs => Int.fract (Quotient.out c))

theorem N_sub (y : ℝ) (hy : y ∈ N) : 0 ≤ y ∧ y < 1 := by
  obtain ⟨c, rfl⟩ := hy
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem fract_rel (x : ℝ) : x - Int.fract x ∈ Qs := by
  rw [Int.self_sub_fract]
  exact (mem_Qs_iff _).mpr ⟨(⌊x⌋ : ℚ), by push_cast; rfl⟩

theorem N_uniq (y z : ℝ) (hy : y ∈ N) (hz : z ∈ N) (h : y - z ∈ Qs) : y = z := by
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨d, rfl⟩ := hz
  have hc : c = d := by
    rw [← QuotientAddGroup.out_eq' c, ← QuotientAddGroup.out_eq' d, QuotientAddGroup.eq]
    have h1 := fract_rel (Quotient.out c)
    have h2 := fract_rel (Quotient.out d)
    have : -Quotient.out c + Quotient.out d =
        -((Quotient.out c - Int.fract (Quotient.out c)) +
          (Int.fract (Quotient.out c) - Int.fract (Quotient.out d))) +
          (Quotient.out d - Int.fract (Quotient.out d)) := by ring
    rw [this]
    exact Qs.add_mem (Qs.neg_mem (Qs.add_mem h1 h)) h2
  rw [hc]

theorem N_cover (x : ℝ) : ∃ y ∈ N, x - y ∈ Qs := by
  refine ⟨Int.fract (Quotient.out (QuotientAddGroup.mk x : ℝ ⧸ Qs)), ⟨_, rfl⟩, ?_⟩
  have h1 := fract_rel (Quotient.out (QuotientAddGroup.mk x : ℝ ⧸ Qs))
  have h2 : -x + Quotient.out (QuotientAddGroup.mk x : ℝ ⧸ Qs) ∈ Qs :=
    QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' _).symm
  have : x - Int.fract (Quotient.out (QuotientAddGroup.mk x : ℝ ⧸ Qs)) =
      -(-x + Quotient.out (QuotientAddGroup.mk x : ℝ ⧸ Qs)) +
        (Quotient.out (QuotientAddGroup.mk x : ℝ ⧸ Qs) -
          Int.fract (Quotient.out (QuotientAddGroup.mk x : ℝ ⧸ Qs))) := by ring
  rw [this]
  exact Qs.add_mem (Qs.neg_mem h2) h1

theorem inner_zero (A : Set ℝ) (hA : MeasurableSet A) (hAN : A ⊆ N) : volume A = 0 := by
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    simp only [c]; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hcinj : Function.Injective c := by
    intro a b h
    simp only [c, one_div, inv_inj] at h
    exact_mod_cast add_right_cancel h
  let F : ℕ → Set ℝ := fun n => (fun x => x + -c n) ⁻¹' A
  have hF : ∀ n, MeasurableSet (F n) := fun n => measurable_add_const _ hA
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    simp only [F, Set.mem_preimage] at hxa hxb
    have h := N_uniq _ _ (hAN hxa) (hAN hxb) (by
      have : x + -c a - (x + -c b) = c b - c a := by ring
      rw [this]
      refine (mem_Qs_iff _).mpr ⟨1 / ((b : ℚ) + 1) - 1 / ((a : ℚ) + 1), ?_⟩
      simp [c])
    exact hab (hcinj (by linarith))
  have hsub : (⋃ n, F n) ⊆ Set.Icc (0 : ℝ) 2 := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    have := N_sub _ (hAN hn)
    have := hc0 n
    have := hc1 n
    constructor <;> linarith
  have hsum : ∑' n, volume (F n) ≤ 2 := by
    rw [← measure_iUnion hdisj hF]
    calc volume (⋃ n, F n) ≤ volume (Set.Icc (0 : ℝ) 2) := measure_mono hsub
      _ = 2 := by simp
  have hFA : ∀ n, volume (F n) = volume A := fun n => measure_preimage_add_right _ _ _
  simp only [hFA] at hsum
  by_contra hne
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum
  exact absurd hsum (by simp)

theorem not_cover (A : Set ℝ) (h0 : volume A = 0) :
    ¬ ((fun x => x + 1 / 2) '' N ⊆ A ∪ N) := by
  intro hsub
  have h1 : (fun x => x + 1 / 2) '' N ⊆ A := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hsub ⟨y, hy, rfl⟩ with h | h
    · exact h
    · exfalso
      have := N_uniq _ _ h hy (by
        rw [show y + 1 / 2 - y = ((1 / 2 : ℚ) : ℝ) by push_cast; ring]; exact mem_Qs _)
      linarith
  have h2 : volume ((fun x => x + 1 / 2) '' N) = 0 := measure_mono_null h1 h0
  rw [Set.image_add_right, measure_preimage_add_right] at h2
  have hcov : (Set.univ : Set ℝ) ⊆ ⋃ q : ℚ, (fun x => x + -(q : ℝ)) ⁻¹' N := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := N_cover x
    obtain ⟨q, hq⟩ := (mem_Qs_iff _).mp hxy
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    simp only [Set.mem_preimage]
    rw [hq]; simpa using hy
  have : volume (Set.univ : Set ℝ) = 0 := by
    refine measure_mono_null hcov ((measure_iUnion_null_iff).mpr fun q => ?_)
    rw [measure_preimage_add_right]; exact h2
  simp at this

/-- Lemma 1 (Vitali set). There is `N ⊆ E` all of whose Borel subsets are Lebesgue null,
and a shift `h` with `N + h` not covered by `N` together with a Lebesgue-null Borel set.
Route: `N` = a choice of one point in `[0, 1)` from each class of `x ~ y ↔ x 0 - y 0 ∈ ℚ`,
`h = 1/2` in the coordinate. The translates `N + r`, `r ∈ ℚ ∩ [-1, 1]`, are pairwise disjoint
and inside `[-1, 2)`, so a Borel `A ⊆ N` has `λ A = 0`; `N + h` is disjoint from `N`, so
`N + h ⊆ A ∪ N` gives `N + h ⊆ A` null, hence `N` null, but countably many rational translates of
`N` cover `E`. -/
theorem vitali : ∃ (N : Set E) (h : E),
    (∀ A : Set E, MeasurableSet A → A ⊆ N → volume A = 0) ∧
    ∀ A : Set E, MeasurableSet A → volume A = 0 → ¬ ((fun x => x + h) '' N ⊆ A ∪ N) := by
  let φ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hφ : MeasurePreserving φ.symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  refine ⟨φ ⁻¹' N, fun _ => 1 / 2, fun A hA hAN => ?_, fun A hA h0 hsub => ?_⟩
  · rw [← hφ.measure_preimage_equiv A]
    refine inner_zero _ (φ.symm.measurable hA) fun t ht => ?_
    have := hAN ht
    simpa [φ] using this
  · refine not_cover (φ.symm ⁻¹' A) (by rw [hφ.measure_preimage_equiv A]; exact h0) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hx : φ.symm t ∈ φ ⁻¹' N := by simpa [φ] using ht
    rcases hsub ⟨φ.symm t, hx, rfl⟩ with h | h
    · left
      simp only [Set.mem_preimage]
      convert h using 1
      funext i
      simp [φ, MeasurableEquiv.funUnique]
    · right
      simpa [φ] using h

/-- Lemma 2a (a.e. Borel representative). If every `σ`-set is a Borel set up to a `μ`-null
set, every `μ`-integrable real function is `μ`-a.e. equal to a Borel function: the property is
closed in `L¹(μ)` (`isClosed_aestronglyMeasurable`), holds for indicators (`hdet`) and sums, so
`Lp.induction` applies. (`μ` is not outer regular, so Mathlib density theorems for regular
measures do not apply to `μ` itself; we go through Borel versions.) -/
theorem ae_borel_rep (σ : MeasurableSpace E) (μ : @Measure E σ) (hle : MeasurableSpace.pi ≤ σ)
    (hdet : ∀ T : Set E, MeasurableSet[σ] T →
      ∃ A : Set E, MeasurableSet[MeasurableSpace.pi] A ∧ μ (symmDiff T A) = 0) :
    letI : MeasurableSpace E := σ
    ∀ f : E → ℝ, Integrable f μ →
      ∃ f' : E → ℝ, StronglyMeasurable[MeasurableSpace.pi] f' ∧ f =ᵐ[μ] f' := by
  intro f hf
  have : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
  have key : ∀ F : Lp ℝ 1 μ, AEStronglyMeasurable[MeasurableSpace.pi] (F : E → ℝ) μ := by
    refine Lp.induction ENNReal.one_ne_top _ ?_ ?_ (isClosed_aestronglyMeasurable hle)
    · intro c s hs hμs
      obtain ⟨A, hA, hsA⟩ := hdet s hs
      refine ⟨A.indicator fun _ => c, stronglyMeasurable_const.indicator hA, ?_⟩
      rw [Lp.simpleFunc.coe_indicatorConst]
      refine indicatorConstLp_coeFn.trans ?_
      have hsA' : s =ᵐ[μ] A := ae_eq_set.mpr
        ⟨measure_mono_null (fun x hx => Or.inl hx) hsA,
          measure_mono_null (fun x hx => Or.inr hx) hsA⟩
      exact indicator_ae_eq_of_ae_eq_set hsA'
    · intro f g hf hg _ hfm hgm
      exact (hfm.add hgm).congr (Lp.coeFn_add _ _).symm
  obtain ⟨g, hg, hfg⟩ := key (hf.toL1 f)
  exact ⟨g, hg, (hf.coeFn_toL1).symm.trans hfg⟩

/-- Lebesgue approximation by continuous compactly supported functions. -/
theorem vol_approx (f : E → ℝ) (hm : StronglyMeasurable f) (hi : Integrable f volume) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧
      StronglyMeasurable (fun x => |f x - g x|) ∧ (∫ x, |f x - g x|) < ε := by
  obtain ⟨g, hgc, hgle, hgcont, -⟩ := hi.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  refine ⟨g, hgcont, hgc, (hm.sub hgcont.stronglyMeasurable).norm, ?_⟩
  simp only [Real.norm_eq_abs] at hgle
  linarith

/-- Density of `C_c` in `L¹(μ)`, from the a.e. Borel representative and Lebesgue density. -/
theorem density_of (σ : MeasurableSpace E) (μ : @Measure E σ) (hle : MeasurableSpace.pi ≤ σ)
    (hμ : μ.trim hle = volume)
    (hdet : ∀ T : Set E, MeasurableSet[σ] T →
      ∃ A : Set E, MeasurableSet[MeasurableSpace.pi] A ∧ μ (symmDiff T A) = 0) :
    letI : MeasurableSpace E := σ
    ∀ f : E → ℝ, Integrable f μ → ∀ ε : ℝ, 0 < ε →
      ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∫ x, |f x - g x| ∂μ) < ε := by
  intro f hf ε hε
  obtain ⟨f', hf'm, hff'⟩ := ae_borel_rep σ μ hle hdet f hf
  have hf'i : Integrable f' μ := hf.congr hff'
  have hf'v : Integrable f' volume := hμ ▸ hf'i.trim hle hf'm
  obtain ⟨g, hgcont, hgc, hgm, hlt⟩ := vol_approx f' hf'm hf'v ε hε
  refine ⟨g, hgcont, hgc, ?_⟩
  have h1 : (∫ x, |f x - g x| ∂μ) = ∫ x, |f' x - g x| ∂μ :=
    integral_congr_ae (hff'.mono fun x hx => by simp only [hx])
  rw [h1, integral_trim hle hgm, hμ]
  exact hlt

theorem cc_facts (f : E → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    StronglyMeasurable f ∧ Integrable f volume :=
  ⟨hf.stronglyMeasurable, hf.integrable_of_hasCompactSupport hfc⟩

/-- Generic transfer: a measure `μ` on a sigma-algebra `σ` finer than the Borel one, equal to
Lebesgue measure on Borel sets, complete, and such that every `σ`-set differs from a Borel set
by a `μ`-null set, has the three properties. -/
theorem good_of (σ : MeasurableSpace E) (μ : @Measure E σ) (hle : MeasurableSpace.pi ≤ σ)
    (hμ : μ.trim hle = volume)
    (hcomp : ∀ A B : Set E, A ⊆ B → MeasurableSet[σ] B → μ B = 0 → MeasurableSet[σ] A)
    (hdet : ∀ T : Set E, MeasurableSet[σ] T →
      ∃ A : Set E, MeasurableSet[MeasurableSpace.pi] A ∧ μ (symmDiff T A) = 0) :
    Good σ μ := by
  refine ⟨fun f hf hfc => ?_, density_of σ μ hle hμ hdet, hcomp⟩
  obtain ⟨hsm, hint⟩ := cc_facts f hf hfc
  refine ⟨integrable_of_integrable_trim hle (by rw [hμ]; exact hint), ?_⟩
  rw [integral_trim hle hsm, hμ]
  rfl

/-- Helper for lemma 2b: the trace sigma-algebra `{T | ∃ A null-measurable, T ∩ S = A ∩ S}`
with `S = Nᶜ`. -/
abbrev traceSpace (N : Set E) : MeasurableSpace E where
  MeasurableSet' T := ∃ A : Set E, NullMeasurableSet A volume ∧ T ∩ Nᶜ = A ∩ Nᶜ
  measurableSet_empty := ⟨∅, nullMeasurableSet_empty, by simp⟩
  measurableSet_compl T := by
    rintro ⟨A, hA, hTA⟩
    refine ⟨Aᶜ, hA.compl, ?_⟩
    ext x
    have := congrArg (fun U => x ∈ U) hTA
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, eq_iff_iff] at this ⊢
    tauto
  measurableSet_iUnion T hT := by
    choose A hA hTA using hT
    refine ⟨⋃ i, A i, NullMeasurableSet.iUnion hA, ?_⟩
    rw [Set.iUnion_inter, Set.iUnion_inter]
    exact Set.iUnion_congr hTA

/-- Helper for lemma 2b: two null-measurable sets with the same trace on `Nᶜ` have the same
Lebesgue measure, when every Borel subset of `N` is null. -/
theorem trace_wd (N : Set E) (hN : ∀ A : Set E, MeasurableSet A → A ⊆ N → volume A = 0)
    (A B : Set E) (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hAB : A ∩ Nᶜ = B ∩ Nᶜ) : volume A = volume B := by
  have hsub : ∀ U : Set E, NullMeasurableSet U volume → U ⊆ N → volume U = 0 := by
    intro U hU hUN
    obtain ⟨V, hVU, hV, hVe⟩ := hU.exists_measurable_subset_ae_eq
    rw [← measure_congr hVe]
    exact hN V hV (hVU.trans hUN)
  have h1 : volume (A \ B) = 0 := hsub _ (hA.diff hB) (by
    intro x ⟨hxA, hxB⟩
    by_contra hxN
    have : x ∈ A ∩ Nᶜ := ⟨hxA, hxN⟩
    rw [hAB] at this
    exact hxB this.1)
  have h2 : volume (B \ A) = 0 := hsub _ (hB.diff hA) (by
    intro x ⟨hxB, hxA⟩
    by_contra hxN
    have : x ∈ B ∩ Nᶜ := ⟨hxB, hxN⟩
    rw [← hAB] at this
    exact hxA this.1)
  exact measure_congr (ae_eq_set.mpr ⟨h1, h2⟩)

/-- Helper: a null-measurable subset of `N` is null. -/
theorem sub_null (N : Set E) (hN : ∀ A : Set E, MeasurableSet A → A ⊆ N → volume A = 0)
    (U : Set E) (hU : NullMeasurableSet U volume) (hUN : U ⊆ N) : volume U = 0 := by
  obtain ⟨V, hVU, hV, hVe⟩ := hU.exists_measurable_subset_ae_eq
  rw [← measure_congr hVe]
  exact hN V hV (hVU.trans hUN)

/-- Helper for lemma 2b: the trace measure `μ T = λ A` on `traceSpace N`. -/
noncomputable def traceMeasure (N : Set E)
    (hN : ∀ A : Set E, MeasurableSet A → A ⊆ N → volume A = 0) :
    @Measure E (traceSpace N) :=
  letI : MeasurableSpace E := traceSpace N
  Measure.ofMeasurable (fun T hT => volume (Classical.choose hT))
    (by
      have h := Classical.choose_spec (MeasurableSet.empty : MeasurableSet (∅ : Set E))
      have := trace_wd N hN _ ∅ h.1 nullMeasurableSet_empty (by rw [← h.2])
      simpa using this)
    (by
      intro T hT hdisj
      have hU := Classical.choose_spec (MeasurableSet.iUnion hT)
      have hi := fun i => Classical.choose_spec (hT i)
      set A := Classical.choose (MeasurableSet.iUnion hT)
      set B := fun i => Classical.choose (hT i)
      have hAB : A ∩ Nᶜ = (⋃ i, B i) ∩ Nᶜ := by
        rw [← hU.2, Set.iUnion_inter, Set.iUnion_inter]
        exact Set.iUnion_congr fun i => (hi i).2
      rw [trace_wd N hN A _ hU.1 (NullMeasurableSet.iUnion fun i => (hi i).1) hAB]
      refine measure_iUnion₀ (fun i j hij => ?_) fun i => (hi i).1
      refine sub_null N hN _ ((hi i).1.inter (hi j).1) ?_
      intro x ⟨hxi, hxj⟩
      by_contra hxN
      have h1 : x ∈ T i ∩ Nᶜ := by rw [(hi i).2]; exact ⟨hxi, hxN⟩
      have h2 : x ∈ T j ∩ Nᶜ := by rw [(hi j).2]; exact ⟨hxj, hxN⟩
      exact Set.disjoint_left.mp (hdisj hij) h1.1 h2.1)

theorem traceMeasure_apply (N : Set E)
    (hN : ∀ A : Set E, MeasurableSet A → A ⊆ N → volume A = 0) (T A : Set E)
    (hT : MeasurableSet[traceSpace N] T) (hA : NullMeasurableSet A volume)
    (hTA : T ∩ Nᶜ = A ∩ Nᶜ) : traceMeasure N hN T = volume A := by
  let _ : MeasurableSpace E := traceSpace N
  rw [traceMeasure, Measure.ofMeasurable_apply T hT]
  have h := Classical.choose_spec hT
  exact trace_wd N hN _ _ h.1 hA (by rw [← h.2, hTA])

/-- Lemma 2b (trace extension). If every Borel subset of `N` is Lebesgue null, there are
`σ ≥ Borel` and `μ` on `σ` with `μ = λ` on Borel sets, complete, every `σ`-set a Borel set up to
a `μ`-null set, `N ∈ σ`, `μ N = 0`, and every `T ∈ σ` inside `A ∪ N` with `μ T = λ A`, `A` Borel.
Route: `S = Nᶜ` satisfies `λ* (A ∩ S) = λ A` for Lebesgue `A`; take
`σ = {T | ∃ A null-measurable, T ∩ S = A ∩ S}` and `μ T = λ A` (well defined since `A Δ A' ⊆ N`
is null when `A ∩ S = A' ∩ S`; countable additivity likewise). Concretely: the outer measure
`OuterMeasure.comap Subtype.val` of Lebesgue outer measure on the subtype `S` has all traces of
Lebesgue sets Caratheodory; take its `toMeasure` and `Measure.map Subtype.val`. -/
theorem extension (N : Set E) (hN : ∀ A : Set E, MeasurableSet A → A ⊆ N → volume A = 0) :
    ∃ (σ : MeasurableSpace E) (μ : @Measure E σ) (hle : MeasurableSpace.pi ≤ σ),
      μ.trim hle = volume ∧
      (∀ A B : Set E, A ⊆ B → MeasurableSet[σ] B → μ B = 0 → MeasurableSet[σ] A) ∧
      (∀ T : Set E, MeasurableSet[σ] T →
        ∃ A : Set E, MeasurableSet[MeasurableSpace.pi] A ∧ μ (symmDiff T A) = 0) ∧
      MeasurableSet[σ] N ∧ μ N = 0 ∧
      ∀ T : Set E, MeasurableSet[σ] T →
        ∃ A : Set E, MeasurableSet[MeasurableSpace.pi] A ∧ T ⊆ A ∪ N ∧ μ T = volume A := by
  have hle : MeasurableSpace.pi ≤ traceSpace N := fun s hs => ⟨s, hs.nullMeasurableSet, rfl⟩
  have hap := traceMeasure_apply N hN
  -- Borel representative of a trace set
  have hrep : ∀ T : Set E, MeasurableSet[traceSpace N] T →
      ∃ A0 A : Set E, NullMeasurableSet A0 volume ∧ T ∩ Nᶜ = A0 ∩ Nᶜ ∧
        MeasurableSet[MeasurableSpace.pi] A ∧ A0 ⊆ A ∧ volume (A \ A0) = 0 ∧
        volume A = volume A0 := by
    intro T ⟨A0, hA0, hTA⟩
    obtain ⟨A, hA0A, hA, hAe⟩ := hA0.exists_measurable_superset_ae_eq
    refine ⟨A0, A, hA0, hTA, hA, hA0A, ?_, measure_congr hAe⟩
    exact (ae_eq_set.mp hAe).1
  refine ⟨traceSpace N, traceMeasure N hN, hle, ?_, ?_, ?_, ⟨∅, nullMeasurableSet_empty, by simp⟩,
    ?_, ?_⟩
  · refine Measure.ext fun s hs => ?_
    rw [trim_measurableSet_eq hle hs, hap s s (hle s hs) hs.nullMeasurableSet rfl]
  · intro A B hAB hB hB0
    obtain ⟨A0, hA0, hBA⟩ := hB
    have h0 : volume A0 = 0 := by rw [← hap B A0 ⟨A0, hA0, hBA⟩ hA0 hBA]; exact hB0
    refine ⟨A ∩ Nᶜ, NullMeasurableSet.of_null (measure_mono_null ?_ h0), by
      rw [Set.inter_assoc, Set.inter_self]⟩
    intro x ⟨hxA, hxN⟩
    have : x ∈ B ∩ Nᶜ := ⟨hAB hxA, hxN⟩
    rw [hBA] at this
    exact this.1
  · intro T hT
    obtain ⟨A0, A, hA0, hTA, hA, hA0A, hdiff, -⟩ := hrep T hT
    refine ⟨A, hA, measure_mono_null (t := N ∪ (A \ A0)) ?_ ?_⟩
    · intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl hxN
      · right
        have hiff : x ∈ T ↔ x ∈ A0 := by
          constructor
          · intro h; have : x ∈ T ∩ Nᶜ := ⟨h, hxN⟩; rw [hTA] at this; exact this.1
          · intro h; have : x ∈ A0 ∩ Nᶜ := ⟨h, hxN⟩; rw [← hTA] at this; exact this.1
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hA0A (hiff.mp h1)) h2
        · exact ⟨h1, fun h => h2 (hiff.mpr h)⟩
    · have hm : MeasurableSet[traceSpace N] (N ∪ (A \ A0)) :=
        ⟨A \ A0, hA.nullMeasurableSet.diff hA0, by ext x; simp; tauto⟩
      rw [hap _ (A \ A0) hm (hA.nullMeasurableSet.diff hA0) (by ext x; simp; tauto)]
      exact hdiff
  · rw [hap N ∅ ⟨∅, nullMeasurableSet_empty, by simp⟩ nullMeasurableSet_empty (by simp)]
    simp
  · intro T hT
    obtain ⟨A0, A, hA0, hTA, hA, hA0A, -, hvol⟩ := hrep T hT
    refine ⟨A, hA, ?_, by rw [hap T A0 hT hA0 hTA, hvol]⟩
    intro x hx
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · left
      have : x ∈ T ∩ Nᶜ := ⟨hx, hxN⟩
      rw [hTA] at this
      exact hA0A this.1

end OMA.P444945

open OMA.P444945 in
theorem OMA.solution : type_of% @OMA.S_mo_444945.main := by
  intro H
  obtain ⟨N, h, hN, hNh⟩ := vitali
  obtain ⟨σ, μ, hle, hμ, hcomp, hae, hNm, hN0, hdet⟩ := extension N hN
  obtain ⟨c1, c2, c3⟩ := good_of σ μ hle hμ hcomp hae
  obtain ⟨hm, heq⟩ := H 1 σ μ c1 c2 c3 N h hNm
  obtain ⟨A, hA, hsub, hμ⟩ := hdet _ hm
  exact hNh A hA (by rw [← hμ, ← heq, hN0]) hsub
