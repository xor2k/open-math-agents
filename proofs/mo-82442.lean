import OMAStatements.S_mo_82442

open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold

namespace OMA.Helper

lemma osc {L P X : Type*} [ConditionallyCompleteLinearOrder L] [TopologicalSpace L]
    [OrderTopology L] [TopologicalSpace P] [PseudoMetricSpace X]
    (bounded : ∀ s : ℕ → L, BddAbove (range s)) {φ : L × P → X} (hφ : Continuous φ)
    {K : Set P} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (a0 : L) :
    ∃ a, ∀ x ≥ a, ∀ x' ≥ a, ∀ y ∈ K, dist (φ (x, y)) (φ (x', y)) < δ := by
  by_contra hcon
  push Not at hcon
  choose X hX X' hX' Y hY hd using hcon
  let a : ℕ → L := fun n => Nat.rec a0 (fun _ an => max (X an) (X' an)) n
  have ha : ∀ n, a (n+1) = max (X (a n)) (X' (a n)) := fun n => rfl
  have hmono : Monotone a := monotone_nat_of_le_succ
    (fun n => by rw [ha]; exact le_trans (hX _) (le_max_left _ _))
  set s := ⨆ n, a n
  have hs : Tendsto a atTop (𝓝 s) := tendsto_atTop_ciSup hmono (bounded a)
  have hs1 : Tendsto (fun n => a (n+1)) atTop (𝓝 s) := hs.comp (tendsto_add_atTop_nat 1)
  have hx : Tendsto (fun n => X (a n)) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hs hs1 (fun n => hX _)
      (fun n => by rw [ha]; exact le_max_left _ _)
  have hx' : Tendsto (fun n => X' (a n)) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hs hs1 (fun n => hX' _)
      (fun n => by rw [ha]; exact le_max_right _ _)
  have hev : ∀ᶠ x in 𝓝 s, ∀ y ∈ K, dist (φ (x, y)) (φ (s, y)) < δ/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have h1 := (hφ.tendsto (s, y)).eventually (Metric.ball_mem_nhds (φ (s,y)) (by linarith : 0 < δ/4))
    have h2 : ∀ᶠ z : L × P in 𝓝 (s, y), φ (s, z.2) ∈ Metric.ball (φ (s, y)) (δ/4) := by
      have hc : Continuous (fun z : L × P => φ (s, z.2)) :=
        hφ.comp (continuous_const.prodMk continuous_snd)
      exact (hc.tendsto (s,y)).eventually (Metric.ball_mem_nhds _ (by linarith))
    filter_upwards [h1, h2] with z hz1 hz2
    rw [Metric.mem_ball] at hz2
    have hz1' : dist (φ z) (φ (s, y)) < δ / 4 := hz1
    have := dist_triangle_right (φ z) (φ (s, z.2)) (φ (s, y))
    simp only [Prod.mk.eta] at *
    linarith
  obtain ⟨n, hn1, hn2⟩ := ((hx.eventually hev).and (hx'.eventually hev)).exists
  have h0 := hd (a n)
  have e1 := hn1 _ (hY (a n))
  have e2 := hn2 _ (hY (a n))
  have := dist_triangle_right (φ (X (a n), Y (a n))) (φ (X' (a n), Y (a n))) (φ (s, Y (a n)))
  linarith

lemma evconst {L P X : Type*} [ConditionallyCompleteLinearOrder L] [TopologicalSpace L]
    [OrderTopology L] [Nonempty L] [TopologicalSpace P] [SigmaCompactSpace P] [MetricSpace X]
    (bounded : ∀ s : ℕ → L, BddAbove (range s)) {φ : L × P → X} (hφ : Continuous φ) :
    ∃ b : L, ∀ x ≥ b, ∀ y, φ (x, y) = φ (b, y) := by
  obtain ⟨a0⟩ := ‹Nonempty L›
  have := fun n : ℕ => osc bounded hφ (isCompact_compactCovering P n)
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) a0
  choose a ha using this
  refine ⟨⨆ n, a n, fun x hx y => ?_⟩
  have hy : y ∈ ⋃ n, compactCovering P n := by rw [iUnion_compactCovering]; exact mem_univ y
  obtain ⟨m, hm⟩ := mem_iUnion.1 hy
  by_contra hne
  have hpos := dist_pos.2 hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have h1 := ha (max n m) x (le_trans (le_ciSup (bounded a) _) hx) (⨆ n, a n)
    (le_ciSup (bounded a) _) y (compactCovering_subset P (le_max_right n m) hm)
  have h2 : 1 / ((max n m : ℕ) + 1 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
    Nat.one_div_le_one_div (le_max_left n m)
  linarith

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_82442.main := by
  intro L P F E D H K _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ J _ _ _ _ _ _ _ _ _
    bounded initial f ε hf hε he
  obtain ⟨p0⟩ := ‹Nonempty P›
  obtain ⟨l0⟩ := ‹Nonempty L›
  refine ⟨?_, ?_, ?_⟩
  · intro hpc
    obtain ⟨v, -, hvc, hvl, hvs⟩ := precise_refinement
      (fun a : L => Iio a ×ˢ (univ : Set P)) (fun a => isOpen_Iio.prod isOpen_univ) (by
        ext ⟨x, y⟩
        simp only [mem_iUnion, mem_prod, mem_Iio, mem_univ, and_true, iff_true]
        exact exists_gt x)
    have hcov : ∀ x : L, ∃ a, (x, p0) ∈ v a := fun x => mem_iUnion.1 (hvc ▸ mem_univ (x, p0))
    choose A hA using hcov
    let a : ℕ → L := fun n => Nat.rec l0 (fun _ an => A an) n
    have ha : ∀ n, a (n+1) = A (a n) := fun n => rfl
    have hlt : ∀ n, a n < a (n+1) := fun n => by
      rw [ha]; exact (mem_prod.1 (hvs _ (hA (a n)))).1
    have hmono : StrictMono a := strictMono_nat_of_lt_succ hlt
    have hs := tendsto_atTop_ciSup hmono.monotone (bounded a)
    obtain ⟨t, ht, hfin⟩ := hvl ((⨆ n, a n), p0)
    have hev : ∀ᶠ n in atTop, (a n, p0) ∈ t :=
      (hs.prodMk_nhds tendsto_const_nhds).eventually ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    apply Set.not_infinite.2 hfin
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a (n + N + 1)) ?_ ?_
    · intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hmono (show i + N + 1 < j + N + 1 by omega)).ne
      · exact h
      · exact absurd hij (hmono (show j + N + 1 < i + N + 1 by omega)).ne'
    · intro n
      refine ⟨(a (n + N), p0), ?_, hN _ (by omega)⟩
      show (a (n+N), p0) ∈ v (A (a (n + N)))
      exact hA _
  · intro hsc
    obtain ⟨r, hr, hcover⟩ := (isLindelof_univ : IsLindelof (univ : Set (L × P))).elim_countable_subcover
      (fun a : L => Iio a ×ˢ (univ : Set P)) (fun a => isOpen_Iio.prod isOpen_univ) (by
        rintro ⟨x, y⟩ -
        simp only [mem_iUnion, mem_prod, mem_Iio, mem_univ, and_true]
        exact exists_gt x)
    rcases r.eq_empty_or_nonempty with h0 | hne
    · have := hcover (mem_univ (l0, p0))
      simp [h0] at this
    · obtain ⟨u, hu⟩ := hr.exists_eq_range hne
      obtain ⟨m, hm⟩ := bounded u
      have := hcover (mem_univ (m, p0))
      simp only [mem_iUnion, mem_prod, mem_Iio, mem_univ, and_true] at this
      obtain ⟨i, hi, hmi⟩ := this
      rw [hu] at hi
      exact absurd (hm hi) (not_le.2 hmi)
  · obtain ⟨b, hb⟩ := OMA.Helper.evconst bounded (hf.prodMk hε)
    have hbf : ∀ x ≥ b, ∀ y, f (x, y) = f (b, y) := fun x hx y => congrArg Prod.fst (hb x hx y)
    have hbe : ∀ x ≥ b, ∀ y, ε (x, y) = ε (b, y) := fun x hx y => congrArg Prod.snd (hb x hx y)
    have hc1 : Continuous (fun y : P => f (b, y)) := hf.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun y : P => ε (b, y)) := hε.comp (continuous_const.prodMk continuous_id)
    obtain ⟨h, hh, -⟩ := Continuous.exists_contMDiff_approx J (⊤ : ℕ∞) hc1 hc2 (fun y => he _)
    obtain ⟨b1, hb1⟩ := exists_gt b
    obtain ⟨b2, hb12⟩ := exists_gt b1
    let U : Opens (L × P) := ⟨Iio b2 ×ˢ (univ : Set P), isOpen_Iio.prod isOpen_univ⟩
    have hU : ∀ p : L × P, p.1 < b2 → p ∈ U := fun p hp => ⟨hp, mem_univ _⟩
    have hσ : IsSigmaCompact (Iio b2 ×ˢ (univ : Set P)) := by
      obtain ⟨Kn, hKc, hKu⟩ := initial b2
      have : Iio b2 ×ˢ (univ : Set P) = ⋃ i : ℕ × ℕ, Kn i.1 ×ˢ compactCovering P i.2 := by
        rw [iUnion_prod, hKu, iUnion_compactCovering]
      rw [this]
      exact isSigmaCompact_iUnion_of_isCompact _ (fun i => (hKc i.1).prod (isCompact_compactCovering P i.2))
    have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp hσ
    let t : U → Set F := fun q => Metric.ball (f q) (ε q) ∩
      (if b1 ≤ (q : L × P).1 then {h (q : L × P).2} else univ)
    have htc : ∀ q, Convex ℝ (t q) := fun q => (convex_ball _ _).inter (by
      split_ifs
      exacts [convex_singleton _, convex_univ])
    have hval : ContMDiff ((I.prod J)) (I.prod J) ∞ (fun r : U => (r : L × P)) := contMDiff_subtype_val
    obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I.prod J) (n := (⊤ : ℕ∞)) htc (by
      intro q
      by_cases hq : b < (q : L × P).1
      · refine ⟨{r : U | b < (r : L × P).1}, ?_, fun r => h (r : L × P).2, ?_, ?_⟩
        · exact IsOpen.mem_nhds (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)) hq
        · exact (h.contMDiff.comp (contMDiff_snd.comp hval)).contMDiffOn
        · intro r hr
          have hr' : b ≤ (r : L × P).1 := le_of_lt hr
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball]
            have e1 := hbf _ hr' (r : L × P).2
            have e2 := hbe _ hr' (r : L × P).2
            simp only [Prod.mk.eta] at e1 e2
            rw [e1, e2]
            exact hh _
          · split_ifs
            · rfl
            · trivial
      · push Not at hq
        refine ⟨{r : U | (r : L × P).1 < b1 ∧ dist (f q) (f r) < ε r}, ?_, fun _ => f q,
          contMDiffOn_const, ?_⟩
        · apply IsOpen.mem_nhds
          · exact (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
              (isOpen_lt (continuous_const.dist (hf.comp continuous_subtype_val))
                (hε.comp continuous_subtype_val))
          · exact ⟨lt_of_le_of_lt hq hb1, by simpa using he q⟩
        · intro r hr
          refine ⟨hr.2, ?_⟩
          rw [if_neg (not_le.2 hr.1)]
          trivial)
    let g : L × P → F := fun p => if hp : p.1 < b1 then G ⟨p, hU p (hp.trans hb12)⟩ else h p.2
    have hGU : ∀ r : U, b1 ≤ (r : L × P).1 → G r = h (r : L × P).2 := by
      intro r hr
      have := (hG r).2
      simp only [if_pos hr, mem_singleton_iff] at this
      exact this
    refine ⟨g, h, b1, ?_, h.contMDiff, ?_, ?_⟩
    · intro p
      by_cases hp : p.1 < b2
      · have key : (fun r : U => g r) = G := by
          funext r
          by_cases hr : (r : L × P).1 < b1
          · simp only [g, dif_pos hr]
          · simp only [g, dif_neg hr]
            exact (hGU r (not_lt.1 hr)).symm
        have := G.contMDiff ⟨p, hU p hp⟩
        rw [← key] at this
        exact (contMDiffAt_subtype_iff (x := (⟨p, hU p hp⟩ : U))).mp this
      · have hev : g =ᶠ[𝓝 p] fun r => h r.2 := by
          have hm : {r : L × P | b1 < r.1} ∈ 𝓝 p :=
            IsOpen.mem_nhds (isOpen_lt continuous_const continuous_fst)
              (lt_of_lt_of_le hb12 (not_lt.1 hp))
          filter_upwards [hm] with r hr
          simp only [g, dif_neg (not_lt.2 (le_of_lt hr))]
        exact ((h.contMDiff.comp contMDiff_snd).contMDiffAt).congr_of_eventuallyEq hev
    · intro p
      by_cases hp : p.1 < b1
      · simp only [g, dif_pos hp]
        exact (hG _).1
      · simp only [g, dif_neg hp]
        have hp' : b ≤ p.1 := le_trans (le_of_lt hb1) (not_lt.1 hp)
        have e1 := hbf _ hp' p.2
        have e2 := hbe _ hp' p.2
        simp only [Prod.mk.eta] at e1 e2
        rw [e1, e2]
        exact hh _
    · intro x hx y
      simp only [g, dif_neg (not_lt.2 hx)]
