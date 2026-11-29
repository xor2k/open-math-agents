import OMAStatements.S_mo_183123
import Mathlib

namespace OMA.P_mo_183123

open Filter Topology Set

/-- the set of pairs of reals with rational difference -/
def S : Set (ℝ × ℝ) := {p | ∃ q : ℚ, p.1 - p.2 = (q : ℝ)}

lemma measurable_ind :
    @Measurable (ℝ × ℝ) ℝ (borel (ℝ × ℝ)) (borel ℝ) (S.indicator (fun _ => (1 : ℝ))) := by
  letI : MeasurableSpace (ℝ × ℝ) := borel (ℝ × ℝ)
  haveI : BorelSpace (ℝ × ℝ) := ⟨rfl⟩
  have hS : MeasurableSet S := by
    have : S = ⋃ q : ℚ, {p : ℝ × ℝ | p.1 - p.2 = (q : ℝ)} := by
      ext p; simp [S]
    rw [this]
    refine MeasurableSet.iUnion fun q => IsClosed.measurableSet ?_
    exact isClosed_eq (continuous_fst.sub continuous_snd) continuous_const
  exact (measurable_const (a := (1 : ℝ))).indicator hS

/-- The sections of the approximating sums cannot converge to the indicator of a coset of
the rationals at every point, by the Baire property of the sets F. -/
lemma key (m : ℕ → ℕ) (E F : (n : ℕ) → Fin (m n) → Set ℝ) (b : (n : ℕ) → Fin (m n) → ℝ)
    (hF : ∀ n k, MeasurableSet (F n k))
    (h : ∀ x y : ℝ, Tendsto
      (fun n => ∑ k : Fin (m n), (E n k ×ˢ F n k).indicator (fun _ => b n k) (x, y))
      atTop (𝓝 (S.indicator (fun _ => (1 : ℝ)) (x, y)))) : False := by
  -- open sets equal to F and to its complement up to meagre sets
  have h1 : ∀ n k, ∃ u : Set ℝ, IsOpen u ∧ F n k =ᶠ[residual ℝ] u :=
    fun n k => (hF n k).residualEq_isOpen
  have h2 : ∀ n k, ∃ u : Set ℝ, IsOpen u ∧ (F n k)ᶜ =ᶠ[residual ℝ] u :=
    fun n k => (hF n k).compl.residualEq_isOpen
  choose U hU hFU using h1
  choose U' hU' hFU' using h2
  set C : Set ℝ := {y | ∀ n k, (y ∈ F n k ↔ y ∈ U n k) ∧ (y ∈ (F n k)ᶜ ↔ y ∈ U' n k)} with hC
  have hCres : C ∈ residual ℝ := by
    have : ∀ᶠ y in residual ℝ, ∀ n k,
        (y ∈ F n k ↔ y ∈ U n k) ∧ (y ∈ (F n k)ᶜ ↔ y ∈ U' n k) := by
      rw [eventually_countable_forall]
      intro n
      rw [eventually_countable_forall]
      intro k
      exact (hFU n k).mem_iff.and (hFU' n k).mem_iff
    exact this
  -- a point x all of whose rational translates lie in C
  have hx : ∃ x : ℝ, ∀ q : ℚ, x - (q : ℝ) ∈ C := by
    have : ∀ᶠ x in residual ℝ, ∀ q : ℚ, x - (q : ℝ) ∈ C := by
      rw [eventually_countable_forall]
      intro q
      have ht : Tendsto (fun x : ℝ => x - (q : ℝ)) (residual ℝ) (residual ℝ) :=
        tendsto_residual_of_isOpenMap (continuous_id.sub continuous_const)
          (Homeomorph.subRight (q : ℝ)).isOpenMap
      exact ht hCres
    exact (dense_of_mem_residual this).nonempty
  obtain ⟨x, hx⟩ := hx
  set g : ℕ → ℝ → ℝ :=
    fun n y => ∑ k : Fin (m n), (E n k ×ˢ F n k).indicator (fun _ => b n k) (x, y) with hg
  set T : Set ℝ := Set.range (fun q : ℚ => x - (q : ℝ)) with hT
  -- limits of the sections
  have lim1 : ∀ y ∈ T, Tendsto (fun n => g n y) atTop (𝓝 1) := by
    intro y hy
    obtain ⟨q, rfl⟩ := hy
    have := h x (x - (q : ℝ))
    have hmem : (x, x - (q : ℝ)) ∈ S := ⟨q, by simp⟩
    rw [Set.indicator_of_mem hmem] at this
    exact this
  have lim0 : ∀ y, y ∉ T → Tendsto (fun n => g n y) atTop (𝓝 0) := by
    intro y hy
    have := h x y
    have hmem : (x, y) ∉ S := by
      rintro ⟨q, hq⟩
      exact hy ⟨q, by simp only at hq; linarith⟩
    rw [Set.indicator_of_notMem hmem] at this
    exact this
  -- each section is locally constant on C
  have loc : ∀ n, ∀ y ∈ C, ∃ O : Set ℝ, IsOpen O ∧ y ∈ O ∧ ∀ y' ∈ O ∩ C, g n y' = g n y := by
    intro n y hy
    classical
    refine ⟨⋂ k : Fin (m n), if y ∈ F n k then U n k else U' n k, ?_, ?_, ?_⟩
    · refine isOpen_iInter_of_finite fun k => ?_
      split_ifs
      · exact hU n k
      · exact hU' n k
    · rw [Set.mem_iInter]
      intro k
      split_ifs with hk
      · exact ((hy n k).1).1 hk
      · exact ((hy n k).2).1 hk
    · rintro y' ⟨hy'O, hy'C⟩
      rw [Set.mem_iInter] at hy'O
      have hiff : ∀ k, (y' ∈ F n k ↔ y ∈ F n k) := by
        intro k
        have hk := hy'O k
        by_cases hyk : y ∈ F n k
        · rw [if_pos hyk] at hk
          exact ⟨fun _ => hyk, fun _ => ((hy'C n k).1).2 hk⟩
        · rw [if_neg hyk] at hk
          have : y' ∈ (F n k)ᶜ := ((hy'C n k).2).2 hk
          exact ⟨fun h' => absurd h' this, fun h' => absurd h' hyk⟩
      simp only [hg]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Set.indicator, Set.mem_prod, hiff k]
  -- the open sets W N
  set W : ℕ → Set ℝ := fun N =>
    {y | ∃ O : Set ℝ, IsOpen O ∧ y ∈ O ∧ ∀ y' ∈ O ∩ C, ∃ n, N ≤ n ∧ (1 / 2 : ℝ) < g n y'} with hW
  have hWopen : ∀ N, IsOpen (W N) := by
    intro N
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨O, hO, hyO, hprop⟩
    exact ⟨O, fun z hz => ⟨O, hO, hz, hprop⟩, hO, hyO⟩
  have hTW : ∀ N, T ⊆ W N := by
    intro N y hy
    have hyC : y ∈ C := by
      obtain ⟨q, rfl⟩ := hy
      exact hx q
    have hev : ∀ᶠ n in atTop, (1 / 2 : ℝ) < g n y :=
      (lim1 y hy).eventually (lt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop N)).exists
    obtain ⟨O, hO, hyO, hconst⟩ := loc n y hyC
    exact ⟨O, hO, hyO, fun y' hy' => ⟨n, hn2, by rw [hconst y' hy']; exact hn1⟩⟩
  have hTdense : Dense T := by
    have h3 : DenseRange (fun q : ℚ => ((q : ℝ))) := Rat.denseRange_cast
    have h4 : DenseRange (fun z : ℝ => x - z) := (Homeomorph.subLeft x).surjective.denseRange
    exact h4.comp h3 (continuous_const.sub continuous_id)
  have hWres : (⋂ N, W N) ∈ residual ℝ := by
    rw [countable_iInter_mem]
    intro N
    exact residual_of_dense_open (hWopen N) (hTdense.mono (hTW N))
  have hTres : Tᶜ ∈ residual ℝ := by
    have : Tᶜ = ⋂ q : ℚ, ({x - (q : ℝ)}ᶜ : Set ℝ) := by
      ext y
      simp only [hT, Set.mem_compl_iff, Set.mem_range, Set.mem_iInter, Set.mem_singleton_iff,
        not_exists]
      exact ⟨fun h' q e => h' q e.symm, fun h' q e => h' q e.symm⟩
    rw [this, countable_iInter_mem]
    intro q
    exact residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton _)
  obtain ⟨y, ⟨hyC, hyW⟩, hyT⟩ :=
    (dense_of_mem_residual (inter_mem (inter_mem hCres hWres) hTres)).nonempty
  have hev : ∀ᶠ n in atTop, g n y < (1 / 2 : ℝ) :=
    (lim0 y hyT).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [Set.mem_iInter] at hyW
  obtain ⟨O, _, hyO, hprop⟩ := hyW N
  obtain ⟨n, hn1, hn2⟩ := hprop y ⟨hyO, hyC⟩
  exact absurd (hN n hn1) (not_lt.mpr hn2.le)

end OMA.P_mo_183123

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_183123.main) := by
  intro hmain
  haveI : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  haveI : SecondCountableTopology (Multiplicative ℝ) :=
    inferInstanceAs (SecondCountableTopology ℝ)
  obtain ⟨m, E, F, b, hmeas, hlim⟩ := hmain (Multiplicative ℝ) ℝ
    (OMA.P_mo_183123.S.indicator (fun _ => (1 : ℝ))) OMA.P_mo_183123.measurable_ind
  exact OMA.P_mo_183123.key m E F b (fun n k => (hmeas n k).2) (fun x y => hlim (x, y))
