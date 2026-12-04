import OMAStatements.S_mo_346888
open OMA.S_mo_346888
open Filter Set

lemma OMA.mo346888_index_embedding (A : Type) [Infinite A] : Nonempty ((A × ℕ) ↪ A) := by
  apply Cardinal.lift_mk_le'.mp
  simp only [Cardinal.lift_id, Cardinal.mk_prod, Cardinal.mk_nat]
  have h := Cardinal.aleph0_le_mk A
  rw [Cardinal.mul_eq_left h h (ne_of_gt Cardinal.aleph0_pos)]

theorem OMA.solution : type_of% @OMA.S_mo_346888.main := by
  intro A hA
  classical
  constructor
  · intro h hs
    obtain ⟨s, hs⟩ := hs
    let f : ℕ → A → ℝ := fun n a => if n ∈ s a then 0 else 1
    have hf (a : A) : TotallyBounded (range fun n => f n a) := by
      have hfinite : ({0, 1} : Set ℝ).Finite := (finite_singleton 1).insert 0
      apply hfinite.totallyBounded.subset
      rintro x ⟨n, rfl⟩
      by_cases hn : n ∈ s a <;> simp [f, hn]
    obtain ⟨σ, g, hσ, hg⟩ := h ℝ f hf
    obtain ⟨a, h0, h1⟩ := hs σ hσ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hg a) (1 / 2) (by norm_num)
    obtain ⟨n, hnN, hn⟩ := frequently_atTop.mp h0 N
    obtain ⟨m, hmN, hm⟩ := frequently_atTop.mp h1 N
    have hleft : dist (0 : ℝ) (g a) < 1 / 2 := by simpa [f, hn] using hN n hnN
    have hright : dist (1 : ℝ) (g a) < 1 / 2 := by simpa [f, hm] using hN m hmN
    have htriangle := dist_triangle (0 : ℝ) (g a) 1
    rw [dist_comm (g a) 1] at htriangle
    have hdist : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
    linarith
  · intro h X _ _ _ f hf
    let B := TopologicalSpace.countableBasis X
    let : Countable B := TopologicalSpace.countable_countableBasis X
    have hBasis : TopologicalSpace.IsTopologicalBasis B :=
      TopologicalSpace.isBasis_countableBasis X
    obtain ⟨index, hindex⟩ := exists_injective_nat B
    obtain ⟨e⟩ := OMA.mo346888_index_embedding A
    let code : A × B → A := fun p => e (p.1, index p.2)
    have hcode : Function.Injective code := by
      intro p q hpq
      have he := e.injective hpq
      have hfirst : p.1 = q.1 := congrArg (fun r : A × ℕ => r.1) he
      have hsecond : index p.2 = index q.2 := congrArg (fun r : A × ℕ => r.2) he
      exact Prod.ext hfirst (hindex hsecond)
    let tests : A × B → Set ℕ := fun p => {n | f n p.1 ∈ (p.2 : Set X)}
    let s : A → Set ℕ := Function.extend code tests (fun _ => ∅)
    have hs (p : A × B) : s (code p) = tests p := hcode.extend_apply _ _ _
    have hex : ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ p : A × B, (∃ᶠ n in atTop, σ n ∈ tests p) →
          ∀ᶠ n in atTop, σ n ∈ tests p := by
      by_contra hbad
      apply h
      refine ⟨s, ?_⟩
      intro σ hσ
      by_contra hsplit
      apply hbad
      refine ⟨σ, hσ, ?_⟩
      intro p hp
      by_contra hpe
      apply hsplit
      refine ⟨code p, ?_⟩
      rw [hs p]
      refine ⟨hp, ?_⟩
      intro hall
      exact hpe (hall.mono fun _ hn => not_not.mp hn)
    obtain ⟨σ, hσ, htests⟩ := hex
    have hlimits (a : A) : ∃ x : X, Tendsto (fun n => f (σ n) a) atTop (nhds x) := by
      let u : ℕ → X := fun n => f (σ n) a
      have hc : IsCompact (closure (range fun n => f n a)) := by
        exact isCompact_iff_totallyBounded_isComplete.mpr
          ⟨(hf a).closure, isClosed_closure.isComplete⟩
      have hu (n : ℕ) : u n ∈ closure (range fun n => f n a) :=
        subset_closure ⟨σ n, rfl⟩
      obtain ⟨x, _, τ, hτ, ht⟩ := hc.isSeqCompact hu
      refine ⟨x, ?_⟩
      show map u atTop ≤ nhds x
      intro U hU
      obtain ⟨V, hVB, hxV, hVU⟩ := hBasis.mem_nhds_iff.mp hU
      let p : A × B := (a, ⟨V, hVB⟩)
      have hV : V ∈ nhds x := (hBasis.isOpen hVB).mem_nhds hxV
      have hev : ∀ᶠ n in atTop, u (τ n) ∈ V := ht hV
      have hfreq : ∃ᶠ n in atTop, u n ∈ V := by
        apply frequently_atTop.mpr
        intro k
        have hk : ∀ᶠ i in atTop, k ≤ τ i := hτ.tendsto_atTop (eventually_ge_atTop k)
        obtain ⟨i, hi, hi'⟩ := (hk.and hev).exists
        exact ⟨τ i, hi, hi'⟩
      exact (htests p hfreq).mono fun n hn => hVU hn
    choose g hg using hlimits
    exact ⟨σ, g, hσ, hg⟩
