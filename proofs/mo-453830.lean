import OMAStatements.S_mo_453830

open OMA.S_mo_453830

namespace MO453830

def constantOp (a : ℝ) : BasicOp :=
  ⟨0, fun _ => a, continuous_const⟩

def unaryOp (h : ℝ → ℝ) (hh : Continuous h) : BasicOp :=
  ⟨1, fun z => h (z 0), hh.comp (continuous_apply (0 : Fin 1))⟩

def testOp (ε : ℝ) : BasicOp :=
  ⟨2, fun z => max (ε - dist (z 0) (z 1)) 0,
    (continuous_const.sub ((continuous_apply (0 : Fin 2)).dist (continuous_apply (1 : Fin 2)))).max continuous_const⟩

def signature (a ε : ℝ) (h : ℝ → ℝ) (hh : Continuous h) : List BasicOp :=
  [constantOp a, constantOp 0, unaryOp h hh, testOp ε]

def sentence (a ε : ℝ) (h : ℝ → ℝ) (hh : Continuous h) : UESentence (signature a ε h hh) where
  universalArity := 0
  existentialArity := 1
  body :=
    let y : Term (signature a ε h hh) (Sum (Fin 0) (Fin 1)) := .var (.inr 0)
    let c : Term (signature a ε h hh) (Sum (Fin 0) (Fin 1)) := .basic ⟨0, by change _ < 4; decide⟩ (fun j => Fin.elim0 j)
    let zero : Term (signature a ε h hh) (Sum (Fin 0) (Fin 1)) := .basic ⟨1, by change _ < 4; decide⟩ (fun j => Fin.elim0 j)
    .and (.eq (.basic ⟨2, by change _ < 4; decide⟩ (fun _ => y)) zero)
      (.and (.not (.eq y c))
        (.not (.eq (.basic ⟨3, by change _ < 4; decide⟩ (by
          change Fin 2 → _
          exact ![Term.distinguished y, Term.distinguished c])) zero)))

lemma sentence_iff (a ε : ℝ) (S : Set ℝ) (hS : IsClosed S) (hneS : S.Nonempty) (g : ℝ → ℝ) :
    (sentence a ε (fun z => Metric.infDist z S) (Metric.continuous_infDist_pt S)).Holds g ↔ ∃ z ∈ S, z ≠ a ∧ dist (g z) (g a) < ε := by
  have hm (z : ℝ) : Metric.infDist z S = 0 ↔ z ∈ S := by
    calc
      _ ↔ z ∈ closure S := (Metric.mem_closure_iff_infDist_zero hneS).symm
      _ ↔ _ := by rw [hS.closure_eq]
  have ht (z : ℝ) : max (ε - dist (g z) (g a)) 0 ≠ 0 ↔ dist (g z) (g a) < ε := by
    calc
      _ ↔ 0 < max (ε - dist (g z) (g a)) 0 :=
        ⟨fun h => lt_of_le_of_ne (le_max_right _ _) h.symm, ne_of_gt⟩
      _ ↔ _ := by simp
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h (fun _ => 0)
    change Metric.infDist (y (0 : Fin 1)) S = 0 ∧
      (y (0 : Fin 1) ≠ a ∧ max (ε - dist (g (y (0 : Fin 1))) (g a)) 0 ≠ 0) at hy
    exact ⟨y (0 : Fin 1), (hm _).1 hy.1, hy.2.1, (ht _).1 hy.2.2⟩
  · rintro ⟨z, hz, hza, hzε⟩ x
    refine ⟨fun _ => z, ?_⟩
    change Metric.infDist z S = 0 ∧
      (z ≠ a ∧ max (ε - dist (g z) (g a)) 0 ≠ 0)
    exact ⟨(hm _).2 hz, hza, (ht _).2 hzε⟩

end MO453830

theorem OMA.solution : type_of% @OMA.S_mo_453830.main := by
  classical
  intro f
  constructor
  · intro hf
    by_contra hn
    rw [continuous_iff_continuousAt] at hn
    push Not at hn
    obtain ⟨a, ha⟩ := hn
    rw [Metric.continuousAt_iff] at ha
    push Not at ha
    obtain ⟨ε, hε, ha⟩ := ha
    have hex (n : ℕ) : ∃ z : ℝ, dist z a < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f z) (f a) :=
      ha _ (by positivity)
    choose u hu hbad using hex
    have hlim : Filter.Tendsto u Filter.atTop (nhds a) := by
      apply Metric.tendsto_atTop.2
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn => (hu n).trans ?_⟩
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hnd : 1 / δ < (n : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ (by positivity)).2 ((div_lt_iff₀ hδ).1 hnd |>.trans_eq (mul_comm _ _))
    let S : Set ℝ := insert a (Set.range u)
    have hS : IsClosed S := by
      apply IsCompact.isClosed
      exact hlim.isCompact_insert_range
    have hneS : S.Nonempty := ⟨a, Set.mem_insert _ _⟩
    let s := MO453830.sentence a ε (fun z => Metric.infDist z S) (Metric.continuous_infDist_pt S)
    have hall (g : ℝ → ℝ) (hg : Continuous g) : s.Holds g := by
      apply (MO453830.sentence_iff a ε S hS hneS g).2
      obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := a)) ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim δ hδ
      have hne : u N ≠ a := by
        intro he
        have hb := hbad N
        rw [he, dist_self] at hb
        exact (not_le_of_gt hε) hb
      exact ⟨u N, Set.mem_insert_of_mem _ (Set.mem_range_self N), hne,
        hδg (hN N le_rfl)⟩
    obtain ⟨z, hz, hza, hzε⟩ :=
      (MO453830.sentence_iff a ε S hS hneS f).1 (hf _ _ hall)
    have hr : z ∈ Set.range u := (Set.mem_insert_iff.1 hz).resolve_left hza
    obtain ⟨n, rfl⟩ := hr
    exact (not_lt_of_ge (hbad n)) hzε
  · intro hf σ s hs
    exact hs f hf
