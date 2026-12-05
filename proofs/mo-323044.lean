import OMAStatements.S_mo_323044
open OMA.S_mo_323044
open scoped ContDiff

private lemma oma_continuousOn {X : Type} {P : Plots X} {n : ℕ}
    {U : Set (E n)} {p : E n → X} (hU : IsOpen U) (hp : P n U p) :
    letI : TopologicalSpace X := functionTopology (functions P)
    ContinuousOn p U := by
  letI : TopologicalSpace X := functionTopology (functions P)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_generateFrom_iff.mpr
  rintro s ⟨g, hg, V, hV, rfl⟩
  have hc := continuousOn_iff_continuous_domRestrict.mp (hg n U hU p hp).continuousOn
  exact hV.preimage hc

private lemma oma_open {X : Type} {P : Plots X} {s : Set X}
    (hs : (functionTopology (functions P)).IsOpen s) : plotOpen P s := by
  letI : TopologicalSpace X := functionTopology (functions P)
  intro n U hU p hp
  exact (oma_continuousOn hU hp).isOpen_inter_preimage hU hs

private lemma oma_sikorski {X : Type} {P : Plots X} (hP : IsDiffeology P) :
    IsSikorski (functions P) := by
  constructor
  · intro n f h hf hh m U hU p hp
    have hc : ContDiffOn ℝ ∞ (fun x => fun i => f i (p x)) U :=
      contDiffOn_pi.mpr (fun i => hf i m U hU p hp)
    exact hh.contDiffOn.comp hc (Set.mapsTo_univ _ _)
  · intro g hg n U hU p hp
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨V, hV, hxV, f, hf, heq⟩ := hg (p x)
    let W := U ∩ p ⁻¹' V
    have hW : IsOpen W := oma_open hV n U hU p hp
    have hWU : W ⊆ U := Set.inter_subset_left
    have hpW : P n W p :=
      hP.2.2.1 n n U W hU hW p id hWU contDiff_id.contDiffOn hp
    refine ⟨W, hW, ⟨hx, hxV⟩, ?_⟩
    rw [Set.inter_eq_right.mpr hWU]
    exact (hf n W hW p hpW).congr (fun y hy => heq hy.2)

private lemma oma_diffeology {X : Type} (F : Family X) : IsDiffeology (plots F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U hU x g hg
    exact contDiffOn_const
  · intro n U hU p q heq hp g hg
    exact (hp g hg).congr (fun x hx => congrArg g (heq hx).symm)
  · intro n m U V hU hV p f hmap hf hp g hg
    exact (hp g hg).comp hf hmap
  · intro n U hU p hp g hg
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨V, hV, hxV, hVU, hpV⟩ := hp x hx
    refine ⟨V, hV, hxV, ?_⟩
    rw [Set.inter_eq_right.mpr hVU]
    exact hpV g hg

private def oma_all : Plots Bool := fun _ _ _ => True

private def oma_upper : Plots Bool := fun _ U p => IsOpen (U ∩ p ⁻¹' {true})

private lemma oma_all_diffeology : IsDiffeology oma_all := by
  exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

private lemma oma_upper_diffeology : IsDiffeology oma_upper := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U hU x
    cases x
    · simpa [oma_upper] using (isOpen_empty : IsOpen (∅ : Set (E n)))
    · simpa [oma_upper] using hU
  · intro n U hU p q heq hp
    change IsOpen (U ∩ q ⁻¹' {true})
    change IsOpen (U ∩ p ⁻¹' {true}) at hp
    convert hp using 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact and_congr_right (fun hx => by rw [heq hx])
  · intro n m U V hU hV p f hmap hf hp
    change IsOpen (U ∩ p ⁻¹' {true}) at hp
    change IsOpen (V ∩ (p ∘ f) ⁻¹' {true})
    have heq : V ∩ (p ∘ f) ⁻¹' {true} = V ∩ f ⁻¹' (U ∩ p ⁻¹' {true}) := by
      apply Set.ext
      intro x
      exact ⟨fun h => ⟨h.1, hmap h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [heq]
    exact hf.continuousOn.isOpen_inter_preimage hV hp
  · intro n U hU p hp
    change IsOpen (U ∩ p ⁻¹' {true})
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨V, hV, hxV, hVU, hpV⟩ := hp x hx.1
    change IsOpen (V ∩ p ⁻¹' {true}) at hpV
    exact Filter.mem_of_superset (hpV.mem_nhds ⟨hxV, hx.2⟩)
      (fun y hy => ⟨hVU hy.1, hy.2⟩)

private noncomputable def oma_step (b : Bool) (x : E 1) : Bool :=
  if x 0 = 0 then b else !b

private def oma_line (t : ℝ) : E 1 := fun _ => t

private lemma oma_line_continuous : Continuous oma_line :=
  continuous_pi (fun _ => continuous_id)

private lemma oma_upper_constant {g : Bool → ℝ} (hg : functions oma_upper g) :
    g false = g true := by
  by_contra hne
  have hp : oma_upper 1 Set.univ (oma_step false) := by
    change IsOpen (Set.univ ∩ oma_step false ⁻¹' {true})
    rw [Set.univ_inter]
    have heq : oma_step false ⁻¹' {true} =
        (fun x : E 1 => x 0) ⁻¹' {y : ℝ | y ≠ 0} := by
      ext x
      by_cases h : x 0 = 0 <;> simp [oma_step, h]
    rw [heq]
    exact (isOpen_ne (x := (0 : ℝ))).preimage (continuous_apply (0 : Fin 1))
  have hc : Continuous (g ∘ oma_step false) :=
    continuousOn_univ.mp (hg 1 Set.univ isOpen_univ _ hp).continuousOn
  have hopen := (isOpen_ne (x := g true)).preimage (hc.comp oma_line_continuous)
  have heq : ((g ∘ oma_step false) ∘ oma_line) ⁻¹' {y | y ≠ g true} = {0} := by
    ext t
    by_cases h : t = 0 <;> simp [oma_step, oma_line, h, hne]
  rw [heq] at hopen
  exact not_isOpen_singleton 0 hopen

private lemma oma_functions_eq : functions oma_all = functions oma_upper := by
  funext g
  apply propext
  constructor
  · intro hg n U hU p hp
    exact hg n U hU p trivial
  · intro hg n U hU p hp
    have heq := oma_upper_constant hg
    apply (contDiffOn_const (c := g true)).congr
    intro x hx
    cases h : p x <;> simp [h, heq]

private lemma oma_all_not_open : ¬ plotOpen oma_all {true} := by
  intro h
  have ho := h 1 Set.univ isOpen_univ (oma_step true) trivial
  rw [Set.univ_inter] at ho
  have ho' := ho.preimage oma_line_continuous
  have heq : oma_line ⁻¹' (oma_step true ⁻¹' {true}) = {0} := by
    ext t
    by_cases ht : t = 0 <;> simp [oma_step, oma_line, ht]
  rw [heq] at ho'
  exact not_isOpen_singleton 0 ho'

theorem OMA.solution : type_of% @OMA.S_mo_323044.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X P hP
    exact ⟨oma_sikorski hP, fun s hs => oma_open hs⟩
  · intro X F hF
    exact oma_diffeology F
  · intro X P F
    constructor
    · intro h n U hU p hp g hg
      exact h g hg n U hU p hp
    · intro h g hg n U hU p hp
      exact h n U hU p hp g hg
  · refine ⟨oma_all, oma_upper, oma_all_diffeology, oma_upper_diffeology,
      oma_functions_eq, fun _ _ _ _ hp => hp, oma_all_not_open, ?_⟩
    rw [← oma_functions_eq]
    exact fun h => oma_all_not_open (oma_open h)
