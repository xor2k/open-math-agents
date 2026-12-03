import OMAStatements.S_mo_259963

open OMA.S_mo_259963
open Topology

lemma mo259963_finite_pi0_of_cw {K : Type} [TopologicalSpace K]
    [CWComplex (Set.univ : Set K)] (hK : CWComplex.Finite (Set.univ : Set K)) :
    Finite (ZerothHomotopy K) := by
  let Cells := RelCWComplex.cell (Set.univ : Set K)
  letI : Finite (Σ n : ℕ, Cells n) :=
    (RelCWComplex.finite_iff_finite_cells
      (C := (Set.univ : Set K)) (D := (∅ : Set K))).mp hK
  let center : (Σ n : ℕ, Cells n) → ZerothHomotopy K := fun i =>
    ZerothHomotopy.mk (RelCWComplex.map (C := (Set.univ : Set K)) i.1 i.2 0)
  apply Finite.of_surjective center
  intro c
  obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective c
  have hcover :
      (⋃ n : ℕ, ⋃ i : Cells n, RelCWComplex.closedCell
        (C := (Set.univ : Set K)) n i) = Set.univ :=
    CWComplex.union
  have hz : z ∈ (Set.univ : Set K) := Set.mem_univ z
  rw [← hcover] at hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
  have hball : IsPathConnected (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall _ _).isPathConnected ⟨0, by simp⟩
  have hcell :
      IsPathConnected (RelCWComplex.closedCell (C := (Set.univ : Set K)) n i) :=
    hball.image' (RelCWComplex.continuousOn (C := (Set.univ : Set K)) n i)
  have hc := RelCWComplex.map_zero_mem_closedCell (C := (Set.univ : Set K)) n i
  exact ⟨⟨n, i⟩, ZerothHomotopy.sound (hcell.joinedIn _ hc z hi).somePath⟩

lemma mo259963_finite_pi0_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : WeaklyEquiv X Y) : Finite (ZerothHomotopy X) ↔ Finite (ZerothHomotopy Y) := by
  let S := Σ T : Type, TopologicalSpace T
  let R : S → S → Prop := fun A B =>
    letI := A.2
    letI := B.2
    ∃ f : C(A.1, B.1), IsWeakHomotopyEquiv f
  let P (A : S) := Finite (@ZerothHomotopy A.1 A.2)
  have aux : ∀ {A B : S}, Relation.EqvGen R A B → (P A ↔ P B) := by
    intro A B hab
    induction hab with
    | rel A B hab =>
      letI := A.2
      letI := B.2
      change ∃ f : C(A.1, B.1), IsWeakHomotopyEquiv f at hab
      obtain ⟨f, hf⟩ := hab
      constructor
      · intro hA
        letI : Finite (ZerothHomotopy A.1) := hA
        exact Finite.of_surjective (pi0Map f) hf.1.2
      · intro hB
        letI : Finite (ZerothHomotopy B.1) := hB
        exact Finite.of_injective (pi0Map f) hf.1.1
    | refl A => exact Iff.rfl
    | symm A B hab ih => exact ih.symm
    | trans A B D hab hbd ihab ihbd => exact ihab.trans ihbd
  exact aux (A := ⟨X, inferInstance⟩) (B := ⟨Y, inferInstance⟩) h

lemma mo259963_finite_pi0_of_weakly_equiv {X : Type} [TopologicalSpace X]
    (h : IsWeaklyEquivToFiniteCW X) : Finite (ZerothHomotopy X) := by
  obtain ⟨K, tK, cK, hK, hXK⟩ := h
  letI : TopologicalSpace K := tK
  letI : CWComplex (Set.univ : Set K) := cK
  exact (mo259963_finite_pi0_iff hXK).mpr (mo259963_finite_pi0_of_cw hK)

lemma mo259963_covering_is_serre {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : IsCoveringMap p) : IsSerreFibration p := by
  refine ⟨hp.continuous, ?_⟩
  intro k H f h₀
  exact ⟨hp.liftHomotopy H f h₀, hp.liftHomotopy_lifts H f h₀,
    hp.liftHomotopy_zero H f h₀⟩

lemma mo259963_surjective_over_covering {X E B : Type}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace B] [PathConnectedSpace E]
    {p : E → B} {q : X → B} (hp : IsCoveringMap p) (hq : IsSerreFibration q)
    (f : C(X, E)) (hf : ∀ a, p (f a) = q a) (x : X) : Function.Surjective f := by
  intro y
  let γ : Path (f x) y := (PathConnectedSpace.joined (f x) y).somePath
  let H : C(unitInterval × (Fin 0 → unitInterval), B) :=
    ⟨fun v => p (γ v.1), hp.continuous.comp (γ.continuous.comp continuous_fst)⟩
  let f₀ : C((Fin 0 → unitInterval), X) := ContinuousMap.const _ x
  have h₀ (z : Fin 0 → unitInterval) : H (0, z) = q (f₀ z) :=
    (congrArg p γ.source).trans (hf x)
  obtain ⟨L, hL, hL₀⟩ := hq.2 0 H f₀ h₀
  let z : Fin 0 → unitInterval := fun _ => 0
  let δ : unitInterval → X := fun t => L (t, z)
  have hδ : Continuous δ := L.continuous.comp (continuous_id.prodMk continuous_const)
  have hcomp : p ∘ (f ∘ δ) = p ∘ (γ : unitInterval → E) := by
    funext t
    exact (hf (δ t)).trans (congrFun hL (t, z))
  have hstart : (f ∘ δ) 0 = γ 0 :=
    (congrArg f (hL₀ z)).trans γ.source.symm
  have heq : f ∘ δ = (γ : unitInterval → E) :=
    hp.eq_of_comp_eq (f.continuous.comp hδ) γ.continuous hcomp 0 hstart
  exact ⟨δ 1, (congrFun heq 1).trans γ.target⟩

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_259963.main := by
  classical
  intro h
  let p : ℝ → AddCircle (1 : ℝ) := fun r => (r : AddCircle (1 : ℝ))
  have hp : IsCoveringMap p := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨En, tEn, q, g, Φ, hq, _, hover, hweak, hfinite⟩ :=
    h ℝ (AddCircle (1 : ℝ)) p (mo259963_covering_is_serre hp)
  letI : ∀ n, TopologicalSpace (En n) := tEn
  obtain ⟨c, _⟩ := hweak.1.2 (ZerothHomotopy.mk (0 : ℝ))
  obtain ⟨u, _⟩ := ZerothHomotopy.mk_surjective c
  let transitions : (i : ℕ) → En i → En (i + 1) := fun i => g i
  obtain ⟨⟨n, x, t⟩, _⟩ :=
    Quot.exists_rep (r := TelescopeRel En transitions) u
  let j : C(En n, MappingTelescope En transitions) :=
    ⟨fun a => Quot.mk (TelescopeRel En transitions) ⟨n, a, 0⟩, by
      have hs : Continuous (@Sigma.mk ℕ (fun i => En i × unitInterval) n) :=
        @continuous_sigmaMk ℕ (fun i => En i × unitInterval) (fun i => inferInstance) n
      exact (continuous_quot_mk (r := TelescopeRel En transitions)).comp
        (hs.comp (continuous_id.prodMk continuous_const))⟩
  let f : C(En n, ℝ) := Φ.comp j
  have hf (a : En n) : p (f a) = q n a := hover n a 0
  have hsurj := mo259963_surjective_over_covering hp (hq n) f hf x
  let F := {a : En n // q n a = 0}
  let value : F → ℝ := fun a => f a.1
  have hvalue : Continuous value := f.continuous.comp continuous_subtype_val
  have hfiber (a : F) : p (value a) = 0 := (hf a.1).trans a.2
  have hpath {a b : F} (γ : Path a b) : value a = value b := by
    have hc := hp.const_of_comp (hvalue.comp γ.continuous)
      (fun s t => (hfiber (γ s)).trans (hfiber (γ t)).symm)
      (0 : unitInterval) (1 : unitInterval)
    change value (γ 0) = value (γ 1) at hc
    simpa only [γ.source, γ.target] using hc
  let componentValue : ZerothHomotopy F → ℝ :=
    ZerothHomotopy.lift value (by
      intro a b γ
      exact hpath γ)
  have hcast (m : ℕ) : p (m : ℝ) = 0 := by
    change ((m : ℝ) : AddCircle (1 : ℝ)) = 0
    induction m with
    | zero => simpa only [Nat.cast_zero] using AddCircle.coe_zero (1 : ℝ)
    | succ m ih => rw [Nat.cast_succ, AddCircle.coe_add_period, ih]
  have hpoints (m : ℕ) : ∃ a : F, value a = (m : ℝ) := by
    obtain ⟨a, ha⟩ := hsurj (m : ℝ)
    exact ⟨⟨a, (hf a).symm.trans ((congrArg p ha).trans (hcast m))⟩, ha⟩
  choose a ha using hpoints
  have hinj : Function.Injective (fun m : ℕ => ZerothHomotopy.mk (a m)) := by
    intro i j hij
    have he : (i : ℝ) = (j : ℝ) := by
      simpa only [componentValue, ZerothHomotopy.lift_mk, ha] using
        congrArg componentValue hij
    exact_mod_cast he
  letI : Finite (ZerothHomotopy F) := mo259963_finite_pi0_of_weakly_equiv (hfinite n 0)
  letI : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ
