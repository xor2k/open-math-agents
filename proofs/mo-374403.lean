import OMAStatements.S_mo_374403

noncomputable section

open scoped Topology

namespace OMA.Mo374403

universe u v

variable {G : Type u} [AddCommGroup G] (φ : G →+ G)

private abbrev transition (i j : ℕ) (_ : i ≤ j) : G →+ G :=
  let ψ : AddMonoid.End G := φ
  ψ ^ (j - i)

private instance : DirectedSystem (fun _ : ℕ => G) (transition φ · · ·) where
  map_self := by
    intro i x
    let ψ : AddMonoid.End G := φ
    change (ψ ^ (i - i)) x = x
    rw [Nat.sub_self, pow_zero, AddMonoid.End.one_apply]
  map_map := by
    intro k j i hij hjk x
    let ψ : AddMonoid.End G := φ
    change (ψ ^ (k - j) * ψ ^ (j - i)) x = (ψ ^ (k - i)) x
    rw [← pow_add, show k - j + (j - i) = k - i by omega]

private abbrev Limit :=
  DirectLimit (fun _ : ℕ => G) (transition φ)

private def stage (n : ℕ) : G →+ Limit φ where
  toFun x := ⟦⟨n, x⟩⟧
  map_zero' := (DirectLimit.zero_def (f := transition φ) n).symm
  map_add' x y := (DirectLimit.add_def (f := transition φ) n x y).symm

private theorem stage_step (n : ℕ) (x : G) : stage φ (n + 1) (φ x) = stage φ n x := by
  have h := DirectLimit.mk_apply (f := transition φ) n (n + 1) x (Nat.le_succ n)
  change stage φ (n + 1) (transition φ n (n + 1) (Nat.le_succ n) x) = stage φ n x at h
  have hstep : transition φ n (n + 1) (Nat.le_succ n) x = φ x := by
    let ψ : AddMonoid.End G := φ
    change (ψ ^ (n + 1 - n)) x = ψ x
    rw [show n + 1 - n = 1 by omega, pow_one]
  rwa [hstep] at h

private theorem compatible {H : Type v} [AddCommGroup H] (a : ℕ → G →+ H)
    (step : ∀ n x, a (n + 1) (φ x) = a n x) :
    ∀ i j (h : i ≤ j) x, a i x = a j (transition φ i j h x) := by
  intro i j h
  induction j, h using Nat.le_induction with
  | base =>
    intro x
    rw [DirectedSystem.map_self' (transition φ)]
  | succ j hij ih =>
    intro x
    have hexp : j + 1 - i = (j - i) + 1 := by omega
    let ψ : AddMonoid.End G := φ
    change a i x = a (j + 1) ((ψ ^ (j + 1 - i)) x)
    rw [hexp, pow_succ']
    change a i x = a (j + 1) (φ (transition φ i j hij x))
    rw [step, ← ih]

private def limitLift {H : Type v} [AddCommGroup H] (a : ℕ → G →+ H)
    (step : ∀ n x, a (n + 1) (φ x) = a n x) : Limit φ →+ H where
  toFun := DirectLimit.lift (transition φ) (fun n => a n) (compatible φ a step)
  map_zero' := DirectLimit.lift_zero a (compatible φ a step)
  map_add' := DirectLimit.lift_add a (compatible φ a step)

private theorem limitLift_stage {H : Type v} [AddCommGroup H] (a : ℕ → G →+ H)
    (step : ∀ n x, a (n + 1) (φ x) = a n x) (n : ℕ) (x : G) :
    limitLift φ a step (stage φ n x) = a n x := rfl

variable [TopologicalSpace G]

-- Give the algebraic direct limit the finest group topology making every stage continuous.
private def limitTopology : AddGroupTopology (Limit φ) :=
  sInf {t | ∀ n, Continuous[‹TopologicalSpace G›, t.toTopologicalSpace] (stage φ n)}

private instance : TopologicalSpace (Limit φ) := (limitTopology φ).toTopologicalSpace

private instance : IsTopologicalAddGroup (Limit φ) := (limitTopology φ).toIsTopologicalAddGroup

private theorem continuous_stage (n : ℕ) : Continuous (stage φ n) := by
  change Continuous[‹TopologicalSpace G›, (limitTopology φ).toTopologicalSpace] (stage φ n)
  rw [limitTopology, AddGroupTopology.toTopologicalSpace_sInf, continuous_sInf_rng]
  rintro _ ⟨t, ht, rfl⟩
  exact ht n

private theorem continuous_limitLift {H : Type v} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] (a : ℕ → G →+ H)
    (step : ∀ n x, a (n + 1) (φ x) = a n x) (ha : ∀ n, Continuous (a n)) :
    Continuous (limitLift φ a step) := by
  let f := limitLift φ a step
  let t : AddGroupTopology (Limit φ) :=
    ⟨TopologicalSpace.induced f ‹TopologicalSpace H›, topologicalAddGroup_induced f⟩
  apply continuous_iff_le_induced.mpr
  change limitTopology φ ≤ t
  apply sInf_le
  intro n
  apply continuous_induced_rng.mpr
  change Continuous fun x => f (stage φ n x)
  simpa only [f, limitLift_stage] using ha n

-- Passing to the separation quotient allows lifts into Hausdorff targets.
private abbrev HausdorffLimit := SeparationQuotient (Limit φ)

private def hausdorffStage (n : ℕ) : G →+ HausdorffLimit φ :=
  SeparationQuotient.mkAddMonoidHom.comp (stage φ n)

private theorem continuous_hausdorffStage (n : ℕ) : Continuous (hausdorffStage φ n) :=
  SeparationQuotient.continuous_mk.comp (continuous_stage φ n)

private theorem hausdorffStage_step (n : ℕ) (x : G) :
    hausdorffStage φ (n + 1) (φ x) = hausdorffStage φ n x :=
  congrArg SeparationQuotient.mk (stage_step φ n x)

private theorem exists_hausdorffStage (y : HausdorffLimit φ) :
    ∃ n x, y = hausdorffStage φ n x := by
  obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk y
  obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk (transition φ) z
  exact ⟨n, x, rfl⟩

private def hausdorffLift {H : Type v} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] (a : ℕ → G →+ H)
    (step : ∀ n x, a (n + 1) (φ x) = a n x) (ha : ∀ n, Continuous (a n)) :
    HausdorffLimit φ →ₜ+ H :=
  let hc := continuous_limitLift φ a step ha
  SeparationQuotient.liftContinuousAddMonoidHom ⟨limitLift φ a step, hc⟩
    (fun _ _ h => (h.map hc).eq)

private theorem hausdorffLift_stage {H : Type v} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] (a : ℕ → G →+ H)
    (step : ∀ n x, a (n + 1) (φ x) = a n x) (ha : ∀ n, Continuous (a n))
    (n : ℕ) (x : G) :
    hausdorffLift φ a step ha (hausdorffStage φ n x) = a n x := rfl

end OMA.Mo374403

open OMA.Mo374403 in
theorem OMA.solution : type_of% @OMA.S_mo_374403.main := by
  intro G _ _ _ _ _ φ hφ
  let L := HausdorffLimit φ
  let j : ℕ → G →+ L := hausdorffStage φ
  have hj (n : ℕ) : Continuous (j n) := continuous_hausdorffStage φ n
  have hjstep (n : ℕ) (x : G) : j (n + 1) (φ x) = j n x := hausdorffStage_step φ n x
  have hjrepr (y : L) : ∃ n x, y = j n x := exists_hausdorffStage φ y

  -- On each stage the forward map acts by φ, and its inverse shifts the stage.
  let forward : L →ₜ+ L :=
    hausdorffLift φ (fun n => (j n).comp φ)
      (fun n x => hjstep n (φ x)) (fun n => (hj n).comp hφ)
  let backward : L →ₜ+ L :=
    hausdorffLift φ (fun n => j (n + 1))
      (fun n x => hjstep (n + 1) x) (fun n => hj (n + 1))
  have hforward (n : ℕ) (x : G) : forward (j n x) = j n (φ x) :=
    hausdorffLift_stage φ _ _ _ n x
  have hbackward (n : ℕ) (x : G) : backward (j n x) = j (n + 1) x :=
    hausdorffLift_stage φ _ _ _ n x
  let σ : L ≃+ L :=
    { forward.toAddMonoidHom with
      invFun := backward
      left_inv := by
        intro y
        obtain ⟨n, x, rfl⟩ := hjrepr y
        change backward (forward (j n x)) = j n x
        rw [hforward, hbackward, hjstep]
      right_inv := by
        intro y
        obtain ⟨n, x, rfl⟩ := hjrepr y
        change forward (backward (j n x)) = j n x
        rw [hbackward, hforward, hjstep] }
  have hσ (n : ℕ) (x : G) : σ (j n x) = j n (φ x) := hforward n x
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, σ, j 0,
    forward.continuous, backward.continuous, hj 0, fun x => (hσ 0 x).symm, ?_⟩
  intro H _ _ _ _ τ _ hτinv f hf hfφ

  -- The factorization on stage n is obtained by applying the inverse of τ n times.
  let a : ℕ → G →+ H := fun n =>
    Nat.rec f (fun _ q => τ.symm.toAddMonoidHom.comp q) n
  have ha (n : ℕ) : Continuous (a n) := by
    induction n with
    | zero => exact hf
    | succ n ih => exact hτinv.comp ih
  have hasucc (n : ℕ) (x : G) : a (n + 1) x = τ.symm (a n x) := rfl
  have hastep (n : ℕ) (x : G) : a (n + 1) (φ x) = a n x := by
    induction n with
    | zero =>
      change τ.symm (f (φ x)) = f x
      rw [hfφ, τ.symm_apply_apply]
    | succ n ih =>
      rw [hasucc (n + 1), ih, hasucc n]
  let g := hausdorffLift φ a hastep ha
  have hg (n : ℕ) (x : G) : g (j n x) = a n x :=
    hausdorffLift_stage φ a hastep ha n x
  refine ⟨g.toAddMonoidHom, ⟨g.continuous, hg 0, ?_⟩, ?_⟩
  · intro y
    obtain ⟨n, x, rfl⟩ := hjrepr y
    change g (σ (j n x)) = τ (g (j n x))
    rw [hσ, hg, hg, ← hastep n x, hasucc, τ.apply_symm_apply]
  · rintro k ⟨_, hk₀, hkσ⟩
    have hk (n : ℕ) (x : G) : k (j n x) = a n x := by
      induction n with
      | zero => exact hk₀ x
      | succ n ih =>
        apply τ.injective
        rw [hasucc, τ.apply_symm_apply, ← hkσ, hσ, hjstep, ih]
    ext y
    obtain ⟨n, x, rfl⟩ := hjrepr y
    exact (hk n x).trans (hg n x).symm
