import OMAStatements.S_mo_322915

open OMA.S_mo_322915
open scoped unitInterval

private lemma eq_of_continuous_discrete {A B : Type} [TopologicalSpace A] [PreconnectedSpace A]
    [TopologicalSpace B] [DiscreteTopology B] {f : A → B} (hf : Continuous f) (a b : A) :
    f a = f b :=
  (isPreconnected_range hf).subsingleton ⟨a, rfl⟩ ⟨b, rfl⟩

private lemma discrete_homotopyGroup_subsingleton (N B : Type) [Nonempty N]
    [TopologicalSpace B] [DiscreteTopology B] (b : B) :
    Subsingleton (HomotopyGroup N B b) := by
  let zero : N → I := fun _ => 0
  have hz : zero ∈ Cube.boundary N := ⟨Classical.choice ‹Nonempty N›, Or.inl rfl⟩
  have constant (f : GenLoop N B b) (t : N → I) : f t = b :=
    (eq_of_continuous_discrete f.val.continuous t zero).trans (GenLoop.boundary f zero hz)
  let : Subsingleton (GenLoop N B b) := ⟨fun f g =>
    GenLoop.ext f g fun t => (constant f t).trans (constant g t).symm⟩
  unfold HomotopyGroup
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_322915.main := by
  let : TopologicalSpace Unit := ⊥
  let : TopologicalSpace Bool := ⊥
  let : DiscreteTopology Unit := ⟨rfl⟩
  let : DiscreteTopology Bool := ⟨rfl⟩
  refine ⟨Unit, Bool, inferInstance, inferInstance, (), false, ?_, ?_⟩
  · intro n
    let := discrete_homotopyGroup_subsingleton (Fin (n + 1)) Unit ()
    let := discrete_homotopyGroup_subsingleton (Fin (n + 1)) Bool false
    let : Unique (HomotopyGroup (Fin (n + 1)) Unit ()) := uniqueOfSubsingleton 1
    let : Unique (HomotopyGroup (Fin (n + 1)) Bool false) := uniqueOfSubsingleton 1
    exact ⟨MulEquiv.ofUnique⟩
  · rintro ⟨e⟩
    have hSphere : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨p, hp⟩ := hSphere
    let s : S3 := ⟨p, hp⟩
    let f : C(S3, Bool) := ContinuousMap.const _ false
    let g : C(S3, Bool) := ContinuousMap.const _ true
    have h : (Quotient.mk (freeRel Bool) f : Classes Bool) = Quotient.mk (freeRel Bool) g :=
      e.symm.injective (Subsingleton.elim _ _)
    obtain ⟨H⟩ := Quotient.exact h
    have hpath : Continuous (fun t : I => H (t, s)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    have he := eq_of_continuous_discrete hpath 0 1
    rw [H.apply_zero, H.apply_one] at he
    exact Bool.false_ne_true he
