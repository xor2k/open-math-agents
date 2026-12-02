import OMAStatements.S_mo_250809

open OMA.S_mo_250809 ProfiniteGrp.ProfiniteCompletion

private theorem evalWord_map {A B : Type*} [Group A] [Group B]
    (f : A →* B) (x : ℕ → A) (w : List (ℕ × Bool)) :
    evalWord (f ∘ x) w = f (evalWord x w) := by
  induction w with
  | nil => simp [evalWord]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [evalWord, ih, Function.comp_apply]

private theorem continuous_evalWord {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (w : List (ℕ × Bool)) :
    Continuous (fun x : ℕ → A => evalWord x w) := by
  induction w with
  | nil => simpa only [evalWord] using
      (continuous_const : Continuous (fun _ : ℕ → A => (1 : A)))
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    have hi : Continuous (fun x : ℕ → A => x i) := continuous_apply i
    cases b
    · change Continuous (fun x : ℕ → A => x i * evalWord x w)
      exact hi.mul ih
    · change Continuous (fun x : ℕ → A => (x i)⁻¹ * evalWord x w)
      exact hi.inv.mul ih

private theorem map_verbal_le {A B : Type*} [Group A] [Group B]
    (f : A →* B) (words : Set (List (ℕ × Bool))) :
    (Subgroup.closure (wordValues words : Set A)).map f ≤
      Subgroup.closure (wordValues words : Set B) := by
  rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro _ ⟨w, hw, x, rfl⟩
  apply Subgroup.subset_closure
  exact ⟨w, hw, f ∘ x, evalWord_map f x w⟩

private theorem topologicalClosure_map_verbal {A B : Type*} [Group A] [Group B]
    [TopologicalSpace B] [IsTopologicalGroup B] (f : A →* B) (hf : DenseRange f)
    (words : Set (List (ℕ × Bool))) :
    ((Subgroup.closure (wordValues words : Set A)).map f).topologicalClosure =
      (Subgroup.closure (wordValues words : Set B)).topologicalClosure := by
  let V := (Subgroup.closure (wordValues words : Set A)).map f
  change V.topologicalClosure = _
  apply le_antisymm (Subgroup.topologicalClosure_mono (map_verbal_le f words))
  refine Subgroup.topologicalClosure_minimal _ ?_ V.isClosed_topologicalClosure
  rw [Subgroup.closure_le]
  rintro _ ⟨w, hw, y, rfl⟩
  have hd : DenseRange (fun x : ℕ → A => f ∘ x) :=
    DenseRange.piMap (fun _ : ℕ => hf)
  refine hd.induction_on (p := fun x => evalWord x w ∈ V.topologicalClosure) y ?_ ?_
  · exact V.isClosed_topologicalClosure.preimage (continuous_evalWord w)
  · intro x
    rw [evalWord_map]
    exact V.le_topologicalClosure
      ⟨evalWord x w, Subgroup.subset_closure ⟨w, hw, x, rfl⟩, rfl⟩

-- As in the answer at https://mathoverflow.net/questions/250809, use an intersection
-- of kernels. The quotient by the closed verbal subgroup satisfies the word laws.
private theorem closedVerbal_map_eq {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (words : Set (List (ℕ × Bool))) (e : H ≃* H)
    (he : Continuous e) (he_inv : Continuous e.symm) :
    (Subgroup.closure (wordValues words : Set H)).topologicalClosure.map e.toMonoidHom =
      (Subgroup.closure (wordValues words : Set H)).topologicalClosure := by
  let V := Subgroup.closure (wordValues words : Set H)
  let C := V.topologicalClosure
  let : V.Characteristic :=
    Subgroup.characteristic_iff_map_le.mpr fun a => map_verbal_le a.toMonoidHom words
  let : C.Normal := V.is_normal_topologicalClosure
  let : T1Space (H ⧸ C) := QuotientGroup.t1Space_iff.mpr V.isClosed_topologicalClosure
  let q := QuotientGroup.mk' C
  have hq : Continuous q := QuotientGroup.continuous_mk
  have word_law (w : List (ℕ × Bool)) (hw : w ∈ words) (x : ℕ → H ⧸ C) :
      evalWord x w = 1 := by
    choose y hy using fun i => QuotientGroup.mk'_surjective C (x i)
    have hxy : q ∘ y = x := funext hy
    rw [← hxy, evalWord_map]
    exact (QuotientGroup.eq_one_iff _).mpr
      (V.le_topologicalClosure (Subgroup.subset_closure ⟨w, hw, y, rfl⟩))
  have mem_iff (x : H) :
      x ∈ C ↔ ∀ (f : H →* H ⧸ C), Continuous f → f x = 1 := by
    constructor
    · intro hx f hf
      have hclosed : IsClosed (f.ker : Set H) := isClosed_singleton.preimage hf
      have hV : V ≤ f.ker := by
        change Subgroup.closure (wordValues words : Set H) ≤ f.ker
        rw [Subgroup.closure_le]
        rintro _ ⟨w, hw, y, rfl⟩
        change f (evalWord y w) = 1
        rw [← evalWord_map]
        exact word_law w hw (f ∘ y)
      exact V.topologicalClosure_minimal hV hclosed hx
    · intro hx
      exact (QuotientGroup.eq_one_iff x).mp (hx q hq)
  have map_le (f : H →* H) (hf : Continuous f) : C.map f ≤ C := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_iff (f x)).mpr fun p hp => (mem_iff x).mp hx (p.comp f) (hp.comp hf)
  change C.map e.toMonoidHom = C
  refine le_antisymm (map_le e.toMonoidHom he) ?_
  intro y hy
  exact ⟨e.symm y, (map_le e.symm.toMonoidHom he_inv) ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G words
  have h : completedVerbal G words =
      (Subgroup.closure (wordValues words : Set (completion G))).topologicalClosure :=
    topologicalClosure_map_verbal (eta G).hom (denseRange G) words
  refine ⟨h, ?_⟩
  rw [h]
  exact closedVerbal_map_eq words
