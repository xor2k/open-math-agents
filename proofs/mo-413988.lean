import OMAStatements.S_mo_413988

open OMA.S_mo_413988

namespace OMA.P413988

theorem image_mem {R A C : Type} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
    {ι : Type} (ω : ι → KaehlerDifferential R A) (hω : Submodule.span A (Set.range ω) = ⊤)
    (N : Submodule C (KaehlerDifferential R C))
    (hN : ∀ i, KaehlerDifferential.map R R A C (ω i) ∈ N) (x : KaehlerDifferential R A) :
    KaehlerDifferential.map R R A C x ∈ N := by
  have hx : x ∈ Submodule.span A (Set.range ω) := by rw [hω]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact hN i
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul a u _ hu =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul C a]
    exact N.smul_mem _ hu

theorem D_mem {R A C : Type} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
    {ι : Type} (ω : ι → KaehlerDifferential R A) (hω : Submodule.span A (Set.range ω) = ⊤)
    (N : Submodule C (KaehlerDifferential R C))
    (hN : ∀ i, KaehlerDifferential.map R R A C (ω i) ∈ N) (a : A) :
    KaehlerDifferential.D R C (algebraMap A C a) ∈ N := by
  have := image_mem ω hω N hN (KaehlerDifferential.D R A a)
  rwa [KaehlerDifferential.map_D] at this

theorem part1 (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (ι : Type) (ω : ι → KaehlerDifferential R A) (hω : Submodule.span A (Set.range ω) = ⊤) :
    Submodule.span B (Set.range fun i => KaehlerDifferential.map R R A B (ω i)) = ⊤ ↔
      Algebra.FormallyUnramified A B := by
  have key : Algebra.FormallyUnramified A B ↔ Subsingleton (KaehlerDifferential A B) := by
    first
    | exact Algebra.formallyUnramified_iff_subsingleton_kaehlerDifferential
    | exact Algebra.FormallyUnramified.iff_subsingleton_kaehlerDifferential A B
    | exact ⟨fun h => h.1, fun h => ⟨h⟩⟩
    | exact ⟨fun _ => inferInstance, fun h => ⟨h⟩⟩
  rw [key]
  have ex : Function.Exact (KaehlerDifferential.mapBaseChange R A B)
      (KaehlerDifferential.map R A B B) := by
    first
    | exact KaehlerDifferential.exact_mapBaseChange_map R A B
    | exact KaehlerDifferential.exact_mapBaseChange_map
  have sj : Function.Surjective (KaehlerDifferential.map R A B B) := by
    first
    | exact KaehlerDifferential.map_surjective R A B
    | exact KaehlerDifferential.map_surjective
  constructor
  · intro h
    have sub : Submodule.span B (Set.range fun i => KaehlerDifferential.map R R A B (ω i)) ≤
        LinearMap.ker (KaehlerDifferential.map R A B B) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have := ex.apply_apply_eq_zero ((1 : B) ⊗ₜ[A] ω i)
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul] at this
      exact this
    have hk : ∀ y : KaehlerDifferential A B, y = 0 := by
      intro y
      obtain ⟨z, rfl⟩ := sj y
      have hz : z ∈ Submodule.span B
          (Set.range fun i => KaehlerDifferential.map R R A B (ω i)) := by
        rw [h]; trivial
      exact sub hz
    exact ⟨fun a b => by rw [hk a, hk b]⟩
  · intro hs
    rw [eq_top_iff]
    intro y _
    obtain ⟨t, rfl⟩ := (ex y).mp (Subsingleton.elim _ _)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      rw [KaehlerDifferential.mapBaseChange_tmul]
      exact Submodule.smul_mem _ b
        (image_mem ω hω
          (Submodule.span B (Set.range fun i => KaehlerDifferential.map R R A B (ω i)))
          (fun i => Submodule.subset_span ⟨i, rfl⟩) x)
    | add s t hs ht => rw [map_add]; exact add_mem (hs trivial) (ht trivial)

theorem part2 (R A B C : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R A B C]
    (ι κ : Type) (ω : ι → KaehlerDifferential R A) (η : κ → KaehlerDifferential R B)
    (hω : Submodule.span A (Set.range ω) = ⊤) (hη : Submodule.span B (Set.range η) = ⊤) :
    Submodule.span C (Set.range (fun i => KaehlerDifferential.map R R A C (ω i)) ∪
      Set.range (fun j => KaehlerDifferential.map R R B C (η j))) = ⊤ := by
  set N := Submodule.span C (Set.range (fun i => KaehlerDifferential.map R R A C (ω i)) ∪
      Set.range (fun j => KaehlerDifferential.map R R B C (η j))) with hNdef
  have DA : ∀ a : A, KaehlerDifferential.D R C (algebraMap A C a) ∈ N :=
    D_mem ω hω N (fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  have DB : ∀ b : B, KaehlerDifferential.D R C (algebraMap B C b) ∈ N :=
    D_mem η hη N (fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  have hbc : IsBaseChange A (IsScalarTower.toAlgHom R B C).toLinearMap :=
    Algebra.IsPushout.out
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  refine hbc.inductionOn c (fun c => KaehlerDifferential.D R C c ∈ N) ?_ ?_ ?_ ?_
  · simp
  · intro b
    exact DB b
  · intro a n hn
    show KaehlerDifferential.D R C (a • n) ∈ N
    rw [Algebra.smul_def, Derivation.leibniz]
    exact add_mem (N.smul_mem _ hn) (N.smul_mem _ (DA a))
  · intro n m hn hm
    show KaehlerDifferential.D R C (n + m) ∈ N
    rw [map_add]
    exact add_mem hn hm

end OMA.P413988

theorem OMA.solution : type_of% @OMA.S_mo_413988.main :=
  ⟨OMA.P413988.part1, OMA.P413988.part2⟩
