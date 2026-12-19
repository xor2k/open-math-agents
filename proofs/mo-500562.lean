import OMAStatements.S_mo_500562

open CategoryTheory Limits

namespace OMA.S_mo_500562.Proof

variable {X k : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [Field k]

private lemma hom_unique (a b : FundamentalGroupoid X) : Nonempty (Unique (a ⟶ b)) := by
  exact ((simply_connected_iff_unique_homotopic X).mp ‹SimplyConnectedSpace X›).2 a.as b.as

private noncomputable def transport (a b : FundamentalGroupoid X) : a ⟶ b :=
  (Classical.choice (hom_unique a b)).default

private lemma hom_eq {a b : FundamentalGroupoid X} (f g : a ⟶ b) : f = g := by
  letI := Classical.choice (hom_unique a b)
  exact Subsingleton.elim f g

private lemma exists_decomp (M : Loc X k) (x : FundamentalGroupoid X)
    [Module.Finite k (M.obj x)] :
    ∃ (n : ℕ) (π : Fin n → (M ⟶ unitSystem X k)) (ι : Fin n → (unitSystem X k ⟶ M)),
      ∑ i : Fin n, π i ≫ ι i = 𝟙 M := by
  let b := Module.finBasis k (M.obj x)
  let p := fun i => ModuleCat.ofHom (b.coord i)
  let j := fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton k (M.obj x) (b i))
  refine ⟨Module.finrank k (M.obj x), ?_, ?_, ?_⟩
  · intro i
    refine
      { app := fun y => M.map (transport y x) ≫ p i
        naturality := fun {y z} f => ?_ }
    change M.map f ≫ M.map (transport z x) ≫ p i =
      (M.map (transport y x) ≫ p i) ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← M.map_comp,
      hom_eq (f ≫ transport z x) (transport y x)]
  · intro i
    refine
      { app := fun y => j i ≫ M.map (transport x y)
        naturality := fun {y z} f => ?_ }
    change 𝟙 _ ≫ j i ≫ M.map (transport x z) =
      (j i ≫ M.map (transport x y)) ≫ M.map f
    rw [Category.id_comp, Category.assoc, ← M.map_comp,
      hom_eq (transport x y ≫ f) (transport x z)]
  · ext y : 2
    rw [NatTrans.app_sum]
    simp only [NatTrans.comp_app, NatTrans.id_app]
    have hsum : ∑ i, p i ≫ j i = 𝟙 (M.obj x) := by
      ext v
      simp [p, j, ModuleCat.hom_sum, LinearMap.sum_apply, b.sum_repr]
    calc
      _ = M.map (transport y x) ≫ (∑ i, p i ≫ j i) ≫ M.map (transport x y) := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
      _ = 𝟙 (M.obj y) := by
        rw [hsum, Category.id_comp, ← M.map_comp,
          hom_eq (transport y x ≫ transport x y) (𝟙 y), M.map_id]

variable {P : Type 1} [Category.{0} P] [Preadditive P] [HasImages P] [HasImageMaps P]
  {A B : Loc X k ⥤ P} (η : A ⟶ B)

private noncomputable def imap {M N : Loc X k} (f : M ⟶ N) :
    image (η.app M) ⟶ image (η.app N) :=
  image.map (Arrow.homMk' (A.map f) (B.map f) (η.naturality f))

private lemma imap_ι {M N : Loc X k} (f : M ⟶ N) :
    imap η f ≫ image.ι (η.app N) = image.ι (η.app M) ≫ B.map f :=
  image.map_ι (Arrow.homMk' (A.map f) (B.map f) (η.naturality f))

private lemma image_decomp [B.Additive] (M : Loc X k) (x : FundamentalGroupoid X)
    [Module.Finite k (M.obj x)] :
    ∃ (n : ℕ)
      (p : Fin n → (image (η.app M) ⟶ image (η.app (unitSystem X k))))
      (j : Fin n → (image (η.app (unitSystem X k)) ⟶ image (η.app M))),
      ∑ i : Fin n, p i ≫ j i = 𝟙 (image (η.app M)) := by
  obtain ⟨n, π, ι, hsum⟩ := exists_decomp M x
  refine ⟨n, fun i => imap η (π i), fun i => imap η (ι i), ?_⟩
  rw [← cancel_mono (image.ι (η.app M)), Preadditive.sum_comp, Category.id_comp]
  calc
    _ = image.ι (η.app M) ≫ B.map (∑ i, π i ≫ ι i) := by
      rw [B.map_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Category.assoc, imap_ι, ← Category.assoc, imap_ι, Category.assoc, B.map_comp]
    _ = image.ι (η.app M) := by rw [hsum, B.map_id, Category.comp_id]

end OMA.S_mo_500562.Proof

theorem OMA.solution : type_of% @OMA.S_mo_500562.main := by
  intro X k _ _ _ P C _ _ _ _ _ _ A B _ η H _ d base M x _ n hn
  obtain ⟨m, p, j, hsum⟩ := OMA.S_mo_500562.Proof.image_decomp η M x
  rw [IsZero.iff_id_eq_zero, ← (H n).map_id, ← hsum, (H n).map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hp : (H n).map (p i) = 0 := (base n hn).eq_of_tgt _ 0
  rw [Functor.map_comp, hp, zero_comp]
