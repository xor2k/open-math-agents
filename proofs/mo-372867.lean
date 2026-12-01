import OMAStatements.S_mo_372867

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Opens
open OMA.S_mo_372867

namespace OMA.Mo372867

noncomputable section

private abbrev X := TopCat.of ℚ
private abbrev Ab : Type 1 := AddCommGrpCat
private abbrev Sh := TopCat.Sheaf Ab X

private abbrev Centers := {c : ℝ // Irrational c}

private def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def forbidden (c : Centers) (n : ℕ) : Set ℚ :=
  (fun q : ℚ => (q : ℝ)) ⁻¹' Metric.closedBall c.val (radius n)

private lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private lemma forbidden_anti (c : Centers) {n m : ℕ} (h : n ≤ m) :
    forbidden c m ⊆ forbidden c n := by
  apply Set.preimage_mono
  apply Metric.closedBall_subset_closedBall
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) 1)

private lemma forbidden_closed (c : Centers) (n : ℕ) : IsClosed (forbidden c n) :=
  Metric.isClosed_closedBall.preimage Rat.isEmbedding_coe_real.continuous

private lemma exists_outside (c : Centers) (x : ℚ) : ∃ n, x ∉ forbidden c n := by
  have h : 0 < dist (x : ℝ) c.val := dist_pos.mpr (c.prop.ne_rat x).symm
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  exact ⟨n, fun hx => (not_le_of_gt hn) (Metric.mem_closedBall.mp hx)⟩

-- Every neighborhood of zero contains the rational points of a real open set containing
-- an irrational center, so it meets every forbidden set for that center.
private lemma exists_forbidden_in (U : Opens X) (hU : (0 : ℚ) ∈ U) :
    ∃ c : Centers, ∀ n : ℕ, ∃ q : U, (q : ℚ) ∈ forbidden c n := by
  obtain ⟨V, hV, hUV⟩ := Rat.isEmbedding_coe_real.isInducing.isOpen_iff.mp U.isOpen
  have h0 : (0 : ℝ) ∈ V := by
    rw [← Rat.cast_zero]
    change (0 : ℚ) ∈ (fun q : ℚ => (q : ℝ)) ⁻¹' V
    rw [hUV]
    exact hU
  obtain ⟨c, hcV, hc⟩ := dense_irrational.inter_open_nonempty V hV ⟨0, h0⟩
  refine ⟨⟨c, hc⟩, fun n => ?_⟩
  obtain ⟨q, hqV, hqB⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (hV.inter Metric.isOpen_ball) ⟨c, hcV, Metric.mem_ball_self (radius_pos n)⟩
  have hq : q ∈ U := by
    change q ∈ (U : Set ℚ)
    rw [← hUV]
    exact hqV
  exact ⟨⟨q, hq⟩, Metric.ball_subset_closedBall hqB⟩

private abbrev functionPresheaf (D : X → Ab) : TopCat.Presheaf Ab X where
  obj U := AddCommGrpCat.of (∀ x : U.unop, D x.val)
  map i := AddCommGrpCat.ofHom
    { toFun := fun s x => s ⟨x.val, leOfHom i.unop x.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev functionSheaf (D : X → Ab) : Sh :=
  ⟨functionPresheaf D, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab) _).mpr
    (TopCat.Presheaf.toTypes_isSheaf X fun x => D x)⟩

private def functionMap {D E : X → Ab} (f : ∀ x, D x ⟶ E x) :
    functionSheaf D ⟶ functionSheaf E :=
  ObjectProperty.homMk (show functionPresheaf D ⟶ functionPresheaf E from
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (s : ∀ x : U.unop, D x.val) (x : U.unop) => f x.val (s x)
          map_zero' := funext fun _ => map_zero _
          map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
      naturality := fun _ _ _ => rfl })

private lemma functionMap_mono {D E : X → Ab} (f : ∀ x, D x ⟶ E x)
    (h : ∀ x, Function.Injective (f x)) : Mono (functionMap f) := by
  apply (TopCat.Sheaf.forget Ab X).mono_of_mono_map
  have (U : (Opens X)ᵒᵖ) : Mono ((functionMap f).hom.app U) := by
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro s t e
    apply funext
    intro x
    exact h x.val (congrFun e x)
  exact NatTrans.mono_of_mono_app (functionMap f).hom

private def vanishing (S : Set ℚ) (x : X) : AddSubgroup ℤ where
  carrier := {z | x ∈ S → z = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun ha hb hx => by
    rw [ha hx, hb hx, add_zero]
  neg_mem' := fun ha hx => by
    rw [ha hx, neg_zero]

private abbrev vanishingSheaf (S : Set ℚ) : Sh :=
  functionSheaf (fun x => AddCommGrpCat.of (vanishing S x))

private abbrev allFunctions : Sh := functionSheaf (fun _ => AddCommGrpCat.of ℤ)

private def allow {S T : Set ℚ} (h : T ⊆ S) : vanishingSheaf S ⟶ vanishingSheaf T :=
  functionMap fun _ => AddCommGrpCat.ofHom (AddSubgroup.inclusion fun _ hz hx => hz (h hx))

private def inclusion (S : Set ℚ) : vanishingSheaf S ⟶ allFunctions :=
  functionMap fun x => AddCommGrpCat.ofHom (vanishing S x).subtype

private lemma allow_mono {S T : Set ℚ} (h : T ⊆ S) : Mono (allow h) :=
  functionMap_mono _ fun x s t e => by
    apply Subtype.ext
    exact congrArg (fun z : vanishing T x => z.val) e

private lemma inclusion_mono (S : Set ℚ) : Mono (inclusion S) :=
  functionMap_mono _ fun _ => Subtype.val_injective

private abbrev chain (c : Centers) : ℕ ⥤ Sh where
  obj n := vanishingSheaf (forbidden c n)
  map i := allow (forbidden_anti c (leOfHom i))
  map_id _ := rfl
  map_comp _ _ := rfl

private def augmentation (c : Centers) : colimit (chain c) ⟶ allFunctions :=
  colimit.desc (chain c)
    { pt := allFunctions
      ι :=
        { app := fun n => inclusion (forbidden c n)
          naturality := by
            intro n m f
            change allow (forbidden_anti c (leOfHom f)) ≫ inclusion (forbidden c m) =
              𝟙 _ ≫ inclusion (forbidden c n)
            rw [Category.id_comp]
            rfl } }

private lemma iota_augmentation (c : Centers) (n : ℕ) :
    colimit.ι (chain c) n ≫ augmentation c = inclusion (forbidden c n) :=
  colimit.ι_desc _ _

private abbrev stalkAt (x : X) : Sh ⥤ Ab :=
  TopCat.Sheaf.forget Ab X ⋙ TopCat.Presheaf.stalkFunctor Ab x

private lemma exists_stage {K : Type} [SmallCategory K] [IsFiltered K]
    (D : K ⥤ Sh) (x : X) (s : (stalkAt x).obj (colimit D)) :
    ∃ (k : K) (t : (stalkAt x).obj (D.obj k)), (stalkAt x).map (colimit.ι D k) t = s := by
  let E := stalkAt x ⋙ forget Ab
  exact Types.jointly_surjective (D ⋙ E) (isColimitOfPreserves E (colimit.isColimit D)) s

private lemma augmentation_stalk_surjective (c : Centers) (x : X) :
    Function.Surjective ((stalkAt x).map (augmentation c)) := by
  intro s
  obtain ⟨U, hxU, t, rfl⟩ := allFunctions.presheaf.exists_germ_eq s
  obtain ⟨n, hn⟩ := exists_outside c x
  let V : Opens X := U ⊓ ⟨(forbidden c n)ᶜ, (forbidden_closed c n).isOpen_compl⟩
  have hxV : x ∈ V := ⟨hxU, hn⟩
  let i : V ⟶ U := homOfLE inf_le_left
  let a : (vanishingSheaf (forbidden c n)).obj.obj (op V) :=
    fun q => ⟨t ⟨q.val, q.property.1⟩, fun h => (q.property.2 h).elim⟩
  refine ⟨(stalkAt x).map (colimit.ι (chain c) n)
    (((chain c).obj n).presheaf.germ V x hxV a), ?_⟩
  change ((stalkAt x).map (colimit.ι (chain c) n) ≫ (stalkAt x).map (augmentation c))
    (((chain c).obj n).presheaf.germ V x hxV a) = _
  rw [← Functor.map_comp, iota_augmentation]
  change ((TopCat.Presheaf.stalkFunctor Ab x).map (inclusion (forbidden c n)).hom)
    (((chain c).obj n).presheaf.germ V x hxV a) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact allFunctions.presheaf.germ_res_apply i x hxV t

-- Away from the irrational center, a sufficiently small forbidden ball misses an entire
-- neighborhood. Thus the inclusions exhaust the function sheaf on each stalk.
private lemma augmentation_isIso (c : Centers) : IsIso (augmentation c) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (augmentation c)).mpr
  intro x
  change IsIso ((stalkAt x).map (augmentation c))
  have : Epi ((stalkAt x).map (augmentation c)) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (augmentation_stalk_surjective c x)
  have : Mono ((stalkAt x).map (augmentation c)) := by
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    change Function.Injective ((stalkAt x).map (augmentation c)).hom
    rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨n, t, rfl⟩ := exists_stage (chain c) x s
    have ht : (stalkAt x).map (inclusion (forbidden c n)) t = 0 := by
      rw [← iota_augmentation, Functor.map_comp, ConcreteCategory.comp_apply]
      exact hs
    have : Mono (inclusion (forbidden c n)) := inclusion_mono _
    have hinj := (AddCommGrpCat.mono_iff_injective _).mp
      ((stalkAt x).map_mono (inclusion (forbidden c n)))
    have ht0 : t = 0 := hinj (by rw [ht, map_zero])
    rw [ht0, map_zero]
  exact isIso_of_mono_of_epi _

private abbrev productDiagram := ab6ProdDiagram Centers (fun _ => ℕ) chain

private abbrev targetFamily : Centers → Sh := fun _ => allFunctions

private def comparison : colimit productDiagram ⟶ ∏ᶜ targetFamily :=
  ab6Comparison Centers (fun _ => ℕ) chain ≫ Limits.Pi.map augmentation

private def stageMap (a : Centers → ℕ) : productDiagram.obj a ⟶ ∏ᶜ targetFamily :=
  colimit.ι productDiagram a ≫ comparison

private lemma stageMap_π (a : Centers → ℕ) (c : Centers) :
    stageMap a ≫ Pi.π targetFamily c =
      Pi.π (fun d => (chain d).obj (a d)) c ≫ inclusion (forbidden c (a c)) := by
  simp [stageMap, comparison, ab6Comparison]
  change ((Limits.Pi.map (fun d => colimit.ι (chain d) (a d)) ≫
    Limits.Pi.map augmentation) ≫ Pi.π targetFamily c) = _
  rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, iota_augmentation]

private def diagonal : allFunctions ⟶ ∏ᶜ targetFamily :=
  Pi.lift fun _ => 𝟙 allFunctions

-- Equality of germs in the product gives equality of every coordinate on a common
-- neighborhood. At each stage, at least one coordinate must vanish somewhere in it.
private lemma comparison_not_epi : ¬ Epi comparison := by
  intro he
  let T := ∏ᶜ targetFamily
  let top : Opens X := ⊤
  have htop : (0 : X) ∈ top := Set.mem_univ _
  let one : allFunctions.obj.obj (op top) := fun _ => 1
  let ones : T.obj.obj (op top) := diagonal.hom.app (op top) one
  have hs := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi comparison).mpr he) (0 : X)
  obtain ⟨y, hy⟩ := hs (T.presheaf.germ top 0 htop ones)
  change (stalkAt (0 : X)).map comparison y = _ at hy
  obtain ⟨a, y₀, rfl⟩ := exists_stage productDiagram (0 : X) y
  change ((stalkAt (0 : X)).map (colimit.ι productDiagram a) ≫
    (stalkAt (0 : X)).map comparison) y₀ = _ at hy
  rw [← Functor.map_comp] at hy
  change (TopCat.Presheaf.stalkFunctor Ab (0 : X)).map (stageMap a).hom y₀ = _ at hy
  obtain ⟨U, hU, s, rfl⟩ := (productDiagram.obj a).presheaf.exists_germ_eq y₀
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hy
  obtain ⟨W, hW, i, j, hw⟩ := T.presheaf.germ_eq (0 : X) hU htop _ ones hy
  obtain ⟨c, hc⟩ := exists_forbidden_in W hW
  obtain ⟨q, hq⟩ := hc (a c)
  change T.obj.map i.op ((stageMap a).hom.app (op U) s) =
    T.obj.map j.op (diagonal.hom.app (op top) one) at hw
  rw [← (stageMap a).hom.naturality_apply, ← diagonal.hom.naturality_apply] at hw
  have hc' : (stageMap a ≫ Pi.π targetFamily c).hom.app (op W)
      ((productDiagram.obj a).obj.map i.op s) =
      (diagonal ≫ Pi.π targetFamily c).hom.app (op W) (allFunctions.obj.map j.op one) :=
    congrArg (fun z => (Pi.π targetFamily c).hom.app (op W) z) hw
  rw [stageMap_π, diagonal, Pi.lift_π] at hc'
  let b := (Pi.π (fun d => (chain d).obj (a d)) c).hom.app (op W)
      ((productDiagram.obj a).obj.map i.op s)
  have heval : (b q).val = (1 : ℤ) := congrFun hc' q
  exact one_ne_zero (heval.symm.trans ((b q).property hq))

private lemma ab6Comparison_not_epi :
    ¬ Epi (ab6Comparison Centers (fun _ => ℕ) chain) := by
  intro h
  have (c : Centers) : IsIso (augmentation c) := augmentation_isIso c
  exact comparison_not_epi (show Epi (ab6Comparison Centers (fun _ => ℕ) chain ≫
    Limits.Pi.map augmentation) from inferInstance)

end

end OMA.Mo372867

open OMA.Mo372867 in
theorem OMA.solution : type_of% @OMA.S_mo_372867.main := by
  constructor
  · intro h
    have hQ : SatisfiesAB6 (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ℚ)) :=
      h (Opens (TopCat.of ℚ)) (Opens.grothendieckTopology (TopCat.of ℚ))
    have := hQ Centers (fun _ => ℕ) chain
    exact ab6Comparison_not_epi (by infer_instance)
  · refine ⟨Centers, chain, ?_, ab6Comparison_not_epi⟩
    intro c n m h
    exact allow_mono (forbidden_anti c h)
