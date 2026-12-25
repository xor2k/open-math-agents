import OMAStatements.S_mo_164087

/-!
# Invertible crossings from representations of categorified quantum `sl₂`

Source: https://mathoverflow.net/questions/164087
Credit: @Kay0k1
-/

namespace Mo164087

open OMA.S_mo_164087 CategoryTheory CategoryTheory.Limits

universe v u

section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]

/-- A homotopy of chain complexes from its components. -/
lemma homotopy_of {C D : ChainComplex 𝒜 ℕ} (f g : C ⟶ D) (k : ∀ i, C.X i ⟶ D.X (i + 1))
    (h0 : f.f 0 = k 0 ≫ D.d 1 0 + g.f 0)
    (hs : ∀ n, f.f (n + 1) = C.d (n + 1) n ≫ k n + k (n + 1) ≫ D.d (n + 2) (n + 1) + g.f (n + 1)) :
    Nonempty (Homotopy f g) := by
  let hom : ∀ i j, C.X i ⟶ D.X j := fun i j =>
    if h : i + 1 = j then k i ≫ eqToHom (by rw [h]) else 0
  have hk : ∀ i, hom i (i + 1) = k i := by
    intro i
    simp [hom]
  refine ⟨{ hom := hom, zero := fun i j w => dif_neg w, comm := ?_ }⟩
  intro i
  rcases i with _ | n
  · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add, hk]
    exact h0
  · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, hk, hk]
    exact hs n

variable [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]

open ZeroObject

section

variable {P M X : 𝒜} (a : P ⟶ M) (e : P ⟶ X) (b : M ⟶ P) (i : X ⟶ P) (w : a ≫ b = e ≫ i)

lemma total_d0 : (total a e b i w).d 1 0 = (biprod.desc b i : M ⊞ X ⟶ P) :=
  ChainComplex.of_d (totalObj P M X) (totalD a e b i) 0

lemma total_d1 : (total a e b i w).d 2 1 = (biprod.lift (-a) e : P ⟶ M ⊞ X) :=
  ChainComplex.of_d (totalObj P M X) (totalD a e b i) 1

/-- The components of the projection to `X`. -/
noncomputable def rF (m : M ⟶ P) : ∀ n, (total a e b i w).X n ⟶ (point X).X n
  | 0 => (0 : P ⟶ 0)
  | 1 => (biprod.desc (m ≫ e) (𝟙 X) : M ⊞ X ⟶ X)
  | _ + 2 => 0

/-- The components of the inclusion of `X`. -/
noncomputable def jF (c : P ⟶ M) : ∀ n, (point X).X n ⟶ (total a e b i w).X n
  | 0 => (0 : 0 ⟶ P)
  | 1 => (biprod.lift (-(i ≫ c)) (𝟙 X) : X ⟶ M ⊞ X)
  | _ + 2 => 0

/-- The components of the homotopy. -/
noncomputable def kF (m : M ⟶ P) (c : P ⟶ M) (a : P ⟶ M) (e : P ⟶ X) (b : M ⟶ P) (i : X ⟶ P)
    (w : a ≫ b = e ≫ i) : ∀ n, (total a e b i w).X n ⟶ (total a e b i w).X (n + 1)
  | 0 => (-(biprod.lift c 0) : P ⟶ M ⊞ X)
  | 1 => (biprod.desc m 0 : M ⊞ X ⟶ P)
  | _ + 2 => 0

/-- The projection to `X`. -/
noncomputable def rMap (m : M ⟶ P) (h1 : a ≫ m = 𝟙 P) : total a e b i w ⟶ point X :=
  ChainComplex.ofHom (rF a e b i w m) (by
    intro n
    rcases n with _ | _ | n
    · exact (isZero_zero 𝒜).eq_of_tgt _ _
    · have key : (biprod.lift (-a) e : P ⟶ M ⊞ X) ≫ biprod.desc (m ≫ e) (𝟙 X) = 0 := by
        rw [biprod.lift_desc, Preadditive.neg_comp, ← Category.assoc, h1, Category.id_comp,
          Category.comp_id, neg_add_cancel]
      have hz : rF a e b i w m 2 ≫ (point X).d 2 1 = 0 := zero_comp
      change rF a e b i w m 2 ≫ (point X).d 2 1 = (total a e b i w).d 2 1 ≫ rF a e b i w m 1
      rw [hz, total_d1]
      exact key.symm
    · exact (isZero_zero 𝒜).eq_of_tgt _ _)

/-- The inclusion of `X`. -/
noncomputable def jMap (c : P ⟶ M) (h2 : c ≫ b = 𝟙 P) : point X ⟶ total a e b i w :=
  ChainComplex.ofHom (jF a e b i w c) (by
    intro n
    rcases n with _ | n
    · have key : (biprod.lift (-(i ≫ c)) (𝟙 X) : X ⟶ M ⊞ X) ≫ biprod.desc b i = 0 := by
        rw [biprod.lift_desc, Preadditive.neg_comp, Category.assoc, h2, Category.id_comp,
          Category.comp_id, neg_add_cancel]
      have hz : (point X).d 1 0 ≫ jF a e b i w c 0 = 0 := comp_zero
      change jF a e b i w c 1 ≫ (total a e b i w).d 1 0 = (point X).d 1 0 ≫ jF a e b i w c 0
      rw [hz, total_d0]
      exact key
    · exact (isZero_zero 𝒜).eq_of_src _ _)

end

/-- The algebra behind the cancellation of the two outer terms. -/
lemma contract {P M X : 𝒜} (a : P ⟶ M) (e : P ⟶ X) (b : M ⟶ P) (i : X ⟶ P)
    (w : a ≫ b = e ≫ i) (m : M ⟶ P) (c : P ⟶ M) (s : P ⟶ M) (t : M ⟶ P)
    (h1 : a ≫ m = 𝟙 P) (h2 : c ≫ b = 𝟙 P)
    (h3 : c ≫ m = 0) (h4 : 𝟙 M = m ≫ s + t ≫ c) :
    Nonempty (HomotopyEquiv (total a e b i w) (point X)) := by
  have hR : 𝟙 M = m ≫ a + b ≫ c - m ≫ e ≫ i ≫ c := by
    have ha : a = s + a ≫ t ≫ c := by
      calc a = a ≫ 𝟙 M := (Category.comp_id a).symm
        _ = (a ≫ m) ≫ s + a ≫ t ≫ c := by rw [h4, Preadditive.comp_add, Category.assoc]
        _ = _ := by rw [h1, Category.id_comp]
    have hb : b = m ≫ e ≫ i + (t - m ≫ a ≫ t) := by
      calc b = 𝟙 M ≫ b := (Category.id_comp b).symm
        _ = m ≫ s ≫ b + t ≫ c ≫ b := by
          rw [h4, Preadditive.add_comp, Category.assoc, Category.assoc]
        _ = m ≫ (a - a ≫ t ≫ c) ≫ b + t := by
          rw [h2, Category.comp_id, eq_sub_of_add_eq ha.symm]
        _ = _ := by
          rw [Preadditive.sub_comp, w, Category.assoc, Category.assoc, h2, Category.comp_id,
            Preadditive.comp_sub]
          abel
    have hb' : b ≫ c = m ≫ e ≫ i ≫ c + (t ≫ c - m ≫ a ≫ t ≫ c) := by
      conv_lhs => rw [hb]
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc]
    have hs : m ≫ s = m ≫ a - m ≫ a ≫ t ≫ c := by
      rw [← Preadditive.comp_sub, ← eq_sub_of_add_eq ha.symm]
    rw [hb', h4, hs]
    abel
  have hr : Nonempty (Homotopy (rMap a e b i w m h1 ≫ jMap a e b i w c h2) (𝟙 (total a e b i w))) := by
    refine homotopy_of _ _ (kF m c a e b i w) ?_ ?_
    · have key : (0 : P ⟶ 0) ≫ (0 : 0 ⟶ P) = (-(biprod.lift c 0 : P ⟶ M ⊞ X)) ≫ biprod.desc b i + 𝟙 P := by
        rw [comp_zero, Preadditive.neg_comp, biprod.lift_desc, h2, zero_comp, add_zero, neg_add_cancel]
      change rF a e b i w m 0 ≫ jF a e b i w c 0 = kF m c a e b i w 0 ≫ (total a e b i w).d 1 0 +
        𝟙 ((total a e b i w).X 0)
      rw [total_d0]
      exact key
    · intro n
      rcases n with _ | _ | n
      · have key : (biprod.desc (m ≫ e) (𝟙 X) : M ⊞ X ⟶ X) ≫ biprod.lift (-(i ≫ c)) (𝟙 X) =
            biprod.desc b i ≫ (-(biprod.lift c 0 : P ⟶ M ⊞ X)) +
            (biprod.desc m 0 : M ⊞ X ⟶ P) ≫ biprod.lift (-a) e + 𝟙 (M ⊞ X) := by
          apply biprod.hom_ext' <;> apply biprod.hom_ext
          · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
              biprod.inl_desc_assoc, biprod.lift_fst, Preadditive.comp_neg, Preadditive.neg_comp,
              Category.comp_id, biprod.inl_fst]
            rw [hR]
            abel
          · simp
          · simp
          · simp
        change rF a e b i w m 1 ≫ jF a e b i w c 1 = (total a e b i w).d 1 0 ≫ kF m c a e b i w 0 +
          kF m c a e b i w 1 ≫ (total a e b i w).d 2 1 + 𝟙 ((total a e b i w).X 1)
        rw [total_d0, total_d1]
        exact key
      · have key : (0 : P ⟶ 0) ≫ (0 : 0 ⟶ P) =
            biprod.lift (-a) e ≫ (biprod.desc m 0 : M ⊞ X ⟶ P) + 𝟙 P := by
          rw [comp_zero, biprod.lift_desc, Preadditive.neg_comp, h1, comp_zero, add_zero,
            neg_add_cancel]
        have hz : kF m c a e b i w 2 ≫ (total a e b i w).d 3 2 = 0 := zero_comp
        change rF a e b i w m 2 ≫ jF a e b i w c 2 = (total a e b i w).d 2 1 ≫ kF m c a e b i w 1 +
          kF m c a e b i w 2 ≫ (total a e b i w).d 3 2 + 𝟙 ((total a e b i w).X 2)
        rw [hz, total_d1, add_zero]
        exact key
      · exact (isZero_zero 𝒜).eq_of_src _ _
  have hj : jMap a e b i w c h2 ≫ rMap a e b i w m h1 = 𝟙 (point X) := by
    apply HomologicalComplex.hom_ext
    intro n
    rcases n with _ | _ | n
    · exact (isZero_zero 𝒜).eq_of_src _ _
    · have hz : c ≫ m ≫ e = 0 := by rw [← Category.assoc, h3, zero_comp]
      have key : (biprod.lift (-(i ≫ c)) (𝟙 X) : X ⟶ M ⊞ X) ≫ biprod.desc (m ≫ e) (𝟙 X) = 𝟙 X := by
        rw [biprod.lift_desc, Preadditive.neg_comp, Category.assoc, hz, comp_zero, neg_zero, zero_add,
          Category.id_comp]
      exact key
    · exact (isZero_zero 𝒜).eq_of_src _ _
  exact ⟨⟨rMap a e b i w m h1, jMap a e b i w c h2, hr.some, Homotopy.ofEq hj⟩⟩

end

section

variable {𝒜 ℬ : Type u} [Category.{v} 𝒜] [Category.{v} ℬ] [Preadditive 𝒜] [Preadditive ℬ]
  [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜] (R : SL2Rep 𝒜 ℬ) (X : 𝒜)

omit [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜] in
lemma bubble_app (Y : ℬ) : R.F.map (R.right.unit.app Y) ≫ R.F.map (R.left.counit.app Y) = 0 := by
  have := R.additive_F
  have h : R.right.unit.app Y ≫ R.left.counit.app Y = 0 := congrArg (fun α => α.app Y) R.bubble
  have h1 := congrArg (fun f => R.F.map f) h
  exact (R.F.map_comp _ _).symm.trans (h1.trans (R.F.map_zero _ _))

omit [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜] in
lemma split_app (Y : ℬ) : 𝟙 (R.F.obj (R.E.obj (R.F.obj Y))) =
    R.F.map (R.left.counit.app Y) ≫ R.F.map (R.cup.app Y) +
      R.F.map (R.cap.app Y) ≫ R.F.map (R.right.unit.app Y) := by
  have := R.additive_F
  have h : 𝟙 (R.E.obj (R.F.obj Y)) =
      R.left.counit.app Y ≫ R.cup.app Y + R.cap.app Y ≫ R.right.unit.app Y :=
    congrArg (fun α => α.app Y) R.split
  have h1 := congrArg (fun f => R.F.map f) h
  have h2 : R.F.map (R.left.counit.app Y ≫ R.cup.app Y + R.cap.app Y ≫ R.right.unit.app Y) =
      R.F.map (R.left.counit.app Y) ≫ R.F.map (R.cup.app Y) +
      R.F.map (R.cap.app Y) ≫ R.F.map (R.right.unit.app Y) :=
    (R.F.map_add).trans (congrArg₂ (· + ·) (R.F.map_comp _ _) (R.F.map_comp _ _))
  exact (R.F.map_id _).symm.trans (h1.trans h2)

lemma first : Nonempty (HomotopyEquiv (R.crossingInverse X) (point X)) := by
  apply contract _ _ _ _ _ (R.F.map (R.left.counit.app (R.E.obj X)))
    (R.F.map (R.right.unit.app (R.E.obj X))) (R.F.map (R.cup.app (R.E.obj X)))
    (R.F.map (R.cap.app (R.E.obj X)))
  · rw [← R.F.map_comp]
    exact (congrArg _ (R.left.left_triangle_components X)).trans (R.F.map_id _)
  · exact R.right.left_triangle_components (R.E.obj X)
  · exact bubble_app R (R.E.obj X)
  · exact split_app R (R.E.obj X)

lemma second : Nonempty (HomotopyEquiv (R.inverseCrossing X) (point X)) := by
  apply contract _ _ _ _ _ (R.F.map (R.left.counit.app (R.E.obj X)))
    (R.F.map (R.right.unit.app (R.E.obj X))) (R.F.map (R.cup.app (R.E.obj X)))
    (R.F.map (R.cap.app (R.E.obj X)))
  · exact R.left.right_triangle_components (R.E.obj X)
  · rw [← R.F.map_comp]
    exact (congrArg _ (R.right.right_triangle_components X)).trans (R.F.map_id _)
  · exact bubble_app R (R.E.obj X)
  · exact split_app R (R.E.obj X)

end

end Mo164087

open OMA.S_mo_164087 Mo164087 in
theorem OMA.solution : type_of% @OMA.S_mo_164087.main := by
  intro 𝒜 ℬ _ _ _ _ _ _ R X
  exact ⟨first R X, second R X⟩
