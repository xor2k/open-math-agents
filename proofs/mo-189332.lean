import OMAStatements.S_mo_189332

namespace OMA.DisproofHelper

open OMA.S_mo_189332

universe u v

noncomputable section

private def K : Type u := ULift.{u} (ZMod 2)

private instance : CommRing K.{u} := inferInstanceAs (CommRing (ULift.{u} (ZMod 2)))

private def down (x : K.{u}) : ZMod 2 := ULift.down x

private def up (x : ZMod 2) : K.{u} := ⟨x⟩
private abbrev L : Type v := ULift.{v} (ZMod 2)
private abbrev A : Type v := DualNumber L.{v}

private def liftHom : K.{u} →+* L.{v} where
  toFun x := ⟨(down x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private instance : Algebra K.{u} A.{v} :=
  ((algebraMap L.{v} A.{v}).comp liftHom).toAlgebra

private def fst : A.{v} →ₗ[K.{u}] K.{u} where
  toFun a := ⟨a.fst.down⟩
  map_add' _ _ := rfl
  map_smul' r a := by
    rfl

private def snd : A.{v} →ₗ[K.{u}] K.{u} where
  toFun a := ⟨a.snd.down⟩
  map_add' _ _ := rfl
  map_smul' r a := by
    change (⟨(r • a).snd.down⟩ : K.{u}) = r * up a.snd.down
    rw [Algebra.smul_def r a]
    change (⟨(TrivSqZeroExt.inl (R := L.{v}) (M := L.{v}) ⟨down r⟩ * a).snd.down⟩ : K.{u}) = _
    rw [TrivSqZeroExt.snd_mul]
    simp
    rfl

private lemma snd_mul (a b : A.{v}) :
    snd.{u,v} (a * b) = fst a * snd b + fst b * snd a := by
  apply ULift.ext
  change (a * b).snd.down = (a.fst * b.snd + b.fst * a.snd).down
  rw [TrivSqZeroExt.snd_mul]
  simp [smul_eq_mul, mul_comm]

private lemma fst_mul (a b : A.{v}) :
    fst.{u,v} (a * b) = fst a * fst b := rfl

private lemma coordinates (a : A.{v}) (h₁ : fst.{u,v} a = 0) (h₂ : snd.{u,v} a = 0) :
    a = 0 := by
  apply TrivSqZeroExt.ext
  · exact ULift.ext _ _ (congrArg down.{u} h₁)
  · exact ULift.ext _ _ (congrArg down.{u} h₂)

private def piece (i : ℤ) : Submodule K.{u} A.{v} :=
  if i = 0 then LinearMap.ker snd else if i = -2 then LinearMap.ker fst else ⊥

private def G : GradedOperations K.{u} A.{v} where
  piece := piece
  one_mem := by
    rw [piece, if_pos rfl]
    rfl
  mul_mem := by
    intro i j a b ha hb
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · change snd.{u,v} a = 0 at ha
        change snd.{u,v} b = 0 at hb
        change snd.{u,v} (a * b) = 0
        simp [snd_mul, ha, hb]
      · rcases eq_or_ne j (-2) with rfl | hj'
        · change fst.{u,v} b = 0 at hb
          change fst.{u,v} (a * b) = 0
          simp [fst_mul, hb]
        · have hb' : b = 0 := by simpa [piece, hj, hj'] using hb
          simp [hb']
    · rcases eq_or_ne i (-2) with rfl | hi'
      · rcases eq_or_ne j 0 with rfl | hj
        · change fst.{u,v} a = 0 at ha
          change fst.{u,v} (a * b) = 0
          simp [fst_mul, ha]
        · rcases eq_or_ne j (-2) with rfl | hj'
          · change fst.{u,v} a = 0 at ha
            change fst.{u,v} b = 0 at hb
            rw [coordinates.{u,v} (a * b) (by simp [fst_mul, ha]) (by simp [snd_mul, ha, hb])]
            exact Submodule.zero_mem _
          · have hb' : b = 0 := by simpa [piece, hj, hj'] using hb
            simp [hb']
      · have ha' : a = 0 := by simpa [piece, hi, hi'] using ha
        simp [ha']
  d := 0
  d_mem := by simp
  d_one := by simp
  d_squared := by simp
  leibniz := by simp

private lemma G_internal : DirectSum.IsInternal G.{u,v}.piece := by
  change DirectSum.IsInternal piece.{u,v}
  have hd : Disjoint (LinearMap.ker snd.{u,v}) (LinearMap.ker fst.{u,v}) := by
    rw [disjoint_iff_inf_le]
    intro a ha
    simpa only [Submodule.mem_bot] using coordinates.{u,v} a ha.2 ha.1
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · change Disjoint (LinearMap.ker snd.{u,v}) _
      refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) hd
      rcases eq_or_ne j (-2) with rfl | hj'
      · exact le_rfl
      · simp [piece, hj, hj']
    · rcases eq_or_ne i (-2) with rfl | hi'
      · change Disjoint (LinearMap.ker fst.{u,v}) _
        refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) hd.symm
        rcases eq_or_ne j 0 with rfl | hj'
        · exact le_rfl
        · simp [piece, hj', hj]
      · simp [piece, hi, hi']
  · apply top_unique
    intro a _
    have ha : a = TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inr a.snd := by
      ext <;> simp
    rw [ha]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 (by rfl))
      (Submodule.mem_iSup_of_mem (-2) (by rfl))

private lemma G_coconnective (n : ℤ) (hn : 0 < n) :
    cycles G.{u,v} n = boundaries G.{u,v} n := by
  have h₁ : n ≠ 0 := by omega
  have h₂ : n ≠ -2 := by omega
  simp [cycles, boundaries, G, piece, h₁, h₂]

private lemma scalar (z : zeroHomology G.{u,v}) : ∃ r : K.{u}, z = r • 1 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z
  have ha : snd.{u,v} (a : A.{v}) = 0 := a.property.1
  refine ⟨fst.{u,v} (a : A.{v}), ?_⟩
  have he : a = fst.{u,v} (a : A.{v}) • (1 : zeroCycles G.{u,v}) := by
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · change _ = (TrivSqZeroExt.inl (R := L.{v}) (M := L.{v}) ((a : A.{v}).fst) * 1).fst
      simp
    · change _ = (TrivSqZeroExt.inl (R := L.{v}) (M := L.{v}) ((a : A.{v}).fst) * 1).snd
      simpa using (ULift.ext _ _ (congrArg down.{u} ha) : (a : A.{v}).snd = 0)
  exact congrArg (fun t : zeroCycles G.{u,v} => (Quotient.mk _ t : zeroHomology G.{u,v})) he

section

variable {R : Type u} [CommRing R] {C : Type v} [Ring C] [Algebra R C]
variable (H : GradedOperations R C)

private lemma scalarRelation (pre post : Words H) (i : ℤ) (a : H.piece i) (r : R) :
    tensorWord H (pre ++ ⟨i, (r • a).val, (r • a).property⟩ :: post) -
      r • tensorWord H (pre ++ ⟨i, a.val, a.property⟩ :: post) ∈ tensorRelations H := by
  unfold tensorRelations
  exact Submodule.subset_span (Or.inr (Or.inl ⟨pre, post, i, a, r, rfl⟩))

private lemma unitRelation (pre post : Words H) (h : pre ≠ []) :
    tensorWord H (pre ++ gradedUnit H :: post) ∈ tensorRelations H := by
  unfold tensorRelations
  exact Submodule.subset_span (Or.inr (Or.inr ⟨pre, post, h, rfl⟩))

private lemma zeroRelation (pre post : Words H) (i : ℤ) :
    tensorWord H (pre ++ ⟨i, 0, (H.piece i).zero_mem⟩ :: post) ∈ tensorRelations H := by
  simpa using scalarRelation H pre post i 0 0

private lemma scaledUnitRelation (pre post : Words H) (h : pre ≠ []) (r : R) :
    tensorWord H (pre ++
      ⟨0, r • (1 : C), (H.piece 0).smul_mem r H.one_mem⟩ :: post) ∈ tensorRelations H := by
  have hr := scalarRelation H pre post 0 ⟨1, H.one_mem⟩ r
  have hu := (tensorRelations H).smul_mem r (unitRelation H pre post h)
  simpa [gradedUnit] using (tensorRelations H).add_mem hr hu

private lemma combinationWord {M : Type*} [AddCommMonoid M] [Module R M]
    (f : Words H → M) (w : Words H) :
    Finsupp.linearCombination R f (tensorWord H w) = f w := by
  classical
  simp [tensorWord]

end

private abbrev D := discreteOperations (K := K.{u}) (A := zeroHomology G.{u,v})

private lemma discreteWord (w : Words D.{u,v}) (hw : w ≠ [])
    (hn : (w.length : ℤ) - 1 + internalDegree D.{u,v} w ≠ 0) :
    tensorWord D.{u,v} w ∈ tensorRelations D.{u,v} := by
  by_cases hh : ∃ a ∈ w, a.degree ≠ 0
  · obtain ⟨a, ha, hd⟩ := hh
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    obtain ⟨i, x, hx⟩ := a
    have hz : x = 0 := by
      change i ≠ 0 at hd
      simpa [D, discreteOperations, discretePiece, hd] using hx
    subst x
    exact zeroRelation D pre post i
  · push Not at hh
    have hint : internalDegree D.{u,v} w = 0 := by
      apply List.sum_eq_zero
      intro i hi
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      exact hh a ha
    rw [hint, add_zero] at hn
    obtain _ | ⟨a, _ | ⟨b, post⟩⟩ := w
    · exact (hw rfl).elim
    · exact (hn (by simp)).elim
    · have hdeg := hh b (by simp)
      obtain ⟨i, x, hx⟩ := b
      change i = 0 at hdeg
      subst i
      obtain ⟨r, hr⟩ := scalar x
      subst x
      exact scaledUnitRelation D [a] post (by simp) r

private lemma discrete_subsingleton : Subsingleton (periodicHomology D.{u,v} (-3)) := by
  have hpc : periodicChains D.{u,v} (-3) ≤ periodicRelations D.{u,v} := by
    intro x hx j _
    have hxj : x j ∈ chainsOfDegree D.{u,v} (-3 + 2 * j) := hx.2 j (Set.mem_univ j)
    refine (Submodule.span_le.mpr ?_) hxj
    rintro _ ⟨w, ⟨h₁, h₂⟩, rfl⟩
    apply discreteWord w h₁
    rw [h₂]
    omega
  have hz : ∀ q : periodicHomology D.{u,v} (-3), q = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.mem_sup_right (hpc x.2.1)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private lemma double (a : K.{u}) : a + a = 0 := by
  change up (down a + down a) = up 0
  exact congrArg up (CharTwo.add_self_eq_zero (down a))

private lemma sign (i : ℤ) : koszulSign K.{u} i = 1 := by
  have he : (-1 : K.{u}) = 1 := congrArg up (by decide : (-1 : ZMod 2) = 1)
  simp [koszulSign, he]

private def wordValue : Words G.{u,v} → K.{u}
  | [a, b] => snd a.value * snd b.value
  | _ => 0

private def psi : FreeChains G.{u,v} →ₗ[K.{u}] K.{u} :=
  Finsupp.linearCombination K.{u} wordValue

private lemma psi_word (w : Words G.{u,v}) : psi (tensorWord G.{u,v} w) = wordValue w :=
  combinationWord G wordValue w

private lemma wordValue_length (w : Words G.{u,v}) (h : w.length ≠ 2) : wordValue w = 0 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · rfl
  · rfl
  · exact (h rfl).elim
  · rfl

private lemma wordValue_unit (w : Words G.{u,v}) :
    wordValue (gradedUnit G.{u,v} :: w) = 0 := by
  rcases w with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · rfl
  · exact zero_mul _
  · rfl

private lemma psi_rel : tensorRelations G.{u,v} ≤ LinearMap.ker psi.{u,v} := by
  rw [tensorRelations, Submodule.span_le]
  rintro z (⟨pre, post, i, a, b, rfl⟩ | ⟨pre, post, i, a, r, rfl⟩ | ⟨pre, post, hne, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, psi_word]
    rcases pre with _ | ⟨p, _ | ⟨q, qs⟩⟩ <;>
      rcases post with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;>
      simp [wordValue, Submodule.coe_add, map_add, add_mul, mul_add]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, psi_word]
    rcases pre with _ | ⟨p, _ | ⟨q, qs⟩⟩ <;>
      rcases post with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;>
      simp [wordValue, map_smul, smul_eq_mul, mul_left_comm, mul_assoc]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, psi_word]
    rcases pre with _ | ⟨p, _ | ⟨q, qs⟩⟩
    · exact (hne rfl).elim
    · rcases post with _ | ⟨x, xs⟩
      · change snd p.value * 0 = 0
        exact mul_zero _
      · rfl
    · simp [wordValue]

private lemma psi_connes (w : Words G.{u,v}) : psi (connesBoundary G.{u,v} w) = 0 := by
  simp only [connesBoundary, map_sum, map_smul, psi_word]
  exact Finset.sum_eq_zero fun j _ => by simp only [List.cons_append, wordValue_unit, smul_zero]

private lemma wordValue_diff (w : Words G.{u,v}) (i : ℕ) (hi : i < w.length) :
    wordValue (w.set i (gradedDiff G.{u,v} (w.getD i (gradedUnit G.{u,v})))) = 0 := by
  by_cases hw : w.length = 2
  · rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp at hw
    · simp at hw
    · have h : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases h with rfl | rfl
      · exact zero_mul _
      · exact mul_zero _
    · simp at hw
  · apply wordValue_length
    simpa

private lemma psi_hoch (w : Words G.{u,v}) : psi (hochschildBoundary G.{u,v} w) = 0 := by
  let I := ∑ i ∈ Finset.range w.length,
    koszulSign K.{u} (((w.length - 1 : ℕ) : ℤ) + internalDegree G.{u,v} (w.take i)) •
      tensorWord G.{u,v} (w.set i (gradedDiff G.{u,v} (w.getD i (gradedUnit G.{u,v}))))
  have hI : psi I = 0 := by
    dsimp only [I]
    simp only [map_sum, map_smul, psi_word]
    exact Finset.sum_eq_zero fun i hi => by
      rw [wordValue_diff _ _ (Finset.mem_range.mp hi), smul_zero]
  dsimp only [hochschildBoundary]
  split
  · exact hI
  · rename_i h
    rw [map_add, map_add, hI, zero_add]
    simp only [map_sum, psi_word, sign, one_smul]
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
    · simp at h
    · simp at h
    · simp [wordValue]
    · simp [Finset.sum_range_succ, wordValue, gradedMul, snd_mul]
      linear_combination
        double (fst a.value * snd b.value * snd c.value) +
        double (fst b.value * snd a.value * snd c.value) +
        double (fst c.value * snd a.value * snd b.value)
    · let w : Words G.{u,v} := a :: b :: c :: d :: ds
      have hw : 4 ≤ w.length := by simp [w]
      have hsum : ∑ i ∈ Finset.range (w.length - 1),
          wordValue (w.take i ++
            gradedMul G.{u,v} (w.getD i (gradedUnit G.{u,v}))
              (w.getD (i + 1) (gradedUnit G.{u,v})) :: w.drop (i + 2)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_range.mp hi
        apply wordValue_length
        simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
        omega
      rw [hsum, zero_add]
      apply wordValue_length
      change (_ :: (w.take (w.length - 1)).drop 1).length ≠ 2
      simp only [List.length_cons, List.length_take, List.length_drop]
      omega

private def x : HomogeneousElement G.{u,v} :=
  ⟨-2, TrivSqZeroExt.inr 1, by rfl⟩

private lemma hoch_pair (a b : HomogeneousElement G.{u,v}) :
    hochschildBoundary G.{u,v} [a, b] =
      tensorWord G.{u,v} [gradedDiff G.{u,v} a, b] +
        tensorWord G.{u,v} [a, gradedDiff G.{u,v} b] +
        tensorWord G.{u,v} [gradedMul G.{u,v} a b] +
        tensorWord G.{u,v} [gradedMul G.{u,v} b a] := by
  dsimp only [hochschildBoundary]
  simp [Finset.sum_range_succ, sign]

private lemma xx_hoch : hochschildBoundary G.{u,v} [x, x] ∈ tensorRelations G.{u,v} := by
  have hd : gradedDiff G.{u,v} x = ⟨-3, 0, (G.{u,v}.piece (-3)).zero_mem⟩ := rfl
  have hm : gradedMul G.{u,v} x x = ⟨-4, 0, (G.{u,v}.piece (-4)).zero_mem⟩ := by
    change (⟨-4, TrivSqZeroExt.inr (1 : L.{v}) * TrivSqZeroExt.inr 1, _⟩ :
      HomogeneousElement G.{u,v}) = _
    congr 1
  rw [hoch_pair, hd, hm]
  have h₁ := zeroRelation G.{u,v} [] [x] (-3)
  have h₂ := zeroRelation G.{u,v} [x] [] (-3)
  have h₃ := zeroRelation G.{u,v} [] [] (-4)
  exact (tensorRelations G.{u,v}).add_mem
    ((tensorRelations G.{u,v}).add_mem ((tensorRelations G.{u,v}).add_mem h₁ h₂) h₃) h₃

private lemma xx_connes : connesBoundary G.{u,v} [x, x] = 0 := by
  have h (z : FreeChains G.{u,v}) : z + z = 0 := by
    ext w
    exact double (z w)
  simpa [connesBoundary, Finset.sum_range_succ, sign] using
    h (tensorWord G.{u,v} [gradedUnit G.{u,v}, x, x])

private def c : LaurentCoefficients G.{u,v} :=
  fun j => if j = 0 then tensorWord G.{u,v} [x, x] else 0

private lemma boundary_at {R : Type u} [CommRing R] {C : Type v} [Ring C] [Algebra R C]
    (H : GradedOperations R C) (y : LaurentCoefficients H) (j : ℤ) :
    periodicBoundary H y j =
      Finsupp.linearCombination R (hochschildBoundary H) (y j) +
      Finsupp.linearCombination R (connesBoundary H) (y (j - 1)) := rfl

private lemma c_cycle : c.{u,v} ∈ periodicCycles G.{u,v} (-3) := by
  refine ⟨⟨⟨0, fun j hj => by simp [c, hj.ne]⟩, ?_⟩, ?_⟩
  · intro j _
    by_cases hj : j = 0
    · subst j
      simp only [c, Int.mul_zero, add_zero]
      exact Submodule.subset_span ⟨[x, x], ⟨by simp, by rfl⟩, rfl⟩
    · simp [c, hj]
  · intro j _
    rw [boundary_at]
    by_cases hj : j = 0
    · subst j
      simpa [c, combinationWord] using xx_hoch.{u,v}
    · by_cases hj' : j - 1 = 0
      · simp [c, hj, hj', combinationWord, xx_connes]
      · simp [c, hj, hj']

private lemma psi_combination (f : Words G.{u,v} → FreeChains G.{u,v})
    (hf : ∀ w, psi (f w) = 0) (z : FreeChains G.{u,v}) :
    psi (Finsupp.linearCombination K.{u} f z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single a r => simp [hf]

private lemma nontrivial_left : ¬ Subsingleton (periodicHomology G.{u,v} (-3)) := by
  intro h
  let z : periodicCycles G.{u,v} (-3) := ⟨c, c_cycle⟩
  have hz : (Submodule.Quotient.mk z : periodicHomology G.{u,v} (-3)) = 0 :=
    @Subsingleton.elim _ h _ _
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
  change c.{u,v} ∈ (periodicChains G.{u,v} (-3 + 1)).map (periodicBoundary G.{u,v}) ⊔
    periodicRelations G.{u,v} at hm
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
  obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp ha
  have hb₀ : psi (b 0) = 0 := psi_rel (hb 0 (Set.mem_univ _))
  have hy₀ : psi (periodicBoundary G.{u,v} y 0) = 0 := by
    rw [boundary_at, map_add, psi_combination _ psi_hoch, psi_combination _ psi_connes, add_zero]
  have hc : psi (c.{u,v} 0) = 0 := by
    rw [← hab, Pi.add_apply, map_add, hy₀, hb₀, add_zero]
  have hc' : psi (c.{u,v} 0) = 1 := by
    rw [show c.{u,v} 0 = tensorWord G.{u,v} [x, x] from rfl, psi_word]
    exact (one_mul (1 : K.{u}))
  rw [hc'] at hc
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg down hc)

end
end OMA.DisproofHelper

open OMA.DisproofHelper in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189332.main) := by
  intro h
  obtain ⟨e⟩ := h K A G G_internal G_coconnective (-3)
  exact nontrivial_left (@Equiv.subsingleton _ _ e.toEquiv discrete_subsingleton)
