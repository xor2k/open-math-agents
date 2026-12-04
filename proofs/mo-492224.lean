import OMAStatements.S_mo_492224
open OMA.S_mo_492224
open CategoryTheory CategoryTheory.Limits

universe u

namespace StoneCounterexample

abbrev J := ULift.{u} ℕ
abbrev Bit := ULift.{u} (Fin 2)
abbrev Stream := ℕ → Bit.{u}
abbrev X : TopCat.{u} := TopCat.of Stream.{u}

def zeroBit : Bit.{u} := ⟨0⟩
def oneBit : Bit.{u} := ⟨1⟩

lemma one_ne_zero : oneBit.{u} ≠ zeroBit.{u} := by
  intro h
  have hh := congrArg (fun b : Bit.{u} => b.down.val) h
  exact Nat.one_ne_zero hh

noncomputable def transition (i j : J.{u}) : X.{u} ⟶ X.{u} :=
  TopCat.ofHom ⟨fun x k => if i.down ≤ k ∧ k < j.down then zeroBit else x k, by
    apply continuous_pi
    intro k
    by_cases h : i.down ≤ k ∧ k < j.down
    · simpa only [if_pos h] using (continuous_const : Continuous (fun _ : Stream.{u} => zeroBit))
    · simpa only [if_neg h] using (continuous_apply k : Continuous (fun x : Stream.{u} => x k))⟩

lemma transition_apply (i j : J.{u}) (x : Stream.{u}) (k : ℕ) :
    transition i j x k = if i.down ≤ k ∧ k < j.down then zeroBit else x k := rfl

noncomputable def B : J.{u} ⥤ TopCat.{u} where
  obj _ := X.{u}
  map {i j} _ := transition i j
  map_id i := by
    ext1 x
    funext k
    change transition i i x k = x k
    rw [transition_apply, if_neg (by omega)]
  map_comp {i j l} f g := by
    have hij : i ≤ j := leOfHom f
    have hjl : j ≤ l := leOfHom g
    change i.down ≤ j.down at hij
    change j.down ≤ l.down at hjl
    ext1 x
    funext k
    change transition i l x k = transition j l (transition i j x) k
    rw [transition_apply, transition_apply, transition_apply]
    split_ifs <;> first | rfl | omega

noncomputable def pulseAt (k : ℕ) (p : Fin (k + 1) → Bit.{u}) : Bit.{u} := by
  classical
  exact if p (Fin.last k) = oneBit ∧ ∀ l : Fin k, p l.castSucc = zeroBit
    then oneBit else zeroBit

noncomputable def pulse : X.{u} ⟶ X.{u} :=
  TopCat.ofHom ⟨fun x k => pulseAt k (fun l => x l.val), by
    apply continuous_pi
    intro k
    exact (continuous_of_discreteTopology (f := pulseAt k)).comp
      (continuous_pi fun l => continuous_apply l.val)⟩

def nil : X.{u} ⟶ X.{u} :=
  TopCat.ofHom ⟨fun _ _ => zeroBit, continuous_const⟩

lemma pulse_apply (x : Stream.{u}) (k : ℕ) :
    pulse.{u} x k = oneBit ↔ x k = oneBit ∧ ∀ l < k, x l = zeroBit := by
  classical
  change pulseAt k (fun l => x l.val) = oneBit ↔ _
  unfold pulseAt
  simp only [Fin.val_last, Fin.val_castSucc]
  split_ifs with h
  · exact iff_of_true rfl ⟨h.1, fun l hl => h.2 ⟨l, hl⟩⟩
  · refine iff_of_false (Ne.symm one_ne_zero) ?_
    exact fun hh => h ⟨hh.1, fun l => hh.2 l.val l.isLt⟩

lemma pulse_eq_zero_or_one (x : Stream.{u}) (k : ℕ) :
    pulse.{u} x k = zeroBit ∨ pulse.{u} x k = oneBit := by
  classical
  change pulseAt k (fun l => x l.val) = zeroBit ∨ pulseAt k (fun l => x l.val) = oneBit
  unfold pulseAt
  split_ifs <;> simp

lemma eventually_equal (x : Stream.{u}) :
    ∃ n : J.{u}, transition ⟨0⟩ n (pulse.{u} x) = transition ⟨0⟩ n (nil.{u} x) := by
  by_cases h : ∃ k, pulse.{u} x k = oneBit
  · obtain ⟨k, hk⟩ := h
    refine ⟨⟨k + 1⟩, ?_⟩
    funext l
    rw [transition_apply, transition_apply]
    split_ifs with hl
    · rfl
    · change pulse.{u} x l = zeroBit
      rcases pulse_eq_zero_or_one x l with he | he
      · exact he
      · have hk' := (pulse_apply x k).mp hk
        have hl' := (pulse_apply x l).mp he
        have hkl : k < l := by
          change ¬ (0 ≤ l ∧ l < k + 1) at hl
          omega
        exact (one_ne_zero (hk'.1.symm.trans (hl'.2 k hkl))).elim
  · refine ⟨⟨0⟩, ?_⟩
    funext l
    rw [transition_apply, transition_apply]
    split_ifs
    · rfl
    · exact (pulse_eq_zero_or_one x l).resolve_right (fun hl => h ⟨l, hl⟩)

lemma stage_maps_ne (n : J.{u}) :
    pulse.{u} ≫ transition ⟨0⟩ n ≠ nil.{u} ≫ transition ⟨0⟩ n := by
  classical
  intro h
  let x : Stream.{u} := fun l => if l = n.down then oneBit else zeroBit
  have hx : pulse.{u} x n.down = oneBit := by
    apply (pulse_apply x n.down).mpr
    refine ⟨by simp [x], ?_⟩
    intro l hl
    simp [x, ne_of_lt hl]
  have he := congrArg (fun f : X.{u} ⟶ X.{u} => f x n.down) h
  change transition ⟨0⟩ n (pulse.{u} x) n.down = transition ⟨0⟩ n (nil.{u} x) n.down at he
  have hn : ¬ ((⟨0⟩ : J.{u}).down ≤ n.down ∧ n.down < n.down) :=
    fun h => (Nat.lt_irrefl _) h.2
  rw [transition_apply, transition_apply, if_neg hn, if_neg hn] at he
  exact one_ne_zero (hx.symm.trans he)

noncomputable abbrev H : J.{u} ⥤ Type u := B.{u} ⋙ coyoneda.obj (Opposite.op X.{u})

noncomputable def pulseClass : stageClasses B.{u} X.{u} := colimit.ι H.{u} ⟨0⟩ pulse.{u}
noncomputable def nilClass : stageClasses B.{u} X.{u} := colimit.ι H.{u} ⟨0⟩ nil.{u}

lemma classes_ne : pulseClass.{u} ≠ nilClass.{u} := by
  intro h
  change colimit.ι H.{u} ⟨0⟩ pulse.{u} = colimit.ι H.{u} ⟨0⟩ nil.{u} at h
  obtain ⟨n, f, g, hn⟩ := (Types.FilteredColimit.colimit_eq_iff H.{u}).mp h
  exact stage_maps_ne n hn

lemma maps_eq : pulse.{u} ≫ colimit.ι B.{u} ⟨0⟩ = nil.{u} ≫ colimit.ι B.{u} ⟨0⟩ := by
  ext1 x
  obtain ⟨n, hn⟩ := eventually_equal x
  let f : (⟨0⟩ : J.{u}) ⟶ n := homOfLE (show (⟨0⟩ : J.{u}) ≤ n from Nat.zero_le n.down)
  have he := colimit.w B.{u} f
  change colimit.ι B.{u} ⟨0⟩ (pulse.{u} x) = colimit.ι B.{u} ⟨0⟩ (nil.{u} x)
  rw [← he]
  change colimit.ι B.{u} n (transition ⟨0⟩ n (pulse.{u} x)) =
    colimit.ι B.{u} n (transition ⟨0⟩ n (nil.{u} x))
  rw [hn]

lemma realize_ι (a : X.{u} ⟶ X.{u}) :
    realizeStage B.{u} X.{u} (colimit.ι H.{u} ⟨0⟩ a) = a ≫ colimit.ι B.{u} ⟨0⟩ := by
  exact congrArg (fun f : (X.{u} ⟶ X.{u}) ⟶ (X.{u} ⟶ colimit B.{u}) => f a)
    (colimit.ι_desc ((coyoneda.obj (Opposite.op X.{u})).mapCocone (colimit.cocone B.{u})) ⟨0⟩)

noncomputable def A : J.{u} ⥤ TopCat.{u} := (Functor.const J.{u}).obj X.{u}

noncomputable def out : colimit A.{u} ⟶ X.{u} :=
  colimit.desc A.{u} { pt := X.{u}, ι := { app := fun _ => 𝟙 X.{u}, naturality := by intros; rfl } }

lemma out_ι (i : J.{u}) : colimit.ι A.{u} i ≫ out.{u} = 𝟙 X.{u} := by
  unfold out
  rw [colimit.ι_desc]

lemma precompose_id (z : stageClasses B.{u} X.{u}) :
    precomposeStage B.{u} (𝟙 X.{u}) z = z := by
  have h : Functor.whiskerLeft B.{u} (coyoneda.map (𝟙 X.{u}).op) = 𝟙 H.{u} := by simp
  unfold precomposeStage
  rw [h]
  exact congrArg (fun f : colimit H.{u} ⟶ colimit H.{u} => f z)
    (colim.map_id H.{u})

noncomputable def realized : colimit A.{u} ⟶ colimit B.{u} :=
  out.{u} ≫ pulse.{u} ≫ colimit.ι B.{u} ⟨0⟩

lemma good (z : stageClasses B.{u} X.{u})
    (hz : realizeStage B.{u} X.{u} z = pulse.{u} ≫ colimit.ι B.{u} ⟨0⟩) :
    (∀ (i i' : J.{u}) (g : i ⟶ i'), precomposeStage B.{u} (A.{u}.map g) z = z) ∧
    (∀ i : J.{u}, realizeStage B.{u} X.{u} z = colimit.ι A.{u} i ≫ realized.{u}) := by
  constructor
  · intro i i' g
    exact precompose_id z
  · intro i
    rw [hz]
    unfold realized
    rw [← Category.assoc, out_ι]
    exact (Category.id_comp (pulse.{u} ≫ colimit.ι B.{u} ⟨0⟩)).symm

lemma impossible
    (h : ∃! x : (i : J.{u}) → stageClasses B.{u} (A.{u}.obj i),
      (∀ (i i' : J.{u}) (g : i ⟶ i'), precomposeStage B.{u} (A.{u}.map g) (x i') = x i) ∧
      (∀ i, realizeStage B.{u} (A.{u}.obj i) (x i) = colimit.ι A.{u} i ≫ realized.{u})) :
    False := by
  obtain ⟨w, _, hu⟩ := h
  have hp := hu (fun _ => pulseClass.{u}) (good pulseClass.{u} (realize_ι pulse.{u}))
  have hn := hu (fun _ => nilClass.{u}) (good nilClass.{u} ((realize_ι nil.{u}).trans maps_eq.symm))
  exact classes_ne (congrFun (hp.trans hn.symm) ⟨0⟩)

lemma space_properties :
    CompactSpace Stream.{u} ∧ T2Space Stream.{u} ∧ TotallyDisconnectedSpace Stream.{u} :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end StoneCounterexample

open StoneCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_492224.main := by
  intro h
  exact impossible (h J J A B
    (fun _ => space_properties)
    (fun _ => space_properties) realized)
