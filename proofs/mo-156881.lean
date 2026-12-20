import OMAStatements.S_mo_156881
import Mathlib

open OMA.S_mo_156881 CategoryTheory CategoryTheory.Limits

namespace OMA_Helpers

section
variable {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
lemma hasSup (e : G ≃o ℝ) (s : Set G) (hn : s.Nonempty) (hb : BddAbove s) :
    ∃ a, IsLUB s a :=
  ⟨_, e.isLUB_image.mp (isLUB_csSup (hn.image e) (e.monotone.map_bddAbove hb))⟩

lemma arch (e : G ≃o ℝ) : Archimedean G := by
  constructor
  intro x y hy
  by_contra! h
  obtain ⟨a, ha⟩ := hasSup e (Set.range fun n : ℕ => n • y)
    (Set.range_nonempty _) ⟨x, by rintro _ ⟨n, rfl⟩; exact (h n).le⟩
  have hh : a ≤ a - y := by
    apply ha.2
    rintro _ ⟨n, rfl⟩
    rw [le_sub_iff_add_le, ← succ_nsmul]
    exact ha.1 (Set.mem_range_self _)
  exact (sub_lt_self a hy).not_ge hh

omit [IsOrderedAddMonoid G] in
lemma onto (e : G ≃o ℝ) (f : G →+ ℝ) (hf : StrictMono f) :
    Function.Surjective f := by
  have hd : Dense (f.range : Set ℝ) := by
    apply AddSubgroup.dense_of_no_min
    · obtain ⟨x, hx⟩ := exists_gt (e 0)
      have hp := hf (e.lt_symm_apply.mpr hx)
      rw [map_zero] at hp
      intro h
      have hm : f (e.symm x) ∈ f.range := ⟨_, rfl⟩
      rw [h, AddSubgroup.mem_bot] at hm
      exact hp.ne' hm
    · rintro ⟨_, ⟨⟨a, rfl⟩, ha⟩, h⟩
      have hp : (0 : G) < a := hf.lt_iff_lt.mp (by simpa using ha)
      obtain ⟨b, hb, hb'⟩ := exists_between (e.strictMono hp)
      exact (hf (e.symm_apply_lt.mpr hb')).not_ge
        (h (show f (e.symm b) ∈ {g | g ∈ f.range ∧ 0 < g} from
          ⟨⟨_, rfl⟩, by simpa using hf (e.lt_symm_apply.mpr hb)⟩))
  intro r
  obtain ⟨_, ⟨a, rfl⟩, _, ha⟩ := hd.exists_between (sub_lt_self r zero_lt_one)
  obtain ⟨_, ⟨b, rfl⟩, hb, _⟩ := hd.exists_between (lt_add_one r)
  obtain ⟨x, hx⟩ := hasSup e {x | f x ≤ r} ⟨a, ha.le⟩
    ⟨b, fun _ hy => hf.le_iff_le.mp (le_trans hy hb.le)⟩
  refine ⟨x, le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · intro h
    obtain ⟨_, ⟨y, rfl⟩, hy, hy'⟩ := hd.exists_between h
    exact hy'.not_ge (hf.monotone (hx.2 (show y ∈ upperBounds {x | f x ≤ r} from
      fun _ hz => hf.le_iff_le.mp (le_trans hz hy.le))))
  · intro h
    obtain ⟨_, ⟨y, rfl⟩, hy, hy'⟩ := hd.exists_between h
    exact hy.not_ge (hf.monotone (hx.1 (show y ∈ {x | f x ≤ r} from hy'.le)))

lemma realIso (e : G ≃o ℝ) : ∃ f : G ≃+ ℝ, StrictMono f := by
  let := arch e
  obtain ⟨f, hi⟩ := Archimedean.exists_orderAddMonoidHom_real_injective G
  have hs : StrictMono f := f.monotone'.strictMono_of_injective hi
  exact ⟨AddEquiv.ofBijective f.toAddMonoidHom ⟨hi, onto e _ hs⟩, hs⟩

omit [IsOrderedAddMonoid G] in
lemma proportional (u : G ≃+ ℝ) (hu : StrictMono u) (v : G →+ ℝ) (hv : StrictMono v) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, v x = a * u x := by
  let f := v.comp u.symm.toAddMonoidHom
  have hf : StrictMono f := hv.comp (show StrictMono u.symm from by
    intro x y h
    exact hu.lt_iff_lt.mp (by simpa using h))
  have hc := hf.monotone.continuous_of_surjective (onto (OrderIso.refl ℝ) f hf)
  refine ⟨f 1, by simpa using hf zero_lt_one, fun x => ?_⟩
  have h := (f.toRealLinearMap hc).map_smul (u x) 1
  change f (u x * 1) = u x * f 1 at h
  rw [mul_one, mul_comm] at h
  simpa [f] using h

end

variable {n : ℕ} {C : Type 1} [Category.{0} C] {D : Model n C}
  {T : C} {i j k : Fin n} {s : Finset (Fin n)} {m : D.Op}

lemma flipMix (s : Finset (Fin n)) (x y : D.Profile T) :
    mix sᶜ x y = mix s y x := by
  funext l
  simp [mix]

lemma same (s : Finset (Fin n)) (x : D.Profile T) : mix s x x = x := by
  funext l
  simp [mix]

lemma swapEq (h : D.Independent) (s : Finset (Fin n)) (x y z : D.Profile T)
    (he : D.eval T (mix s x (D.base T)) = D.eval T (mix s y (D.base T))) :
    D.eval T (mix s x z) = D.eval T (mix s y z) := by
  let := D.ord T
  apply le_antisymm
  · exact (h T s x y z _).mpr he.le
  · exact (h T s y x z _).mpr he.ge

def Splits (D : Model n C) (m : D.Op) (s : Finset (Fin n)) : Prop :=
  ∀ T (x y : D.Profile T),
    m T (D.eval T (mix s x (D.base T))) (D.eval T (mix s (D.base T) y)) =
      D.eval T (mix s x y)

def rev (D : Model n C) (m : D.Op) : D.Op := fun T a b => m T b a

lemma reverseSplit (p : Splits D m s) : Splits D (rev D m) sᶜ := by
  intro T x y
  simp only [flipMix, rev]
  exact p T y x

lemma pick (hi : D.Solvable i) (hs : i ∈ s) (a : T ⟶ D.S) :
    ∃ x : D.Profile T, D.eval T (mix s x (D.base T)) = a := by
  obtain ⟨x, hx⟩ := hi T (D.base T) a
  refine ⟨mix {i} x (D.base T), ?_⟩
  rw [← hx]
  congr 1
  funext l
  by_cases hl : l = i <;> simp [mix, hl, hs]

lemma other (hj : D.Solvable j) (hs : j ∉ s) (a : T ⟶ D.S) :
    ∃ y : D.Profile T, D.eval T (mix s (D.base T) y) = a := by
  simpa only [flipMix] using pick hj (Finset.mem_compl.mpr hs) a

lemma makeOp (h : D.Independent) (hi : D.Solvable i) (hj : D.Solvable j)
    (hij : i ≠ j) : ∃ m, Splits D m {i} := by
  choose x hx using fun T => hi T (D.base T)
  choose y hy using fun T => other (T := T) hj (s := {i}) (by simp [Ne.symm hij])
  refine ⟨fun T a b => D.eval T (mix {i} (x T a) (y T b)), ?_⟩
  intro T a b
  refine (swapEq h {i} _ a _ (hx T _)).trans ?_
  have e := swapEq h ({i} : Finset (Fin n))ᶜ
    (y T (D.eval T (mix {i} (D.base T) b))) b a
  simp only [flipMix] at e
  exact e (hy T _)

lemma extendSplit (h : D.Independent) (hi : D.Solvable i)
    (p : Splits D m {i}) (hs : i ∈ s) : Splits D m s := by
  intro T x y
  obtain ⟨z, hz⟩ := hi T (D.base T) (D.eval T (mix s x (D.base T)))
  have eq : mix s (mix {i} z (D.base T)) (D.base T) = mix {i} z (D.base T) := by
    funext l
    by_cases hl : l = i <;> simp [mix, hl, hs]
  refine Eq.trans ?_ (swapEq h s _ x y ((congrArg (D.eval T) eq).trans hz))
  rw [← hz, ← show mix {i} (D.base T) (mix s (D.base T) y) = mix s (D.base T) y by
    funext l; by_cases hl : l = i <;> simp [mix, hl, hs], p]
  congr 1
  funext l
  by_cases hl : l = i <;> simp [mix, hl, hs]

lemma uniq (p : Splits D m s) {m' : D.Op} (q : Splits D m' s)
    (hi : D.Solvable i) (hj : D.Solvable j) (his : i ∈ s) (hjs : j ∉ s) : m = m' := by
  funext T a b
  obtain ⟨x, rfl⟩ := pick hi his a
  obtain ⟨y, rfl⟩ := other hj hjs b
  rw [p, q]

lemma allSplit (h : D.Independent) (hi : D.Solvable i) (hj : D.Solvable j)
    (hk : D.Solvable k) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (p : Splits D m {i}) : rev D m = m ∧ ∀ s, Splits D m s := by
  have q : Splits D (rev D m) {j} := by
    simpa using reverseSplit (extendSplit h hi p (s := {j}ᶜ) (by simp [hij]))
  have hc : rev D m = m := uniq
    (extendSplit h hj q (s := {k}ᶜ) (by simp [hjk]))
    (extendSplit h hi p (by simp [Ne.symm hki])) hi hk (by simp [Ne.symm hki]) (by simp)
  refine ⟨hc, fun s => ?_⟩
  by_cases hs : i ∈ s
  · exact extendSplit h hi p hs
  · simpa only [compl_compl, hc] using
      reverseSplit (extendSplit h hi p (Finset.mem_compl.mpr hs))

lemma insertScore (p : Splits D m {i}) (x y : D.Profile T) (hy : y i = D.base T i) :
    m T (D.eval T (mix {i} x (D.base T))) (D.eval T y) = D.eval T (mix {i} x y) := by
  have he : mix {i} (D.base T) y = y := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [mix, hy]
    · simp [mix, hl]
  simpa only [he] using p T x y

lemma assocScore (hi : D.Solvable i) (hj : D.Solvable j) (hk : D.Solvable k)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hc : ∀ T a b, m T a b = m T b a) (p : ∀ s, Splits D m s)
    (a b c : T ⟶ D.S) : m T (m T a b) c = m T a (m T b c) := by
  obtain ⟨x, rfl⟩ := hi T (D.base T) a
  obtain ⟨y, rfl⟩ := hj T (D.base T) b
  obtain ⟨z, rfl⟩ := hk T (D.base T) c
  rw [hc T (m T _ _), hc T (D.eval T (mix {j} _ _)) _]
  have h1 := insertScore (p {i}) x (mix {j} y (D.base T)) (by simp [mix, hij])
  have h2 := insertScore (p {k}) z (mix {j} y (D.base T)) (by simp [mix, Ne.symm hjk])
  rw [h1, h2, insertScore (p {k}) z _ (by simp [mix, hki, Ne.symm hjk]),
    insertScore (p {i}) x _ (by simp [mix, Ne.symm hki, hij])]
  congr 1
  funext l
  by_cases hl : l = i <;> simp [mix, hl, Ne.symm hki]

lemma mapMix {U : C} (f : U ⟶ T) (x y : D.Profile T) (s : Finset (Fin n)) :
    (fun l => f ≫ mix s x y l) = mix s (fun l => f ≫ x l) (fun l => f ≫ y l) := by
  funext l
  by_cases hl : l ∈ s <;> simp [mix, hl]

lemma groupLaw (h : D.Independent) (ht : D.Three) : ∃! m, D.Represents m := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hjk, hki⟩ := ht
  have hji : j ∉ ({i} : Finset (Fin n)) := by simp [Ne.symm hij]
  obtain ⟨m, hm⟩ := makeOp h hi hj hij
  obtain ⟨he, p⟩ := allSplit h hi hj hk hij hjk hki hm
  have hc : ∀ T a b, m T a b = m T b a := fun T a b =>
    congrArg (fun r : D.Op => r T b a) he
  refine ⟨m, ⟨?_, ?_, hc, fun _ => assocScore hi hj hk hij hjk hki hc p,
    ?_, ?_, fun T s => p s T⟩, fun m' h' =>
      uniq (fun T => h'.split T {i}) hm hi hj (by simp) hji⟩
  · intro T U f a b
    obtain ⟨x, rfl⟩ := hi T (D.base T) a
    obtain ⟨y, rfl⟩ := other hj hji b
    rw [hm, D.eval_nat, D.eval_nat, D.eval_nat]
    simp only [mapMix, D.base_nat]
    exact (hm U _ _).symm
  · intro T a
    obtain ⟨x, rfl⟩ := hi T (D.base T) a
    simpa only [same, Model.zeroScore] using hm T x (D.base T)
  · intro T a
    obtain ⟨y, rfl⟩ := other hj hji a
    obtain ⟨x, hx⟩ := hi T y (D.zeroScore T)
    exact ⟨_, (hc T _ _).trans ((hm T x y).trans hx)⟩
  · intro T a b c
    obtain ⟨x, rfl⟩ := hi T (D.base T) a
    obtain ⟨y, rfl⟩ := hi T (D.base T) b
    obtain ⟨z, rfl⟩ := other hj hji c
    rw [hm, hm]
    exact h T {i} x y z (D.base T)

lemma sumFormula (hm : D.Represents m) (u : (T ⟶ D.S) → ℝ)
    (hz : u (D.zeroScore T) = 0) (ha : ∀ a b, u (m T a b) = u a + u b)
    (x : D.Profile T) (s : Finset (Fin n)) :
    u (D.eval T (mix s x (D.base T))) =
      ∑ i ∈ s, u (D.eval T (mix {i} x (D.base T))) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : mix ∅ x (D.base T) = D.base T := by funext l; simp [mix]
    rw [e, Finset.sum_empty]
    exact hz
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih, ← ha,
      insertScore (m := m) (fun U => hm.split U {i}) x _ (by simp [mix, hi])]
    congr 2
    funext l
    by_cases hl : l = i <;> simp [mix, hl]

lemma scales (ht : D.Three) (hm : D.Represents m)
    (hw : ∃ w : (T ⟶ D.S) → ℝ, Function.Bijective w ∧
        ∀ a b, (D.ord T).le a b ↔ w a ≤ w b) : D.RealRepresentation T := by
  obtain ⟨w, hw, hle⟩ := hw
  let : Add (T ⟶ D.S) := ⟨m T⟩
  let : Zero (T ⟶ D.S) := ⟨D.zeroScore T⟩
  let : Neg (T ⟶ D.S) := ⟨fun a => (hm.inverse T a).choose⟩
  let : AddGroup (T ⟶ D.S) := AddGroup.ofLeftAxioms (hm.assoc T)
    (fun a => (hm.comm T _ _).trans (hm.unit T a))
    (fun a => (hm.comm T _ _).trans (hm.inverse T a).choose_spec)
  let : AddCommGroup (T ⟶ D.S) := ⟨hm.comm T⟩
  let : LinearOrder (T ⟶ D.S) := LinearOrder.lift' w hw.1
  have hw' (a b : T ⟶ D.S) : (D.ord T).le a b ↔ a ≤ b := hle a b
  have hr (a b : T ⟶ D.S) (hab : a ≤ b) (c : T ⟶ D.S) : a + c ≤ b + c :=
    (hw' _ _).mp ((hm.ordered T a b c).mpr ((hw' _ _).mpr hab))
  let : IsOrderedAddMonoid (T ⟶ D.S) := ⟨hr, fun a b hab c => by
    rw [add_comm c a, add_comm c b]
    exact hr a b hab c⟩
  obtain ⟨u, hu⟩ := realIso (G := T ⟶ D.S) ⟨Equiv.ofBijective w hw, by intros; rfl⟩
  have hu' (a b : T ⟶ D.S) : (D.ord T).le a b ↔ u a ≤ u b :=
    (hw' a b).trans hu.le_iff_le.symm
  have hz : u (D.zeroScore T) = 0 := map_zero u
  have ha (a b) : u (m T a b) = u a + u b := map_add u a b
  refine ⟨u, u.bijective, ⟨hu', ?_⟩, ?_, ?_⟩
  · intro s x y
    rw [hz, add_zero, ← ha, hm.split]
  · intro x
    have e : mix Finset.univ x (D.base T) = x := by funext l; simp [mix]
    simpa only [e] using sumFormula hm u hz ha x Finset.univ
  · rintro v ⟨hv, hs⟩
    obtain ⟨i, j, _, hi, hj, _, hij, _⟩ := ht
    have he (a b : T ⟶ D.S) : v (m T a b) + v (D.zeroScore T) = v a + v b := by
      obtain ⟨x, rfl⟩ := hi T (D.base T) a
      obtain ⟨y, rfl⟩ := other hj (s := {i}) (by simp [Ne.symm hij]) b
      rw [hm.split]
      exact hs _ _ _
    let g : (T ⟶ D.S) →+ ℝ :=
      { toFun := fun a => v a - v (D.zeroScore T)
        map_zero' := sub_self _
        map_add' := fun a b => by
          change v (m T a b) - _ = _ + _
          linarith [he a b] }
    have hg : StrictMono g := by
      intro a b hab
      apply sub_lt_sub_right
      exact lt_of_not_ge fun h => hab.not_ge ((hw' _ _).mp ((hv _ _).mpr h))
    obtain ⟨a, ha', hg'⟩ := proportional u hu g hg
    exact ⟨a, v (D.zeroScore T), ha', fun x => sub_eq_iff_eq_add.mp (hg' x)⟩

lemma obstructionProof : obstruction := by
  let f : ℝ → ℝ → ℝ := fun x y => max (x + 2*y) (2*x + y)
  have row (x : ℝ) : StrictMono (f x) ∧ Function.Surjective (f x) := by
    constructor
    · intro a b hab
      exact max_lt (lt_max_of_lt_left (by linarith)) (lt_max_of_lt_right (by linarith))
    · intro r
      by_cases h : 3*x ≤ r
      · refine ⟨(r-x)/2, ?_⟩
        dsimp [f]
        rw [max_eq_left (by linarith)]
        ring
      · refine ⟨r-2*x, ?_⟩
        dsimp [f]
        rw [max_eq_right (by linarith)]
        ring
  have symm (y : ℝ) : (fun x => f x y) = f y := by
    funext x
    dsimp [f]
    rw [add_comm x, add_comm _ y, max_comm]
  refine ⟨f, ⟨row, fun y => by rw [symm]; exact row y⟩, ?_⟩
  rintro ⟨u, v, h⟩
  have h₁ := (h 0 4 3 2).mp (by norm_num [f])
  have h₂ := (h 3 3 1 4).mp (by norm_num [f])
  have h₃ : ¬ f 0 3 ≤ f 1 2 := by norm_num [f]
  exact h₃ ((h 0 3 1 2).mpr (by linarith))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_156881.main := by
  refine ⟨?_, obstructionProof⟩
  intro n C inst prod D h ht
  have hg := groupLaw h ht
  obtain ⟨m, hm⟩ := hg.exists
  exact ⟨hg, fun _ => scales ht hm⟩
