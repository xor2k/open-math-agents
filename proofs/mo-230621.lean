import OMAStatements.S_mo_230621

namespace OMA.Mo230621Helper

open OMA.S_mo_230621

private def listSum : List Int → Int
  | [] => 0
  | a :: as => a + listSum as

private lemma listSum_append (l₁ l₂ : List Int) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, Int.add_assoc]

private lemma listSum_map_zero {α : Type _} (l : List α) :
    listSum (l.map (fun _ => (0 : Int))) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [listSum, ih]

private lemma listSum_map_add {α : Type _} (l : List α) (f g : α → Int) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    omega

private lemma listSum_map_mul {α : Type _} (l : List α) (a : Int) (f : α → Int) :
    listSum (l.map (fun x => a * f x)) = a * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih, Int.mul_add]

private def atomDecomp (X : ConstructibleSpace) (A : X.CSet) : List X.CSet → List X.CSet
  | [] => [A]
  | B :: bs => atomDecomp X (X.inter A B) bs ++ atomDecomp X (X.diff A B) bs

private lemma chi_inter_univ (X : ConstructibleSpace) (W : X.CSet) :
    X.chi (X.inter W X.univ) = X.chi W := by
  apply X.chi_ext
  intro x
  simp [X.mem_inter, X.mem_univ]

private lemma chi_inter_atomDecomp (X : ConstructibleSpace) (W A : X.CSet) (bs : List X.CSet) :
    listSum ((atomDecomp X A bs).map (fun C => X.chi (X.inter W C))) = X.chi (X.inter W A) := by
  induction bs generalizing A with
  | nil => simp [atomDecomp, listSum]
  | cons B bs ih =>
    simp only [atomDecomp, List.map_append, listSum_append, ih]
    have h1 : X.chi (X.inter W (X.inter A B)) = X.chi (X.inter (X.inter W A) B) := by
      apply X.chi_ext
      intro x
      simp [X.mem_inter, Bool.and_assoc]
    have h2 : X.chi (X.inter W (X.diff A B)) = X.chi (X.diff (X.inter W A) B) := by
      apply X.chi_ext
      intro x
      simp [X.mem_inter, X.mem_diff, Bool.and_assoc]
    rw [h1, h2, ← X.chi_split]

private lemma mem_atomDecomp_subset (X : ConstructibleSpace) :
    ∀ {A : X.CSet} {bs : List X.CSet} {C : X.CSet},
      C ∈ atomDecomp X A bs → ∀ x, X.mem C x = true → X.mem A x = true
  | A, [], C, hC, x, hx => by
    simp [atomDecomp] at hC
    subst hC
    exact hx
  | A, B :: bs, C, hC, x, hx => by
    simp only [atomDecomp, List.mem_append] at hC
    rcases hC with h1 | h2
    · have := mem_atomDecomp_subset X h1 x hx
      rw [X.mem_inter, Bool.and_eq_true] at this
      exact this.1
    · have := mem_atomDecomp_subset X h2 x hx
      rw [X.mem_diff, Bool.and_eq_true] at this
      exact this.1

private lemma mem_atomDecomp_const (X : ConstructibleSpace) :
    ∀ {A : X.CSet} {bs : List X.CSet} {C : X.CSet},
      C ∈ atomDecomp X A bs → ∀ B ∈ bs,
        (∀ x, X.mem C x = true → X.mem B x = true) ∨
        (∀ x, X.mem C x = true → X.mem B x = false)
  | A, [], C, _, B, hB => by simp at hB
  | A, B' :: bs, C, hC, B, hB => by
    simp only [atomDecomp, List.mem_append] at hC
    simp only [List.mem_cons] at hB
    rcases hB with rfl | hB
    · rcases hC with h1 | h2
      · left
        intro x hx
        have := mem_atomDecomp_subset X h1 x hx
        rw [X.mem_inter, Bool.and_eq_true] at this
        exact this.2
      · right
        intro x hx
        have := mem_atomDecomp_subset X h2 x hx
        rw [X.mem_diff, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.2
    · rcases hC with h1 | h2
      · exact mem_atomDecomp_const X h1 B hB
      · exact mem_atomDecomp_const X h2 B hB

private lemma eulerIntegral_eq_sum_atomDecomp (X : ConstructibleSpace)
    (L : List (Int × X.CSet)) (bs : List X.CSet) :
    eulerIntegral X L =
      listSum ((atomDecomp X X.univ bs).map
        (fun C => eulerIntegral X (L.map (fun (a, W) => (a, X.inter W C))))) := by
  induction L with
  | nil =>
    simp [eulerIntegral, listSum_map_zero]
  | cons aw rest ih =>
    rcases aw with ⟨a, W⟩
    simp only [List.map_cons, eulerIntegral]
    rw [listSum_map_add, listSum_map_mul, chi_inter_atomDecomp, chi_inter_univ, ← ih]

private lemma eulerIntegral_map_inter_atom (X : ConstructibleSpace)
    (L : List (Int × X.CSet)) (bs : List X.CSet) (C : X.CSet)
    (hC : C ∈ atomDecomp X X.univ bs)
    (hL : ∀ p ∈ L, p.2 ∈ bs) :
    (∀ x, X.mem C x = false) →
      eulerIntegral X (L.map (fun (a, W) => (a, X.inter W C))) = 0 := by
  intro hEmpty
  induction L with
  | nil => rfl
  | cons aw rest ih =>
    rcases aw with ⟨a, W⟩
    simp only [List.map_cons, eulerIntegral]
    have h0 : X.chi (X.inter W C) = 0 := by
      apply X.chi_empty_of_forall_false
      intro x
      simp [X.mem_inter, hEmpty x]
    rw [h0, Int.mul_zero, Int.zero_add]
    exact ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))

private lemma eulerIntegral_map_inter_atom_nonempty (X : ConstructibleSpace)
    (L : List (Int × X.CSet)) (bs : List X.CSet) (C : X.CSet)
    (hC : C ∈ atomDecomp X X.univ bs)
    (hL : ∀ p ∈ L, p.2 ∈ bs)
    (x₀ : X.Pt) (hx₀ : X.mem C x₀ = true) :
    eulerIntegral X (L.map (fun (a, W) => (a, X.inter W C))) = evalComb X L x₀ * X.chi C := by
  induction L with
  | nil => simp [eulerIntegral, evalComb]
  | cons aw rest ih =>
    rcases aw with ⟨a, W⟩
    have hW : W ∈ bs := hL (a, W) (List.mem_cons_self ..)
    have ih' := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, eulerIntegral, evalComb, ih']
    have hchi : X.chi (X.inter W C) = if X.mem W x₀ then X.chi C else 0 := by
      rcases mem_atomDecomp_const X hC W hW with ht | hf
      · have hw0 : X.mem W x₀ = true := ht x₀ hx₀
        rw [if_pos hw0]
        apply X.chi_ext
        intro x
        rw [X.mem_inter]
        cases hcx : X.mem C x
        · simp
        · simp [ht x hcx]
      · have hw0 : X.mem W x₀ = false := hf x₀ hx₀
        simp only [hw0, Bool.false_eq_true, ↓reduceIte]
        apply X.chi_empty_of_forall_false
        intro x
        rw [X.mem_inter]
        cases hcx : X.mem C x
        · simp
        · simp [hf x hcx]
    rw [hchi]
    cases X.mem W x₀ <;> simp [Int.add_mul]

private lemma eulerIntegral_eq_of_evalComb_eq (X : ConstructibleSpace)
    (L₁ L₂ : List (Int × X.CSet))
    (h : ∀ x, evalComb X L₁ x = evalComb X L₂ x) :
    eulerIntegral X L₁ = eulerIntegral X L₂ := by
  let bs := L₁.map Prod.snd ++ L₂.map Prod.snd
  rw [eulerIntegral_eq_sum_atomDecomp X L₁ bs, eulerIntegral_eq_sum_atomDecomp X L₂ bs]
  congr 1
  apply List.map_congr_left
  intro C hC
  have hL₁ : ∀ p ∈ L₁, p.2 ∈ bs := fun p hp =>
    List.mem_append_left _ (List.mem_map_of_mem hp)
  have hL₂ : ∀ p ∈ L₂, p.2 ∈ bs := fun p hp =>
    List.mem_append_right _ (List.mem_map_of_mem hp)
  by_cases hne : ∃ x₀, X.mem C x₀ = true
  · rcases hne with ⟨x₀, hx₀⟩
    rw [eulerIntegral_map_inter_atom_nonempty X L₁ bs C hC hL₁ x₀ hx₀,
        eulerIntegral_map_inter_atom_nonempty X L₂ bs C hC hL₂ x₀ hx₀,
        h x₀]
  · have hEmpty : ∀ x, X.mem C x = false := by
      intro x
      cases hcx : X.mem C x
      · rfl
      · exfalso; exact hne ⟨x, hcx⟩
    rw [eulerIntegral_map_inter_atom X L₁ bs C hC hL₁ hEmpty,
        eulerIntegral_map_inter_atom X L₂ bs C hC hL₂ hEmpty]

private lemma evalComb_map_inter (X : ConstructibleSpace) (L : List (Int × X.CSet))
    (F : X.CSet) (x : X.Pt) :
    evalComb X (L.map (fun (a, W) => (a, X.inter W F))) x =
      if X.mem F x then evalComb X L x else 0 := by
  induction L with
  | nil => simp [evalComb]
  | cons aw rest ih =>
    rcases aw with ⟨a, W⟩
    simp only [List.map_cons, evalComb, ih, X.mem_inter]
    cases X.mem F x <;> cases X.mem W x <;> simp

private lemma eulerIntegral_append (X : ConstructibleSpace) (L₁ L₂ : List (Int × X.CSet)) :
    eulerIntegral X (L₁ ++ L₂) = eulerIntegral X L₁ + eulerIntegral X L₂ := by
  induction L₁ with
  | nil => simp [eulerIntegral]
  | cons aw rest ih =>
    rcases aw with ⟨a, W⟩
    simp [eulerIntegral, ih, Int.add_assoc]

private lemma evalComb_append (X : ConstructibleSpace) (L₁ L₂ : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (L₁ ++ L₂) x = evalComb X L₁ x + evalComb X L₂ x := by
  induction L₁ with
  | nil => simp [evalComb]
  | cons aw rest ih =>
    rcases aw with ⟨a, W⟩
    simp [evalComb, ih, Int.add_assoc]

private lemma evalComb_map_scale (X : ConstructibleSpace) (a : Int)
    (L : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (L.map (fun (b, U) => (a * b, U))) x = a * evalComb X L x := by
  induction L with
  | nil => simp [evalComb]
  | cons bu rest ih =>
    rcases bu with ⟨b, U⟩
    simp only [List.map_cons, evalComb, ih]
    cases X.mem U x <;> simp [Int.mul_add]

private lemma eulerIntegral_map_scale (X : ConstructibleSpace) (a : Int)
    (ss : List X.CSet) (c : X.CSet → Int) :
    eulerIntegral X (ss.map (fun S => (a * c S, S))) =
      a * eulerIntegral X (ss.map (fun S => (c S, S))) := by
  induction ss with
  | nil => simp [eulerIntegral]
  | cons S rest ih =>
    simp only [List.map_cons, eulerIntegral, ih, Int.mul_add, Int.mul_assoc]

private lemma evalComb_strat_false (Y : ConstructibleSpace) (ss : List Y.CSet)
    (c : Y.CSet → Int) (y : Y.Pt) (h : ∀ S ∈ ss, Y.mem S y = false) :
    evalComb Y (ss.map (fun S => (c S, S))) y = 0 := by
  induction ss with
  | nil => rfl
  | cons S rest ih =>
    simp only [List.map_cons, evalComb]
    have hS : Y.mem S y = false := h S (List.mem_cons_self ..)
    have hrest : ∀ R ∈ rest, Y.mem R y = false := fun R hR => h R (List.mem_cons_of_mem _ hR)
    simp [hS, ih hrest]

private lemma evalComb_strat_mem (Y : ConstructibleSpace) (ss : List Y.CSet)
    (c : Y.CSet → Int) (y : Y.Pt)
    (hdisj : ∀ i j (hi : i < ss.length) (hj : j < ss.length),
      i ≠ j → Y.mem (ss[i]'hi) y = true → Y.mem (ss[j]'hj) y = false) :
    ∀ S ∈ ss, Y.mem S y = true → evalComb Y (ss.map (fun R => (c R, R))) y = c S := by
  induction ss with
  | nil => intro S hS; simp at hS
  | cons S₀ rest ih =>
    intro S hS hyS
    have hdisj_rest : ∀ i j (hi : i < rest.length) (hj : j < rest.length),
        i ≠ j → Y.mem (rest[i]'hi) y = true → Y.mem (rest[j]'hj) y = false := by
      intro i j hi hj hij hri
      have hi' : i + 1 < (S₀ :: rest).length := Nat.succ_lt_succ hi
      have hj' : j + 1 < (S₀ :: rest).length := Nat.succ_lt_succ hj
      have hij' : i + 1 ≠ j + 1 := fun h => hij (Nat.succ.inj h)
      exact hdisj (i + 1) (j + 1) hi' hj' hij' hri
    by_cases h0 : Y.mem S₀ y = true
    · have hrest_false : ∀ R ∈ rest, Y.mem R y = false := by
        intro R hR
        rcases List.mem_iff_getElem.mp hR with ⟨j, hj, rfl⟩
        have h0' : Y.mem ((S₀ :: rest)[0]'(Nat.zero_lt_succ _)) y = true := h0
        exact hdisj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_ne_add_one j) h0'
      have hSS₀ : S = S₀ := by
        simp only [List.mem_cons] at hS
        rcases hS with rfl | hR
        · rfl
        · rw [hrest_false S hR] at hyS
          contradiction
      subst hSS₀
      simp only [List.map_cons, evalComb, h0, ↓reduceIte]
      rw [evalComb_strat_false Y rest c y hrest_false, Int.add_zero]
    · have h0f : Y.mem S₀ y = false := by
        cases h' : Y.mem S₀ y
        · rfl
        · contradiction
      have hSrest : S ∈ rest := by
        simp only [List.mem_cons] at hS
        rcases hS with rfl | hR
        · rw [h0f] at hyS
          contradiction
        · exact hR
      simp only [List.map_cons, evalComb, h0f, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact ih hdisj_rest S hSrest hyS

private lemma pushforward_comp_helper (X Y Z : ConstructibleSpace)
    (f : Morphism X Y) (g : Morphism Y Z) (h : Morphism X Z)
    (z : Z.Pt)
    (hStrat : ∀ (W : X.CSet),
      ∃ (st : Stratification Y (g.fiber z)) (c : Y.CSet → Int),
        (∀ S ∈ st.strata, ∀ y, Y.mem S y = true → X.chi (X.inter W (f.fiber y)) = c S) ∧
        X.chi (X.inter W (h.fiber z)) =
          eulerIntegral Y (st.strata.map (fun S => (c S, S)))) :
    ∀ (L : List (Int × X.CSet)),
      ∃ L_strat : List (Int × Y.CSet),
        (∀ y, evalComb Y L_strat y = if Y.mem (g.fiber z) y then pushforwardComb f L y else 0) ∧
        eulerIntegral Y L_strat = pushforwardComb h L z
  | [] => ⟨[], fun y => by simp [evalComb, pushforwardComb, eulerIntegral], rfl⟩
  | (a, W) :: rest => by
    rcases hStrat W with ⟨st, c, hc₁, hc₂⟩
    rcases pushforward_comp_helper X Y Z f g h z hStrat rest with ⟨L_rest, h_eval_rest, h_int_rest⟩
    refine ⟨st.strata.map (fun S => (a * c S, S)) ++ L_rest, ?_, ?_⟩
    · intro y
      rw [evalComb_append, h_eval_rest y]
      by_cases hy : Y.mem (g.fiber z) y = true
      · rcases st.cover y hy with ⟨S, hS, hyS⟩
        have hev := evalComb_strat_mem Y st.strata (fun S => a * c S) y
          (fun i j hi hj hij => st.disjoint i j hi hj hij y) S hS hyS
        rw [hev, ← hc₁ S hS y hyS]
        simp [hy, pushforwardComb, eulerIntegral]
      · have hyf : Y.mem (g.fiber z) y = false := by
          cases h' : Y.mem (g.fiber z) y
          · rfl
          · contradiction
        have hfalse : ∀ S ∈ st.strata, Y.mem S y = false := by
          intro S hS
          cases h' : Y.mem S y
          · rfl
          · exfalso; exact hy (st.subset S hS y h')
        rw [evalComb_strat_false Y st.strata (fun S => a * c S) y hfalse]
        simp [hyf]
    · rw [eulerIntegral_append, eulerIntegral_map_scale, ← hc₂, h_int_rest]
      rfl

end OMA.Mo230621Helper

theorem OMA.solution : type_of% @OMA.S_mo_230621.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X L₁ L₂ h
    exact OMA.Mo230621Helper.eulerIntegral_eq_of_evalComb_eq X L₁ L₂ h
  · intro X Y f
    refine ⟨?_, ?_, ?_⟩
    · intro L₁ L₂ h p
      apply OMA.Mo230621Helper.eulerIntegral_eq_of_evalComb_eq
      intro x
      rw [OMA.Mo230621Helper.evalComb_map_inter, OMA.Mo230621Helper.evalComb_map_inter, h x]
    · intro L₁ L₂ p
      simp [OMA.S_mo_230621.pushforwardComb, List.map_append,
        OMA.Mo230621Helper.eulerIntegral_append]
    · intro W p
      simp [OMA.S_mo_230621.pushforwardComb, OMA.S_mo_230621.eulerIntegral]
  · intro X Y f W st c hc
    refine ⟨st.strata.map (fun S => (c S, S)), ?_⟩
    intro p
    rcases st.cover p (Y.mem_univ p) with ⟨S, hS, hpS⟩
    have hev := OMA.Mo230621Helper.evalComb_strat_mem Y st.strata c p
      (fun i j hi hj hij => st.disjoint i j hi hj hij p) S hS hpS
    rw [hev, ← hc S hS p hpS]
    simp [OMA.S_mo_230621.pushforwardComb, OMA.S_mo_230621.eulerIntegral]
  · intro X Y f hW L
    induction L with
    | nil =>
      exact ⟨[], fun p => by simp [OMA.S_mo_230621.evalComb, OMA.S_mo_230621.pushforwardComb,
        OMA.S_mo_230621.eulerIntegral]⟩
    | cons aw rest ih =>
      rcases aw with ⟨a, W⟩
      rcases hW W with ⟨Lw, hLw⟩
      rcases ih with ⟨Lrest, hLrest⟩
      refine ⟨Lw.map (fun (b, U) => (a * b, U)) ++ Lrest, ?_⟩
      intro p
      rw [OMA.Mo230621Helper.evalComb_append, OMA.Mo230621Helper.evalComb_map_scale,
        hLw p, hLrest p]
      simp [OMA.S_mo_230621.pushforwardComb, OMA.S_mo_230621.eulerIntegral]
  · intro X Y f Φ h0 hcons hind L p
    induction L with
    | nil => exact h0 p
    | cons aw rest ih =>
      rcases aw with ⟨a, W⟩
      rw [hcons a W rest p, hind W p, ih]
      rfl
  · intro X idM hid hchi L x
    induction L with
    | nil => rfl
    | cons aw rest ih =>
      rcases aw with ⟨a, W⟩
      simp only [OMA.S_mo_230621.pushforwardComb, List.map_cons, OMA.S_mo_230621.eulerIntegral,
        OMA.S_mo_230621.evalComb]
      change a * X.chi (X.inter W (idM.fiber x)) +
          OMA.S_mo_230621.pushforwardComb idM rest x =
        (if X.mem W x then a else 0) + OMA.S_mo_230621.evalComb X rest x
      rw [ih]
      congr 1
      cases hWx : X.mem W x
      · have hzero : X.chi (X.inter W (idM.fiber x)) = 0 := by
          apply X.chi_empty_of_forall_false
          intro y
          rw [X.mem_inter]
          cases hy : X.mem (idM.fiber x) y
          · simp
          · have hfx : idM.toFun y = x := (idM.mem_fiber x y).mp hy
            have hyx : y = x := by rw [← hid y, hfx]
            subst hyx
            simp [hWx]
        simp [hzero]
      · have hsame : X.chi (X.inter W (idM.fiber x)) = X.chi (idM.fiber x) := by
          apply X.chi_ext
          intro y
          rw [X.mem_inter]
          cases hy : X.mem (idM.fiber x) y
          · simp
          · have hfx : idM.toFun y = x := (idM.mem_fiber x y).mp hy
            have hyx : y = x := by rw [← hid y, hfx]
            subst hyx
            simp [hWx]
        simp [hsame, hchi x]
  · intro X Y Z f g h L z Lf hLf hStrat
    rcases OMA.Mo230621Helper.pushforward_comp_helper X Y Z f g h z hStrat L with
      ⟨L_strat, h_eval, h_int⟩
    rw [← h_int]
    apply OMA.Mo230621Helper.eulerIntegral_eq_of_evalComb_eq
    intro y
    rw [h_eval y, OMA.Mo230621Helper.evalComb_map_inter, hLf y]
