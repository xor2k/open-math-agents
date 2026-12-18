import OMAStatements.S_mo_458604

open OMA.S_mo_458604

namespace DeterminacyProof

variable {T U : Formula → Prop} {Γ Δ : List Formula} {p q : Formula}

lemma under (h : Γ ⊆ Δ) : p :: Γ ⊆ p :: Δ := by
  intro a ha
  exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (fun b => h b))

lemma mapped (h : Γ ⊆ Δ) : Γ.map shift1 ⊆ Δ.map shift1 := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (h hb)

lemma extend (inc : ∀ {a}, T a → U a) (d : IPrf T Γ p) (sub : Γ ⊆ Δ) :
    IPrf U Δ p := by
  induction d generalizing Δ with
  | ax h => exact .ax (inc h)
  | hyp h => exact .hyp (sub h)
  | impI _ ih => exact .impI (ih (under sub))
  | impE _ _ i j => exact .impE (i sub) (j sub)
  | conjI _ _ i j => exact .conjI (i sub) (j sub)
  | conjEL _ i => exact .conjEL (i sub)
  | conjER _ i => exact .conjER (i sub)
  | disjIL _ i => exact .disjIL (i sub)
  | disjIR _ i => exact .disjIR (i sub)
  | disjE _ _ _ i j k => exact .disjE (i sub) (j (under sub)) (k (under sub))
  | botE _ i => exact .botE (i sub)
  | allI _ i => exact .allI (i (mapped sub))
  | allE s _ i => exact .allE s (i sub)
  | exI s _ i => exact .exI s (i sub)
  | exE _ _ i j => exact .exE (i sub) (j (under (mapped sub)))
  | eqRefl x => exact .eqRefl x
  | eqSubst x y p _ _ i j => exact .eqSubst x y p (i sub) (j sub)

lemma equiv (em : ∀ a : Formula, IPrf T [] a.lem) :
    CPrf T Γ p ↔ IPrf T Γ p := by
  constructor
  · intro d
    induction d with
    | ax h => exact .ax h
    | hyp h => exact .hyp h
    | impI _ ih => exact .impI ih
    | impE _ _ i j => exact .impE i j
    | conjI _ _ i j => exact .conjI i j
    | conjEL _ i => exact .conjEL i
    | conjER _ i => exact .conjER i
    | disjIL _ i => exact .disjIL i
    | disjIR _ i => exact .disjIR i
    | disjE _ _ _ i j k => exact .disjE i j k
    | botE _ i => exact .botE i
    | allI _ i => exact .allI i
    | allE s _ i => exact .allE s i
    | exI s _ i => exact .exI s i
    | exE _ _ i j => exact .exE i j
    | eqRefl x => exact .eqRefl x
    | eqSubst x y p _ _ i j => exact .eqSubst x y p i j
    | lemAx a => exact extend (fun h => h) (em a) (List.nil_subset _)
  · intro d
    induction d with
    | ax h => exact .ax h
    | hyp h => exact .hyp h
    | impI _ ih => exact .impI ih
    | impE _ _ i j => exact .impE i j
    | conjI _ _ i j => exact .conjI i j
    | conjEL _ i => exact .conjEL i
    | conjER _ i => exact .conjER i
    | disjIL _ i => exact .disjIL i
    | disjIR _ i => exact .disjIR i
    | disjE _ _ _ i j k => exact .disjE i j k
    | botE _ i => exact .botE i
    | allI _ i => exact .allI i
    | allE s _ i => exact .allE s i
    | exI s _ i => exact .exI s i
    | exE _ _ i j => exact .exE i j
    | eqRefl x => exact .eqRefl x
    | eqSubst x y p _ _ i j => exact .eqSubst x y p i j

lemma comp (a : Formula) (r s : Nat → Nat) :
    (a.rename r).rename s = a.rename (fun i => s (r i)) := by
  have lift (f g : Nat → Nat) :
      (fun i => liftRen g (liftRen f i)) = liftRen (fun i => g (f i)) := by
    funext i
    cases i <;> rfl
  induction a generalizing r s <;> simp_all only [Formula.rename]

lemma agree (a : Formula) (n : Nat) (h : FreeBound n a)
    (r s : Nat → Nat) (e : ∀ i, i < n → r i = s i) :
    a.rename r = a.rename s := by
  have lift {m : Nat} {f g : Nat → Nat} (d : ∀ i, i < m → f i = g i) :
      ∀ i, i < m + 1 → liftRen f i = liftRen g i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (d i (Nat.lt_of_succ_lt_succ hi))
  induction a generalizing n r s with
  | bot => rfl
  | eq i j | mem i j =>
    simp only [FreeBound] at h
    simp only [Formula.rename, e i h.1, e j h.2]
  | imp a b i j | conj a b i j | disj a b i j =>
    simp only [FreeBound] at h
    simp only [Formula.rename, i n h.1 r s e, j n h.2 r s e]
  | all a i | ex a i =>
    simp only [Formula.rename, i (n+1) h _ _ (lift e)]

lemma one (h : FreeBound 1 p) (x : Nat) (r : Nat → Nat) :
    (app1 p x).rename r = app1 p (r x) := by
  unfold app1
  rw [comp]
  apply agree _ _ h
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ hi))

variable (G : GameSpec)

lemma three (x y z : Nat) (r : Nat → Nat) :
    (app3 G.outcomeRel x y z).rename r = app3 G.outcomeRel (r x) (r y) (r z) := by
  unfold app3
  rw [comp]
  apply agree _ _ G.outcomeRel_bound
  intro i hi
  match i with
  | 0 | 1 | 2 => rfl
  | i + 3 => exact False.elim (Nat.not_lt_zero i
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))

lemma useProof (d : IPrf T Γ p) (k : IPrf T Γ p → IPrf T Γ q) : IPrf T Γ q := k d

lemma here : IPrf T (p :: Γ) p := .hyp (.head _)

lemma nextHyp (h : IPrf T Γ p) : IPrf T (q :: Γ) p :=
  extend (fun a => a) h (fun _ ha => .tail _ ha)

lemma base (h : IPrf IZF [] p) : IPrf (IZF_plus_AD G) Γ p :=
  extend Or.inl h (List.nil_subset _)

lemma excluded (sets : IPrf IZF [] (playSetExists G))
    (play : IPrf IZF [] (playable G)) (a : Formula) :
    IPrf (IZF_plus_AD G) [] a.lem := by
  -- Separate the plays satisfying a, shifting past the play set and element.
  apply IPrf.exE (base G sets)
  have sep : IPrf (IZF_plus_AD G) [] (axSep (shift1 (shift1 a))) :=
    .ax (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))))
  apply IPrf.exE (IPrf.allE 0 (nextHyp sep))
  have det : IPrf (IZF_plus_AD G) [] (AD_axiom G) := .ax (.inr rfl)
  refine useProof (IPrf.allE 0 (nextHyp (nextHyp det))) ?_
  intro game
  simp only [List.map_cons, List.map_nil, shift1, subst0, Formula.lem, Formula.neg,
    Formula.iff, Formula.rename, one G.playMem_bound, one G.aliceStratMem_bound,
    one G.bobStratMem_bound, three G, liftRen, comp] at game ⊢
  refine IPrf.disjE (IPrf.impE game ?_) ?_ ?_
  · apply IPrf.allI
    apply IPrf.impI
    refine useProof (IPrf.allE 0 (nextHyp here)) ?_
    intro payoff
    refine useProof (IPrf.allE 0 (nextHyp (nextHyp here))) ?_
    intro space
    simp only [List.map_cons, List.map_nil, shift1, subst0, Formula.rename,
      one G.playMem_bound, liftRen, comp] at payoff space ⊢
    exact space.conjEL.impE (payoff.conjEL.impE here).conjEL
  -- Against Alice's winning strategy, choose any Bob strategy.
  · refine IPrf.exE here ?_
    refine IPrf.exE (base G play).conjEL.conjER ?_
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G,
      liftRen, comp]
    refine useProof ((base G play).conjER.allE 1) ?_
    intro first
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.aliceStratMem_bound,
      one G.bobStratMem_bound, three G, liftRen] at first
    refine useProof ((first.impE (nextHyp here).conjEL).allE 0) ?_
    intro second
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.bobStratMem_bound, three G, liftRen] at second
    refine IPrf.exE (second.impE here) ?_
    apply IPrf.disjIL
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G,
      liftRen, comp]
    refine useProof ((nextHyp (nextHyp here)).conjER.allE 1) ?_
    intro win
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.bobStratMem_bound, three G, liftRen] at win
    refine useProof ((win.impE (nextHyp here)).allE 0) ?_
    intro result
    refine useProof ((nextHyp (nextHyp (nextHyp (nextHyp here)))).allE 0) ?_
    intro payoff
    simp only [subst0, Formula.rename, one G.playMem_bound, three G, comp] at result payoff
    exact (payoff.conjEL.impE ((result.impE here.conjEL).impE here.conjER)).conjER
  -- Against Bob's winning strategy, membership would give a contradiction.
  · refine IPrf.exE here ?_
    refine IPrf.exE (base G play).conjEL.conjEL ?_
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G,
      liftRen, comp]
    refine useProof ((base G play).conjER.allE 0) ?_
    intro first
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.aliceStratMem_bound,
      one G.bobStratMem_bound, three G, liftRen] at first
    refine useProof ((first.impE here).allE 1) ?_
    intro second
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.bobStratMem_bound, three G, liftRen] at second
    refine IPrf.exE (second.impE (nextHyp here).conjEL) ?_
    apply IPrf.disjIR
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G,
      liftRen, comp]
    refine useProof ((nextHyp (nextHyp here)).conjER.allE 1) ?_
    intro win
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.aliceStratMem_bound,
      three G, liftRen] at win
    refine useProof ((win.impE (nextHyp here)).allE 0) ?_
    intro result
    refine useProof ((nextHyp (nextHyp (nextHyp (nextHyp here)))).allE 0) ?_
    intro payoff
    refine useProof ((nextHyp (nextHyp (nextHyp (nextHyp (nextHyp here))))).allE 0) ?_
    intro space
    simp only [subst0, Formula.rename, one G.playMem_bound, three G, comp] at result payoff space
    have lose := (result.impE here.conjEL).impE here.conjER
    have inside := space.conjER.impE here.conjEL
    exact .impI (.impE (nextHyp lose)
      (.impE (nextHyp payoff.conjER) (.conjI (nextHyp inside) here)))

universe u

lemma decideGame (X : Type u) (C : GameClock.{u}) (d : AD X C) (P : Prop) :
    P ∨ ¬ P := by
  rcases d (fun _ => P) with ⟨s, h⟩ | ⟨t, h⟩
  · exact Or.inl (h s)
  · exact Or.inr (h t)

end DeterminacyProof

open DeterminacyProof

theorem OMA.solution : type_of% @OMA.S_mo_458604.main := by
  refine ⟨?_, fun X C _ => decideGame X C, fun X _ => decideGame X omegaClock, ?_⟩
  · intro X C σ τ β
    unfold outcome
    rw [WellFounded.fix_eq]
  · intro G sets play
    have em := excluded G sets play
    exact ⟨em, fun _ => DeterminacyProof.equiv em, DeterminacyProof.equiv em⟩
