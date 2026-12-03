import OMAStatements.S_mo_301400

open OMA.S_mo_301400

namespace OMA.Mo301400

lemma distanceTwo {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c) (hn : ¬ G.Adj a c) :
    G.dist a c = 2 := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  have hle : G.dist a c ≤ 2 := SimpleGraph.dist_le p
  have hr : G.Reachable a c := ⟨p⟩
  have hlt : 1 < G.dist a c := hr.one_lt_dist_of_ne_of_not_adj hne hn
  omega

lemma pentagon : ArrowsI3 (SimpleGraph.cycleGraph 5) := by
  classical
  intro O hO
  by_contra hn
  have edge (i : Fin 5) : (SimpleGraph.cycleGraph 5).Adj i (i + 1) := by
    fin_cases i <;> decide
  have gap (i : Fin 5) :
      i ≠ (i + 1) + 1 ∧ ¬ (SimpleGraph.cycleGraph 5).Adj i ((i + 1) + 1) := by
    fin_cases i <;> decide
  have alternates (i : Fin 5) : O i (i + 1) ↔ ¬ O (i + 1) ((i + 1) + 1) := by
    have hab := edge i
    have hbc := edge (i + 1)
    have hne := (gap i).1
    have hna := (gap i).2
    constructor
    · intro hoab hobc
      exact hn ⟨i, i + 1, (i + 1) + 1, hoab, hobc, distanceTwo hab hbc hne hna⟩
    · intro hobc
      by_contra hoab
      have hocb := (hO.2 ((i + 1) + 1) (i + 1) hbc.symm).2 hobc
      have hoba := (hO.2 (i + 1) i hab.symm).2 hoab
      exact hn ⟨(i + 1) + 1, i + 1, i, hocb, hoba,
        distanceTwo hbc.symm hab.symm hne.symm (fun h => hna h.symm)⟩
  have h0 : O 0 1 ↔ ¬ O 1 2 := alternates 0
  have h1 : O 1 2 ↔ ¬ O 2 3 := alternates 1
  have h2 : O 2 3 ↔ ¬ O 3 4 := alternates 2
  have h3 : O 3 4 ↔ ¬ O 4 0 := alternates 3
  have h4 : O 4 0 ↔ ¬ O 0 1 := alternates 4
  tauto

def upperEdge (a b c d e f : Bool) (x y : Fin 4) : Bool :=
  if x = 0 then
    if y = 1 then a else if y = 2 then b else c
  else if x = 1 then
    if y = 2 then d else e
  else f

abbrev fourAdj (a b c d e f : Bool) (x y : Fin 4) : Prop :=
  (if x < y then upperEdge a b c d e f x y
    else if y < x then upperEdge a b c d e f y x
    else false) = true

def rankAt (r₀ r₁ r₂ r₃ x : Fin 4) : Fin 4 :=
  if x = 0 then r₀ else if x = 1 then r₁ else if x = 2 then r₂ else r₃

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma fourRanks (a b c d e f : Bool) :
    ∃ r₀ r₁ r₂ r₃ : Fin 4,
      (∀ x y : Fin 4, x ≠ y → rankAt r₀ r₁ r₂ r₃ x ≠ rankAt r₀ r₁ r₂ r₃ y) ∧
      (∀ x y z : Fin 4, fourAdj a b c d e f x y → fourAdj a b c d e f y z →
        rankAt r₀ r₁ r₂ r₃ x < rankAt r₀ r₁ r₂ r₃ y →
        rankAt r₀ r₁ r₂ r₃ y < rankAt r₀ r₁ r₂ r₃ z →
        fourAdj a b c d e f x z) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

lemma orderedPairs :
    ∀ x y : Fin 4, x < y →
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨
      (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by
  decide

lemma graphRanks (G : SimpleGraph (Fin 4)) :
    ∃ r : Fin 4 → Fin 4, Function.Injective r ∧
      ∀ x y z, G.Adj x y → G.Adj y z → r x < r y → r y < r z → G.Adj x z := by
  classical
  let a := decide (G.Adj 0 1)
  let b := decide (G.Adj 0 2)
  let c := decide (G.Adj 0 3)
  let d := decide (G.Adj 1 2)
  let e := decide (G.Adj 1 3)
  let f := decide (G.Adj 2 3)
  have hUpper (x y : Fin 4) (hxy : x < y) :
      G.Adj x y ↔ upperEdge a b c d e f x y = true := by
    rcases orderedPairs x y hxy with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change G.Adj 0 1 ↔ a = true
      exact decide_eq_true_iff.symm
    · change G.Adj 0 2 ↔ b = true
      exact decide_eq_true_iff.symm
    · change G.Adj 0 3 ↔ c = true
      exact decide_eq_true_iff.symm
    · change G.Adj 1 2 ↔ d = true
      exact decide_eq_true_iff.symm
    · change G.Adj 1 3 ↔ e = true
      exact decide_eq_true_iff.symm
    · change G.Adj 2 3 ↔ f = true
      exact decide_eq_true_iff.symm
  have hAdj (x y : Fin 4) : G.Adj x y ↔ fourAdj a b c d e f x y := by
    unfold fourAdj
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [if_pos hxy]
      exact hUpper x y hxy
    · simp [G.irrefl]
    · rw [if_neg (not_lt_of_ge (le_of_lt hyx)), if_pos hyx]
      exact (G.adj_comm x y).trans (hUpper y x hyx)
  obtain ⟨r₀, r₁, r₂, r₃, hDistinct, hStep⟩ := fourRanks a b c d e f
  refine ⟨rankAt r₀ r₁ r₂ r₃, ?_, ?_⟩
  · intro x y heq
    by_contra hne
    exact hDistinct x y hne heq
  · intro x y z hxy hyz hrxy hryz
    exact (hAdj x z).2 (hStep x y z ((hAdj x y).1 hxy) ((hAdj y z).1 hyz) hrxy hryz)

lemma smallGraph {k : ℕ} (hk : k < 5) (G : SimpleGraph (Fin k)) : ¬ ArrowsI3 G := by
  intro hArrows
  have hk₄ : k ≤ 4 := by omega
  let f : Fin k ↪ Fin 4 := ⟨Fin.castLE hk₄, Fin.castLE_injective hk₄⟩
  let H : SimpleGraph (Fin 4) := G.map f
  have hMap (u v : Fin k) : H.Adj (f u) (f v) ↔ G.Adj u v :=
    SimpleGraph.map_adj_apply (G := G) (f := f)
  obtain ⟨r, hr, hStep⟩ := graphRanks H
  let O : Fin k → Fin k → Prop := fun u v => G.Adj u v ∧ r (f u) < r (f v)
  have hO : IsOrientation G O := by
    refine ⟨fun _ _ h => h.1, ?_⟩
    intro u v huv
    constructor
    · intro ho hv
      exact lt_asymm ho.2 hv.2
    · intro hn
      rcases lt_trichotomy (r (f u)) (r (f v)) with hlt | heq | hgt
      · exact ⟨huv, hlt⟩
      · exact (huv.ne (f.injective (hr heq))).elim
      · exact (hn ⟨huv.symm, hgt⟩).elim
  obtain ⟨a, b, c, hab, hbc, hd⟩ := hArrows O hO
  have hac : G.Adj a c :=
    (hMap a c).1 (hStep (f a) (f b) (f c)
      ((hMap a b).2 hab.1) ((hMap b c).2 hbc.1) hab.2 hbc.2)
  have hOne : G.dist a c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hac
  omega

end OMA.Mo301400

theorem OMA.solution : type_of% @OMA.S_mo_301400.main := by
  refine ⟨OMA.Mo301400.pentagon, ?_⟩
  intro k hk G
  exact OMA.Mo301400.smallGraph hk G
