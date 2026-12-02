import OMAStatements.S_mo_480132

open OMA.S_mo_480132

namespace AdjacentEquations

private def binary (i j : ℕ) : Term := .op (.var i) (.var j)

private def weak : Equation := (.op (binary 0 1) (.var 2), .op (binary 1 0) (.var 2))

private def comm : Equation := (binary 0 1, binary 1 0)

private def conditional : QuasiEquation :=
  ⟨[(.op (.var 2) (binary 0 1), .op (.var 5) (binary 4 3))],
    (.op (binary 0 1) (.var 2), .op (binary 3 4) (.var 5))⟩

private theorem equation_iff {α : Type} {mul : α → α → α} {e : Equation} :
    (asQuasi e).valid α mul ↔ ∀ a, e.1.eval mul a = e.2.eval mul a := by
  simp [asQuasi, QuasiEquation.valid, Equation.holds]

private theorem comm_iff {α : Type} {mul : α → α → α} :
    (asQuasi comm).valid α mul ↔ ∀ x y, mul x y = mul y x := by
  rw [equation_iff]
  change (∀ a : ℕ → α, mul (a 0) (a 1) = mul (a 1) (a 0)) ↔ _
  constructor
  · intro h x y
    exact h (fun i => if i = 0 then x else y)
  · intro h a
    exact h (a 0) (a 1)

private theorem weak_iff {α : Type} {mul : α → α → α} :
    (asQuasi weak).valid α mul ↔ ∀ x y z, mul (mul x y) z = mul (mul y x) z := by
  rw [equation_iff]
  change (∀ a : ℕ → α, mul (mul (a 0) (a 1)) (a 2) = mul (mul (a 1) (a 0)) (a 2)) ↔ _
  constructor
  · intro h x y z
    exact h (fun i => if i = 0 then x else if i = 1 then y else z)
  · intro h a
    exact h (a 0) (a 1) (a 2)

private theorem conditional_iff {α : Type} {mul : α → α → α} :
    conditional.valid α mul ↔ ∀ x y z u v w,
      mul z (mul x y) = mul w (mul v u) → mul (mul x y) z = mul (mul u v) w := by
  have h : ∀ a : ℕ → α, (∀ e ∈ conditional.premises, e.holds mul a) ↔
      mul (a 2) (mul (a 0) (a 1)) = mul (a 5) (mul (a 4) (a 3)) := by
    intro a
    simp [conditional, binary, Equation.holds, Term.eval]
  constructor
  · intro hvalid x y z u v w hp
    let a : ℕ → α
      | 0 => x
      | 1 => y
      | 2 => z
      | 3 => u
      | 4 => v
      | _ => w
    exact hvalid a ((h a).mpr hp)
  · intro himp a hp
    exact himp (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) ((h a).mp hp)

private theorem conditional_implies_weak : implies conditional (asQuasi weak) := by
  intro α mul h
  exact weak_iff.mpr (fun x y z => conditional_iff.mp h x y z y x z rfl)

private theorem comm_implies_conditional : implies (asQuasi comm) conditional := by
  intro α mul h
  have hc := comm_iff.mp h
  apply conditional_iff.mpr
  intro x y z u v w hp
  calc
    mul (mul x y) z = mul z (mul x y) := hc _ _
    _ = mul w (mul v u) := hp
    _ = mul w (mul u v) := congrArg (mul w) (hc v u)
    _ = mul (mul u v) w := hc _ _

private theorem weak_not_implies_conditional : ¬ implies (asQuasi weak) conditional := by
  intro h
  let right : Bool → Bool → Bool := fun _ y => y
  have hc := conditional_iff.mp (h Bool right (weak_iff.mpr (fun _ _ _ => rfl)))
  have he : false = true := hc false false false false false true rfl
  exact Bool.noConfusion he

/-- The nonzero elements represent a leaf, a pair, or a triple with a distinguished pair. -/
private inductive Trunc (P : Type)
  | zero
  | atom (a : ℕ)
  | pair (ab : P)
  | triple (ab : P) (c : ℕ)

private abbrev Ordered := Trunc (ℕ × ℕ)

private def pairOp : Ordered → Ordered → Ordered
  | .atom a, .atom b => .pair (a, b)
  | _, _ => .zero

private theorem pairOp_nested (x y z : Ordered) : pairOp (pairOp x y) z = .zero := by
  cases x <;> cases y <;> rfl

private theorem conditional_not_implies_comm : ¬ implies conditional (asQuasi comm) := by
  intro h
  have hq : conditional.valid Ordered pairOp :=
    conditional_iff.mpr (fun x y z u v w _ => by rw [pairOp_nested, pairOp_nested])
  have he := comm_iff.mp (h Ordered pairOp hq) (.atom 0) (.atom 1)
  change Trunc.pair (0, 1) = Trunc.pair (1, 0) at he
  cases he

private def commOp : Trunc (Sym2 ℕ) → Trunc (Sym2 ℕ) → Trunc (Sym2 ℕ)
  | .atom a, .atom b => .pair s(a, b)
  | .pair ab, .atom c => .triple ab c
  | .atom c, .pair ab => .triple ab c
  | _, _ => .zero

private theorem commOp_comm (x y : Trunc (Sym2 ℕ)) : commOp x y = commOp y x := by
  cases x <;> cases y <;> first | rfl | simp [commOp]

/-- The value of a right-nested triple can vanish, keep the inner pair, or reverse it. -/
private inductive RightNest
  | vanish
  | preserve
  | reverse

private def testOp (mode : RightNest) : Ordered → Ordered → Ordered
  | .atom a, .atom b => .pair (a, b)
  | .pair ab, .atom c => .triple ab c
  | .atom c, .pair ab =>
      match mode with
      | .vanish => .zero
      | .preserve => .triple ab c
      | .reverse => .triple ab.swap c
  | _, _ => .zero

private theorem testOp_right_nest (mode : RightNest) (x y z : Ordered) :
    testOp mode z (testOp mode x y) =
      match mode with
      | .vanish => .zero
      | .preserve => testOp mode (testOp mode x y) z
      | .reverse => testOp mode (testOp mode y x) z := by
  cases mode <;> cases x <;> cases y <;> cases z <;> rfl

private theorem testOp_not_weak (mode : RightNest) :
    ¬ (asQuasi weak).valid Ordered (testOp mode) := by
  intro h
  have he := weak_iff.mp h (.atom 0) (.atom 1) (.atom 2)
  change Trunc.triple (0, 1) 2 = Trunc.triple (1, 0) 2 at he
  cases he

private def leaves : Term → ℕ
  | .var _ => 1
  | .op l r => leaves l + leaves r

private theorem leaves_pos (t : Term) : 0 < leaves t := by
  induction t with
  | var _ => exact Nat.zero_lt_one
  | op l r hl hr => exact Nat.add_pos_left hl (leaves r)

private theorem eval_add_one (t : Term) : t.eval Nat.add (fun _ => 1) = leaves t := by
  induction t with
  | var _ => rfl
  | op l r hl hr => exact congrArg₂ Nat.add hl hr

private def grade : Ordered → ℕ
  | .zero => 0
  | .atom _ => 1
  | .pair _ => 2
  | .triple _ _ => 3

private theorem grade_le_three (x : Ordered) : grade x ≤ 3 := by
  cases x <;> simp [grade]

private theorem testOp_grade (mode : RightNest) (x y : Ordered)
    (h : testOp mode x y ≠ .zero) : grade (testOp mode x y) = grade x + grade y := by
  cases mode <;> cases x <;> cases y <;> simp_all [testOp, grade]

private theorem eval_le_grade (mode : RightNest) (a : ℕ → Ordered) (t : Term)
    (h : t.eval (testOp mode) a ≠ .zero) : leaves t ≤ grade (t.eval (testOp mode) a) := by
  induction t with
  | var i =>
      change 1 ≤ grade (a i)
      change a i ≠ .zero at h
      cases hi : a i <;> simp_all [grade]
  | op l r hl hr =>
      simp only [Term.eval] at h
      have hleft : l.eval (testOp mode) a ≠ .zero := by
        intro he
        rw [he] at h
        exact h (by cases r.eval (testOp mode) a <;> rfl)
      have hright : r.eval (testOp mode) a ≠ .zero := by
        intro he
        rw [he] at h
        exact h (by cases l.eval (testOp mode) a <;> rfl)
      rw [Term.eval, leaves, testOp_grade _ _ _ h]
      exact Nat.add_le_add (hl hleft) (hr hright)

private theorem eval_of_large (mode : RightNest) (a : ℕ → Ordered) (t : Term)
    (h : 3 < leaves t) : t.eval (testOp mode) a = .zero := by
  by_contra hn
  have h₁ := eval_le_grade mode a t hn
  have h₂ := grade_le_three (t.eval (testOp mode) a)
  omega

private theorem var_of_leaves_one {t : Term} (h : leaves t = 1) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | op l r =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      change leaves l + leaves r = 1 at h
      omega

private theorem pair_of_leaves_two {t : Term} (h : leaves t = 2) :
    ∃ i j, t = binary i j := by
  cases t with
  | var i =>
      change 1 = 2 at h
      omega
  | op l r =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      change leaves l + leaves r = 2 at h
      obtain ⟨i, rfl⟩ := var_of_leaves_one (t := l) (by omega)
      obtain ⟨j, rfl⟩ := var_of_leaves_one (t := r) (by omega)
      exact ⟨i, j, rfl⟩

private def tri : Bool → ℕ → ℕ → ℕ → Term
  | false, i, j, k => .op (binary i j) (.var k)
  | true, i, j, k => .op (.var k) (binary i j)

private theorem tri_of_leaves_three {t : Term} (h : leaves t = 3) :
    ∃ side i j k, t = tri side i j k := by
  cases t with
  | var i =>
      change 1 = 3 at h
      omega
  | op l r =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      change leaves l + leaves r = 3 at h
      by_cases hleft : leaves l = 1
      · obtain ⟨i, j, rfl⟩ := pair_of_leaves_two (t := r) (by omega)
        obtain ⟨k, rfl⟩ := var_of_leaves_one hleft
        exact ⟨true, i, j, k, rfl⟩
      · obtain ⟨i, j, rfl⟩ := pair_of_leaves_two (t := l) (by omega)
        obtain ⟨k, rfl⟩ := var_of_leaves_one (t := r) (by omega)
        exact ⟨false, i, j, k, rfl⟩

private theorem eval_tri_comm (side : Bool) (i j k : ℕ) :
    (tri side i j k).eval commOp Trunc.atom = .triple s(i, j) k := by
  cases side <;> rfl

private theorem reflexive_equation (q : QuasiEquation) (t : Term) :
    implies q (asQuasi (t, t)) := fun _ _ _ => equation_iff.mpr (fun _ => rfl)

private theorem test_excludes {l r : Term} (mode : RightNest)
    (hm : implies (asQuasi (l, r)) (asQuasi weak))
    (h : ∀ a, l.eval (testOp mode) a = r.eval (testOp mode) a) : False :=
  testOp_not_weak mode (hm Ordered (testOp mode) (equation_iff.mpr h))

private theorem recover_comm {i j : ℕ} (hne : i ≠ j) :
    implies (asQuasi (binary i j, binary j i)) (asQuasi comm) := by
  intro α mul h
  apply comm_iff.mpr
  intro x y
  have he := equation_iff.mp h (fun k => if k = i then x else y)
  simpa [binary, Term.eval, Ne.symm hne] using he

/-- Commutativity preserves the leaf count and the unordered shape of small terms. -/
private theorem adjacent (l r : Term)
    (hcm : implies (asQuasi comm) (asQuasi (l, r)))
    (hmw : implies (asQuasi (l, r)) (asQuasi weak)) :
    implies (asQuasi weak) (asQuasi (l, r)) ∨ implies (asQuasi (l, r)) (asQuasi comm) := by
  have heval {α : Type} (mul : α → α → α) (hc : ∀ x y, mul x y = mul y x) (a : ℕ → α) :
      l.eval mul a = r.eval mul a := equation_iff.mp (hcm α mul (comm_iff.mpr hc)) a
  have hcount : leaves l = leaves r := by
    simpa only [eval_add_one] using heval Nat.add Nat.add_comm (fun _ => 1)
  by_cases hlarge : 3 < leaves l
  · exact (test_excludes .vanish hmw (fun a =>
      (eval_of_large .vanish a l hlarge).trans (eval_of_large .vanish a r (by omega)).symm)).elim
  have hlpos := leaves_pos l
  have hsmall : leaves l = 1 ∨ leaves l = 2 ∨ leaves l = 3 := by omega
  rcases hsmall with hone | htwo | hthree
  · obtain ⟨i, rfl⟩ := var_of_leaves_one hone
    obtain ⟨j, rfl⟩ := var_of_leaves_one (t := r) (by omega)
    have hij : i = j := heval Nat.add Nat.add_comm id
    subst j
    exact .inl (reflexive_equation _ _)
  · obtain ⟨i, j, rfl⟩ := pair_of_leaves_two htwo
    obtain ⟨i', j', rfl⟩ := pair_of_leaves_two (t := r) (by omega)
    have hpair : s(i, j) = s(i', j') := Trunc.pair.inj (heval commOp commOp_comm Trunc.atom)
    rcases Sym2.eq_iff.mp hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i'
      subst j'
      exact .inl (reflexive_equation _ _)
    · subst j'
      subst i'
      by_cases hij : i = j
      · subst j
        exact .inl (reflexive_equation _ _)
      · exact .inr (recover_comm hij)
  · obtain ⟨side, i, j, k, rfl⟩ := tri_of_leaves_three hthree
    obtain ⟨side', i', j', k', rfl⟩ := tri_of_leaves_three (t := r) (by omega)
    have he := heval commOp commOp_comm Trunc.atom
    simp only [eval_tri_comm] at he
    obtain ⟨hpair, hk⟩ := Trunc.triple.inj he
    subst k'
    rcases Sym2.eq_iff.mp hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i'
      subst j'
      cases side <;> cases side'
      · exact .inl (reflexive_equation _ _)
      · exact (test_excludes .preserve hmw (fun a =>
          (testOp_right_nest .preserve (a i) (a j) (a k)).symm)).elim
      · exact (test_excludes .preserve hmw (fun a =>
          testOp_right_nest .preserve (a i) (a j) (a k))).elim
      · exact .inl (reflexive_equation _ _)
    · subst j'
      subst i'
      cases side <;> cases side'
      · exact .inl (fun _ _ h => equation_iff.mpr (fun a => weak_iff.mp h (a i) (a j) (a k)))
      · exact (test_excludes .reverse hmw (fun a =>
          (testOp_right_nest .reverse (a j) (a i) (a k)).symm)).elim
      · exact (test_excludes .reverse hmw (fun a =>
          testOp_right_nest .reverse (a i) (a j) (a k))).elim
      · exact (test_excludes .vanish hmw (fun a =>
          (testOp_right_nest .vanish (a i) (a j) (a k)).trans
            (testOp_right_nest .vanish (a j) (a i) (a k)).symm)).elim

end AdjacentEquations

open AdjacentEquations in
theorem OMA.solution : type_of% @OMA.S_mo_480132.main := by
  refine ⟨weak, comm, ⟨?_, ?_⟩, ?_,
    ⟨conditional, ⟨conditional_implies_weak, weak_not_implies_conditional⟩,
      ⟨comm_implies_conditional, conditional_not_implies_comm⟩⟩⟩
  · intro α mul hc
    exact conditional_implies_weak α mul (comm_implies_conditional α mul hc)
  · intro h
    exact weak_not_implies_conditional (fun α mul hw => comm_implies_conditional α mul (h α mul hw))
  · rintro ⟨⟨l, r⟩, hl, hr⟩
    rcases adjacent l r hr.1 hl.1 with h | h
    · exact hl.2 h
    · exact hr.2 h
