import OMAStatements.S_mo_444961
import Mathlib

namespace OMA.S_mo_444961.Sol

private theorem radoEdge_symm (u v : Nat) : radoEdge u v ↔ radoEdge v u := by
  unfold radoEdge
  exact or_comm

private theorem radoEdge_irrefl (u : Nat) : ¬ radoEdge u u := by
  intro h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Nat.lt_irrefl u h

private def listBound : List Nat → Nat
  | [] => 0
  | x :: xs => max (x + 1) (listBound xs)

private theorem lt_listBound {L : List Nat} {x : Nat} (hx : x ∈ L) : x < listBound L := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

private theorem testBit_foldl_or (A : List Nat) (init i : Nat) :
    (A.foldl (fun acc a => acc ||| 2 ^ a) init).testBit i =
      (init.testBit i || decide (i ∈ A)) := by
  induction A generalizing init with
  | nil => simp
  | cons a A ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons]
    cases init.testBit i <;> simp [eq_comm]

private theorem rado_ext (A B : List Nat) (hdisj : ∀ a ∈ A, a ∉ B) :
    ∃ x : Nat, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b) := by
  let N := listBound (A ++ B)
  let x := A.foldl (fun acc a => acc ||| 2 ^ a) (2 ^ N)
  have hxN : x.testBit N = true := by
    simp [x, testBit_foldl_or]
  have hNx : N < x := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit hxN)
  refine ⟨x, ?_, ?_⟩
  · intro a ha
    have haN : a < N := lt_listBound (List.mem_append_left B ha)
    have hax : a < x := Nat.lt_trans haN hNx
    have hbit : x.testBit a = true := by
      simp [x, testBit_foldl_or, ha]
    exact Or.inr ⟨hax, hbit⟩
  · intro b hb hE
    have hbN : b < N := lt_listBound (List.mem_append_right A hb)
    have hbx : b < x := Nat.lt_trans hbN hNx
    have hbA : b ∉ A := fun ha => hdisj b ha hb
    have hbit : x.testBit b = false := by
      simp [x, testBit_foldl_or, hbA, Nat.ne_of_gt hbN]
    rcases hE with ⟨hxb, _⟩ | ⟨_, h⟩
    · exact Nat.lt_asymm hbx hxb
    · simp [hbit] at h

private theorem rado_ip : ∀ n : Nat, ∃ a : Fin n → Nat, ∀ S : Fin n → Bool, ∃ b : Nat,
    ∀ i : Fin n, radoEdge (a i) b ↔ S i = true := by
  intro n
  refine ⟨fun i => i.val, fun S => ?_⟩
  let A := ((List.finRange n).filter (fun i => S i)).map Fin.val
  let B := ((List.finRange n).filter (fun i => !S i)).map Fin.val
  have hdisj : ∀ a ∈ A, a ∉ B := by
    intro a ha hb
    simp only [A, B, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb with ⟨j, hj, hij⟩
    have heq : i = j := Fin.ext hij.symm
    subst heq
    simp [hi] at hj
  obtain ⟨b, hbA, hbB⟩ := rado_ext A B hdisj
  refine ⟨b, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hS
    have hiB : i.val ∈ B := by
      simp only [B, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨i, by cases hSi : S i <;> simp_all, rfl⟩
    exact hbB i.val hiB ((radoEdge_symm _ _).mp h)
  · have hiA : i.val ∈ A := by
      simp only [A, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨i, h, rfl⟩
    exact (radoEdge_symm _ _).mpr (hbA i.val hiA)

private theorem rado_nondividing :
    ∀ seq : Nat → Nat × Nat, IsPairIndiscernible seq → (seq 0).1 ≠ (seq 0).2 →
      ∀ I : List Nat, ∃ x : Nat, ∀ i ∈ I, radoFormula x (seq i) := by
  intro seq ⟨h1, h2⟩ h0 I
  have hneq : ∀ k, (seq k).1 ≠ (seq k).2 := by
    intro k hk
    exact h0 ((h2 0 k).mpr hk)
  let A := I.map (fun i => (seq i).1)
  let B := I.map (fun i => (seq i).2)
  have hdisj : ∀ a ∈ A, a ∉ B := by
    intro a ha hb
    simp only [A, B, List.mem_map] at ha hb
    rcases ha with ⟨i, _, rfl⟩
    rcases hb with ⟨j, _, hij⟩
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · have h02 := (h1 i j 0 2 hlt (by omega)).2.2.1.mp hij.symm
      have h12 := (h1 i j 1 2 hlt (by omega)).2.2.1.mp hij.symm
      have h01 := (h1 i j 0 1 hlt (by omega)).2.2.1.mp hij.symm
      exact hneq 1 (h12.trans (h02.symm.trans h01))
    · exact hneq i hij.symm
    · have h02 := (h1 j i 0 2 hgt (by omega)).2.2.2.mp hij
      have h12 := (h1 j i 1 2 hgt (by omega)).2.2.2.mp hij
      have h01 := (h1 j i 0 1 hgt (by omega)).2.2.2.mp hij
      exact hneq 1 (h01.symm.trans (h02.trans h12.symm))
  obtain ⟨x, hxA, hxB⟩ := rado_ext A B hdisj
  refine ⟨x, fun i hi => ⟨?_, ?_⟩⟩
  · exact hxA (seq i).1 (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · exact hxB (seq i).2 (List.mem_map.mpr ⟨i, hi, rfl⟩)

private theorem not_radoEdge_two_pow {k y : Nat} (hy : y < k) : ¬ radoEdge (2 ^ k) y := by
  intro h
  have hyk : y < 2 ^ k := Nat.lt_trans hy Nat.lt_two_pow_self
  rcases h with ⟨hky, _⟩ | ⟨_, hbit⟩
  · exact Nat.lt_asymm hyk hky
  · rw [Nat.testBit_two_pow] at hbit
    have hne : k ≠ y := Nat.ne_of_gt hy
    simp [hne] at hbit

private theorem rado_counterexample :
    ∀ M : List Nat, ∃ d : Nat × Nat, d.1 ≠ d.2 ∧
      ∀ θ : GraphFormula2, paramsIn M θ → evalFormula2 θ d →
        ∃ d₁ d₂ : Nat × Nat, evalFormula2 θ d₁ ∧ evalFormula2 θ d₂ ∧
          ∀ x : Nat, ¬ (radoFormula x d₁ ∧ radoFormula x d₂) := by
  intro M
  let N := listBound M
  let a := 2 ^ N
  let b := 2 ^ (a + 1)
  let c := 2 ^ (b + 1)
  have hNa : N < a := Nat.lt_two_pow_self
  have hab : a < b := Nat.lt_trans (Nat.lt_succ_self a) Nat.lt_two_pow_self
  have hbc : b < c := Nat.lt_trans (Nat.lt_succ_self b) Nat.lt_two_pow_self
  have hac : a < c := Nat.lt_trans hab hbc
  have heq_eval : ∀ θ : GraphFormula2, paramsIn M θ →
      (evalFormula2 θ (a, b) ↔ evalFormula2 θ (c, a)) := by
    intro θ hθ
    induction θ with
    | varEq =>
      simp only [evalFormula2]
      exact ⟨fun h => absurd h (Nat.ne_of_lt hab), fun h => absurd h (Nat.ne_of_gt hac)⟩
    | varEdge =>
      simp only [evalFormula2]
      have h1 : ¬ radoEdge a b := fun h =>
        not_radoEdge_two_pow (Nat.lt_succ_self a) ((radoEdge_symm a b).mp h)
      have h2 : ¬ radoEdge c a := not_radoEdge_two_pow (Nat.lt_trans hab (Nat.lt_succ_self b))
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    | eqParam1 m =>
      have hm : m < N := lt_listBound hθ
      simp only [evalFormula2]
      exact ⟨fun h => absurd h (Nat.ne_of_gt (Nat.lt_trans hm hNa)),
             fun h => absurd h (Nat.ne_of_gt (Nat.lt_trans hm (Nat.lt_trans hNa hac)))⟩
    | eqParam2 m =>
      have hm : m < N := lt_listBound hθ
      simp only [evalFormula2]
      exact ⟨fun h => absurd h (Nat.ne_of_gt (Nat.lt_trans hm (Nat.lt_trans hNa hab))),
             fun h => absurd h (Nat.ne_of_gt (Nat.lt_trans hm hNa))⟩
    | edgeParam1 m =>
      have hm : m < N := lt_listBound hθ
      have h1 : ¬ radoEdge a m := not_radoEdge_two_pow hm
      have h2 : ¬ radoEdge c m := not_radoEdge_two_pow (Nat.lt_trans hm (Nat.lt_trans hNa (Nat.lt_trans hab (Nat.lt_succ_self b))))
      simp only [evalFormula2]
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    | edgeParam2 m =>
      have hm : m < N := lt_listBound hθ
      have h1 : ¬ radoEdge b m := not_radoEdge_two_pow (Nat.lt_trans hm (Nat.lt_trans hNa (Nat.lt_succ_self a)))
      have h2 : ¬ radoEdge a m := not_radoEdge_two_pow hm
      simp only [evalFormula2]
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    | not φ ih =>
      simp only [evalFormula2, ih hθ]
    | and φ ψ ih₁ ih₂ =>
      simp only [evalFormula2, ih₁ hθ.1, ih₂ hθ.2]
    | or φ ψ ih₁ ih₂ =>
      simp only [evalFormula2, ih₁ hθ.1, ih₂ hθ.2]
  refine ⟨(a, b), Nat.ne_of_lt hab, fun θ hθ hsat => ⟨(a, b), (c, a), hsat, (heq_eval θ hθ).mp hsat, ?_⟩⟩
  intro x ⟨⟨hxa, _⟩, ⟨_, hxna⟩⟩
  exact hxna hxa

end OMA.S_mo_444961.Sol

theorem OMA.solution : type_of% @OMA.S_mo_444961.main :=
  ⟨OMA.S_mo_444961.Sol.radoEdge_symm,
   OMA.S_mo_444961.Sol.radoEdge_irrefl,
   OMA.S_mo_444961.Sol.rado_ext,
   OMA.S_mo_444961.Sol.rado_ip,
   OMA.S_mo_444961.Sol.rado_nondividing,
   OMA.S_mo_444961.Sol.rado_counterexample⟩
