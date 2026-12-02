import OMAStatements.S_mo_515131

open OMA.S_mo_515131

namespace OMA.Mo515131

private theorem sigmaInd (M : L2Structure) (h : ModelsSigma01Ind M)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) (hσ : ∀ i, σ i ∈ M.S)
    (φ : Formula) (hφ : IsSigma01 φ) {P : M.N → Prop}
    (hP : ∀ x, evalFormula M (Function.update ν 0 x) σ φ ↔ P x)
    (hz : P M.zero) (hs : ∀ x, P x → P (M.add x M.one)) : ∀ x, P x := by
  intro x
  apply (hP x).mp
  exact h φ 0 ν σ hσ hφ ((hP _).mpr hz) (fun y hy => (hP _).mpr (hs y ((hP _).mp hy))) x

private theorem zeroAdd (M : L2Structure) (h : ModelsRCA0 M) : ∀ x : M.N, M.add M.zero x = x := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.add .zero (.var 0)) (.var 0))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · exact h.1.2.2.1 _
  · intro x ih
    rw [h.1.2.2.2.1, ih]

private theorem succAdd (M : L2Structure) (h : ModelsRCA0 M) (a : M.N) : ∀ x : M.N, M.add (M.add a M.one) x = M.add (M.add a x) M.one := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.add (.add (.var 1) .one) (.var 0)) (.add (.add (.var 1) (.var 0)) .one))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · simp only [h.1.2.2.1]
  · intro x ih
    rw [h.1.2.2.2.1, ih, h.1.2.2.2.1]

private theorem addComm (M : L2Structure) (h : ModelsRCA0 M) (a : M.N) : ∀ x : M.N, M.add a x = M.add x a := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · rw [h.1.2.2.1, zeroAdd M h]
  · intro x ih
    rw [h.1.2.2.2.1, succAdd M h, ih]

private theorem addAssoc (M : L2Structure) (h : ModelsRCA0 M) (a b : M.N) : ∀ x : M.N, M.add (M.add a b) x = M.add a (M.add b x) := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else if i = 2 then b else M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0))))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · simp only [h.1.2.2.1]
  · intro x ih
    rw [h.1.2.2.2.1, ih, h.1.2.2.2.1 b, h.1.2.2.2.1 a]

private theorem addCancel (M : L2Structure) (h : ModelsRCA0 M) (a b : M.N) : ∀ x : M.N, M.add a x = M.add b x → a = b := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else if i = 2 then b else M.zero) (fun _ => A)
    (fun _ => hA)
    (.imp (.eq (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0))) (.eq (.var 1) (.var 2)))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · simp only [h.1.2.2.1, imp_self]
  · intro x ih hab
    apply ih
    exact h.1.2.1 _ _ (by simpa only [h.1.2.2.2.1] using hab)

private theorem zeroMul (M : L2Structure) (h : ModelsRCA0 M) : ∀ x : M.N, M.mul M.zero x = M.zero := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.mul .zero (.var 0)) .zero)
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · exact h.1.2.2.2.2.1 _
  · intro x ih
    rw [h.1.2.2.2.2.2.1, ih, h.1.2.2.1]

private theorem succMul (M : L2Structure) (h : ModelsRCA0 M) (a : M.N) : ∀ x : M.N, M.mul (M.add a M.one) x = M.add (M.mul a x) x := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.mul (.add (.var 1) .one) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.var 0)))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · simp only [h.1.2.2.2.2.1, h.1.2.2.1]
  · intro x ih
    rw [h.1.2.2.2.2.2.1, ih, h.1.2.2.2.2.2.1 a, ← addAssoc M h,
      h.1.2.2.2.1]
    congr 1
    rw [addAssoc M h, addAssoc M h, addComm M h x a]

private theorem mulComm (M : L2Structure) (h : ModelsRCA0 M) (a : M.N) : ∀ x : M.N, M.mul a x = M.mul x a := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · rw [h.1.2.2.2.2.1, zeroMul M h]
  · intro x ih
    rw [h.1.2.2.2.2.2.1, succMul M h, ih]

private theorem mulAdd (M : L2Structure) (h : ModelsRCA0 M) (a b : M.N) : ∀ x : M.N, M.mul a (M.add b x) = M.add (M.mul a b) (M.mul a x) := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else if i = 2 then b else M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.mul (.var 1) (.add (.var 2) (.var 0))) (.add (.mul (.var 1) (.var 2)) (.mul (.var 1)
      (.var 0))))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · simp only [h.1.2.2.1, h.1.2.2.2.2.1]
  · intro x ih
    rw [h.1.2.2.2.1, h.1.2.2.2.2.2.1, ih, h.1.2.2.2.2.2.1, addAssoc M h]

private theorem mulAssoc (M : L2Structure) (h : ModelsRCA0 M) (a b : M.N) : ∀ x : M.N, M.mul (M.mul a b) x = M.mul a (M.mul b x) := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else if i = 2 then b else M.zero) (fun _ => A)
    (fun _ => hA)
    (.eq (.mul (.mul (.var 1) (.var 2)) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 0))))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · simp only [h.1.2.2.2.2.1]
  · intro x ih
    rw [h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.1 b, mulAdd M h, ih]

private theorem ltWitness (M : L2Structure) (h : ModelsRCA0 M) (a : M.N) : ∀ x : M.N, ∃ k : M.N, M.lt a x → M.add a (M.add k M.one) = x := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else M.zero) (fun _ => A)
    (fun _ => hA)
    (.exN 2 (.imp (.lt (.var 1) (.var 0)) (.eq (.add (.var 1) (.add (.var 2) .one)) (.var 0))))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · exact ⟨M.zero, fun hx => (h.1.2.2.2.2.2.2.1 _ hx).elim⟩
  · intro x ⟨k, hk⟩
    by_cases hax : M.lt a x
    · exact ⟨M.add k M.one, fun _ => by rw [h.1.2.2.2.1, hk hax]⟩
    · refine ⟨M.zero, fun hx => ?_⟩
      rcases (h.1.2.2.2.2.2.2.2 a x).mp hx with hlt | rfl
      · exact (hax hlt).elim
      · rw [zeroAdd M h]

private theorem ltOfWitness (M : L2Structure) (h : ModelsRCA0 M) (a : M.N) : ∀ x : M.N, M.lt a (M.add a (M.add x M.one)) := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else M.zero) (fun _ => A)
    (fun _ => hA)
    (.lt (.var 1) (.add (.var 1) (.add (.var 0) .one)))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · rw [zeroAdd M h]
    exact (h.1.2.2.2.2.2.2.2 a a).mpr (Or.inr rfl)
  · intro x hx
    rw [h.1.2.2.2.1]
    exact (h.1.2.2.2.2.2.2.2 _ _).mpr (Or.inl hx)

private theorem zeroOrSucc (M : L2Structure) (h : ModelsRCA0 M) : ∀ x : M.N, ∃ k : M.N, x = M.zero ∨ M.add k M.one = x := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => M.zero) (fun _ => A)
    (fun _ => hA)
    (.exN 1 (.or (.eq (.var 0) .zero) (.eq (.add (.var 1) .one) (.var 0))))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · exact ⟨M.zero, Or.inl rfl⟩
  · exact fun x _ => ⟨x, Or.inr rfl⟩

private theorem orderTotal (M : L2Structure) (h : ModelsRCA0 M) (a : M.N) : ∀ x : M.N, ∃ k : M.N, x = a ∨ M.add a (M.add k M.one) = x ∨ M.add x (M.add k M.one) = a := by
  classical
  obtain ⟨A, hA⟩ := M.S_nonempty
  refine sigmaInd M h.2.1 (fun i => if i = 1 then a else M.zero) (fun _ => A)
    (fun _ => hA)
    (.exN 2 (.or (.eq (.var 0) (.var 1)) (.or (.eq (.add (.var 1) (.add (.var 2) .one)) (.var
      0)) (.eq (.add (.var 0) (.add (.var 2) .one)) (.var 1)))))
    (by simp [IsSigma01, IsDelta00]) (fun x => ?_) ?_ ?_
  · simp [evalFormula, evalTerm, Function.update]
  · obtain ⟨k, rfl | hk⟩ := zeroOrSucc M h a
    · exact ⟨M.zero, Or.inl rfl⟩
    · exact ⟨k, Or.inr (Or.inr (by rwa [zeroAdd M h]))⟩
  · intro x
    rintro ⟨k, hEq | hLt | hGt⟩
    · subst x
      exact ⟨M.zero, Or.inr (Or.inl (by rw [zeroAdd M h]))⟩
    · exact ⟨M.add k M.one, Or.inr (Or.inl (by rw [h.1.2.2.2.1, hLt]))⟩
    · obtain ⟨l, hl⟩ := zeroOrSucc M h k
      rcases hl with rfl | hl
      · exact ⟨M.zero, Or.inl (by simpa only [zeroAdd M h] using hGt)⟩
      · refine ⟨l, Or.inr (Or.inr ?_)⟩
        rw [addAssoc M h x M.one, ← addAssoc M h M.one l M.one, addComm M h M.one l, hl]
        exact hGt

section Arithmetic

variable (M : L2Structure) [hM : Fact (ModelsRCA0 M)]

private instance modelSemiring : CommSemiring M.N where
  add := M.add
  zero := M.zero
  one := M.one
  mul := M.mul
  add_assoc := addAssoc M hM.out
  zero_add := zeroAdd M hM.out
  add_zero := hM.out.1.2.2.1
  add_comm := addComm M hM.out
  mul_assoc := mulAssoc M hM.out
  mul_comm := mulComm M hM.out
  zero_mul := zeroMul M hM.out
  mul_zero := hM.out.1.2.2.2.2.1
  left_distrib := mulAdd M hM.out
  right_distrib a b c := by
    change M.mul (M.add a b) c = M.add (M.mul a c) (M.mul b c)
    rw [mulComm M hM.out _ c, mulAdd M hM.out, mulComm M hM.out c a, mulComm M hM.out c b]
  mul_one a := by
    change M.mul a M.one = a
    rw [← zeroAdd M hM.out M.one, hM.out.1.2.2.2.2.2.1, hM.out.1.2.2.2.2.1, zeroAdd M hM.out]
  one_mul a := by
    change M.mul M.one a = a
    rw [mulComm M hM.out M.one a]
    rw [← zeroAdd M hM.out M.one, hM.out.1.2.2.2.2.2.1, hM.out.1.2.2.2.2.1, zeroAdd M hM.out]
  nsmul n a := Nat.rec M.zero (fun _ x => M.add x a) n
  natCast := Nat.rec M.zero (fun _ x => M.add x M.one)
  natCast_zero := rfl
  natCast_succ _ := rfl

private theorem modelLt (a b : M.N) : M.lt a b ↔ ∃ k : M.N, a + (k + 1) = b := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := ltWitness M hM.out a b
    exact ⟨k, hk h⟩
  · rintro ⟨k, rfl⟩
    exact ltOfWitness M hM.out a k

private theorem succNeZero (x : M.N) : x + 1 ≠ 0 := hM.out.1.1 x

private theorem rawLtIrrefl (a : M.N) : ¬ M.lt a a := by
  intro h
  obtain ⟨k, hk⟩ := (modelLt M a a).mp h
  apply succNeZero M k
  apply addCancel M hM.out (k + 1) 0 a
  change (k + 1) + a = 0 + a
  rw [zero_add, add_comm, hk]

private theorem rawLtTrans {a b c : M.N} (hab : M.lt a b) (hbc : M.lt b c) : M.lt a c := by
  obtain ⟨k, rfl⟩ := (modelLt M a b).mp hab
  obtain ⟨l, rfl⟩ := (modelLt M _ c).mp hbc
  exact (modelLt M _ _).mpr ⟨k + 1 + l, by ac_rfl⟩

private theorem rawTotal (a b : M.N) : M.lt a b ∨ a = b ∨ M.lt b a := by
  obtain ⟨k, hk⟩ := orderTotal M hM.out a b
  rcases hk with rfl | h | h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ((modelLt M _ _).mpr ⟨k, h⟩)
  · exact Or.inr (Or.inr ((modelLt M _ _).mpr ⟨k, h⟩))

private noncomputable instance modelOrder : LinearOrder M.N where
  le := M.le
  lt := M.lt
  le_refl _ := Or.inr rfl
  le_trans a b c ab bc := by
    rcases ab with ab | rfl
    · rcases bc with bc | rfl
      · exact Or.inl (rawLtTrans M ab bc)
      · exact Or.inl ab
    · exact bc
  le_antisymm a b ab ba := by
    rcases ab with ab | rfl
    · rcases ba with ba | rfl
      · exact (rawLtIrrefl M a (rawLtTrans M ab ba)).elim
      · rfl
    · rfl
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inl hab, ?_⟩
      rintro (hba | rfl)
      · exact rawLtIrrefl M a (rawLtTrans M hab hba)
      · exact rawLtIrrefl M _ hab
    · rintro ⟨hab | rfl, hba⟩
      · exact hab
      · exact (hba (Or.inr rfl)).elim
  le_total a b := by
    rcases rawTotal M a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

private theorem modelLtSucc (a b : M.N) : a < b + 1 ↔ a ≤ b := hM.out.1.2.2.2.2.2.2.2 a b

private theorem modelNonneg (x : M.N) : 0 ≤ x :=
  le_of_not_gt (hM.out.1.2.2.2.2.2.2.1 x)

private theorem modelExistsAdd {a b : M.N} (h : a ≤ b) : ∃ k : M.N, b = a + k := by
  rcases lt_or_eq_of_le h with hl | rfl
  · obtain ⟨k, hk⟩ := (modelLt M a b).mp hl
    exact ⟨k + 1, hk.symm⟩
  · exact ⟨0, (add_zero _).symm⟩

private theorem modelAddLt (a b c : M.N) (h : a < b) : a + c < b + c := by
  obtain ⟨k, rfl⟩ := (modelLt M a b).mp h
  exact (modelLt M _ _).mpr ⟨k, by ac_rfl⟩

private theorem modelMulLt (a b c : M.N) (ha : 0 < a) (h : b < c) : a * b < a * c := by
  obtain ⟨k, rfl⟩ := (modelLt M b c).mp h
  obtain ⟨l, hl⟩ := (modelLt M 0 a).mp ha
  have ha' : a = l + 1 := by simpa only [zero_add] using hl.symm
  apply (modelLt M _ _).mpr
  use a * k + l
  simp only [mul_add, mul_one, add_assoc, ha']

private instance modelOrdered : IsStrictOrderedRing M.N where
  add_le_add_left a b h c := by
    rcases lt_or_eq_of_le h with hl | rfl
    · exact (modelAddLt M a b c hl).le
    · exact le_rfl
  le_of_add_le_add_left a b c h := by
    exact le_of_not_gt (fun hl => not_le_of_gt (modelAddLt M c b a hl)
      (by simpa only [add_comm a] using h))
  zero_le_one := modelNonneg M 1
  exists_pair_ne := ⟨1, 0, by simpa only [zero_add] using succNeZero M 0⟩
  mul_lt_mul_of_pos_left a ha b c h := modelMulLt M a b c ha h
  mul_lt_mul_of_pos_right a ha b c h := by
    simpa only [mul_comm _ a] using modelMulLt M a b c ha h

private theorem modelSplit (x : M.N) : x = 0 ∨ ∃ k : M.N, x = k + 1 := by
  obtain ⟨k, hk⟩ := zeroOrSucc M hM.out x
  exact hk.imp_right fun h => ⟨k, h.symm⟩

private theorem pairExists (a b : M.N) : ∃ p : M.N, IsPair M a b p := by
  have step : ∀ s : M.N, ∃ t : M.N, (1 + 1) * t = s * (s + 1) := by
    obtain ⟨A, hA⟩ := M.S_nonempty
    refine sigmaInd M hM.out.2.1 (fun _ => M.zero) (fun _ => A) (fun _ => hA)
      (.exN 1 (.eq (.mul (.add .one .one) (.var 1)) (.mul (.var 0) (.add (.var 0) .one))))
      (by simp [IsSigma01, IsDelta00])
      (P := fun s => ∃ t : M.N, (1 + 1) * t = s * (s + 1))
      (fun x => by simp [evalFormula, evalTerm, Function.update]; rfl) ?_ ?_
    · change ∃ t : M.N, (1 + 1) * t = (0 : M.N) * (0 + 1)
      exact ⟨0, by simp⟩
    · rintro s ⟨t, ht⟩
      change ∃ t : M.N, (1 + 1) * t = (s + 1) * (s + 1 + 1)
      refine ⟨t + (s + 1), ?_⟩
      rw [mul_add, ht]
      ring
  obtain ⟨t, ht⟩ := step (a + b)
  refine ⟨t + a, ?_⟩
  change (1 + 1) * (t + a) = (a + b) * (a + b + 1) + (1 + 1) * a
  rw [mul_add, ht]

private theorem twiceInj {a b : M.N} (h : (1 + 1 : M.N) * a = (1 + 1 : M.N) * b) : a = b := by
  rcases lt_trichotomy a b with hl | he | hg
  · exact (ne_of_lt (mul_lt_mul_of_pos_left hl (add_pos zero_lt_one zero_lt_one)) h).elim
  · exact he
  · exact (ne_of_lt (mul_lt_mul_of_pos_left hg (add_pos zero_lt_one zero_lt_one)) h.symm).elim

private theorem pairValue {a b p q : M.N} (hp : IsPair M a b p) (hq : IsPair M a b q) : p = q := by
  have h : (1 + 1 : M.N) * p = (1 + 1 : M.N) * q := hp.trans hq.symm
  exact twiceInj M h

private theorem pairInputs {a b c d p : M.N} (h₁ : IsPair M a b p) (h₂ : IsPair M c d p) :
    a = c ∧ b = d := by
  have bound {x y u v : M.N} (h : x + y < u + v) :
      (x + y) * (x + y + 1) + (1 + 1) * x <
      (u + v) * (u + v + 1) + (1 + 1) * u := by
    have hs : x + y + 1 ≤ u + v := by
      by_contra hn
      exact (not_lt_of_ge ((modelLtSucc M _ _).mp (lt_of_not_ge hn))) h
    have hx : x ≤ x + y := le_add_of_nonneg_right (modelNonneg M y)
    have hpos : (1 + 1 : M.N) > 0 := add_pos zero_lt_one zero_lt_one
    calc
      _ ≤ (x + y) * (x + y + 1) + (1 + 1) * (x + y) := by gcongr
      _ < (x + y + 1) * (x + y + 1 + 1) := by
        have he : (x + y + 1) * (x + y + 1 + 1) =
            (x + y) * (x + y + 1) + (1 + 1) * (x + y) + (1 + 1) := by ring
        rw [he]
        exact lt_add_of_pos_right _ hpos
      _ ≤ (u + v) * (u + v + 1) :=
        mul_le_mul hs (add_le_add_left hs 1) (modelNonneg M _) (modelNonneg M _)
      _ ≤ _ := le_add_of_nonneg_right (modelNonneg M _)
  have he : (a + b) * (a + b + 1) + (1 + 1) * a =
      (c + d) * (c + d + 1) + (1 + 1) * c := h₁.symm.trans h₂
  have hs : a + b = c + d := le_antisymm
    (le_of_not_gt fun h => (ne_of_lt (bound h)) he.symm)
    (le_of_not_gt fun h => (ne_of_lt (bound h)) he)
  rw [hs, add_right_inj] at he
  have ha := twiceInj M he
  exact ⟨ha, le_antisymm
    (le_of_add_le_add_left (show c + b ≤ c + d from (by simpa only [ha] using hs.le)))
    (le_of_add_le_add_left (show c + d ≤ c + b from (by simpa only [ha] using hs.ge)))⟩

end Arithmetic

section Comprehension

/- Recursion along the singleton order yields arithmetical comprehension from ATR.
   Applying induction to membership in the resulting set yields arithmetical induction. -/

variable (M : L2Structure) [hM : Fact (ModelsRCA0 M)]

private theorem singletonCode : ({M.zero} : Set M.N) ∈ M.S := by
  obtain ⟨A, hA⟩ := M.S_nonempty
  have hc := hM.out.2.2 (.eq (.var 0) .zero) (.eq (.var 0) .zero) 0
    (fun _ => M.zero) (fun _ => A) (fun _ => hA)
    (by simp [IsSigma01, IsDelta00]) (by simp [IsPi01, IsDelta00]) (fun _ => Iff.rfl)
  simpa [evalFormula, evalTerm] using hc

private theorem pairSingleton (a b : M.N) :
    PairIn M a b ({M.zero} : Set M.N) ↔ a = M.zero ∧ b = M.zero := by
  have hp : IsPair M M.zero M.zero M.zero := by
    change (1 + 1 : M.N) * 0 = (0 + (0 : M.N)) * (0 + 0 + (1 : M.N)) + (1 + 1) * 0
    simp
  constructor
  · rintro ⟨p, hp', rfl : p = M.zero⟩
    exact pairInputs M hp' hp
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, hp, rfl⟩

private theorem singletonWO : IsWO M ({M.zero} : Set M.N) := by
  constructor
  · unfold IsLO
    simp only [pairSingleton M]
    grind
  · intro f _ _ hf
    obtain ⟨a, b, _, _, hba, hn⟩ := hf M.zero
    obtain ⟨hb, ha⟩ := (pairSingleton M _ _).mp hba
    exact hn (hb.trans ha.symm)

private theorem sliceZero (Y : Set M.N) (hY : Y ∈ M.S) :
    {a : M.N | PairIn M a M.zero Y} ∈ M.S := by
  let t : Term := .add .one .one
  let e : Formula := .eq (.mul t (.var 1))
    (.add (.mul (.add (.var 0) .zero) (.add (.add (.var 0) .zero) .one)) (.mul t (.var 0)))
  let φ : Formula := .exN 1 (.and e (.mem (.var 1) 0))
  let ψ : Formula := .allN 1 (.imp e (.mem (.var 1) 0))
  have hc := hM.out.2.2 φ ψ 0 (fun _ => M.zero) (fun _ => Y) (fun _ => hY)
    (by simp [φ, e, IsSigma01, IsDelta00]) (by simp [ψ, e, IsPi01, IsDelta00])
  have hf (a : M.N) : evalFormula M (Function.update (fun _ => M.zero) 0 a) (fun _ => Y) φ
      ↔ PairIn M a M.zero Y := by
    simp [φ, e, t, PairIn, IsPair, evalFormula, evalTerm, Function.update]
  have hg (a : M.N) : evalFormula M (Function.update (fun _ => M.zero) 0 a) (fun _ => Y) ψ
      ↔ ∀ p : M.N, IsPair M a M.zero p → p ∈ Y := by
    simp [ψ, e, t, IsPair, evalFormula, evalTerm, Function.update]
  have hfg (a : M.N) : PairIn M a M.zero Y ↔
      ∀ p : M.N, IsPair M a M.zero p → p ∈ Y := by
    constructor
    · rintro ⟨q, hq, hy⟩ p hp
      rwa [pairValue M hp hq]
    · intro hy
      obtain ⟨p, hp⟩ := pairExists M a M.zero
      exact ⟨p, hp, hy _ hp⟩
  simpa only [hf] using hc (fun a => (hf a).trans ((hfg a).trans (hg a).symm))

private theorem arithComp (h : ModelsATR0 M)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) (hσ : ∀ i, σ i ∈ M.S)
    (φ : Formula) (hφ : IsArithmetical φ) {P : M.N → Prop}
    (hP : ∀ x Z, evalFormula M (Function.update ν 0 x) (Function.update σ 0 Z) φ ↔ P x) :
    {x : M.N | P x} ∈ M.S := by
  let W : Set M.N := {M.zero}
  obtain ⟨Y, hY, _, hHierarchy⟩ :=
    h.2 φ 0 0 ν σ W hσ hφ (singletonCode M) (singletonWO M)
  have he (x : M.N) : PairIn M x M.zero Y ↔ P x := by
    rw [hHierarchy, hP]
    simp [W, pairSingleton M]
  simpa only [he] using sliceZero M Y hY

private theorem arithInd (h : ModelsATR0 M)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) (hσ : ∀ i, σ i ∈ M.S)
    (φ : Formula) (hφ : IsArithmetical φ) {P : M.N → Prop}
    (hP : ∀ x Z, evalFormula M (Function.update ν 0 x) (Function.update σ 0 Z) φ ↔ P x)
    (hz : P M.zero) (hs : ∀ x, P x → P (M.add x M.one)) : ∀ x, P x := by
  have hC := arithComp M h ν σ hσ φ hφ hP
  exact sigmaInd M hM.out.2.1 (fun _ => M.zero) (fun _ => _) (fun _ => hC)
    (.mem (.var 0) 0) (by simp [IsSigma01, IsDelta00])
    (fun x => by simp [evalFormula, evalTerm]) hz hs

end Comprehension

section Decoding

variable (M : L2Structure) [hM : Fact (ModelsRCA0 M)]

private theorem pairDecode (p : M.N) : ∃ a b : M.N, IsPair M a b p := by
  obtain ⟨A, hA⟩ := M.S_nonempty
  have hh : ∀ s : M.N, ∃ a b : M.N, IsPair M a b s := by
    refine sigmaInd M hM.out.2.1 (fun _ => M.zero) (fun _ => A) (fun _ => hA)
      (.exN 1 (.exN 2 (.eq (.mul (.add .one .one) (.var 0))
        (.add (.mul (.add (.var 1) (.var 2)) (.add (.add (.var 1) (.var 2)) .one))
          (.mul (.add .one .one) (.var 1))))))
      (by simp [IsSigma01, IsDelta00])
      (P := fun s => ∃ a b : M.N, IsPair M a b s)
      (fun x => by simp [evalFormula, evalTerm, Function.update, IsPair]) ?_ ?_
    · refine ⟨M.zero, M.zero, ?_⟩
      change (1 + 1 : M.N) * 0 = (0 + (0 : M.N)) * (0 + 0 + (1 : M.N)) + (1 + 1) * 0
      simp
    · rintro s ⟨a, b, hab⟩
      change (1 + 1 : M.N) * s = (a + b) * (a + b + 1) + (1 + 1) * a at hab
      rcases modelSplit M b with rfl | ⟨b, rfl⟩
      · refine ⟨0, a + 1, ?_⟩
        change (1 + 1 : M.N) * (s + 1) = (0 + (a + 1)) * (0 + (a + 1) + 1) + (1 + 1) * 0
        rw [mul_add, hab]
        ring
      · refine ⟨a + 1, b, ?_⟩
        change (1 + 1 : M.N) * (s + 1) = (a + 1 + b) * (a + 1 + b + 1) + (1 + 1) * (a + 1)
        rw [mul_add, hab]
        ring
  exact hh p

private theorem tripleDecode (p : M.N) : ∃ a b c : M.N, IsTriple M a b c p := by
  obtain ⟨a, q, hp⟩ := pairDecode M p
  obtain ⟨b, c, hq⟩ := pairDecode M q
  exact ⟨a, b, c, q, hq, hp⟩

private theorem tripleExists (a b c : M.N) : ∃ p : M.N, IsTriple M a b c p := by
  obtain ⟨q, hq⟩ := pairExists M b c
  obtain ⟨p, hp⟩ := pairExists M a q
  exact ⟨p, q, hq, hp⟩

private theorem tripleInputs {a b c a' b' c' p : M.N}
    (h : IsTriple M a b c p) (h' : IsTriple M a' b' c' p) : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨q, hq, hp⟩ := h
  obtain ⟨q', hq', hp'⟩ := h'
  obtain ⟨ha, rfl⟩ := pairInputs M hp hp'
  exact ⟨ha, pairInputs M hq hq'⟩

end Decoding

section OrderedFractions

/- The signed differences of model numbers form an ordered domain. Its fraction field
   gives the order and arithmetic of the rational codes, even for a nonstandard model. -/

open Lean.Grind.Ring.OfSemiring (Q toQ toQ_zero toQ_ofNat toQ_add toQ_mul)

variable (M : L2Structure) [hM : Fact (ModelsRCA0 M)]

private def ModelInt (M : L2Structure) [Fact (ModelsRCA0 M)] := Q M.N

private abbrev commRingFromGrind (R : Type) [s : Lean.Grind.CommRing R] : CommRing R :=
  letI : NatCast R := Lean.Grind.Semiring.natCast
  letI : IntCast R := Lean.Grind.Ring.intCast
  { s with
    zero_add := Lean.Grind.AddCommMonoid.zero_add
    right_distrib := Lean.Grind.Semiring.right_distrib
    mul_zero := Lean.Grind.Semiring.mul_zero
    one_mul := Lean.Grind.Semiring.one_mul
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    natCast := Nat.cast
    natCast_zero := Lean.Grind.Semiring.natCast_zero
    natCast_succ n := Lean.Grind.Semiring.natCast_succ n
    intCast := Int.cast
    intCast_ofNat := Lean.Grind.Ring.intCast_natCast
    intCast_negSucc n := by
      rw [Int.negSucc_eq, Lean.Grind.Ring.intCast_neg,
        Lean.Grind.Ring.intCast_natCast_add_one, Lean.Grind.Semiring.natCast_succ] }

private instance modelIntRing : CommRing (ModelInt M) :=
  show CommRing (Q M.N) from commRingFromGrind _

private def natToInt : M.N →+* ModelInt M where
  toFun := toQ
  map_zero' := toQ_zero
  map_one' := toQ_ofNat 1
  map_add' := toQ_add
  map_mul' := toQ_mul

private theorem natToIntInj : Function.Injective (natToInt M) := by
  intro a b h
  have he : toQ a = toQ b := h
  obtain ⟨k, hk⟩ := Q.exact he
  change a + 0 + k = 0 + b + k at hk
  apply addCancel M hM.out a b k
  change a + k = b + k
  simpa only [add_zero, zero_add] using hk

private theorem intRepresent (z : ModelInt M) : ∃ a b : M.N, z = natToInt M a - natToInt M b := by
  change ∃ a b : M.N, (show Q M.N from z) = _
  induction z using Q.ind
  rename_i ab
  obtain ⟨a, b⟩ := ab
  refine ⟨a, b, ?_⟩
  change Q.mk (a, b) = Lean.Grind.Ring.OfSemiring.sub (toQ a) (toQ b)
  apply Quot.sound
  exact ⟨0, by
    change a + (b + 0) + 0 = b + (a + 0) + 0
    simp [add_comm]⟩

private def integerCone : RingCone (ModelInt M) where
  carrier := {z | ∃ a : M.N, z = natToInt M a}
  zero_mem' := ⟨0, (map_zero _).symm⟩
  one_mem' := ⟨1, (map_one _).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (map_add _ _ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, (map_mul _ _ _).symm⟩
  eq_zero_of_mem_of_neg_mem' := by
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have he : a + b = 0 := natToIntInj M (by rw [map_add, map_zero, ← hb, add_neg_cancel])
    have ha : a = 0 := le_antisymm (he ▸ le_add_of_nonneg_right (modelNonneg M b)) (modelNonneg M a)
    rw [ha, map_zero]

private theorem integerConeMem (z : ModelInt M) :
    z ∈ integerCone M ↔ ∃ a : M.N, z = natToInt M a := Iff.rfl

private instance integerConeTotal : HasMemOrNegMem (integerCone M) where
  mem_or_neg_mem z := by
    obtain ⟨a, b, rfl⟩ := intRepresent M z
    simp only [integerConeMem, neg_sub]
    rcases le_total b a with h | h
    · obtain ⟨c, rfl⟩ := modelExistsAdd M h
      exact Or.inl ⟨c, by simp⟩
    · obtain ⟨c, rfl⟩ := modelExistsAdd M h
      exact Or.inr ⟨c, by simp⟩

private noncomputable instance modelIntOrder : LinearOrder (ModelInt M) := by
  letI : DecidablePred (· ∈ integerCone M) := Classical.decPred _
  exact LinearOrder.mkOfAddGroupCone (integerCone M)

private instance modelIntOrdered : IsOrderedRing (ModelInt M) :=
  IsOrderedRing.mkOfCone (integerCone M)

private theorem intNonnegRepresent (z : ModelInt M) (hz : 0 ≤ z) : ∃ a : M.N, z = natToInt M a := by
  change z - 0 ∈ integerCone M at hz
  simpa only [sub_zero, integerConeMem] using hz

private theorem natToIntLe (a b : M.N) : natToInt M a ≤ natToInt M b ↔ a ≤ b := by
  change natToInt M b - natToInt M a ∈ integerCone M ↔ _
  rw [integerConeMem]
  constructor
  · rintro ⟨c, hc⟩
    have he : b = c + a := natToIntInj M (by rw [map_add]; exact sub_eq_iff_eq_add.mp hc)
    rw [he]
    exact le_add_of_nonneg_left (modelNonneg M c)
  · intro h
    obtain ⟨c, rfl⟩ := modelExistsAdd M h
    exact ⟨c, by simp⟩

private theorem natToIntLt (a b : M.N) : natToInt M a < natToInt M b ↔ a < b := by
  simp only [lt_iff_not_ge, natToIntLe]

private instance modelIntNontrivial : Nontrivial (ModelInt M) where
  exists_pair_ne := ⟨natToInt M 0, natToInt M 1, (natToIntInj M).ne zero_ne_one⟩

private instance modelIntStrictOrdered : IsStrictOrderedRing (ModelInt M) :=
  IsStrictOrderedRing.of_mul_pos fun x y hx hy => by
    obtain ⟨a, rfl⟩ := intNonnegRepresent M x hx.le
    obtain ⟨b, rfl⟩ := intNonnegRepresent M y hy.le
    rw [← map_zero (natToInt M), natToIntLt] at hx hy
    rw [← map_mul, ← map_zero (natToInt M), natToIntLt]
    exact mul_pos hx hy

private abbrev ModelRat (M : L2Structure) [Fact (ModelsRCA0 M)] := FractionRing (ModelInt M)

private noncomputable def intToRat : ModelInt M →+* ModelRat M := algebraMap _ _

private theorem intToRatInj : Function.Injective (intToRat M) := IsFractionRing.injective _ _

private theorem posDenom (z : ModelRat M) :
    ∃ a b : ModelInt M, 0 < b ∧ z = intToRat M a / intToRat M b := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (ModelInt M) z
  change intToRat M a / intToRat M b = z at he
  have hn : b ≠ 0 := (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  rcases lt_or_gt_of_ne hn with hl | hl
  · refine ⟨-a, -b, neg_pos.mpr hl, he.symm.trans ?_⟩
    rw [map_neg, map_neg]
    exact (neg_div_neg_eq (intToRat M a) (intToRat M b)).symm
  · exact ⟨a, b, hl, he.symm⟩

private theorem intToRatNe {b : ModelInt M} (h : b ≠ 0) : intToRat M b ≠ 0 := by
  rw [← map_zero (intToRat M)]
  exact (intToRatInj M).ne h

private noncomputable def fractionCone : RingCone (ModelRat M) where
  carrier := {z | ∃ a b : ModelInt M, 0 ≤ a ∧ 0 < b ∧ z = intToRat M a / intToRat M b}
  zero_mem' := ⟨0, 1, le_rfl, zero_lt_one, by simp⟩
  one_mem' := ⟨1, 1, zero_le_one, zero_lt_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    refine ⟨a * d + c * b, b * d,
      add_nonneg (mul_nonneg ha hd.le) (mul_nonneg hc hb.le), mul_pos hb hd, ?_⟩
    simp only [map_add, map_mul]
    field_simp [intToRatNe M hb.ne', intToRatNe M hd.ne']
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨a * c, b * d, mul_nonneg ha hc, mul_pos hb hd, by simp [div_mul_div_comm]⟩
  eq_zero_of_mem_of_neg_mem' := by
    rintro z ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, he⟩
    rw [← neg_div, ← map_neg, div_eq_div_iff (intToRatNe M hb.ne')
      (intToRatNe M hd.ne'), ← map_mul, ← map_mul] at he
    have hh := intToRatInj M he
    have hnon := mul_nonneg hc hb.le
    rw [← hh, neg_mul, neg_nonneg] at hnon
    have hz : a * d = 0 := le_antisymm hnon (mul_nonneg ha hd.le)
    have hza : a = 0 := (mul_eq_zero.mp hz).resolve_right hd.ne'
    simp [hza]

private theorem fractionConeMem (z : ModelRat M) :
    z ∈ fractionCone M ↔
      ∃ a b : ModelInt M, 0 ≤ a ∧ 0 < b ∧ z = intToRat M a / intToRat M b := Iff.rfl

private instance fractionConeTotal : HasMemOrNegMem (fractionCone M) where
  mem_or_neg_mem z := by
    obtain ⟨a, b, hb, rfl⟩ := posDenom M z
    simp only [fractionConeMem]
    rcases le_total 0 a with ha | ha
    · exact Or.inl ⟨a, b, ha, hb, rfl⟩
    · exact Or.inr ⟨-a, b, neg_nonneg.mpr ha, hb, by
        rw [map_neg]
        exact (neg_div (intToRat M b) (intToRat M a)).symm⟩

private noncomputable instance modelRatOrder : LinearOrder (ModelRat M) := by
  letI : DecidablePred (· ∈ fractionCone M) := Classical.decPred _
  exact LinearOrder.mkOfAddGroupCone (fractionCone M)

private instance modelRatOrdered : IsOrderedRing (ModelRat M) :=
  IsOrderedRing.mkOfCone (fractionCone M)

private theorem intToRatNonneg (x : ModelInt M) : 0 ≤ intToRat M x ↔ 0 ≤ x := by
  change intToRat M x - 0 ∈ fractionCone M ↔ _
  rw [sub_zero, fractionConeMem]
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    rw [eq_div_iff (intToRatNe M hb.ne'), ← map_mul] at he
    exact nonneg_of_mul_nonneg_right (by rw [mul_comm b x, intToRatInj M he]; exact ha) hb
  · exact fun h => ⟨x, 1, h, zero_lt_one, by simp⟩

private theorem intToRatLe (a b : ModelInt M) : intToRat M a ≤ intToRat M b ↔ a ≤ b := by
  rw [← sub_nonneg, ← map_sub, intToRatNonneg, sub_nonneg]

private noncomputable def natToRat : M.N →+* ModelRat M := (intToRat M).comp (natToInt M)

private theorem natToRatLe (a b : M.N) : natToRat M a ≤ natToRat M b ↔ a ≤ b :=
  (intToRatLe M _ _).trans (natToIntLe M _ _)

private theorem natToRatLt (a b : M.N) : natToRat M a < natToRat M b ↔ a < b := by
  simp only [lt_iff_not_ge, natToRatLe]

end OrderedFractions

section RationalIntervals

variable (M : L2Structure) [hM : Fact (ModelsRCA0 M)]

private noncomputable def fractionOf (a b c : M.N) : ModelRat M :=
  (natToRat M a - natToRat M b) / (natToRat M c + 1)

private theorem ratValExists (q : M.N) :
    ∃ z : ModelRat M, ∀ a b c, IsTriple M a b c q → z = fractionOf M a b c := by
  obtain ⟨a, b, c, hc⟩ := tripleDecode M q
  refine ⟨fractionOf M a b c, ?_⟩
  intro a' b' c' hc'
  obtain ⟨rfl, rfl, rfl⟩ := tripleInputs M hc hc'
  rfl

private noncomputable def ratVal (q : M.N) : ModelRat M := (ratValExists M q).choose

private theorem ratValSpec {a b c q : M.N} (h : IsTriple M a b c q) :
    ratVal M q = fractionOf M a b c := (ratValExists M q).choose_spec a b c h

private theorem natToRatNonneg (x : M.N) : 0 ≤ natToRat M x := by
  rw [← map_zero (natToRat M), natToRatLe]
  exact modelNonneg M x

private theorem denomPos (x : M.N) : 0 < natToRat M x + 1 :=
  add_pos_of_nonneg_of_pos (natToRatNonneg M x) zero_lt_one

private theorem denotePosDenom (z : ModelRat M) :
    ∃ a : ModelInt M, ∃ d : M.N, 0 < d ∧ z = intToRat M a / natToRat M d := by
  obtain ⟨a, b, hb, he⟩ := posDenom M z
  obtain ⟨d, hd⟩ := intNonnegRepresent M b hb.le
  use a, d
  refine ⟨?_, ?_⟩
  · rw [hd, ← map_zero (natToInt M), lt_iff_not_ge, natToIntLe] at hb
    exact lt_of_not_ge hb
  · rw [he, hd]
    rfl

private theorem ratValSurj (z : ModelRat M) : ∃ q, ratVal M q = z := by
  obtain ⟨m, d, hd, he⟩ := denotePosDenom M z
  obtain ⟨a, b, rfl⟩ := intRepresent M m
  rcases modelSplit M d with h | ⟨c, rfl⟩
  · exact (hd.ne' h).elim
  · obtain ⟨q, hq⟩ := tripleExists M a b c
    refine ⟨q, ?_⟩
    rw [ratValSpec M hq, he, map_sub, map_add, map_one]
    rfl

private noncomputable def eps (k : M.N) : ModelRat M := 1 / (natToRat M k + 1)

private theorem epsPos (k : M.N) : 0 < eps M k :=
  div_pos zero_lt_one (denomPos M k)

private theorem epsSmall {δ : ModelRat M} (hδ : 0 < δ) :
    ∃ k : M.N, 2 * eps M k < δ := by
  obtain ⟨m, d, hd, he⟩ := denotePosDenom M δ
  have hd' : 0 < natToRat M d := by
    rw [← map_zero (natToRat M), natToRatLt]
    exact hd
  have hm' : 0 < intToRat M m := by
    rw [he] at hδ
    exact (div_pos_iff_of_pos_right hd').mp hδ
  have hm : 0 < m := by
    rw [← map_zero (intToRat M), lt_iff_not_ge, intToRatLe] at hm'
    exact lt_of_not_ge hm'
  obtain ⟨a, rfl⟩ := intNonnegRepresent M m hm.le
  have ha : a ≠ 0 := by
    intro haz
    rw [haz, map_zero] at hm
    exact (lt_irrefl _ hm)
  rcases modelSplit M a with h | ⟨a, rfl⟩
  · exact (ha h).elim
  · refine ⟨(1 + 1) * d, ?_⟩
    rw [he, eps, ← mul_div_assoc, mul_one]
    have hn : intToRat M (natToInt M (a + 1)) = natToRat M a + 1 := by
      change natToRat M (a + 1) = _
      simp
    rw [hn, div_lt_div_iff₀ (denomPos M _) hd']
    simp only [map_mul, map_add, map_one]
    have ha' := natToRatNonneg M a
    have hh := mul_nonneg ha' (show 0 ≤ (1 + 1) * natToRat M d + 1 by positivity)
    linarith

private theorem shiftComparison {a b c d e f q r : M.N}
    (hq : IsTriple M a b c q) (hr : IsTriple M d e f r) (k : M.N) :
    let L := a * (f + 1) + e * (c + 1)
    let R := d * (c + 1) + b * (f + 1)
    let D := (c + 1) * (f + 1)
    let kp := k + 1
    ((L * kp + D < R * kp) ↔ ratVal M q + eps M k < ratVal M r) ∧
    ((R * kp ≤ L * kp + D) ↔ ratVal M r ≤ ratVal M q + eps M k) := by
  dsimp only
  suffices hh : ((a * (f + 1) + e * (c + 1)) * (k + 1) + (c + 1) * (f + 1)
      < (d * (c + 1) + b * (f + 1)) * (k + 1)) ↔ ratVal M q + eps M k < ratVal M r from
    ⟨hh, by simpa only [not_lt] using not_congr hh⟩
  rw [← natToRatLt M, ratValSpec M hq, ratValSpec M hr, fractionOf, fractionOf, eps]
  simp only [map_add, map_mul, map_one]
  conv_rhs =>
    rw [← mul_lt_mul_iff_left₀ (mul_pos (mul_pos (denomPos M c) (denomPos M f)) (denomPos M k))]
  let A := natToRat M a
  let B := natToRat M b
  let C := natToRat M c + 1
  let D := natToRat M d
  let E := natToRat M e
  let F := natToRat M f + 1
  let K := natToRat M k + 1
  change ((A * F + E * C) * K + C * F < (D * C + B * F) * K) ↔
    ((A - B) / C + 1 / K) * (C * F * K) < (D - E) / F * (C * F * K)
  have hc : C ≠ 0 := (denomPos M c).ne'
  have hf : F ≠ 0 := (denomPos M f).ne'
  have hk : K ≠ 0 := (denomPos M k).ne'
  have hL : ((A - B) / C + 1 / K) * (C * F * K) = (A - B) * F * K + C * F := by
    field_simp [hc, hk]
  have hR : (D - E) / F * (C * F * K) = (D - E) * C * K := by
    field_simp [hf]
  rw [hL, hR]
  constructor <;> intro H <;> linarith only [H]

private theorem addInvIff (q k r : M.N) :
    RatAddInvLt M q k r ↔ ratVal M q + eps M k < ratVal M r := by
  constructor
  · rintro ⟨a, b, c, d, e, f, hq, hr, h⟩
    exact (shiftComparison M hq hr k).1.mp h
  · intro h
    obtain ⟨a, b, c, hq⟩ := tripleDecode M q
    obtain ⟨d, e, f, hr⟩ := tripleDecode M r
    exact ⟨a, b, c, d, e, f, hq, hr, (shiftComparison M hq hr k).1.mpr h⟩

private theorem distBounds {q r k : M.N} (h : RatDistLeInv M q r k) :
    ratVal M q ≤ ratVal M r + eps M k ∧ ratVal M r ≤ ratVal M q + eps M k := by
  obtain ⟨a, b, c, d, e, f, hq, hr, hL, hR⟩ := h
  have hh : (a * (f + 1) + e * (c + 1)) * (k + 1) ≤
      (d * (c + 1) + b * (f + 1)) * (k + 1) + (c + 1) * (f + 1) := hL
  exact ⟨(shiftComparison M hr hq k).2.mp
    (by simpa only [mul_comm (f + 1) (c + 1)] using hh), (shiftComparison M hq hr k).2.mp hR⟩

private def RatLt (q r : M.N) : Prop := ∃ k, RatAddInvLt M q k r

private theorem ratLtIff (q r : M.N) : RatLt M q r ↔ ratVal M q < ratVal M r := by
  simp only [RatLt, addInvIff M]
  constructor
  · rintro ⟨k, hk⟩
    have hh := epsPos M k
    linarith
  · intro h
    obtain ⟨k, hk⟩ := epsSmall M (sub_pos.mpr h)
    have hh := epsPos M k
    exact ⟨k, by linarith⟩

private theorem lowerMono {x : Set M.N} {a b : M.N}
    (hab : ratVal M a ≤ ratVal M b) (hx : RatLtReal M b x) : RatLtReal M a x := by
  obtain ⟨k, r, hr, hlt⟩ := hx
  have hh := (addInvIff M _ _ _).mp hlt
  exact ⟨k, r, hr, (addInvIff M _ _ _).mpr (by linarith)⟩

private theorem upperMono {x : Set M.N} {a b : M.N}
    (hab : ratVal M a ≤ ratVal M b) (hx : RealLtRat M x a) : RealLtRat M x b := by
  obtain ⟨k, r, hr, hlt⟩ := hx
  exact ⟨k, r, hr, (addInvIff M _ _ _).mpr (((addInvIff M _ _ _).mp hlt).trans_le hab)⟩

private theorem lowerStrict {x : Set M.N} {a : M.N} (h : RatLtReal M a x) :
    ∃ b, RatLt M a b ∧ RatLtReal M b x := by
  obtain ⟨k, r, hr, hlt⟩ := h
  have hh := (addInvIff M _ _ _).mp hlt
  obtain ⟨b, hb⟩ := ratValSurj M ((ratVal M a + (ratVal M r - eps M k)) / 2)
  exact ⟨b, (ratLtIff M _ _).mpr (by rw [hb]; linarith),
    ⟨k, r, hr, (addInvIff M _ _ _).mpr (by rw [hb]; linarith)⟩⟩

private theorem upperStrict {x : Set M.N} {a : M.N} (h : RealLtRat M x a) :
    ∃ b, RatLt M b a ∧ RealLtRat M x b := by
  obtain ⟨k, r, hr, hlt⟩ := h
  have hh := (addInvIff M _ _ _).mp hlt
  obtain ⟨b, hb⟩ := ratValSurj M ((ratVal M a + (ratVal M r + eps M k)) / 2)
  exact ⟨b, (ratLtIff M _ _).mpr (by rw [hb]; linarith),
    ⟨k, r, hr, (addInvIff M _ _ _).mpr (by rw [hb]; linarith)⟩⟩

private theorem realBounds {x : Set M.N} (hx : IsReal M x) :
    ∃ a b, RatLtReal M a x ∧ RealLtRat M x b := by
  obtain ⟨r, hr, _⟩ := hx.2.1 M.zero
  obtain ⟨a, ha⟩ := ratValSurj M (ratVal M r - eps M M.zero - 1)
  obtain ⟨b, hb⟩ := ratValSurj M (ratVal M r + eps M M.zero + 1)
  exact ⟨a, b, ⟨M.zero, r, hr, (addInvIff M _ _ _).mpr (by rw [ha]; linarith)⟩,
    ⟨M.zero, r, hr, (addInvIff M _ _ _).mpr (by rw [hb]; linarith)⟩⟩

private theorem cutsDisjoint {x : Set M.N} (hx : IsReal M x) {a : M.N}
    (hl : RatLtReal M a x) (hu : RealLtRat M x a) : False := by
  obtain ⟨k, q, hq, hL⟩ := hl
  obtain ⟨l, r, hr, hR⟩ := hu
  have h₁ := (addInvIff M _ _ _).mp hL
  have h₂ := (addInvIff M _ _ _).mp hR
  rcases le_total k l with h | h
  · obtain ⟨m, rfl⟩ := modelExistsAdd M h
    have h₃ := (distBounds M (hx.2.2 k m q r hq hr)).1
    have hp := epsPos M (k + m)
    linarith
  · obtain ⟨m, rfl⟩ := modelExistsAdd M h
    have h₃ := (distBounds M (hx.2.2 l m r q hr hq)).2
    have hp := epsPos M (l + m)
    linarith

private theorem cutsLocated {x : Set M.N} (hx : IsReal M x) {a b : M.N}
    (hab : RatLt M a b) : RatLtReal M a x ∨ RealLtRat M x b := by
  obtain ⟨k, hk⟩ := epsSmall M (sub_pos.mpr ((ratLtIff M _ _).mp hab))
  obtain ⟨r, hr, _⟩ := hx.2.1 k
  by_cases h : ratVal M a + eps M k < ratVal M r
  · exact Or.inl ⟨k, r, hr, (addInvIff M _ _ _).mpr h⟩
  · exact Or.inr ⟨k, r, hr, (addInvIff M _ _ _).mpr (by have := le_of_not_gt h; linarith)⟩

private def outsideCode (a b : M.N) : Set M.N :=
  {p | ∃ l r, IsPair M l r p ∧ (¬ RatLt M a r ∨ ¬ RatLt M l b)}

private theorem outsidePair (a b l r : M.N) :
    PairIn M l r (outsideCode M a b) ↔ ¬ RatLt M a r ∨ ¬ RatLt M l b := by
  constructor
  · rintro ⟨p, hp, l', r', hp', h⟩
    obtain ⟨rfl, rfl⟩ := pairInputs M hp hp'
    exact h
  · intro h
    obtain ⟨p, hp⟩ := pairExists M l r
    exact ⟨p, hp, l, r, hp, h⟩

private theorem outsideOpen {x : Set M.N} (hx : IsReal M x) (a b : M.N) :
    InOpen M x (outsideCode M a b) ↔ RealLtRat M x a ∨ RatLtReal M b x := by
  constructor
  · rintro ⟨l, r, hp, hl, hr⟩
    rcases (outsidePair M a b l r).mp hp with h | h
    · exact Or.inl (upperMono M (le_of_not_gt (fun hz => h ((ratLtIff M _ _).mpr hz))) hr)
    · exact Or.inr (lowerMono M (le_of_not_gt (fun hz => h ((ratLtIff M _ _).mpr hz))) hl)
  · obtain ⟨l, r, hl, hr⟩ := realBounds M hx
    rintro (ha | hb)
    · exact ⟨l, a, (outsidePair M a b l a).mpr (Or.inl (by simp [ratLtIff M])), hl, ha⟩
    · exact ⟨b, r, (outsidePair M a b b r).mpr (Or.inr (by simp [ratLtIff M])), hb, hr⟩

end RationalIntervals

section Reduction

/- A closed piece is indexed by the pair of its cover index and its original slice index.
   An admissible interval lies strictly inside an open interval from the complement
   of each earlier eligible piece. -/

variable (M : L2Structure)

private def hits (n : M.N) (X x : Set M.N) (p : M.N) : Prop :=
  ∃ i j, IsPair M i j p ∧ M.le i n ∧ InClosed M x (Slice M (Slice M X i) j)

private def admissible (n : M.N) (X : Set M.N) (p a b : M.N) : Prop :=
  ∀ i j q, IsPair M i j q → M.lt q p → M.le i n →
    ∃ l r, PairIn M l r (Slice M (Slice M X i) j) ∧ RatLt M l a ∧ RatLt M b r

private def intervalWitness (n : M.N) (X x : Set M.N) (k : M.N) : Prop :=
  ∃ a b, RatLtReal M a x ∧ RealLtRat M x b ∧ admissible M n X k a b

private def codeRule (n : M.N) (X : Set M.N) (i s l r : M.N) : Prop :=
  ∀ j a b p, IsTriple M j a b s → IsPair M i j p →
    ¬ admissible M n X p a b ∨
      PairIn M l r (Slice M (Slice M X i) j) ∨ (¬ RatLt M a r ∨ ¬ RatLt M l b)

private def refinedCode (n : M.N) (X : Set M.N) : Set M.N :=
  {z | ∃ i s u t l r, IsPair M i u z ∧ IsPair M s t u ∧ IsPair M l r t ∧ codeRule M n X i s l r}

variable [hM : Fact (ModelsRCA0 M)]

/- The formulas below reserve set variable zero for the recursion argument.
   Their remaining free variables are assigned by the comprehension and induction proofs. -/
private def pairFormula (a b p : ℕ) : Formula :=
  let s : Term := .add (.var a) (.var b)
  let t : Term := .add .one .one
  .eq (.mul t (.var p)) (.add (.mul s (.add s .one)) (.mul t (.var a)))

private def tripleFormula (a b c p u : ℕ) : Formula :=
  .exN u (.and (pairFormula b c u) (pairFormula a u p))

private def pairMemFormula (a b p X : ℕ) : Formula :=
  .exN p (.and (pairFormula a b p) (.mem (.var p) X))

private def slicePairFormula (l r i j p u v X : ℕ) : Formula :=
  .exN p (.and (pairFormula l r p) (.exN u (.and (pairFormula j p u) (pairMemFormula i u v X))))

private def shiftedLtFormula (q k r a b c d e f u : ℕ) : Formula :=
  let C : Term := .add (.var c) .one
  let F : Term := .add (.var f) .one
  let K : Term := .add (.var k) .one
  let L : Term := .add (.mul (.var a) F) (.mul (.var e) C)
  let R : Term := .add (.mul (.var d) C) (.mul (.var b) F)
  .exN a (.exN b (.exN c (.exN d (.exN e (.exN f
    (.and (tripleFormula a b c q u) (.and (tripleFormula d e f r u)
      (.lt (.add (.mul L K) (.mul C F)) (.mul R K)))))))))

private def priorMissesFormula : Formula :=
  (.allN 2 (.imp (.lt (.var 2) (.var 0)) (.not (.exN 3 (.exN 4 (.and (pairFormula 3 4 2) (.and
    (.or (.lt (.var 3) (.var 1)) (.eq (.var 3) (.var 1))) (.not (.exN 5 (.exN 6 (.and
    (slicePairFormula 5 6 3 4 7 8 9 1) (.and (.exN 7 (.exN 8 (.and (pairMemFormula 7 8 9 2)
    (shiftedLtFormula 5 7 8 9 10 11 12 13 14 15)))) (.exN 7 (.exN 8 (.and (pairMemFormula 7 8 9
    2) (shiftedLtFormula 8 7 6 9 10 11 12 13 14 15))))))))))))))))

private def intervalWitnessFormula : Formula :=
  (.imp (.or (.lt (.var 0) (.var 2)) (.eq (.var 0) (.var 2))) (.exN 3 (.exN 4 (.and (.exN 5
    (.exN 6 (.and (pairMemFormula 5 6 7 2) (shiftedLtFormula 3 5 6 7 8 9 10 11 12 13)))) (.and
    (.exN 5 (.exN 6 (.and (pairMemFormula 5 6 7 2) (shiftedLtFormula 6 5 4 7 8 9 10 11 12 13))))
    (.allN 5 (.allN 6 (.allN 7 (.imp (pairFormula 5 6 7) (.imp (.lt (.var 7) (.var 0)) (.imp
    (.or (.lt (.var 5) (.var 1)) (.eq (.var 5) (.var 1))) (.exN 8 (.exN 9 (.and
    (slicePairFormula 8 9 5 6 10 11 12 1) (.and (.exN 10 (shiftedLtFormula 8 10 3 11 12 13 14 15
    16 17)) (.exN 10 (shiftedLtFormula 4 10 9 11 12 13 14 15 16 17)))))))))))))))))

private def refinedCodeFormula : Formula :=
  (.exN 2 (.exN 3 (.exN 4 (.exN 5 (.exN 6 (.exN 7 (.and (pairFormula 2 4 0) (.and (pairFormula 3
    5 4) (.and (pairFormula 6 7 5) (.allN 8 (.allN 9 (.allN 10 (.allN 11 (.imp (tripleFormula 8
    9 10 3 12) (.imp (pairFormula 2 8 11) (.or (.not (.allN 12 (.allN 13 (.allN 14 (.imp
    (pairFormula 12 13 14) (.imp (.lt (.var 14) (.var 11)) (.imp (.or (.lt (.var 12) (.var 1))
    (.eq (.var 12) (.var 1))) (.exN 15 (.exN 16 (.and (slicePairFormula 15 16 12 13 17 18 19 1)
    (.and (.exN 17 (shiftedLtFormula 15 17 9 18 19 20 21 22 23 24)) (.exN 17 (shiftedLtFormula
    10 17 16 18 19 20 21 22 23 24))))))))))))) (.or (slicePairFormula 6 7 2 8 12 13 14 1) (.or
    (.not (.exN 12 (shiftedLtFormula 9 12 7 13 14 15 16 17 18 19))) (.not (.exN 12
    (shiftedLtFormula 6 12 10 13 14 15 16 17 18 19)))))))))))))))))))))

set_option maxHeartbeats 2000000 in
private theorem leastHit (h : ModelsATR0 M) (n : M.N) (X x : Set M.N)
    (hX : X ∈ M.S) (hx : x ∈ M.S) (hex : ∃ p, hits M n X x p) :
    ∃ p, hits M n X x p ∧ ∀ q, M.lt q p → ¬ hits M n X x q := by
  classical
  by_contra hn
  let σ : ℕ → Set M.N := fun i => if i = 1 then X else x
  have hσ : ∀ i, σ i ∈ M.S := by
    intro i
    dsimp [σ]
    split_ifs <;> assumption
  have hh : ∀ k, ∀ q, M.lt q k → ¬ hits M n X x q := by
    refine arithInd M h (fun i => if i = 1 then n else M.zero) σ hσ priorMissesFormula
      (by simp [priorMissesFormula, slicePairFormula, pairMemFormula,
        shiftedLtFormula, tripleFormula, pairFormula, IsArithmetical]) (fun k Z => ?_) ?_ ?_
    · simp [priorMissesFormula, slicePairFormula, pairMemFormula, shiftedLtFormula,
        tripleFormula, pairFormula, σ, evalFormula, evalTerm, Function.update,
        hits, PairIn, IsPair, IsTriple, InClosed, InOpen, RatLtReal, RealLtRat, RatAddInvLt,
        Slice, L2Structure.le]
    · exact fun q hq => (h.1.1.2.2.2.2.2.2.1 q hq).elim
    · intro k hk q hq
      rcases (h.1.1.2.2.2.2.2.2.2 q k).mp hq with hlt | he
      · exact hk q hlt
      · subst q
        intro hHit
        exact hn ⟨k, hHit, hk⟩
  obtain ⟨p, hp⟩ := hex
  exact hh (p + 1) p ((modelLtSucc M _ _).mpr le_rfl) hp

set_option maxHeartbeats 2000000 in
private theorem fitInterval (h : ModelsATR0 M) (n : M.N) (X x : Set M.N)
    (hX : X ∈ M.S) (hx : IsReal M x) (p : M.N)
    (hmin : ∀ q, M.lt q p → ¬ hits M n X x q) :
    intervalWitness M n X x p := by
  classical
  let σ : ℕ → Set M.N := fun i => if i = 1 then X else x
  have hσ : ∀ i, σ i ∈ M.S := by
    intro i
    dsimp [σ]
    split_ifs <;> first | exact hX | exact hx.1
  have hi : ∀ k, M.le k p → intervalWitness M n X x k := by
    refine arithInd M h (fun i => if i = 1 then n else if i = 2 then p else M.zero)
      σ hσ intervalWitnessFormula (by simp [intervalWitnessFormula, slicePairFormula, pairMemFormula,
        shiftedLtFormula, tripleFormula, pairFormula, IsArithmetical])
      (fun k Z => ?_) ?_ ?_
    · simp [intervalWitnessFormula, slicePairFormula, pairMemFormula, shiftedLtFormula,
        tripleFormula, pairFormula, σ, evalFormula, evalTerm, Function.update,
        intervalWitness, admissible, PairIn, IsPair, IsTriple, RatLtReal, RealLtRat,
        RatLt, RatAddInvLt, Slice, L2Structure.le]
    · intro _
      obtain ⟨a, b, ha, hb⟩ := realBounds M hx
      exact ⟨a, b, ha, hb, fun i j q _ hq _ => (not_lt_of_ge (modelNonneg M q) hq).elim⟩
    · intro k ih hk
      have hkp : k < p := lt_of_lt_of_le ((modelLtSucc M k k).mpr le_rfl) hk
      obtain ⟨a₀, b₀, ha₀, hb₀, h₀⟩ := ih hkp.le
      obtain ⟨i, j, hij⟩ := pairDecode M k
      by_cases hin : M.le i n
      · have ho : InOpen M x (Slice M (Slice M X i) j) := by
          by_contra hc
          exact hmin k hkp ⟨i, j, hij, hin, hc⟩
        obtain ⟨l, r, hmem, hl, hr⟩ := ho
        obtain ⟨a₁, hla, ha₁⟩ := lowerStrict M hl
        obtain ⟨b₁, hbr, hb₁⟩ := upperStrict M hr
        have ha : ∃ a, RatLtReal M a x ∧ ratVal M a₀ ≤ ratVal M a ∧ ratVal M a₁ ≤ ratVal M a := by
          rcases le_total (ratVal M a₀) (ratVal M a₁) with hle | hle
          · exact ⟨a₁, ha₁, hle, le_rfl⟩
          · exact ⟨a₀, ha₀, le_rfl, hle⟩
        have hb : ∃ b, RealLtRat M x b ∧ ratVal M b ≤ ratVal M b₀ ∧ ratVal M b ≤ ratVal M b₁ := by
          rcases le_total (ratVal M b₀) (ratVal M b₁) with hle | hle
          · exact ⟨b₀, hb₀, le_rfl, hle⟩
          · exact ⟨b₁, hb₁, hle, le_rfl⟩
        obtain ⟨a, ha, haa₀, haa₁⟩ := ha
        obtain ⟨b, hb, hbb₀, hbb₁⟩ := hb
        refine ⟨a, b, ha, hb, ?_⟩
        intro u v q huv hq hu
        rcases lt_or_eq_of_le ((modelLtSucc M q k).mp hq) with hq | rfl
        · obtain ⟨l', r', hm, hl', hr'⟩ := h₀ u v q huv hq hu
          exact ⟨l', r', hm, (ratLtIff M _ _).mpr (((ratLtIff M _ _).mp hl').trans_le haa₀),
            (ratLtIff M _ _).mpr (hbb₀.trans_lt ((ratLtIff M _ _).mp hr'))⟩
        · obtain ⟨rfl, rfl⟩ := pairInputs M huv hij
          exact ⟨l, r, hmem, (ratLtIff M _ _).mpr (((ratLtIff M _ _).mp hla).trans_le haa₁),
            (ratLtIff M _ _).mpr (hbb₁.trans_lt ((ratLtIff M _ _).mp hbr))⟩
      · refine ⟨a₀, b₀, ha₀, hb₀, ?_⟩
        intro u v q huv hq hu
        rcases lt_or_eq_of_le ((modelLtSucc M q k).mp hq) with hq | rfl
        · exact h₀ u v q huv hq hu
        · obtain ⟨rfl, rfl⟩ := pairInputs M huv hij
          exact (hin hu).elim
  exact hi p (Or.inr rfl)

set_option maxHeartbeats 2000000 in
private theorem refinedCodeMem (h : ModelsATR0 M) (n : M.N) (X : Set M.N) (hX : X ∈ M.S) :
    refinedCode M n X ∈ M.S := by
  refine arithComp M h (fun i => if i = 1 then n else M.zero) (fun _ => X) (fun _ => hX)
    refinedCodeFormula (P := fun z => z ∈ refinedCode M n X)
    (by simp [refinedCodeFormula, slicePairFormula, pairMemFormula, shiftedLtFormula, tripleFormula,
      pairFormula, IsArithmetical]) ?_
  intro z Z
  simp [refinedCodeFormula, slicePairFormula, pairMemFormula, shiftedLtFormula,
    tripleFormula, pairFormula, evalFormula, evalTerm, Function.update, refinedCode, codeRule, admissible,
    RatLt, RatAddInvLt, Slice, PairIn, IsPair, IsTriple, L2Structure.le]

private theorem refinedPair (n : M.N) (X : Set M.N) (i s l r : M.N) :
    PairIn M l r (Slice M (Slice M (refinedCode M n X) i) s) ↔ codeRule M n X i s l r := by
  constructor
  · rintro ⟨t, ht, u, hu, z, hz, i', s', u', t', l', r', hz', hu', ht', hR⟩
    obtain ⟨rfl, rfl⟩ := pairInputs M hz hz'
    obtain ⟨rfl, rfl⟩ := pairInputs M hu hu'
    obtain ⟨rfl, rfl⟩ := pairInputs M ht ht'
    exact hR
  · intro h
    obtain ⟨t, ht⟩ := pairExists M l r
    obtain ⟨u, hu⟩ := pairExists M s t
    obtain ⟨z, hz⟩ := pairExists M i u
    exact ⟨t, ht, u, hu, z, hz, i, s, u, t, l, r, hz, hu, ht, h⟩

private theorem codeRuleIff (n : M.N) (X : Set M.N)
    {i s l r j a b p : M.N} (hs : IsTriple M j a b s) (hp : IsPair M i j p) :
    codeRule M n X i s l r ↔
      (¬ admissible M n X p a b ∨ PairIn M l r (Slice M (Slice M X i) j) ∨
        (¬ RatLt M a r ∨ ¬ RatLt M l b)) := by
  constructor
  · exact fun h => h _ _ _ _ hs hp
  · intro h j' a' b' p' hs' hp'
    obtain ⟨rfl, rfl, rfl⟩ := tripleInputs M hs hs'
    have hpp := pairValue M hp hp'
    subst p'
    exact h

private theorem refinedClosed (n : M.N) (X x : Set M.N) (hx : IsReal M x)
    {i s j a b p : M.N} (hs : IsTriple M j a b s) (hp : IsPair M i j p) :
    InClosed M x (Slice M (Slice M (refinedCode M n X) i) s) ↔
      admissible M n X p a b ∧ InClosed M x (Slice M (Slice M X i) j) ∧
        ¬ RealLtRat M x a ∧ ¬ RatLtReal M b x := by
  classical
  have he : InOpen M x (Slice M (Slice M (refinedCode M n X) i) s) ↔
      ¬ admissible M n X p a b ∨ InOpen M x (Slice M (Slice M X i) j) ∨
        InOpen M x (outsideCode M a b) := by
    constructor
    · rintro ⟨l, r, h, hl, hr⟩
      rcases (codeRuleIff M n X hs hp).mp ((refinedPair M n X _ _ _ _).mp h) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨l, r, h, hl, hr⟩)
      · exact Or.inr (Or.inr ⟨l, r, (outsidePair M a b l r).mpr h, hl, hr⟩)
    · rintro (hn | ⟨l, r, hm, hl, hr⟩ | ⟨l, r, hm, hl, hr⟩)
      · obtain ⟨l, r, hl, hr⟩ := realBounds M hx
        exact ⟨l, r, (refinedPair M n X _ _ _ _).mpr
          ((codeRuleIff M n X hs hp).mpr (Or.inl hn)), hl, hr⟩
      · exact ⟨l, r, (refinedPair M n X _ _ _ _).mpr
          ((codeRuleIff M n X hs hp).mpr (Or.inr (Or.inl hm))), hl, hr⟩
      · exact ⟨l, r, (refinedPair M n X _ _ _ _).mpr
          ((codeRuleIff M n X hs hp).mpr (Or.inr (Or.inr ((outsidePair M _ _ _ _).mp hm)))), hl, hr⟩
  simp only [InClosed, he, outsideOpen M hx, not_or, not_not]

private theorem refinedMembership (n : M.N) (X x : Set M.N) (hx : IsReal M x) (i : M.N) :
    InFSigma M x (Slice M (refinedCode M n X) i) ↔
      ∃ j p a b, IsPair M i j p ∧ admissible M n X p a b ∧
        InClosed M x (Slice M (Slice M X i) j) ∧ ¬ RealLtRat M x a ∧ ¬ RatLtReal M b x := by
  constructor
  · rintro ⟨s, hclosed⟩
    obtain ⟨j, a, b, hs⟩ := tripleDecode M s
    obtain ⟨p, hp⟩ := pairExists M i j
    exact ⟨j, p, a, b, hp, (refinedClosed M n X x hx hs hp).mp hclosed⟩
  · rintro ⟨j, p, a, b, hp, hrest⟩
    obtain ⟨s, hs⟩ := tripleExists M j a b
    exact ⟨s, (refinedClosed M n X x hx hs hp).mpr hrest⟩

private theorem earlierOpen (n : M.N) (X x : Set M.N) (hx : IsReal M x)
    {p a b i j q : M.N} (h : admissible M n X p a b) (ha : ¬ RealLtRat M x a)
    (hb : ¬ RatLtReal M b x) (hp : IsPair M i j q) (hq : M.lt q p) (hi : M.le i n) :
    InOpen M x (Slice M (Slice M X i) j) := by
  obtain ⟨l, r, hm, hl, hr⟩ := h i j q hp hq hi
  exact ⟨l, r, hm, (cutsLocated M hx hl).resolve_right ha, (cutsLocated M hx hr).resolve_left hb⟩

private theorem reduction (h : ModelsATR0 M) : FSigmaCoverReduction M := by
  intro n X hX hcover
  refine ⟨refinedCode M n X, refinedCodeMem M h n X hX, ?_, ?_, ?_⟩
  · intro i i' hi hi' hne x hx hh
    obtain ⟨j, p, a, b, hp, had, hc, ha, hb⟩ := (refinedMembership M n X x hx i).mp hh.1
    obtain ⟨j', p', a', b', hp', had', hc', ha', hb'⟩ := (refinedMembership M n X x hx i').mp hh.2
    rcases lt_trichotomy p p' with hl | rfl | hl
    · exact hc (earlierOpen M n X x hx had' ha' hb' hp hl hi)
    · exact hne (pairInputs M hp hp').1
    · exact hc' (earlierOpen M n X x hx had ha hb hp' hl hi')
  · intro x hx
    have hex : ∃ p, hits M n X x p := by
      obtain ⟨i, hi, j, hj⟩ := hcover x hx
      obtain ⟨p, hp⟩ := pairExists M i j
      exact ⟨p, i, j, hp, hi, hj⟩
    obtain ⟨p, ⟨i, j, hp, hi, hj⟩, hmin⟩ := leastHit M h n X x hX hx.1 hex
    obtain ⟨a, b, ha, hb, had⟩ := fitInterval M h n X x hX hx p hmin
    exact ⟨i, hi, (refinedMembership M n X x hx i).mpr
      ⟨j, p, a, b, hp, had, hj, cutsDisjoint M hx ha, fun h' => cutsDisjoint M hx h' hb⟩⟩
  · intro i _ x hx hh
    obtain ⟨j, _, _, _, _, _, hj, _, _⟩ := (refinedMembership M n X x hx i).mp hh
    exact ⟨j, hj⟩

end Reduction
end OMA.Mo515131

theorem OMA.solution : type_of% @OMA.S_mo_515131.main := by
  intro M h
  let _ : Fact (ModelsRCA0 M) := ⟨h.1⟩
  exact OMA.Mo515131.reduction M h
