import OMAStatements.S_mo_195019
import Mathlib.Algebra.Group.Basic

namespace OMA.S_mo_195019_proof

open OMA.S_mo_195019

private theorem splitCuts :
    ∀ {r : Nat} (Z : Fin r → Type) [∀ i, AddCommGroup (Z i)] (Γ : ProdSubgroup Z),
      IsSplitCut Γ (fun _ => false) ∧
      IsSplitCut Γ (fun _ => true) ∧
      (∀ A, IsSplitCut Γ A → IsSplitCut Γ (fun i => !A i)) ∧
      (∀ A B, IsSplitCut Γ A → IsSplitCut Γ B → IsSplitCut Γ (fun i => A i && B i)) ∧
      (∀ A B, IsSplitCut Γ A → IsSplitCut Γ B → IsSplitCut Γ (fun i => A i || B i)) := by
  intro r Z _ Γ
  have hnot : ∀ A, IsSplitCut Γ A → IsSplitCut Γ (fun i => !A i) := by
    intro A hA x hx
    have h := Γ.add_mem hx (Γ.neg_mem (hA x hx))
    have heq : (fun i => x i + -coordProj A x i) = coordProj (fun i => !A i) x := by
      funext i
      cases hi : A i <;> simp [coordProj, hi]
    rwa [heq] at h
  have hand : ∀ A B, IsSplitCut Γ A → IsSplitCut Γ B →
      IsSplitCut Γ (fun i => A i && B i) := by
    intro A B hA hB x hx
    have h := hA _ (hB x hx)
    have heq : coordProj A (coordProj B x) = coordProj (fun i => A i && B i) x := by
      funext i
      cases ha : A i <;> cases hb : B i <;> simp [coordProj, ha, hb]
    rwa [heq] at h
  refine ⟨fun _ _ => Γ.zero_mem, fun _ hx => hx, hnot, hand, ?_⟩
  intro A B hA hB
  have h := hnot _ (hand _ _ (hnot A hA) (hnot B hB))
  have heq : (fun i => !((!A i) && (!B i))) = (fun i => A i || B i) := by
    funext i
    cases A i <;> cases B i <;> rfl
  rwa [heq] at h

private theorem indecomposable {a : Nat} (hpos : 0 < a) (hlt : a < 5) :
    ¬ IsDecomposable11 (diagKernel 5 a) := by
  rintro ⟨ΓT, ΓS, h⟩
  let z : Fin 1 → Fin 5 := fun _ => 0
  let o : Fin 1 → Fin 5 := fun _ => 1
  let t : Fin 1 → Fin 5 := fun _ => ⟨a, hlt⟩
  have hzz := (h z z).mp (by
    change 0 = (a * 0) % 5
    simp)
  have hot := (h o t).mp (by
    change a = (a * 1) % 5
    omega)
  have hzt := (h z t).mpr ⟨hzz.1, hot.2⟩
  change a = (a * 0) % 5 at hzt
  omega

private theorem notIso (hm : 0 < 5) :
    ¬ CompactLieIso hm (diagKernel 5 1) (diagKernel 5 2) := by
  rintro ⟨A, σ, h⟩
  have hmul : A.mat 0 0 * A.inv 0 0 = 1 := by
    have hmul := A.mul_inv 0 0
    change 0 + A.mat 0 0 * A.inv 0 0 = 1 at hmul
    simpa only [Int.zero_add] using hmul
  have habs : (A.mat 0 0).natAbs * (A.inv 0 0).natAbs = 1 := by
    rw [← Int.natAbs_mul, hmul]
    rfl
  have ha : (A.mat 0 0).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
  have hsign : A.mat 0 0 = 1 ∨ A.mat 0 0 = -1 := by omega
  have h' := (h (fun _ => 1) (fun _ => 1)).mp (by rfl)
  change (if σ.sign 0 then (5 - 1) % 5 else 1) =
    2 * ((0 + A.mat 0 0 * (1 : Int)) % 5).toNat % 5 at h'
  rcases hsign with ha' | ha' <;> cases hs : σ.sign 0 <;> rw [ha', hs] at h' <;>
    (revert h'; decide)

private def matTwo (i j : Fin 2) : Int :=
  if i = 0 then (if j = 0 then -12 else 5) else (if j = 0 then 5 else -2)

private def invTwo (i j : Fin 2) : Int :=
  if i = 0 then (if j = 0 then 2 else 5) else (if j = 0 then 5 else 12)

private def glTwo : IntGL 2 :=
  ⟨matTwo, invTwo, by decide, by decide⟩

private def signedId (r : Nat) (s : Bool) : SignedPerm r :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => s⟩

private theorem squareIso (hm : 0 < 5) :
    CompactLieIso hm (directProd11 (diagKernel 5 1) (diagKernel 5 1))
      (directProd11 (diagKernel 5 2) (diagKernel 5 2)) := by
  have htable : ∀ x y : Fin 5,
      let v : Fin 2 → Fin 5 := fun i => if i = 0 then x else y
      2 * (matActMod (by decide) glTwo.mat v 0).val % 5 = x.val ∧
        2 * (matActMod (by decide) glTwo.mat v 1).val % 5 = y.val := by decide
  refine ⟨glTwo, signedId 2 false, ?_⟩
  intro v w
  have hv : (fun i : Fin 2 => if i = 0 then v 0 else v 1) = v := by
    have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    funext i
    rcases hi i with rfl | rfl <;> rfl
  have hmat := htable (v 0) (v 1)
  dsimp only at hmat
  rw [hv] at hmat
  change ((w 0).val = (1 * (v 0).val) % 5 ∧
      (w 1).val = (1 * (v 1).val) % 5) ↔
    ((w 0).val = 2 * (matActMod hm glTwo.mat v 0).val % 5 ∧
      (w 1).val = 2 * (matActMod hm glTwo.mat v 1).val % 5)
  simp only [hmat.1, hmat.2, Nat.one_mul, Nat.mod_eq_of_lt (v 0).isLt,
    Nat.mod_eq_of_lt (v 1).isLt]

private def glOne : IntGL 1 where
  mat := fun _ _ => 1
  inv := fun _ _ => 1
  mul_inv := by decide
  inv_mul := by decide

private theorem smallUnit (m : Nat) (hs : m = 2 ∨ m = 3 ∨ m = 4) :
    ∀ x y : Fin m, (x.val * y.val) % m = 1 → x.val = 1 ∨ x.val = m - 1 := by
  rcases hs with rfl | rfl | rfl <;> decide

private theorem smallIso (m : Nat) (hm : 0 < m) (hs : m = 2 ∨ m = 3 ∨ m = 4)
    (a b : Nat) (hab : (a * b) % m = 1) :
    CompactLieIso hm (diagKernel m 1) (diagKernel m a) := by
  have hprod : ((a % m) * (b % m)) % m = 1 := (Nat.mul_mod a b m).symm.trans hab
  have hunit := smallUnit m hs ⟨a % m, Nat.mod_lt a hm⟩ ⟨b % m, Nat.mod_lt b hm⟩ hprod
  have hact (v : Fin 1 → Fin m) : (matActMod hm glOne.mat v 0).val = (v 0).val := by
    change ((0 + 1 * ((v 0).val : Int)) % (m : Int)).toNat = (v 0).val
    rw [Int.one_mul, Int.zero_add, ← Int.natCast_emod, Nat.mod_eq_of_lt (v 0).isLt]
    rfl
  have hres (x : Nat) : (a * x) % m = ((a % m) * x) % m := by
    simp only [Nat.mod_mul_mod]
  change a % m = 1 ∨ a % m = m - 1 at hunit
  rcases hunit with ha | ha
  · refine ⟨glOne, signedId 1 false, ?_⟩
    intro v w
    change (w 0).val = (1 * (v 0).val) % m ↔
      (w 0).val = (a * (matActMod hm glOne.mat v 0).val) % m
    rw [hact, hres, ha]
  · refine ⟨glOne, signedId 1 true, ?_⟩
    intro v w
    change (w 0).val = (1 * (v 0).val) % m ↔
      (m - (w 0).val) % m = (a * (matActMod hm glOne.mat v 0).val) % m
    rw [hact, hres, ha, Nat.one_mul, Nat.mod_eq_of_lt (v 0).isLt]
    have hv := (v 0).isLt
    have hw := (w 0).isLt
    rcases hs with rfl | rfl | rfl <;> omega

end OMA.S_mo_195019_proof

theorem OMA.solution : type_of% @OMA.S_mo_195019.main := by
  open OMA.S_mo_195019_proof in
  exact ⟨splitCuts, ⟨indecomposable (by decide) (by decide),
    indecomposable (by decide) (by decide), notIso (by decide), squareIso (by decide)⟩,
    smallIso⟩
