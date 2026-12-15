import OMAStatements.S_mo_18338
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Int.ModEq

namespace OMA.S_mo_18338.Proof

private lemma addZero (S : Semiring) (a : S.Carrier) :
    S.str.add a S.str.zero = a := by
  rw [S.str.add_comm, S.str.zero_add]

private lemma cancelInv (G : Grp) (a b : G.Carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private lemma cancelMul (G : Grp) (a b : G.Carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private lemma invOne (G : Grp) : G.inv G.one = G.one :=
  (G.mul_one _).symm.trans (G.inv_mul G.one)

private lemma invProd (G : Grp) (a b x : G.Carrier) :
    G.mul (G.inv (G.mul a b)) x = G.mul (G.inv b) (G.mul (G.inv a) x) := by
  calc
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b)
        (G.mul (G.inv b) (G.mul (G.inv a) x))) := by
      rw [G.mul_assoc a b, cancelMul, cancelMul]
    _ = _ := cancelInv G _ _

private lemma sumZero {α : Type} (S : Semiring) (l : List α) :
    listSum S (l.map (fun _ => S.str.zero)) = S.str.zero := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, listSum, ih, S.str.zero_add]

private lemma sumAdd {α : Type} (S : Semiring) (l : List α) (f g : α → S.Carrier) :
    listSum S (l.map (fun a => S.str.add (f a) (g a))) =
      S.str.add (listSum S (l.map f)) (listSum S (l.map g)) := by
  induction l with
  | nil => exact (S.str.zero_add _).symm
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih]
    rw [S.str.add_assoc, ← S.str.add_assoc (g a), S.str.add_comm (g a) (listSum S (l.map f)),
      S.str.add_assoc (listSum S (l.map f)), ← S.str.add_assoc]

private lemma mulSum {α : Type} (S : Semiring) (l : List α) (c : S.Carrier) (f : α → S.Carrier) :
    S.str.mul c (listSum S (l.map f)) = listSum S (l.map (fun a => S.str.mul c (f a))) := by
  induction l with
  | nil => exact S.str.mul_zero _
  | cons a l ih => simp only [List.map_cons, listSum, S.str.left_distrib, ih]

private lemma sumMul {α : Type} (S : Semiring) (l : List α) (f : α → S.Carrier) (c : S.Carrier) :
    S.str.mul (listSum S (l.map f)) c = listSum S (l.map (fun a => S.str.mul (f a) c)) := by
  induction l with
  | nil => exact S.str.zero_mul _
  | cons a l ih => simp only [List.map_cons, listSum, S.str.right_distrib, ih]

private lemma sumSwap {α β : Type} (S : Semiring) (l : List α) (r : List β)
    (F : α → β → S.Carrier) :
    listSum S (l.map (fun a => listSum S (r.map (fun b => F a b)))) =
      listSum S (r.map (fun b => listSum S (l.map (fun a => F a b)))) := by
  induction l with
  | nil => exact (sumZero S r).symm
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih]
    rw [← sumAdd]

private lemma sumPerm (S : Semiring) {l r : List S.Carrier} (h : l.Perm r) :
    listSum S l = listSum S r := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listSum, ih]
  | swap x y l =>
    simp only [listSum]
    rw [← S.str.add_assoc, S.str.add_comm y x, S.str.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma sumSingle {α : Type} (S : Semiring) (l : List α) (a : α)
    (hnd : l.Nodup) (ha : a ∈ l) (F : α → S.Carrier)
    (hz : ∀ y, y ≠ a → F y = S.str.zero) :
    listSum S (l.map F) = F a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, listSum]
    rcases List.mem_cons.mp ha with h | h
    · subst x
      have he : xs.map F = xs.map (fun _ => S.str.zero) := by
        apply List.map_congr_left
        intro y hy
        exact hz y (fun e => hnd.1 (e ▸ hy))
      rw [he, sumZero, addZero]
    · have hne : x ≠ a := fun e => hnd.1 (e ▸ h)
      rw [hz x hne, S.str.zero_add, ih hnd.2 h]

private lemma translateSum (G : FinGrp) (S : Semiring) (y : G.Carrier)
    (F : G.Carrier → S.Carrier) :
    listSum S (G.elems.map (fun w => F (G.mul y w))) = listSum S (G.elems.map F) := by
  have inj : Function.Injective (G.mul y) :=
    Function.LeftInverse.injective (g := G.mul (G.inv y)) (cancelInv G.toGrp y)
  have hd := List.Nodup.map inj G.nodup_elems
  have hp : (G.elems.map (G.mul y)).Perm G.elems := by
    apply (List.perm_ext_iff_of_nodup hd G.nodup_elems).mpr
    intro x
    exact ⟨fun _ => G.mem_elems x, fun _ =>
      List.mem_map.mpr ⟨_, G.mem_elems _, cancelMul G.toGrp y x⟩⟩
  have h := sumPerm S (hp.map F)
  rw [List.map_map] at h
  exact h

private lemma deltaEq (G : FinGrp) (S : Semiring) : finDelta G S G.one = S.str.one := by
  unfold finDelta
  split
  · rfl
  · contradiction

private lemma deltaNe (G : FinGrp) (S : Semiring) (y : G.Carrier) (h : y ≠ G.one) :
    finDelta G S y = S.str.zero := by
  unfold finDelta
  split
  · contradiction
  · rfl

private def convolution (G : FinGrp) (S : Semiring) : SemiringOn (G.Carrier → S.Carrier) where
  zero := fun _ => S.str.zero
  add := fun f h x => S.str.add (f x) (h x)
  one := finDelta G S
  mul := finConv G S
  add_assoc := fun a b c => funext fun x => S.str.add_assoc (a x) (b x) (c x)
  add_comm := fun a b => funext fun x => S.str.add_comm (a x) (b x)
  zero_add := fun a => funext fun x => S.str.zero_add (a x)
  mul_assoc := fun f g h => funext fun x => by
    simp only [finConv, sumMul, mulSum, S.str.mul_assoc]
    rw [sumSwap]
    congr 1
    apply List.map_congr_left
    intro y _
    rw [← translateSum G S y (fun z =>
      S.str.mul (f y) (S.str.mul (g (G.mul (G.inv y) z)) (h (G.mul (G.inv z) x))))]
    simp only [cancelInv, invProd]
  one_mul := fun h => funext fun x => by
    unfold finConv
    rw [sumSingle S G.elems G.one G.nodup_elems (G.mem_elems G.one)]
    · rw [deltaEq, S.str.one_mul, invOne, G.one_mul]
    · intro y hy
      rw [deltaNe G S y hy, S.str.zero_mul]
  mul_one := fun f => funext fun x => by
    unfold finConv
    rw [sumSingle S G.elems x G.nodup_elems (G.mem_elems x)]
    · rw [G.inv_mul, deltaEq, S.str.mul_one]
    · intro y hy
      have hn : G.mul (G.inv y) x ≠ G.one := by
        intro e
        have h := congrArg (G.mul y) e
        rw [cancelMul, G.mul_one] at h
        exact hy h.symm
      rw [deltaNe G S _ hn, S.str.mul_zero]
  zero_mul := fun h => funext fun x => by simp only [finConv, S.str.zero_mul, sumZero]
  mul_zero := fun f => funext fun x => by simp only [finConv, S.str.mul_zero, sumZero]
  left_distrib := fun a b c => funext fun x => by simp only [finConv, S.str.left_distrib, sumAdd]
  right_distrib := fun a b c => funext fun x => by simp only [finConv, S.str.right_distrib, sumAdd]

private lemma translates (G : Grp) (S : Semiring) (μ : LeftInvMeasure G S)
    (B : G.Carrier → Prop) (k : Nat) (g : Fin k → G.Carrier)
    (hd : ∀ i j : Fin k, i ≠ j → ∀ x,
      ¬ (B (G.mul (G.inv (g i)) x) ∧ B (G.mul (G.inv (g j)) x))) :
    μ.meas (fun x => ∃ i : Fin k, B (G.mul (G.inv (g i)) x)) = nsmul S k (μ.meas B) := by
  induction k with
  | zero =>
    have he : (fun x => ∃ i : Fin 0, B (G.mul (G.inv (g i)) x)) = (fun _ => False) :=
      funext fun _ => propext ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
    rw [he]
    exact μ.meas_empty
  | succ k ih =>
    have he : (fun x => ∃ i : Fin (k + 1), B (G.mul (G.inv (g i)) x)) =
        (fun x => (∃ i : Fin k, B (G.mul (G.inv (g i.castSucc)) x)) ∨
          B (G.mul (G.inv (g (Fin.last k))) x)) :=
      funext fun _ => propext Fin.exists_fin_succ'
    rw [he, μ.meas_union_disj]
    · have h := ih (fun i => g i.castSucc) (fun i j hij =>
        hd i.castSucc j.castSucc (fun e => hij (Fin.castSucc_injective k e)))
      rw [h, μ.meas_left_inv (g (Fin.last k)) B]
      rfl
    · rintro x ⟨⟨i, hi⟩, hl⟩
      exact hd i.castSucc (Fin.last k) (Fin.castSucc_ne_last i) x ⟨hi, hl⟩

private lemma obstruction (G : Grp) (S : Semiring) (μ : LeftInvMeasure G S) (n : Nat)
    (ht : ∀ s : S.Carrier, nsmul S n s = S.str.zero)
    (A B : G.Carrier → Prop) (g : Fin n → G.Carrier)
    (hd : ∀ i j : Fin n, i ≠ j → ∀ x,
      ¬ (B (G.mul (G.inv (g i)) x) ∧ B (G.mul (G.inv (g j)) x)))
    (hc : ∀ x, A x ↔ ∃ i : Fin n, B (G.mul (G.inv (g i)) x)) :
    μ.meas A = S.str.zero := by
  rw [funext (fun x => propext (hc x)), translates G S μ B n g hd, ht]

private lemma torsion (n : Nat) (s : Fin (n + 1)) :
    nsmul (zmodSemiring n) (n + 1) s = (zmodSemiring n).str.zero := by
  have hv (k : Nat) : (nsmul (zmodSemiring n) k s).val = (k * s.val) % (n + 1) := by
    induction k with
    | zero => simp [nsmul, zmodSemiring, zmodSemiringOn]
    | succ k ih =>
      change ((nsmul (zmodSemiring n) k s).val + s.val) % (n + 1) =
        ((k + 1) * s.val) % (n + 1)
      rw [ih, Nat.mod_add_mod, Nat.succ_mul]
  apply Fin.ext
  rw [hv, Nat.mul_mod_right]
  rfl

private lemma integerCase (n : Nat) (μ : LeftInvMeasure intAddGrp (zmodSemiring n)) :
    μ.meas (fun _ => True) = (zmodSemiring n).str.zero := by
  let m : Int := (n : Int) + 1
  let B : Int → Prop := fun y => m ∣ y
  let g : Fin (n + 1) → Int := fun i => i.val
  have residue (i : Fin (n + 1)) (x : Int) :
      B (intAddGrp.mul (intAddGrp.inv (g i)) x) ↔ (i.val : Int) = x % m := by
    change m ∣ -(i.val : Int) + x ↔ _
    rw [Int.add_comm, ← Int.sub_eq_add_neg, ← Int.modEq_iff_dvd]
    change (i.val : Int) % m = x % m ↔ _
    rw [Int.emod_eq_of_lt (by omega) (by unfold m; omega)]
  apply obstruction intAddGrp (zmodSemiring n) μ (n + 1) (torsion n) (fun _ => True) B g
  · rintro i j hij x ⟨hi, hj⟩
    have e := ((residue i x).mp hi).trans ((residue j x).mp hj).symm
    exact hij (Fin.ext (Int.ofNat_inj.mp e))
  · intro x
    change Int at x
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    have hp : 0 < m := by unfold m; omega
    have h₀ := Int.emod_nonneg x (Int.ne_of_gt hp)
    have h₁ := Int.emod_lt_of_pos x hp
    let i : Fin (n + 1) := ⟨(x % m).toNat, by omega⟩
    exact ⟨i, (residue i x).mpr (Int.toNat_of_nonneg h₀)⟩

private lemma asProduct (G : Grp) (X Y : G.Carrier → Prop) :
    boolConv G X Y = minkowskiProd G X Y := by
  funext z
  apply propext
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, _, ha, hb, cancelMul G a z⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, ha, by rwa [cancelInv]⟩

private def tropical : SemiringOn (Option Int) where
  zero := none
  add := tropAdd
  one := some 0
  mul := tropMul
  add_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tropAdd, max_assoc]
  add_comm := fun a b => by
    cases a <;> cases b <;> simp [tropAdd, max_comm]
  zero_add := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tropMul, Int.add_assoc]
  one_mul := fun a => by cases a <;> simp [tropMul]
  mul_one := fun a => by cases a <;> simp [tropMul]
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tropAdd, tropMul]
  right_distrib := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tropAdd, tropMul]

private lemma addMono {a b c d : Option Int} (ha : tropLe a b) (hc : tropLe c d) :
    tropLe (tropAdd a c) (tropAdd b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [tropAdd, tropLe] at ha hc ⊢ <;> omega

private lemma mulMono {a b c d : Option Int} (ha : tropLe a b) (hc : tropLe c d) :
    tropLe (tropMul a c) (tropMul b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [tropMul, tropLe] at ha hc ⊢ <;> omega

private lemma sumMono {α : Type} (l : List α) (u v : α → Option Int)
    (h : ∀ y, tropLe (u y) (v y)) :
    tropLe (listSum ⟨Option Int, tropical⟩ (l.map u))
      (listSum ⟨Option Int, tropical⟩ (l.map v)) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact addMono (h a) ih

end OMA.S_mo_18338.Proof

open OMA.S_mo_18338 OMA.S_mo_18338.Proof

theorem OMA.solution : type_of% @OMA.S_mo_18338.main := by
  refine ⟨fun G S => ⟨convolution G S, rfl, rfl, rfl, rfl⟩,
    ⟨obstruction, integerCase⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro G S a b hab ⟨μ, hm⟩
    have h := μ.meas_union_disj (fun x => x = a) (fun x => x = b)
      (fun _ ⟨ha, hb⟩ => hab (ha.symm.trans hb))
    rw [hm _ ⟨a, Or.inl rfl⟩, hm (fun x => x = a) ⟨a, rfl⟩,
      hm (fun x => x = b) ⟨b, rfl⟩] at h
    refine ⟨h.symm, fun s => ?_⟩
    have e := S.str.right_distrib S.str.one S.str.one s
    rw [← h, S.str.one_mul] at e
    exact e.symm
  · intro G S hi
    let μ : List G.Carrier → S.Carrier
      | [] => S.str.zero
      | _ :: _ => S.str.one
    refine ⟨μ, rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro A B
      cases A with
      | nil => exact (S.str.zero_add (μ B)).symm
      | cons a l =>
        cases B with
        | nil => exact (addZero S S.str.one).symm
        | cons b r => exact hi.symm
    · intro g A
      cases A <;> rfl
  · intro G X Y Z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      rw [asProduct]
    · intro z
      simp only [asProduct]
      constructor
      · rintro ⟨w, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
        exact ⟨a, G.mul b c, ha, ⟨b, c, hb, hc, rfl⟩, (G.mul_assoc a b c).symm⟩
      · rintro ⟨a, w, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
        exact ⟨G.mul a b, c, ⟨a, b, ha, hb, rfl⟩, hc, G.mul_assoc a b c⟩
    · intro z
      rw [asProduct]
      simp [minkowskiProd, G.one_mul]
    · intro z
      rw [asProduct]
      simp [minkowskiProd, G.mul_one]
    · intro z
      exact ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
    · intro I F z
      constructor
      · rintro ⟨y, hy, i, hi⟩
        exact ⟨i, y, hy, hi⟩
      · rintro ⟨i, y, hy, hi⟩
        exact ⟨y, hy, i, hi⟩
  · refine ⟨tropical, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro G f₁ f₂ h₁ h₂ hf hh x
    exact sumMono G.elems _ _ (fun y => mulMono (hf y) (hh (G.mul (G.inv y) x)))
