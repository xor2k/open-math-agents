import OMAStatements.S_mo_166295
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_166295

namespace SphereProof

variable {G : GroupData} {g : Nat} {b : Bool}

private instance (G : GroupData) : DecidableEq G.Carrier := G.decEq

private lemma foldSum {α : Type} (f : α → Int) (l : List α) (a : Int) :
    l.foldl (fun z t => z + f t) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih => simp [ih, add_assoc]

private lemma evSum (x : FreePi2 G g) (r : G.Carrier) (i : Fin g) :
    evalCoord x r i = (x.map fun t => if t.2.1 = r ∧ t.2.2 = i then t.1 else 0).sum := by
  have step (a : Int) (t : Int × G.Carrier × Fin g) :
      (if t.2.1 = r ∧ t.2.2 = i then a + t.1 else a) =
      a + (if t.2.1 = r ∧ t.2.2 = i then t.1 else 0) := by split <;> simp
  simp only [evalCoord, step, foldSum, zero_add]

private lemma augSum (x : FreePi2 G g) :
    totalAug x = (x.map Prod.fst).sum := by
  simp only [totalAug, foldSum, zero_add]

private lemma evCons (t : Int × G.Carrier × Fin g) (x : FreePi2 G g)
    (r : G.Carrier) (i : Fin g) :
    evalCoord (t :: x) r i =
    (if t.2.1 = r ∧ t.2.2 = i then t.1 else 0) + evalCoord x r i := by
  simp [evSum]

private lemma evNil (r : G.Carrier) (i : Fin g) :
    evalCoord ([] : FreePi2 G g) r i = 0 := rfl

private lemma evAdd (x y : FreePi2 G g) (r : G.Carrier) (i : Fin g) :
    evalCoord (x ++ y) r i = evalCoord x r i + evalCoord y r i := by
  simp [evSum]

private lemma evNeg (x : FreePi2 G g) (r : G.Carrier) (i : Fin g) :
    evalCoord (freeNeg x) r i = -evalCoord x r i := by
  induction x with
  | nil => simp [freeNeg, evNil]
  | cons t x ih =>
    change evalCoord ((-t.1, t.2.1, t.2.2) :: freeNeg x) r i = _
    simp only [evCons, ih]
    split <;> omega

private lemma evSub (x y : FreePi2 G g) (r : G.Carrier) (i : Fin g) :
    evalCoord (freeSub x y) r i = evalCoord x r i - evalCoord y r i := by
  rw [freeSub, evAdd, evNeg, sub_eq_add_neg]

private lemma augCons (t : Int × G.Carrier × Fin g) (x : FreePi2 G g) :
    totalAug (t :: x) = t.1 + totalAug x := by simp [augSum]

private lemma augNil : totalAug ([] : FreePi2 G g) = 0 := rfl

private lemma augAdd (x y : FreePi2 G g) :
    totalAug (x ++ y) = totalAug x + totalAug y := by simp [augSum]

private lemma augNeg (x : FreePi2 G g) : totalAug (freeNeg x) = -totalAug x := by
  induction x with
  | nil => simp [freeNeg, augNil]
  | cons t x ih =>
    change totalAug ((-t.1, t.2.1, t.2.2) :: freeNeg x) = _
    rw [augCons, ih, augCons]
    omega

private lemma augSub (x y : FreePi2 G g) :
    totalAug (freeSub x y) = totalAug x - totalAug y := by
  rw [freeSub, augAdd, augNeg, sub_eq_add_neg]

private lemma mulIff (a r t : G.Carrier) :
    G.mul a r = t ↔ a = G.mul t (G.inv r) := by
  have inv : G.mul r (G.inv r) = G.one := by
    calc
      _ = G.mul G.one (G.mul r (G.inv r)) := (G.one_mul _).symm
      _ = G.mul (G.inv (G.inv r)) (G.mul (G.inv r) (G.mul r (G.inv r))) := by
        rw [← G.mul_assoc (G.inv (G.inv r)), G.mul_left_inv]
      _ = G.one := by rw [← G.mul_assoc (G.inv r), G.mul_left_inv, G.one_mul, G.mul_left_inv]
  constructor
  · intro h
    rw [← h, G.mul_assoc, inv, G.mul_one]
  · intro h
    rw [h, G.mul_assoc, G.mul_left_inv, G.mul_one]

private lemma autIff (φ : GroupAut G) (a t : G.Carrier) :
    φ.toFun a = t ↔ a = φ.invFun t := by
  constructor
  · intro h
    rw [← h, φ.left_inv]
  · intro h
    rw [h, φ.right_inv]

private lemma permIff (σ : FinPerm g) (i k : Fin g) :
    σ.toFun i = k ↔ i = σ.invFun k := by
  constructor
  · intro h
    rw [← h, σ.left_inv]
  · intro h
    rw [h, σ.right_inv]

private def asPerm (e : Equiv.Perm (Fin g)) : FinPerm g :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

private def identityAut (G : GroupData) : GroupAut G :=
  ⟨id, id, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private lemma evPerm (σ : FinPerm g) (φ : GroupAut G) (x : FreePi2 G g)
    (t : G.Carrier) (k : Fin g) :
    evalCoord (permAct σ φ x) t k = evalCoord x (φ.invFun t) (σ.invFun k) := by
  simp [evSum, permAct, Function.comp_def, autIff, permIff]

private lemma revEq (φ : GroupAut G) (x : FreePi2 G g) :
    orientRevAct φ x = freeNeg (summandAct φ x) := by
  simp [orientRevAct, freeNeg, summandAct, Function.comp_def]

private lemma evSlideOther (i j : Fin g) (r : G.Carrier) (φ : GroupAut G)
    (x : FreePi2 G g) (t : G.Carrier) (k : Fin g) (hk : k ≠ i) :
    evalCoord (slideAct i j r φ x) t k = evalCoord x (φ.invFun t) k := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    unfold slideAct at *
    rw [List.flatMap_cons, evAdd, ih, evCons]
    split <;> rename_i ha
    · simp [evCons, evNil, ha, Ne.symm hk]
    · split
      · rename_i hj
        simp [evCons, evNil, hj, Ne.symm hk, autIff]
      · simp [evCons, evNil, autIff]

private lemma evSlide (i j : Fin g) (h : i ≠ j) (r : G.Carrier) (φ : GroupAut G)
    (x : FreePi2 G g) (t : G.Carrier) :
    evalCoord (slideAct i j r φ x) t i =
      evalCoord x (φ.invFun (G.mul t (G.inv r))) i + evalCoord x (φ.invFun t) j -
      evalCoord x (φ.invFun (G.mul t (G.inv r))) j := by
  induction x with
  | nil => simp [slideAct, evNil]
  | cons a x ih =>
    unfold slideAct at *
    rw [List.flatMap_cons, evAdd, ih]
    split
    · rename_i hi
      simp [evCons, evNil, hi, h, mulIff, autIff]
      omega
    · rename_i hi
      split
      · rename_i hj
        simp [evCons, evNil, hj, Ne.symm h, mulIff, autIff]
        split_ifs <;> omega
      · rename_i hj
        simp [evCons, evNil, hi, hj]

private lemma slidePreserves {x y : FreePi2 G g} (h : Pi2Eq x y)
    (i j : Fin g) (hij : i ≠ j) (r : G.Carrier) (φ : GroupAut G) :
    Pi2Eq (slideAct i j r φ x) (slideAct i j r φ y) := by
  intro t k l
  have aux (u : Fin g) :
      evalCoord (slideAct i j r φ x) t u - evalCoord (slideAct i j r φ y) t u =
      evalCoord x (φ.invFun t) j - evalCoord y (φ.invFun t) j := by
    by_cases hu : u = i
    · subst u
      rw [evSlide i j hij, evSlide i j hij]
      have := h (φ.invFun (G.mul t (G.inv r))) i j
      omega
    · rw [evSlideOther i j r φ x t u hu, evSlideOther i j r φ y t u hu]
      exact h _ _ _
  exact (aux k).trans (aux l).symm

private lemma augPerm (σ : FinPerm g) (φ : GroupAut G) (x : FreePi2 G g) :
    totalAug (permAct σ φ x) = totalAug x := by
  simp [augSum, permAct, Function.comp_def]

private lemma augSummand (φ : GroupAut G) (x : FreePi2 G g) :
    totalAug (summandAct φ x) = totalAug x :=
  augPerm (asPerm (Equiv.refl _)) φ x

private lemma augSlide (i j : Fin g) (r : G.Carrier) (φ : GroupAut G) (x : FreePi2 G g) :
    totalAug (slideAct i j r φ x) = totalAug x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    unfold slideAct at *
    rw [List.flatMap_cons, augAdd, ih, augCons]
    split_ifs <;> simp [augCons, augNil]

private lemma augCoords (x : FreePi2 G g) (s : Finset G.Carrier)
    (hs : ∀ a ∈ x, a.2.1 ∈ s) :
    totalAug x = ∑ r ∈ s, ∑ i : Fin g, evalCoord x r i := by
  induction x with
  | nil => simp [evNil, augNil]
  | cons a x ih =>
    have ha := hs a (by simp)
    rw [augCons, ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))]
    simp only [evCons, Finset.sum_add_distrib]
    congr 1
    simp [ite_and, ha]

private lemma piDvd (s0 : Fin g) {x y : FreePi2 G g} (h : Pi2Eq x y) :
    (g : Int) ∣ totalAug x - totalAug y := by
  let s := ((x ++ y).map fun a => a.2.1).toFinset
  have hx : ∀ a ∈ x, a.2.1 ∈ s := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, List.mem_append_left _ ha, rfl⟩)
  have hy : ∀ a ∈ y, a.2.1 ∈ s := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, List.mem_append_right _ ha, rfl⟩)
  rw [augCoords x s hx, augCoords y s hy, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro r _
  rw [← Finset.sum_sub_distrib]
  have hc := fun i => h r i s0
  calc
    (g : Int) ∣ (g : Int) * (evalCoord x r s0 - evalCoord y r s0) := dvd_mul_right _ _
    _ = ∑ i : Fin g, (evalCoord x r i - evalCoord y r i) := by
      conv_rhs => arg 2; ext i; rw [hc i]
      simp [mul_sub]

private lemma necessary (s0 : Fin g) (d : Int) (hg : d ∣ (g : Int))
    (hr : b = true → d ∣ 2) {x : FreePi2 G g} (h : InCoinvSubgroup G g b x) :
    d ∣ totalAug x := by
  induction h with
  | of_pi2_zero x hx => simpa [augNil] using dvd_trans hg (piDvd s0 hx)
  | of_pi2_eq hxy _ ih =>
    simpa using dvd_sub ih (dvd_trans hg (piDvd s0 hxy))
  | of_perm σ φ a => simp [augSub, augPerm]
  | of_slide i j _ r φ a => simp [augSub, augSlide]
  | of_summand φ a => simp [augSub, augSummand]
  | of_orientRev hb φ a =>
    rw [augSub, revEq, augNeg, augSummand, sub_neg_eq_add, ← two_mul]
    exact dvd_mul_of_dvd_left (hr hb) _
  | add _ _ h₁ h₂ =>
    rw [augAdd]
    exact dvd_add h₁ h₂
  | neg _ ih => simpa [augNeg] using ih

open InCoinvSubgroup

private lemma repack {x y : FreePi2 G g} (hx : InCoinvSubgroup G g b x)
    (h : ∀ r i, evalCoord x r i = evalCoord y r i) : InCoinvSubgroup G g b y := by
  apply of_pi2_eq _ hx
  intro r i j
  rw [h r i, h r j, sub_self, sub_self]

private lemma single (hg : 2 ≤ g) (s : Fin g) (c : Int) (r : G.Carrier) (i : Fin g) :
    CoinvEq G g b [(c, r, i)] (sphereGen G c s) := by
  obtain ⟨j, hij⟩ : ∃ j : Fin g, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, hg⟩, fun he => by have : i.val = 1 := congrArg Fin.val he; omega⟩
    · exact ⟨⟨0, by omega⟩, fun he => h (congrArg Fin.val he)⟩
  have hs := of_slide (allowRev := b) i j hij r (identityAut G) (sphereGen G c i)
  have hp := of_perm (allowRev := b) (asPerm (Equiv.swap i s)) (identityAut G) (sphereGen G c i)
  have es : slideAct i j r (identityAut G) (sphereGen G c i) = [(c, r, i)] := by
    simp [slideAct, sphereGen, identityAut, G.one_mul]
  have ep : permAct (asPerm (Equiv.swap i s)) (identityAut G) (sphereGen G c i) =
      sphereGen G c s := by
    simp [permAct, sphereGen, asPerm, identityAut]
  rw [es] at hs
  rw [ep] at hp
  apply repack (add (neg hs) hp)
  intro t k
  simp only [evAdd, evNeg, evSub]
  omega

private lemma reduceToSphere (hg : 2 ≤ g) (s : Fin g) (x : FreePi2 G g) :
    CoinvEq G g b x (sphereGen G (totalAug x) s) := by
  unfold CoinvEq
  induction x with
  | nil =>
    apply of_pi2_zero
    intro r i j
    simp [evSub, sphereGen, evCons, evNil, augNil]
  | cons a x ih =>
    have h : CoinvEq G g b [a] (sphereGen G a.1 s) := single hg s a.1 a.2.1 a.2.2
    apply repack (add h ih)
    intro r i
    simp only [evAdd, evSub, augCons, sphereGen, evCons, evNil, add_zero]
    split_ifs <;> omega

private lemma transfer (hg : 2 ≤ g) (s : Fin g) {x y : FreePi2 G g}
    (hy : InCoinvSubgroup G g b y) (h : totalAug x = totalAug y) :
    InCoinvSubgroup G g b x := by
  have hx := reduceToSphere (b := b) hg s x
  rw [h] at hx
  apply repack (add (add hx (neg (reduceToSphere hg s y))) hy)
  intro r i
  simp only [evAdd, evSub, evNeg]
  omega

private lemma gRelation (G : GroupData) (g : Nat) (b : Bool) (m : Int) :
    ∃ x : FreePi2 G g, InCoinvSubgroup G g b x ∧ totalAug x = (g : Int) * m := by
  refine ⟨List.ofFn (fun i : Fin g => (m, G.one, i)), of_pi2_zero _ ?_, ?_⟩
  · intro r i j
    by_cases h : G.one = r <;>
      simp [evSum, List.map_ofFn, Function.comp_def, Fin.sum_ofFn, h]
  · simp [augSum, List.map_ofFn, Function.comp_def]

private lemma twoRelation (G : GroupData) (s : Fin g) (n : Int) :
    ∃ x : FreePi2 G g, InCoinvSubgroup G g true x ∧ totalAug x = 2 * n := by
  refine ⟨_, of_orientRev rfl (identityAut G) (sphereGen G n s), ?_⟩
  rw [augSub, revEq, augNeg, augSummand, sub_neg_eq_add, ← two_mul]
  simp [sphereGen, augCons, augNil]

private lemma chiral (hg : 2 ≤ g) (x : FreePi2 G g) :
    InCoinvSubgroup G g false x ↔ (g : Int) ∣ totalAug x := by
  let s : Fin g := ⟨0, by omega⟩
  refine ⟨necessary s _ (dvd_refl _) (by simp), ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨y, hy, he⟩ := gRelation G g false m
  exact transfer hg s hy (hm.trans he.symm)

private lemma full (hg : 2 ≤ g) (x : FreePi2 G g) :
    InCoinvSubgroup G g true x ↔ (Nat.gcd g 2 : Int) ∣ totalAug x := by
  let s : Fin g := ⟨0, by omega⟩
  refine ⟨necessary s _ (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left g 2))
    (fun _ => Int.ofNat_dvd.mpr (Nat.gcd_dvd_right g 2)), ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨y, hy, ey⟩ := gRelation G g true (Nat.gcdA g 2 * m)
  obtain ⟨z, hz, ez⟩ := twoRelation G s (Nat.gcdB g 2 * m)
  apply transfer hg s (add hy hz)
  rw [augAdd, ey, ez, hm, Nat.gcd_eq_gcd_ab, add_mul, mul_assoc, mul_assoc]
  rfl

private lemma orderChiral (hg : 2 ≤ g) (s : Fin g) (k : Int) :
    CoinvEq G g false (sphereGen G k s) [] ↔ (g : Int) ∣ k := by
  rw [CoinvEq, chiral hg, augSub, augNil, sub_zero]
  simp [sphereGen, augCons, augNil]

private lemma orderFull (hg : 2 ≤ g) (s : Fin g) (k : Int) :
    CoinvEq G g true (sphereGen G k s) [] ↔ (Nat.gcd g 2 : Int) ∣ k := by
  rw [CoinvEq, full hg, augSub, augNil, sub_zero]
  simp [sphereGen, augCons, augNil]

private lemma evSummand (φ : GroupAut G) (x : FreePi2 G g) (r : G.Carrier) (i : Fin g) :
    evalCoord (summandAct φ x) r i = evalCoord x (φ.invFun r) i :=
  evPerm (asPerm (Equiv.refl _)) φ x r i

end SphereProof

open SphereProof

theorem OMA.solution : type_of% @OMA.S_mo_166295.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G g x y h
    refine ⟨?_, slidePreserves h, ?_, ?_⟩
    · intro σ φ r i j
      simp only [evPerm]
      exact h _ _ _
    · intro φ r i j
      simp only [evSummand]
      exact h _ _ _
    · intro φ r i j
      simp only [revEq, evNeg, evSummand]
      have := h (φ.invFun r) i j
      omega
  · intro G g hg s
    exact ⟨chiral hg, reduceToSphere hg s, orderChiral hg s⟩
  · intro G g hg s
    refine ⟨full hg, ?_, ?_⟩
    · intro he k
      rw [orderFull hg, Nat.gcd_comm, Nat.gcd_rec, he]
      rfl
    · intro ho x
      rw [full hg, Nat.gcd_comm, Nat.gcd_rec, ho]
      exact one_dvd _
  · simp only [orderChiral (g := 3) (by decide), orderFull (g := 3) (by decide),
      orderChiral (g := 4) (by decide), orderFull (g := 4) (by decide)]
    decide
