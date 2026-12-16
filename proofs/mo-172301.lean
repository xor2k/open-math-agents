import OMAStatements.S_mo_172301
import Mathlib

open OMA.S_mo_172301

namespace CobarProof

local instance (A : AbGrp) : Zero A.carrier := ⟨A.zero⟩
local instance (A : AbGrp) : Add A.carrier := ⟨A.add⟩
local instance (A : AbGrp) : Neg A.carrier := ⟨A.neg⟩

local instance (A : AbGrp) : AddCommGroup A.carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)

lemma pi_iota (n : N.carrier) : S.pi (S.iota n) = Q.one :=
  (S.exact_ker _).2 ⟨n, rfl⟩

section
variable [d : DecidableEq G.carrier] [e : DecidableEq Q.carrier]

lemma consCoeff {α : Type} [a : DecidableEq α] (g x : α) (c : ℤ)
    (xs : List (α × ℤ)) :
    coeff a ((g,c) :: xs) x = (if g = x then c else 0) + coeff a xs x := by
  rw [coeff]
  cases h : a g x with
  | isTrue t => simp [t]
  | isFalse t => simp [t]

lemma pushSum (xs : List (G.carrier × ℤ)) (K : Finset G.carrier)
    (h : ∀ a ∈ xs, a.1 ∈ K) (q : Q.carrier) :
    coeff e (piPush S xs) q = ∑ x ∈ K, if S.pi x = q then coeff d xs x else 0 := by
  induction xs with
  | nil => simp [piPush, coeff]
  | cons a xs ih =>
    obtain ⟨g,c⟩ := a
    have hg : g ∈ K := h (g,c) (by simp)
    change coeff e ((S.pi g,c) :: piPush S xs) q = _
    rw [consCoeff, ih (fun a ha => h a (by simp [ha]))]
    have aux (x : G.carrier) :
        (if S.pi x = q then coeff d ((g,c)::xs) x else 0) =
        (if g = x then (if S.pi g = q then c else 0) else 0) +
        (if S.pi x = q then coeff d xs x else 0) := by
      by_cases t : g = x
      · subst x
        by_cases b : S.pi g = q <;> simp [consCoeff, b]
      · simp [consCoeff, t]
    simp only [aux, Finset.sum_add_distrib, Finset.sum_ite_eq, hg, if_true]

lemma ker (xs : List (G.carrier × ℤ)) :
    (∀ q, coeff e (piPush S xs) q = 0) ↔ InHBPlus S d xs := by
  constructor
  · intro h
    let T := fun a : G.carrier × ℤ => (S.sec (S.pi a.1), (S.kernSplit a.1).val, a.2)
    refine ⟨xs.map T, fun x => ?_⟩
    suffices coeff d (hbPlusElem S (xs.map T)) x =
        coeff d xs x - (if S.sec (S.pi x) = x then coeff e (piPush S xs) (S.pi x) else 0) by
      simp [this, h]
    clear h
    induction xs with
    | nil => simp [hbPlusElem, coeff, piPush]
    | cons a xs ih =>
      obtain ⟨g,c⟩ := a
      have eq : S.sec (S.pi g) = x ↔ S.pi g = S.pi x ∧ S.sec (S.pi x) = x := by
        constructor
        · intro u
          have b := congrArg S.pi u
          rw [S.pi_sec] at b
          exact ⟨b, b ▸ u⟩
        · rintro ⟨u,v⟩
          rw [u,v]
      change coeff d ((G.mul (S.sec (S.pi g)) (S.iota (S.kernSplit g).val), c) ::
          (S.sec (S.pi g), -c) :: hbPlusElem S (xs.map T)) x =
        coeff d ((g,c)::xs) x - (if S.sec (S.pi x) = x then
          coeff e ((S.pi g,c)::piPush S xs) (S.pi x) else 0)
      rw [(S.kernSplit g).property, consCoeff, consCoeff, ih, consCoeff, consCoeff]
      split_ifs <;> first | omega | grind
  · rintro ⟨ts, ht⟩ q
    let K := (xs.map Prod.fst ++ (hbPlusElem S ts).map Prod.fst).toFinset
    rw [pushSum S xs K (fun a ha => by simp [K]; exact Or.inl ⟨a.2,ha⟩)]
    simp_rw [ht]
    rw [← pushSum S _ K (fun a ha => by simp [K]; exact Or.inr ⟨a.2,ha⟩)]
    clear ht K
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨g,n,c⟩ := t
      change coeff e ((S.pi (G.mul g (S.iota n)),c)::(S.pi g,-c)::piPush S (hbPlusElem S ts)) q = 0
      rw [consCoeff, consCoeff, S.pi_mul, pi_iota, Q.mul_one, ih]
      split <;> omega

lemma primitive (xs : List (G.carrier × ℤ)) :
    IsCotensorPrimitive S d e xs ↔ ∀ g, coeff d xs g ≠ 0 → ∃ n, S.iota n = g := by
  constructor
  · intro h g hg
    apply (S.exact_ker g).mp
    specialize h g Q.one
    split at h <;> split at h <;> grind
  · intro h g q
    have u : coeff d xs g ≠ 0 → S.pi g = Q.one := fun b => (S.exact_ker g).mpr (h g b)
    split <;> split <;> grind

end

section
variable (A : AbGrp)

lemma sum_eq (m : ℕ) (f : Fin m → A.carrier) :
    finSum A m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]; rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, finSum, ih]
    rfl

lemma signs {i j k l : ℕ} (x : A.carrier) (h : (i+j)%2 ≠ (k+l)%2) :
    signAct A i (signAct A j x) = -signAct A k (signAct A l x) := by
  change signAct A i (signAct A j x) = A.neg _
  have hn : ∀ a, A.neg (A.neg a) = a := fun a => neg_neg a
  unfold signAct
  split_ifs <;> first | rfl | (simp only [hn]; done) | omega

def grid {m n : ℕ} (f : Fin m → Fin n → A.carrier) :=
  ∑ i, ∑ j, f i j

lemma twice {m n : ℕ} (f : Fin m → Fin n → A.carrier) :
    altSum A m (fun i => altSum A n (f i)) =
    grid A (fun i j => signAct A i.val (signAct A j.val (f i j))) := by
  simp only [altSum, sum_eq, grid]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val % 2 = 0
  · simp only [signAct, h, if_true]
  · simp only [signAct, h, if_false]
    exact (Finset.sum_neg_distrib _).symm

lemma peel {m n : ℕ} (f : Fin (m+1) → Fin (n+1) → A.carrier) :
    grid A f = grid A (fun (i : Fin m) (j : Fin n) => f i.castSucc j.castSucc) +
      (∑ i : Fin m, f i.castSucc (Fin.last n)) + ∑ j, f (Fin.last m) j := by
  unfold grid
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc (n := n), Finset.sum_add_distrib]

end
section
variable (A : AbGrp)

lemma square (m : ℕ) (u : Fin (m+1) → Fin m → A.carrier)
    (h : ∀ i j : Fin m, i.val ≤ j.val → u i.castSucc j = -u j.succ i) :
    grid A u = 0 := by
  induction m with
  | zero => simp [grid]
  | succ m ih =>
    rw [peel, ih _ (fun i j e => h i.castSucc j.castSucc e)]
    have hc : ∀ i : Fin (m+1), u i.castSucc (Fin.last m) = -u (Fin.last (m+1)) i :=
      fun i => h i (Fin.last m) (Nat.le_of_lt_succ i.isLt)
    simp only [hc, Finset.sum_neg_distrib, zero_add, neg_add_cancel]

lemma prism (m : ℕ) (u : Fin (m+1) → Fin (m+2) → A.carrier)
    (v : Fin (m+1) → Fin m → A.carrier)
    (diag : ∀ j : Fin m, u j.succ j.succ.castSucc = -u j.castSucc j.succ.castSucc)
    (lo : ∀ (i : Fin (m+1)) (j : Fin m), i.val ≤ j.val → u j.succ i.castSucc = -v i j)
    (hi : ∀ (i : Fin (m+1)) (j : Fin m), j.val < i.val → u j.castSucc i.succ = -v i j) :
    grid A u + grid A v = u 0 0 + u (Fin.last m) (Fin.last (m+1)) := by
  induction m with
  | zero =>
    simp [grid, Fin.sum_univ_succ, Fin.last]
  | succ m ih =>
    rw [peel A u, peel A v]
    have h := ih (fun i j => u i.castSucc j.castSucc) (fun i j => v i.castSucc j.castSucc)
      (fun j => diag j.castSucc) (fun i j => lo i.castSucc j.castSucc)
      (fun i j => hi i.castSucc j.castSucc)
    have hc : ∀ i : Fin (m+1), u i.castSucc (Fin.last (m+2)) = -v (Fin.last (m+1)) i :=
      fun i => hi (Fin.last (m+1)) i i.isLt
    have hr : ∀ i : Fin (m+1), u (Fin.last (m+1)) i.castSucc.castSucc =
        -v i.castSucc (Fin.last m) :=
      fun i => lo i.castSucc (Fin.last m) (Nat.le_of_lt_succ i.isLt)
    have hd : u (Fin.last (m+1)) (Fin.last (m+1)).castSucc =
        -u (Fin.last m).castSucc (Fin.last (m+1)).castSucc := diag (Fin.last m)
    rw [Fin.sum_univ_castSucc (fun j => u (Fin.last (m+1)) j),
        Fin.sum_univ_castSucc (fun j : Fin (m+2) => u (Fin.last (m+1)) j.castSucc)]
    simp only [hc, hr, hd, Finset.sum_neg_distrib]
    change grid A _ + grid A _ = u 0 0 + u (Fin.last m).castSucc (Fin.last (m+1)).castSucc at h
    rw [eq_sub_of_add_eq h]
    abel

end
lemma chainExt {n : ℕ} {f g : CobarChain N M n} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g
  congr 1
  exact funext h

lemma dd (n : ℕ) (f : CobarChain N M n) :
    cobarDiff N M (n+1) (cobarDiff N M n f) = cobarZero N M (n+2) := by
  apply chainExt
  intro x
  change altSum M.ab (n+3) (fun i => altSum M.ab (n+2) (fun j =>
    f.toFun (fun k => x (faceMap i (faceMap j k))))) = 0
  rw [twice]
  apply square
  intro i j h
  have e : (fun k => x (faceMap i.castSucc (faceMap j k))) =
      fun k => x (faceMap j.succ (faceMap i k)) := by
    funext k
    apply congrArg x
    apply Fin.ext
    unfold faceMap
    simp only [Fin.val_castSucc, Fin.val_succ]
    repeat' split
    all_goals dsimp only at * <;> omega
  rw [e]
  apply signs
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

def step {X : Type} (p : X → X) {m : ℕ} (x : Fin m → X) (j : Fin m)
    (k : Fin (m+1)) : X :=
  if h : k.val ≤ j.val then x ⟨k.val, by omega⟩ else p (x ⟨k.val-1, by omega⟩)

set_option maxHeartbeats 1000000 in
lemma prismId {X : Type} (A : AbGrp) (p : X → X) (m : ℕ)
    (x : Fin (m+1) → X) (f : (Fin (m+1) → X) → A.carrier) :
    A.add (altSum A (m+1) (fun j => altSum A (m+2) (fun i =>
        f (fun k => step p x j (faceMap i k)))))
      (altSum A (m+1) (fun i => altSum A m (fun j =>
        f (step p (fun r => x (faceMap i r)) j)))) =
      A.add (f (fun k => p (x k))) (A.neg (f x)) := by
  rw [twice, twice]
  have z : (fun k => step p x 0 (faceMap 0 k)) = fun k => p (x k) := by
    funext k
    simp [step, faceMap]
  have t : (fun k => step p x (Fin.last m) (faceMap (Fin.last (m+1)) k)) = x := by
    funext k
    simp [step, faceMap, k.isLt, Nat.le_of_lt_succ k.isLt]
  change grid A _ + grid A _ = _
  rw [prism]
  · rw [z, t]
    have last : ∀ a, signAct A m (signAct A (m+1) a) = -signAct A 0 (signAct A 0 a) :=
      fun a => signs A a (by omega)
    rw [Fin.val_last, Fin.val_last, last]
    rfl
  · intro j
    have e : (fun k => step p x j.succ (faceMap j.succ.castSucc k)) =
        fun k => step p x j.castSucc (faceMap j.succ.castSucc k) := by
      funext k
      unfold step faceMap
      simp only [Fin.val_castSucc, Fin.val_succ]
      repeat' split
      all_goals first | rfl | grind only [Fin.val_mk, Fin.ext_iff]
    rw [e]
    apply signs
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  · intro i j h
    have e : (fun k => step p x j.succ (faceMap i.castSucc k)) =
        step p (fun r => x (faceMap i r)) j := by
      funext k
      unfold step faceMap
      simp only [Fin.val_castSucc, Fin.val_succ]
      repeat' split
      all_goals first | rfl | grind only [Fin.val_mk, Fin.ext_iff]
    rw [e]
    apply signs
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  · intro i j h
    have e : (fun k => step p x j.castSucc (faceMap i.succ k)) =
        step p (fun r => x (faceMap i r)) j := by
      funext k
      unfold step faceMap
      simp only [Fin.val_castSucc, Fin.val_succ]
      repeat' split
      all_goals first | rfl | grind only [Fin.val_mk, Fin.ext_iff]
    rw [e]
    apply signs
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

lemma invInv (a : G.carrier) : G.inv (G.inv a) = a := by
  calc
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.mul_left_inv, G.mul_one]
    _ = a := by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

lemma invMul (a b : G.carrier) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc b, G.mul_right_inv, G.one_mul, G.mul_right_inv]
  calc
    _ = G.mul (G.inv (G.mul a b)) G.one := (G.mul_one _).symm
    _ = _ := by rw [← h, ← G.mul_assoc, G.mul_left_inv, G.one_mul]

lemma kernelLift (g : G.carrier) : ∃ n, S.iota n = G.mul g (G.inv (S.sec (S.pi g))) := by
  apply (S.exact_ker _).mp
  rw [S.pi_mul, S.pi_inv, S.pi_sec, Q.mul_right_inv]

noncomputable def r (g : G.carrier) := (kernelLift S g).choose

lemma incR (g : G.carrier) : S.iota (r S g) = G.mul g (G.inv (S.sec (S.pi g))) :=
  (kernelLift S g).choose_spec

lemma rInc (a : N.carrier) : r S (S.iota a) = a := by
  apply S.iota_inj
  have h := G.mul_left_inv G.one
  rw [G.mul_one] at h
  rw [incR, pi_iota, S.sec_one, h, G.mul_one]

lemma rMul (a : N.carrier) (g : G.carrier) :
    r S (G.mul (S.iota a) g) = N.mul a (r S g) := by
  apply S.iota_inj
  rw [incR, S.pi_mul, pi_iota, Q.one_mul, S.iota_mul, incR, G.mul_assoc]

lemma coExt {u v : CoindElem S M} (h : ∀ g, u.toFun g = v.toFun g) : u = v := by
  cases u; cases v
  congr 1
  exact funext h

variable {S M} {n : ℕ}

def ev (f : CobarChain G (coindMod S M) n) (x : Fin (n+1) → G.carrier) :=
  (f.toFun x).toFun G.one

lemma evEq (f : CobarChain G (coindMod S M) n) (a : N.carrier) (x : Fin (n+1) → G.carrier) :
    ev f (fun i => G.mul (S.iota a) (x i)) = M.smul a (ev f x) := by
  unfold ev
  rw [f.equiv]
  change (f.toFun x).toFun (G.mul (G.inv (S.iota a)) G.one) = _
  rw [G.mul_one, ← G.one_mul (G.inv _), ← S.iota_inv, (f.toFun x).equiv, invInv]

lemma evExt {f g : CobarChain G (coindMod S M) n} (h : ∀ x, ev f x = ev g x) :
    f = g := by
  apply chainExt
  intro x
  apply coExt
  intro a
  specialize h (fun i => G.mul (G.inv a) (x i))
  unfold ev at h
  rw [f.equiv, g.equiv] at h
  change (f.toFun x).toFun (G.mul (G.inv (G.inv a)) G.one) =
    (g.toFun x).toFun (G.mul (G.inv (G.inv a)) G.one) at h
  rwa [invInv, G.mul_one] at h

variable (S M)

def liftC (F : (Fin (n+1) → G.carrier) → M.ab.carrier)
    (h : ∀ a x, F (fun i => G.mul (S.iota a) (x i)) = M.smul a (F x)) :
    CobarChain G (coindMod S M) n where
  toFun x := ⟨fun g => F (fun i => G.mul (G.inv g) (x i)), by
    intro g a
    rw [← h]
    apply congrArg F
    funext i
    rw [invMul, S.iota_inv, G.mul_assoc]⟩
  equiv g x := by
    apply coExt
    intro a
    change F (fun i => G.mul (G.inv a) (G.mul g (x i))) =
      F (fun i => G.mul (G.inv (G.mul (G.inv g) a)) (x i))
    apply congrArg F
    funext i
    rw [invMul, invInv, G.mul_assoc]

lemma evLift (F : (Fin (n+1) → G.carrier) → M.ab.carrier) (h) (x) :
    ev (liftC S M F h) x = F x := by
  change F (fun i => G.mul (G.inv G.one) (x i)) = _
  have u := G.mul_left_inv G.one
  rw [G.mul_one] at u
  simp only [u, G.one_mul]

def phi (n : ℕ) (f : CobarChain G (coindMod S M) n) : CobarChain N M n where
  toFun x := ev f (fun i => S.iota (x i))
  equiv a x := by simp only [S.iota_mul, evEq]

noncomputable def psi (n : ℕ) (f : CobarChain N M n) : CobarChain G (coindMod S M) n :=
  liftC S M (fun x => f.toFun (fun i => r S (x i))) (by
    intro a x
    simp only [rMul, f.equiv])

lemma mapAlt {A B : AbGrp} (u : A.carrier → B.carrier) (h0 : u A.zero = B.zero)
    (ha : ∀ x y, u (A.add x y) = B.add (u x) (u y)) (hn : ∀ x, u (A.neg x) = B.neg (u x))
    (m : ℕ) (F : Fin m → A.carrier) :
    u (altSum A m F) = altSum B m (fun i => u (F i)) := by
  have aux (k : ℕ) (f : Fin k → A.carrier) :
      u (finSum A k f) = finSum B k (fun i => u (f i)) := by
    induction k with
    | zero => exact h0
    | succ k ih => rw [finSum, finSum, ha, ih]
  unfold altSum
  rw [aux]
  apply congrArg (finSum B m)
  funext i
  unfold signAct
  split <;> first | rfl | apply hn

lemma evDiff (f : CobarChain G (coindMod S M) n) (x) :
    ev (cobarDiff G (coindMod S M) n f) x =
      altSum M.ab (n+2) (fun i => ev f (fun k => x (faceMap i k))) :=
  mapAlt (A := coindAbGrp S M) (B := M.ab) (fun a => a.toFun G.one)
    rfl (fun _ _ => rfl) (fun _ => rfl) _ (fun i => f.toFun (fun k => x (faceMap i k)))

noncomputable def H (n : ℕ) (f : CobarChain G (coindMod S M) (n+1)) :
    CobarChain G (coindMod S M) n :=
  liftC S M (fun x => altSum M.ab (n+1) (fun j => ev f (step (S.iota ∘ r S) x j))) (by
    intro a x
    rw [mapAlt (A := M.ab) (B := M.ab) _ (M.smul_zero a) (M.smul_add a) (M.smul_neg a)]
    apply congrArg (altSum M.ab (n+1))
    funext j
    rw [← evEq]
    apply congrArg (ev f)
    funext k
    unfold step
    split
    · rfl
    · simp only [Function.comp_apply, rMul, S.iota_mul])

lemma closed : cobarDiff z2Grp trivZ2Mod 2 z2Cocycle = cobarZero z2Grp trivZ2Mod 3 := by
  apply chainExt
  intro x
  have aux : ∀ a b c d : Bool,
      (cobarDiffVal z2Grp trivZ2Mod 2 z2Cocycle ![a,b,c,d] : ℤ) = 0 := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have hx : x = ![x 0,x 1,x 2,x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact aux _ _ _ _

lemma nontriv (b : CobarChain z2Grp trivZ2Mod 1) :
    cobarDiff z2Grp trivZ2Mod 1 b ≠ z2Cocycle := by
  intro h
  let B : (Fin 2 → Bool) → ℤ := b.toFun
  have aux (a c d : Bool) :
      0 + B ![c,d] + -B ![a,d] + B ![a,c] = (z2Cocycle.toFun ![a,c,d] : ℤ) := by
    have e := congrArg (fun f => f.toFun ![a,c,d]) h
    let x := ![a,c,d]
    change 0 + B (fun k => x (faceMap 0 k)) + -B (fun k => x (faceMap 1 k)) +
      B (fun k => x (faceMap 2 k)) = _ at e
    have h0 : (fun k => x (faceMap 0 k)) = ![c,d] := by funext k; fin_cases k <;> rfl
    have h1 : (fun k => x (faceMap 1 k)) = ![a,d] := by funext k; fin_cases k <;> rfl
    have h2 : (fun k => x (faceMap 2 k)) = ![a,c] := by funext k; fin_cases k <;> rfl
    rwa [h0,h1,h2] at e
  have h0 := aux false false false
  have h1 := aux false true false
  have he : B ![true,false] = B ![false,true] := by
    have e : ![true,false] = (fun i => z2Grp.mul true (![false,true] i)) := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact b.equiv true ![false,true]
  change 0 + B ![false,false] + -B ![false,false] + B ![false,false] = 0 at h0
  change 0 + B ![true,false] + -B ![false,false] + B ![false,true] = 1 at h1
  omega

end CobarProof

open CobarProof

theorem OMA.solution : type_of% @OMA.S_mo_172301.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N G Q S d e xs
    exact ⟨ker S (d := d) (e := e) xs, primitive S (d := d) (e := e) xs⟩
  · intro N G Q S M
    refine ⟨dd M, dd (coindMod S M), phi S M, psi S M, H S M,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      rfl
    · intro n f g
      rfl
    · intro n
      rfl
    · intro n f g
      rfl
    · intro n f
      apply chainExt
      intro x
      exact (evDiff S M f (fun k => S.iota (x k))).symm
    · intro n f
      apply evExt
      intro x
      simp only [evDiff, psi, evLift]
      rfl
    · intro n f
      apply chainExt
      intro x
      change ev (psi S M n f) (fun i => S.iota (x i)) = f.toFun x
      simp only [psi, evLift, rInc]
    · intro f
      apply evExt
      intro x
      change ev (H S M 0 _) x = M.ab.add (ev (psi S M 0 (phi S M 0 f)) x) (M.ab.neg (ev f x))
      simp only [H, psi, evLift, evDiff, phi]
      have h := prismId M.ab (S.iota ∘ r S) 0 x (ev f)
      change M.ab.add _ (M.ab.add M.ab.zero M.ab.zero) = _ at h
      rw [M.ab.add_zero M.ab.zero] at h
      rw [M.ab.add_zero] at h
      exact h
    · intro n f
      apply evExt
      intro x
      change M.ab.add (ev (H S M (n+1) (cobarDiff G _ (n+1) f)) x)
          (ev (cobarDiff G _ n (H S M n f)) x) =
        M.ab.add (ev (psi S M (n+1) (phi S M (n+1) f)) x) (M.ab.neg (ev f x))
      simp only [H, psi, evLift, evDiff, phi]
      exact prismId M.ab (S.iota ∘ r S) (n+1) x (ev f)
  · refine ⟨?_, ?_, ?_, closed, nontriv, ?_⟩
    · rintro ⟨s,hs,hm⟩
      have h0 : s false = z4Grp.one := by
        have h := congrArg (z4Grp.mul (z4Grp.inv (s false))) (hm false false)
        change z4Grp.mul (z4Grp.inv (s false)) (s false) =
          z4Grp.mul (z4Grp.inv (s false)) (z4Grp.mul (s false) (s false)) at h
        rw [← z4Grp.mul_assoc, z4Grp.mul_left_inv, z4Grp.one_mul] at h
        exact h.symm
      have aux (b : Fin 4) (p : z2z4z2SES.pi b = true) (q : z4Grp.one = z4Grp.mul b b) :
          False := by
        have u := congrArg Fin.val q
        fin_cases b
        · exact Bool.noConfusion p
        · exact absurd u (by decide)
        · exact Bool.noConfusion p
        · exact absurd u (by decide)
      exact aux (s true) (hs true) (h0.symm.trans (hm true true))
    · intro g q
      change Fin 4 at g
      change Bool at q
      fin_cases g <;> cases q <;> rfl
    · intro h
      exact absurd (h ⟨1,by decide⟩ true) (by decide)
    · intro F P z df dp ret
      constructor
      · rw [dp, closed, z]
      · intro b hb
        apply nontriv (F 1 b)
        rw [df, hb, ret]
