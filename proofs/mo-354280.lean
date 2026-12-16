import OMAStatements.S_mo_354280
import Mathlib

open OMA.S_mo_354280
namespace Strings354280

abbrev Crystal := AbstractCrystal affineSl2Datum

lemma finiteLevi (J : Fin 2 → Bool) :
    IsFiniteTypeSubset affineSl2Datum J ↔ ¬ (J 0 = true ∧ J 1 = true) := by
  constructor
  · intro h p
    have H := h (fun _ => 1) (by intro i; fin_cases i <;> simp [p.1, p.2])
      ⟨0, by decide⟩
    exact (by decide : ¬ 0 < rank2QuadForm affineSl2Datum (fun _ => 1)) H
  · intro h v hv hn
    have ne : v 0 ≠ v 1 := by
      intro he
      obtain ⟨i, hi⟩ := hn
      have z : v 0 = 0 := by
        cases a : J 0
        · exact hv 0 a
        cases b : J 1
        · exact he.trans (hv 1 b)
        exact (h ⟨a,b⟩).elim
      fin_cases i <;> simp_all
    change 0 < v 0 * 1 * 2 * v 0 + v 0 * 1 * (-2) * v 1 +
      v 1 * 1 * (-2) * v 0 + v 1 * 1 * 2 * v 1
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

variable {X : Type} {u v : X → Option X} {p q : X → ℤ}

lemma ends {x : X} {n : ℤ} (hn : 0 ≤ n)
    (a : (iterOp u n.toNat x).isSome = true)
    (b : iterOp u (n.toNat + 1) x = none) : u x = none ↔ n = 0 := by
  constructor
  · intro e
    cases h : n.toNat with
    | zero => omega
    | succ k => simp [h, iterOp, e] at a
  · rintro rfl
    cases e : u x <;> simp_all [iterOp]

lemma travel (endp : ∀ x, u x = none ↔ p x = 0)
    (rev : ∀ x y, u x = some y → v y = some x)
    (dec : ∀ x y, u x = some y → p y = p x - 1)
    (inc : ∀ x y, u x = some y → q y = q x + 1)
    (k : ℕ) (x : X) (h : k ≤ p x) :
    ∃ y, iterOp u k x = some y ∧ iterOp v k y = some x ∧
      p y = p x - k ∧ q y = q x + k := by
  induction k with
  | zero => exact ⟨x, rfl, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨y, a, b, c, d⟩ := ih (by omega)
    cases e : u y with
    | none => have := (endp y).mp e; omega
    | some z =>
      refine ⟨z, ?_, by simp [iterOp, rev _ _ e, b], ?_, ?_⟩
      · clear b c d h ih
        induction k generalizing x with
        | zero => simp [iterOp] at a; subst x; simp [iterOp, e]
        | succ k ih =>
          cases f : u x with
          | none => simp [iterOp, f] at a
          | some w => simp [iterOp, f] at a; simpa [iterOp, f] using ih w a
      · rw [dec _ _ e]; omega
      · rw [inc _ _ e]; omega

lemma exactCount (endp : ∀ x, u x = none ↔ p x = 0)
    (dec : ∀ x y, u x = some y → p y = p x - 1)
    (x : X) (k : ℕ) (h : p x = k) :
    (iterOp u k x).isSome = true ∧ iterOp u (k+1) x = none := by
  induction k generalizing x with
  | zero => simp [iterOp, (endp x).mpr (by omega)]
  | succ k ih =>
    cases e : u x with
    | none => have := (endp x).mp e; omega
    | some y =>
      have := dec _ _ e
      simpa only [iterOp, e] using ih y (by omega)

variable (B : Crystal) (i : Fin 2)

def LocalEnds : Prop := ∀ b : B.Carrier,
  0 ≤ B.eps i b ∧ 0 ≤ B.phi i b ∧
  (B.e i b = none ↔ B.eps i b = 0) ∧ (B.f i b = none ↔ B.phi i b = 0)

lemma semi (h : ∀ i, LocalEnds B i) : IsSeminormalCrystal B := by
  intro i b
  obtain ⟨a,c,_,_⟩ := h i b
  exact ⟨a,c, (exactCount (p := B.eps i) (fun x => (h i x).2.2.1) (B.e_eps i) b _ (by omega)).1,
    (exactCount (p := B.eps i) (fun x => (h i x).2.2.1) (B.e_eps i) b _ (by omega)).2,
    exactCount (p := B.phi i) (fun x => (h i x).2.2.2) (B.f_phi i) b _ (by omega)⟩

lemma localOfInt (h : IsIntegrableSl2At B i) : LocalEnds B i := by
  obtain ⟨C,l,t,_,_,_,e,f,a,b⟩ := h
  intro x
  rw [a,b, ← Option.map_eq_none_iff (f := t) (x := B.e i x), ← e,
    ← Option.map_eq_none_iff (f := t) (x := B.f i x), ← f]
  obtain ⟨c,⟨k,hk⟩⟩ := t x
  cases k <;> simp [sl2DirectSumE, sl2DirectSumF]; omega

lemma coordEq {C : Type} {l : C → ℕ} {a b : (c : C) × Fin (l c + 1)}
    (h : a.1 = b.1) (k : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  change a = b at h
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext k)

lemma mapE {C : Type} {l : C → ℕ} {a b : (c : C) × Fin (l c + 1)}
    (h : a.1 = b.1) (k : a.2.val = b.2.val + 1) :
    sl2DirectSumE a = some b := by
  rcases a with ⟨c,⟨m,hm⟩⟩
  cases m with
  | zero => simp at k
  | succ m => exact congrArg some (coordEq h (Nat.succ.inj k))

lemma mapF {C : Type} {l : C → ℕ} {a b : (c : C) × Fin (l c + 1)}
    (h : a.1 = b.1) (k : a.2.val + 1 = b.2.val) :
    sl2DirectSumF a = some b := by
  rcases a with ⟨c,⟨m,hm⟩⟩
  change c = b.1 at h
  change m + 1 = b.2.val at k
  have H : m + 1 < l c + 1 := by rw [k,h]; exact b.2.isLt
  simp only [sl2DirectSumF, dif_pos H]
  exact congrArg some (coordEq h k)

lemma decompose (s : IsSeminormalCrystal B) : IsIntegrableSl2At B i := by
  have H : LocalEnds B i := by
    intro x
    obtain ⟨a,b,c,d,e,f⟩ := s i x
    exact ⟨a,b,ends a c d,ends b e f⟩
  have up := travel (p := B.eps i) (q := B.phi i) (v := B.f i)
    (fun x => (H x).2.2.1) (fun x y => (B.f_iff_e i y x).mpr) (B.e_eps i) (B.e_phi i)
  have down := travel (p := B.phi i) (q := B.eps i) (v := B.e i)
    (fun x => (H x).2.2.2) (fun x y => (B.f_iff_e i x y).mp) (B.f_phi i) (B.f_eps i)
  choose top ht hr hz hl using fun x => up (B.eps i x).toNat x
    (by have := (H x).1; omega)
  let C := {x : B.Carrier // B.eps i x = 0}
  let l := fun c : C => (B.phi i c.val).toNat
  let root : B.Carrier → C := fun x => ⟨top x, by
    have := (H x).1; rw [hz]; omega⟩
  have len (x) : l (root x) = (B.phi i x + B.eps i x).toNat := by
    change (B.phi i (top x)).toNat = _
    rw [hl]; have := (H x).1; omega
  let t : B.Carrier → (c : C) × Fin (l c + 1) := fun x =>
    ⟨root x, ⟨(B.eps i x).toNat, by rw [len]; have := (H x).2.1; omega⟩⟩
  have inj : Function.Injective t := by
    intro x y he
    have a : top x = top y := congrArg (fun z => z.1.val) he
    have b : (B.eps i x).toNat = (B.eps i y).toNat := congrArg (fun z => z.2.val) he
    have r := hr x
    rw [a,b,hr] at r
    exact (Option.some.inj r).symm
  have sur : Function.Surjective t := by
    rintro ⟨c,⟨k,hk⟩⟩
    unfold l at hk
    obtain ⟨y,_,r,_,e⟩ := down k c.val (by have := (H c.val).2.1; omega)
    have ek : (B.eps i y).toNat = k := by rw [e,c.property]; omega
    refine ⟨y, coordEq (Subtype.ext ?_) ek⟩
    have a := ht y
    rw [ek,r] at a
    exact (Option.some.inj a).symm
  let g := Equiv.ofBijective t ⟨inj,sur⟩
  have same (x y) (e : B.e i x = some y) : (t x).1 = (t y).1 := by
    apply Subtype.ext
    have k : (B.eps i x).toNat = (B.eps i y).toNat + 1 := by
      have := B.e_eps i x y e; have := (H y).1; omega
    have a := ht x
    rw [k,iterOp,e] at a
    exact Option.some.inj (a.symm.trans (ht y))
  refine ⟨C,l,t,g.symm,g.symm_apply_apply,g.apply_symm_apply,?_,?_,?_,?_⟩
  · intro x
    cases e : B.e i x with
    | none =>
      have z := (H x).2.2.1.mp e
      simp [t,sl2DirectSumE]; split <;> first | rfl | omega
    | some y =>
      apply mapE (same x y e)
      change (B.eps i x).toNat = (B.eps i y).toNat + 1
      have := B.e_eps i x y e; have := (H y).1; omega
  · intro x
    cases e : B.f i x with
    | none =>
      have z := (H x).2.2.2.mp e
      simp [t,sl2DirectSumF,len,z]
    | some y =>
      apply mapF (same y x ((B.f_iff_e i x y).mp e)).symm
      change (B.eps i x).toNat + 1 = (B.eps i y).toNat
      have := B.f_eps i x y e; have := (H x).1; omega
  · intro x
    change B.eps i x = ↑(B.eps i x).toNat
    have := (H x).1; omega
  · intro x
    change B.phi i x = ↑(l (root x) - (B.eps i x).toNat)
    rw [len]; obtain ⟨a,b,_⟩ := H x; omega

lemma normal (A : Crystal) : IsKashiwaraNormal A ↔ IsSeminormalCrystal A := by
  constructor
  · intro h
    apply semi
    intro j
    apply localOfInt
    apply h (fun k => decide (k = j)) ((finiteLevi _).mpr ?_) j (by simp)
    simp
    omega
  · intro h _ _ j _
    exact decompose A j h

def line : Crystal where
  Carrier := ℤ
  wt := fun n => (2 * (n % 2) - 1, 1 - 2 * (n % 2), (n+1)/2)
  e := fun j n => if n % 2 = (j.val : ℤ) then some (n+1) else none
  f := fun j n => if n % 2 = (j.val : ℤ) then none else some (n-1)
  eps := fun j n => if n % 2 = (j.val : ℤ) then 1 else 0
  phi := fun j n => if n % 2 = (j.val : ℤ) then 0 else 1
  phi_sub_eps := by
    intro j n
    fin_cases j <;> simp [affineSl2Datum, affineSl2Coroot] <;> split <;> omega
  e_wt := by
    intro j n m h
    fin_cases j <;> simp [affineSl2Datum, affineSl2Root] at * <;> omega
  e_eps := by
    intro j n m h
    split_ifs at * <;> simp at * <;> omega
  e_phi := by
    intro j n m h
    split_ifs at * <;> simp at * <;> omega
  f_wt := by
    intro j n m h
    fin_cases j <;> simp [affineSl2Datum, affineSl2Root] at * <;> omega
  f_eps := by
    intro j n m h
    split_ifs at * <;> simp at * <;> omega
  f_phi := by
    intro j n m h
    split_ifs at * <;> simp at * <;> omega
  f_iff_e := by
    intro j n m
    split_ifs <;> simp <;> omega

lemma lineUp (n : ℤ) : ∃ j, line.e j n = some (n+1) := by
  refine ⟨⟨(n%2).toNat, by omega⟩, ?_⟩
  simp [line]; omega

lemma connected : IsConnectedCrystal line := by
  change ∀ x y : ℤ, CrystalReach line x y
  intro x y
  induction d : (x-y).natAbs generalizing x with
  | zero =>
    have : x = y := by omega
    subst x
    exact .refl _
  | succ k ih =>
    by_cases h : x < y
    · obtain ⟨j,e⟩ := lineUp x
      exact .step ⟨j,Or.inl e⟩ (ih (x+1) (by omega))
    · obtain ⟨j,e⟩ := lineUp (x-1)
      rw [sub_add_cancel] at e
      exact .step ⟨j,Or.inr ((line.f_iff_e j x (x-1)).mpr e)⟩ (ih (x-1) (by omega))

lemma lineSemi : IsSeminormalCrystal line := by
  apply semi
  intro j x
  simp [line]
  split <;> simp

lemma noTop (x : line.Carrier) : ¬ IsHighestWeight line x := by
  intro h
  obtain ⟨j,e⟩ := lineUp x
  rw [h j] at e
  contradiction

end Strings354280
open Strings354280

theorem OMA.solution : type_of% @OMA.S_mo_354280.main := by
  refine ⟨finiteLevi, Strings354280.normal, line, ⟨(0 : ℤ)⟩, connected,
    (Strings354280.normal line).mpr lineSemi, noTop, ?_⟩
  rintro A ⟨y,hy⟩ ⟨g⟩
  apply noTop (g.invFun y)
  intro j
  have h := g.map_e j (g.invFun y)
  rw [g.right_inv,hy] at h
  exact Option.map_eq_none_iff.mp h.symm
