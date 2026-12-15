import OMAStatements.S_mo_366463
import Mathlib

open OMA.S_mo_366463

namespace FlagProof

instance (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance (A : AbGroup) : AddCommGroup A.Carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel x := (A.add_comm _ _).trans (A.add_neg x)
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem split {B C : Type} [AddCommGroup B] [AddCommGroup C] {n : ℕ}
    (i : ℤ →+ B) (j : B →+ C) (f : (Fin n → ℤ) →+ C)
    (hi : ∀ t, i t = 0 → t = 0) (hj : Function.Surjective j)
    (hz : ∀ t, j (i t) = 0) (he : ∀ b, j b = 0 → ∃ t, i t = b)
    (hf : Function.Bijective f) :
    ∃ g : (Fin (n+1) → ℤ) →+ B, Function.Bijective g := by
  let e (k : Fin n) : Fin n → ℤ := fun l => if k = l then 1 else 0
  choose v hv using fun k => hj (f (e k))
  let s : (Fin n → ℤ) →+ B :=
    { toFun := fun x => ∑ k, x k • v k
      map_zero' := by simp
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib] }
  have hs (x : Fin n → ℤ) : j (s x) = f x := by
    change j (∑ k, x k • v k) = _
    simp only [map_sum, map_zsmul, hv]
    simp only [← map_zsmul f, ← map_sum f]
    congr 1
    funext l
    simp [Finset.sum_apply, e]
  let g : (Fin (n+1) → ℤ) →+ B :=
    { toFun := fun x => i (x 0) + s (fun k => x k.succ)
      map_zero' := by change i 0 + s 0 = 0; simp
      map_add' := by
        intro x y
        change i (x 0 + y 0) + s ((fun k : Fin n => x k.succ) + (fun k => y k.succ)) = _
        rw [map_add, map_add, add_add_add_comm] }
  have hg (x : Fin (n+1) → ℤ) : j (g x) = f (fun k => x k.succ) := by
    change j (i _ + s _) = _
    rw [map_add, hz, zero_add, hs]
  refine ⟨g, (injective_iff_map_eq_zero g).2 ?_, ?_⟩
  · intro x hx
    have ht : (fun k : Fin n => x k.succ) = 0 :=
      hf.1 (by rw [← hg, hx, map_zero, map_zero])
    change i (x 0) + s (fun k => x k.succ) = 0 at hx
    rw [ht, map_zero, add_zero] at hx
    funext k
    exact Fin.cases (hi _ hx) (fun l => congrFun ht l) k
  · intro b
    obtain ⟨x, hx⟩ := hf.2 (j b)
    obtain ⟨t, ht⟩ := he (b - s x) (by rw [map_sub, hs, hx, sub_self])
    refine ⟨Fin.cons (α := fun _ => ℤ) t x, ?_⟩
    change i (Fin.cons (α := fun _ => ℤ) t x 0) +
      s (fun k : Fin n => Fin.cons (α := fun _ => ℤ) t x k.succ) = b
    simp [ht]

theorem evenCells (K : ComplexKTheory) (dims : List Nat) (X : K.Space)
    (ev : ∀ d ∈ dims, ∃ k : Nat, d = 2 * k)
    (fil : HasCellFiltration K dims X) :
    IsTrivial (K.K1 X) ∧
    ∃ φ : AbHom (freeAbGroup (dims.length + 1)) (K.K0 X), IsGroupIso φ := by
  induction fil with
  | base => exact ⟨K.K1_pt, K.K0_pt⟩
  | @attach ds X Y d prev att ih =>
    obtain ⟨k, rfl⟩ := ev d (by simp)
    obtain ⟨tx, f, hf⟩ := ih (fun a ha => ev a (by simp [ha]))
    obtain ⟨H⟩ := K.attach_hexagon att
    obtain ⟨u, hu⟩ := K.bott1 k
    have ts : IsTrivial (K.K1_sphere (2*k)) := by
      intro x
      obtain ⟨y, rfl⟩ := hu.2 x
      rw [K.K1_pt y, u.map_zero]
    constructor
    · intro y
      obtain ⟨z, rfl⟩ := H.exact_K1Y.2 y (tx _)
      rw [ts z, H.q1.map_zero]
    obtain ⟨a, ha⟩ := K.K0_pt
    obtain ⟨b, hb⟩ := K.bott0 k
    let i : ℤ →+ (K.K0 Y).Carrier :=
      { toFun := fun t => H.q0.toFun (b.toFun (a.toFun (fun _ => t)))
        map_zero' := by
          change H.q0.toFun (b.toFun (a.toFun (freeAbGroup 1).zero)) = _
          rw [a.map_zero, b.map_zero, H.q0.map_zero]
          rfl
        map_add' := by
          intro t s
          change H.q0.toFun (b.toFun (a.toFun ((freeAbGroup 1).add (fun _ => t) (fun _ => s)))) = _
          erw [a.map_add, b.map_add, H.q0.map_add]
          rfl }
    let j : (K.K0 Y).Carrier →+ (K.K0 X).Carrier :=
      ⟨⟨H.j0.toFun, H.j0.map_zero⟩, H.j0.map_add⟩
    let F : (Fin (ds.length+1) → ℤ) →+ (K.K0 X).Carrier :=
      ⟨⟨f.toFun, f.map_zero⟩, f.map_add⟩
    have hi (t : ℤ) (ht : i t = 0) : t = 0 := by
      obtain ⟨z, hz⟩ := H.exact_K0S.2 (b.toFun (a.toFun (fun _ => t))) ht
      rw [tx z, H.δ1.map_zero, ← b.map_zero, ← a.map_zero] at hz
      have h := ha.1 _ _ (hb.1 _ _ hz)
      exact congrArg (fun x : Fin 1 → ℤ => x 0) h.symm
    have he (y) (hy : j y = 0) : ∃ t, i t = y := by
      obtain ⟨z, rfl⟩ := H.exact_K0Y.2 y hy
      obtain ⟨p, rfl⟩ := hb.2 z
      obtain ⟨x, rfl⟩ := ha.2 p
      have h : (fun _ : Fin 1 => x 0) = x := funext fun l =>
        congrArg x (Subsingleton.elim 0 l)
      exact ⟨x 0, congrArg (fun v => H.q0.toFun (b.toFun (a.toFun v))) h⟩
    obtain ⟨g, hg⟩ := split i j F hi (fun x => H.exact_K0X.2 x (ts _))
      (fun t => H.exact_K0Y.1 (b.toFun (a.toFun (fun _ => t)))) he
      ⟨fun _ _ h => hf.1 _ _ h, hf.2⟩
    exact ⟨⟨g, g.map_zero, g.map_add⟩, fun _ _ h => hg.1 h, hg.2⟩

def equivPerm (n : ℕ) : Perm n ≃ Equiv.Perm (Fin n) where
  toFun w := ⟨w.toFun, w.invFun, w.left_inv, w.right_inv⟩
  invFun w := ⟨w.toFun, w.invFun, w.left_inv, w.right_inv⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (n : ℕ) : Fintype (Perm n) :=
  Fintype.ofEquiv _ (equivPerm n).symm

theorem count (n : ℕ) : Fintype.card (Perm n) = fact n := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (equivPerm n), Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih, fact]

theorem size {n : ℕ} {ws : List (Perm n)} (h : IsBruhatCellList n ws) :
    ws.length = fact n := by
  classical
  have eq : ws.toFinset = Finset.univ := by ext w; simp [h.2.2 w]
  rw [← List.toFinset_card_of_nodup h.2.1, eq, Finset.card_univ, count]

def flipTwo : Perm 2 where
  toFun i := 1 - i
  invFun i := 1 - i
  left_inv := by decide
  right_inv := by decide

theorem enumeration (n : ℕ) :
    ∃ ws : List (Perm n), IsBruhatCellList n ws ∧
      (n = 2 → ws.map bruhatCellRealDim = [0, 2]) := by
  classical
  by_cases hn : n = 2
  · subst n
    let l := [permId 2, flipTwo]
    have ne : permId 2 ≠ flipTwo := by
      intro h
      have hh := congrArg (fun w : Perm 2 => w.toFun 0) h
      revert hh
      decide
    have nd : l.Nodup := by simp [l, ne]
    have eq : l.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, count, List.toFinset_card_of_nodup nd]
      exact le_rfl
    refine ⟨l, ⟨rfl, nd, fun w => ?_⟩, fun _ => ?_⟩
    · rw [← List.mem_toFinset, eq]; simp
    · rfl
  · let s := Finset.univ.erase (permId n)
    refine ⟨permId n :: s.toList, ⟨rfl, ?_, ?_⟩, fun h => (hn h).elim⟩
    · simp [s, Finset.nodup_toList]
    · intro w
      by_cases hw : w = permId n <;> simp [s, hw]

def ident (A : AbGroup) : AbHom A A := ⟨id, rfl, fun _ _ => rfl⟩

def nilMap (A B : AbGroup) : AbHom A B :=
  ⟨fun _ => B.zero, rfl, fun _ _ => (B.zero_add _).symm⟩

theorem selfIso (A : AbGroup) : ∃ f : AbHom A A, IsGroupIso f :=
  ⟨ident A, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩

abbrev Z := freeAbGroup 1
abbrev T := freeAbGroup 0

theorem trivialT : IsTrivial T := by
  intro x
  funext i
  exact Fin.elim0 i

def hex : CellAttachHexagon Z T Z Z T Z where
  q0 := nilMap T Z
  j0 := ident Z
  δ0 := nilMap Z Z
  q1 := ident Z
  j1 := nilMap Z T
  δ1 := nilMap T T
  exact_K0Y := ⟨fun _ => rfl, fun _ h => ⟨T.zero, h.symm⟩⟩
  exact_K0X := ⟨fun _ => rfl, fun x _ => ⟨x, rfl⟩⟩
  exact_K1S := ⟨fun _ => rfl, fun _ h => ⟨Z.zero, h.symm⟩⟩
  exact_K1Y := ⟨fun _ => rfl, fun x _ => ⟨x, rfl⟩⟩
  exact_K1X := ⟨fun _ => rfl, fun x _ => ⟨Z.zero, (trivialT x).symm⟩⟩
  exact_K0S := ⟨fun _ => rfl, fun x _ => ⟨T.zero, (trivialT x).symm⟩⟩

def model : ComplexKTheory where
  Space := Bool
  pt := false
  K0 := fun _ => Z
  K1 := fun x => if x then Z else T
  K0_sphere := fun d => if d = 1 then T else Z
  K1_sphere := fun d => if d = 1 then Z else T
  K0_pt := selfIso Z
  K1_pt := trivialT
  bott0 := by
    intro k
    rw [if_neg (show 2*k ≠ 1 by omega)]
    exact selfIso Z
  bott1 := by
    intro k
    rw [if_neg (show 2*k ≠ 1 by omega)]
    exact selfIso T
  AttachCell := fun x y d => x = false ∧ y = true ∧ d = 1
  attach_hexagon := by
    rintro x y d ⟨rfl, rfl, rfl⟩
    exact ⟨hex⟩

end FlagProof

open FlagProof

theorem OMA.solution : type_of% @OMA.S_mo_366463.main := by
  refine ⟨evenCells, ?_, ?_, ?_⟩
  · intro n _
    obtain ⟨ws, h, h2⟩ := enumeration n
    exact ⟨ws, h, size h, fun w _ => ⟨bruhatLength w, rfl⟩, h2⟩
  · rintro K n X _ ⟨ws, h, fil⟩
    have hl : (ws.tail.map bruhatCellRealDim).length + 1 = fact n := by
      rw [← size h, List.length_map]
      cases ws with
      | nil => exact absurd h.1 (by simp)
      | cons => rfl
    rw [← hl]
    apply evenCells K _ X _ fil
    intro d hd
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hd
    exact ⟨bruhatLength w, rfl⟩
  · refine ⟨model, true, .attach .base ⟨rfl, rfl, rfl⟩, ?_⟩
    intro h
    have bad : (1 : ℤ) = 0 :=
      congrArg (fun x : Fin 1 → ℤ => x 0) (h (fun _ => 1))
    exact one_ne_zero bad
