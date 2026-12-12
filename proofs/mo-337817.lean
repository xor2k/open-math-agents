import OMAStatements.S_mo_337817
import Mathlib

namespace OMA.S_mo_337817
namespace Proof


section Field

variable {K : Type} (F : FinField K)

private abbrev fieldOf : Field K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Inv K := ⟨F.inv⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  Field.ofMinimalAxioms K F.add_assoc F.zero_add F.add_left_neg F.mul_assoc
    F.mul_comm F.one_mul F.mul_inv_cancel F.inv_zero F.left_distrib
    ⟨F.zero, F.one, F.zero_ne_one⟩

private lemma zero_mul' (a : K) : F.mul F.zero a = F.zero :=
  @zero_mul K (fieldOf F).toMulZeroClass a

private lemma mul_zero' (a : K) : F.mul a F.zero = F.zero := by
  let _ := fieldOf F
  exact mul_zero a

private lemma add_zero' (a : K) : F.add a F.zero = a := by
  let _ := fieldOf F
  exact add_zero a

private lemma div_one' (a : K) : F.div a F.one = a := by
  let _ := fieldOf F
  exact div_one a

private lemma div_ne' {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.div a b ≠ F.zero := by
  let _ := fieldOf F
  exact div_ne_zero ha hb

private lemma div_eq_zero' {a b : K} (hb : b ≠ F.zero) (h : F.div a b = F.zero) :
    a = F.zero := by
  let _ := fieldOf F
  exact (div_eq_zero_iff.mp h).resolve_right hb

private lemma mul_div' (a b x : K) :
    F.div (F.mul a x) b = F.mul (F.div a b) x := by
  let _ := fieldOf F
  change a * x / b = a / b * x
  ring

private lemma div_mul' (a b x : K) :
    F.div a (F.mul b x) = F.div (F.div a b) x := by
  let _ := fieldOf F
  change a / (b * x) = a / b / x
  rw [div_div]

end Field

section Mobius

variable {K : Type} {F : FinField K}

private def shape (e : Bool) (M : Mobius F) : Prop :=
  if e then M.a = F.zero ∧ M.d = F.zero ∧ M.b ≠ F.zero ∧ M.c ≠ F.zero
  else M.b = F.zero ∧ M.c = F.zero ∧ M.a ≠ F.zero ∧ M.d ≠ F.zero

private lemma diag_ne (M : Mobius F) (hc : M.c = F.zero) :
    M.a ≠ F.zero ∧ M.d ≠ F.zero := by
  let _ := fieldOf F
  have hd := M.det_ne
  change M.a * M.d - M.b * M.c ≠ 0 at hd
  change M.c = 0 at hc
  change M.a ≠ 0 ∧ M.d ≠ 0
  rw [hc, mul_zero, sub_zero, mul_ne_zero_iff] at hd
  exact hd

private lemma offdiag_ne (M : Mobius F) (ha : M.a = F.zero) :
    M.b ≠ F.zero ∧ M.c ≠ F.zero := by
  let _ := fieldOf F
  have hd := M.det_ne
  change M.a * M.d - M.b * M.c ≠ 0 at hd
  change M.a = 0 at ha
  change M.b ≠ 0 ∧ M.c ≠ 0
  rw [ha, zero_mul, zero_sub, neg_ne_zero, mul_ne_zero_iff] at hd
  exact hd

private lemma marked_shape (M : Mobius F) (s t : Bool)
    (h0 : M.eval (some F.zero) = branchPt F s)
    (h1 : M.eval none = branchPt F t) : t = !s ∧ shape s M := by
  let _ := F.decEq
  by_cases hc : M.c = F.zero
  · have hn := diag_ne M hc
    cases t <;> simp [Mobius.eval, hc, branchPt] at h1
    cases s <;> simp [Mobius.eval, mul_zero', F.zero_add, hn.2, branchPt] at h0
    exact ⟨rfl, div_eq_zero' F hn.2 h0, hc, hn.1, hn.2⟩
  · cases t <;> simp [Mobius.eval, hc, branchPt] at h1
    have ha := div_eq_zero' F hc h1
    have hn := offdiag_ne M ha
    by_cases hd : M.d = F.zero
    · cases s <;> simp [Mobius.eval, mul_zero', F.zero_add, hd, branchPt] at h0
      exact ⟨rfl, ha, hd, hn.1, hc⟩
    · cases s <;> simp [Mobius.eval, mul_zero', F.zero_add, hd, branchPt] at h0
      exact (hn.1 (div_eq_zero' F hd h0)).elim

private def coeff (e : Bool) (M : Mobius F) : K :=
  if e then F.div M.b M.c else F.div M.a M.d

private lemma coeff_ne (M : Mobius F) (e : Bool) (h : shape e M) :
    coeff e M ≠ F.zero := by
  cases e <;> exact div_ne' F h.2.2.1 h.2.2.2

private def normal (F : FinField K) (e : Bool) (u : K) : P1 K → P1 K
  | none => if e then some F.zero else none
  | some x =>
    letI := F.decEq
    if e then (if x = F.zero then none else some (F.div u x)) else some (F.mul u x)

private lemma eval_normal (M : Mobius F) (e : Bool) (h : shape e M) (p : P1 K) :
    M.eval p = normal F e (coeff e M) p := by
  let _ := F.decEq
  cases e
  · rcases h with ⟨hb, hc, _, hd⟩
    cases p <;> simp [Mobius.eval, normal, coeff, hc, hb, zero_mul', add_zero', F.zero_add, hd, mul_div']
  · rcases h with ⟨ha, hd, _, hc⟩
    rw [show coeff true M = F.div M.b M.c from rfl]
    cases p with
    | none =>
      simp [Mobius.eval, normal, hc, ha, FinField.div, zero_mul']
    | some x =>
      by_cases hx : x = F.zero
      · simp [Mobius.eval, normal, hx, hd, mul_zero', F.zero_add]
      · have hcx : F.mul M.c x ≠ F.zero := by
          let _ := fieldOf F
          exact mul_ne_zero hc hx
        simp [Mobius.eval, normal, ha, hd, hx, hcx, zero_mul', add_zero', F.zero_add, div_mul']

private lemma normal_one (e : Bool) (u : K) :
    normal F e u (some F.one) = some u := by
  have h : F.mul u F.one = u := by
    let _ := fieldOf F
    exact mul_one u
  cases e <;> simp [normal, F.zero_ne_one.symm, div_one', h]

private lemma normal_branch (e b : Bool) (u : K) :
    normal F e u (branchPt F b) = branchPt F (xor e b) := by
  cases e <;> cases b <;> simp [normal, branchPt, mul_zero']

private def matrix (e : Bool) (u : UnitOf F) : Mobius F :=
  if e then
    ⟨F.zero, u.1, F.one, F.zero, by
      let _ := fieldOf F
      change 0 * 0 - (u.1 : K) * 1 ≠ 0
      simpa using (show (u.1 : K) ≠ 0 from u.2)⟩
  else
    ⟨u.1, F.zero, F.zero, F.one, by
      let _ := fieldOf F
      change (u.1 : K) * 1 - 0 * 0 ≠ 0
      simpa using (show (u.1 : K) ≠ 0 from u.2)⟩

private lemma matrix_shape (e : Bool) (u : UnitOf F) : shape e (matrix e u) := by
  cases e <;> exact ⟨rfl, rfl, u.2, F.zero_ne_one.symm⟩

private lemma matrix_coeff (e : Bool) (u : UnitOf F) : coeff e (matrix e u) = u.1 := by
  cases e <;> exact div_one' F u.1

private lemma matrix_eval (e : Bool) (u : UnitOf F) (p : P1 K) :
    (matrix e u).eval p = normal F e u.1 p := by
  rw [eval_normal _ _ (matrix_shape e u), matrix_coeff]

end Mobius

section Dihedral

variable {m : ℕ} [NeZero m]

private def signed (e : Bool) (i : Fin m) : Fin m := if e then -i else i

private lemma signed_add (e : Bool) (i j : Fin m) :
    signed e (i + j) = signed e i + signed e j := by
  cases e <;> simp [signed, add_comm]

omit [NeZero m] in
private lemma add_mod_base (hm : m ≥ 1) (r i : Fin m) (e : Bool) :
    dihedralAct m hm r e i = r + signed e i := by
  apply Fin.ext
  cases e
  · rfl
  · simp [dihedralAct, signed, Fin.val_add, Fin.neg_def, Nat.add_mod_mod]

private lemma node_rule (i j : Fin m) (b c : Bool) :
    SameNode m (i, b) (j, c) ↔
      if b = c then i = j else if b then j = i + 1 else i = j + 1 := by
  have hs (x : Fin m) : (x + 1).val = (x.val + 1) % m := by
    simp [Fin.val_add, Nat.add_mod_mod]
  cases b <;> cases c <;> simp [SameNode, Fin.ext_iff, hs]

private lemma reflect_step (r i j : Fin m) :
    j = i + 1 ↔ r + -i = r + -j + 1 := by
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      j = -(r + -j) + r := by abel
      _ = -(r + -j + 1) + r + 1 := by abel
      _ = i + 1 := by rw [← h]; abel

private lemma act_node (hm : m ≥ 1) (r : Fin m) (e : Bool) (p q : Fin m × Bool) :
    SameNode m p q ↔
      SameNode m (dihedralAct m hm r e p.1, xor e p.2)
                 (dihedralAct m hm r e q.1, xor e q.2) := by
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  simp only [add_mod_base, node_rule]
  cases e <;> cases b <;> cases c <;> simp [signed, add_assoc]
  · simpa using reflect_step (0 : Fin m) j i
  · simpa using reflect_step (0 : Fin m) i j

private def actEquiv (r : Fin m) (e : Bool) : Fin m ≃ Fin m where
  toFun i := r + signed e i
  invFun i := signed e (i - r)
  left_inv i := by cases e <;> simp [signed, sub_eq_add_neg]
  right_inv i := by cases e <;> simp [signed, sub_eq_add_neg]

end Dihedral

section Composition

variable {K : Type} {F : FinField K}

private lemma div_pair_mul (a b c d : K) :
    F.div (F.mul a b) (F.mul c d) = F.mul (F.div a c) (F.div b d) := by
  let _ := fieldOf F
  change (a * b) / (c * d) = a / c * (b / d)
  rw [div_mul_div_comm]

private lemma div_div_swap (a b c : K) :
    F.mul a (F.div c b) = F.div a (F.div b c) := by
  let _ := fieldOf F
  change a * (c / b) = a / (b / c)
  rw [div_eq_mul_inv a, inv_div]

private lemma mul_ne' {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  let _ := fieldOf F
  exact mul_ne_zero ha hb

private lemma comp_normal (M N : Mobius F) (hdet) (e f : Bool)
    (hM : shape e M) (hN : shape f N) :
    shape (xor e f) (Mobius.comp M N hdet) ∧
    coeff (xor e f) (Mobius.comp M N hdet) =
      (if e then F.div (coeff e M) (coeff f N) else F.mul (coeff e M) (coeff f N)) := by
  cases e <;> cases f <;>
    rcases hM with ⟨h₁, h₂, h₃, h₄⟩ <;>
    rcases hN with ⟨k₁, k₂, k₃, k₄⟩ <;>
    (simp [shape, coeff, Mobius.comp, h₁, h₂, k₁, k₂, zero_mul', mul_zero',
      F.zero_add, add_zero', mul_ne' h₃ k₃, mul_ne' h₄ k₄, mul_ne' h₃ k₄,
      mul_ne' h₄ k₃, div_pair_mul, div_div_swap])

end Composition

section Classification

variable {K : Type} {F : FinField K} {m : ℕ} {hm : m ≥ 1}

private def idx0 (hm : m ≥ 1) : Fin m := ⟨0, hm⟩

private def flip (g : NeronAutRaw F m hm) : Bool := g.branchMap (idx0 hm) false

private lemma branch_inj : Function.Injective (branchPt F) := by
  intro b c h
  cases b <;> cases c <;> simp_all [branchPt]

private lemma raw_ends (g : NeronAutRaw F m hm) (i : Fin m) :
    g.branchMap i true = !(g.branchMap i false) ∧ shape (g.branchMap i false) (g.φ i) :=
  marked_shape (g.φ i) _ _ (g.pres_branch i false) (g.pres_branch i true)

private lemma raw_edge [NeZero m] (g : NeronAutRaw F m hm) (i : Fin m) :
    g.branchMap (i + 1) false = g.branchMap i false ∧
    g.σ (i + 1) = g.σ i + signed (g.branchMap i false) 1 := by
  have hn := (g.pres_node (i, true) (i + 1, false)).mp (by rw [node_rule]; rfl)
  change SameNode m (g.σ i, g.branchMap i true) (g.σ (i + 1), g.branchMap (i + 1) false) at hn
  rw [node_rule, (raw_ends g i).1] at hn
  have inj := Function.LeftInverse.injective g.σ_left
  cases hi : g.branchMap i false <;> cases hj : g.branchMap (i + 1) false <;>
    simp [hi, hj, signed] at hn ⊢
  · exact hn
  · have h := congrArg (fun k => g.branchMap k false) (inj hn)
    simp [hi, hj] at h
  · have h := congrArg (fun k => g.branchMap k false) (inj hn)
    simp [hi, hj] at h
  · rw [hn]
    abel

private lemma raw_coords (g : NeronAutRaw F m hm) (i : Fin m) :
    g.branchMap i false = flip g ∧
    g.σ i = dihedralAct m hm (g.σ (idx0 hm)) (flip g) i := by
  let _ : NeZero m := ⟨by omega⟩
  rw [add_mod_base]
  have hz : (0 : Fin m) = idx0 hm := by
    apply Fin.ext
    simp [idx0]
  let fromNat (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
  have step (k : ℕ) : fromNat (k + 1) = fromNat k + 1 := by
    apply Fin.ext
    simp [fromNat, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
  have h (k : ℕ) : g.branchMap (fromNat k) false = flip g ∧
      g.σ (fromNat k) = g.σ (idx0 hm) + signed (flip g) (fromNat k) := by
    induction k with
    | zero =>
      have hzero : fromNat 0 = idx0 hm := by
        apply Fin.ext
        simp [fromNat, idx0]
      rw [hzero]
      refine ⟨rfl, ?_⟩
      rw [← hz]
      cases flip g <;> simp [signed]
    | succ k ih =>
      rw [step, (raw_edge g _).1, (raw_edge g _).2, ih.1, ih.2, signed_add, add_assoc]
      exact ⟨rfl, rfl⟩
  have hi : fromNat i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [hi] using h i.val

private lemma raw_branch (g : NeronAutRaw F m hm) (i : Fin m) (b : Bool) :
    g.branchMap i b = xor (flip g) b := by
  cases b
  · simpa using (raw_coords g i).1
  · simp [(raw_ends g i).1, (raw_coords g i).1]

private lemma raw_shape (g : NeronAutRaw F m hm) (i : Fin m) : shape (flip g) (g.φ i) :=
  (raw_coords g i).1 ▸ (raw_ends g i).2

private def toSemi (g : NeronAutRaw F m hm) : SemidirectAut F m :=
  ⟨g.σ (idx0 hm), flip g, fun i => ⟨coeff (flip g) (g.φ i), coeff_ne _ _ (raw_shape g i)⟩⟩

private lemma semi_ext (s t : SemidirectAut F m)
    (hr : s.r = t.r) (he : s.ε = t.ε) (hl : s.lam = t.lam) : s = t := by
  cases s
  cases t
  congr

private lemma toSemi_congr {g h : NeronAutRaw F m hm} (he : NeronAutEq g h) :
    toSemi g = toSemi h := by
  have hflip : flip g = flip h := by
    apply branch_inj (F := F)
    exact (g.pres_branch _ false).symm.trans ((he.2 _ _).trans (h.pres_branch _ false))
  have hl (i : Fin m) : (toSemi g).lam i = (toSemi h).lam i := by
    apply Subtype.ext
    apply Option.some.inj
    have hg := (eval_normal (g.φ i) _ (raw_shape g i) (some F.one)).trans (normal_one _ _)
    have hh := (eval_normal (h.φ i) _ (raw_shape h i) (some F.one)).trans (normal_one _ _)
    exact hg.symm.trans ((he.2 i _).trans hh)
  exact semi_ext _ _ (he.1 _) hflip (funext hl)

private def fromSemi (s : SemidirectAut F m) : NeronAutRaw F m hm := by
  let _ : NeZero m := ⟨by omega⟩
  refine {
    σ := dihedralAct m hm s.r s.ε
    σInv := (actEquiv s.r s.ε).symm
    σ_left := ?_
    σ_right := ?_
    φ := fun i => matrix s.ε (s.lam i)
    branchMap := fun _ b => xor s.ε b
    pres_branch := ?_
    pres_node := act_node hm s.r s.ε }
  · intro i
    rw [add_mod_base]
    exact (actEquiv s.r s.ε).left_inv i
  · intro i
    rw [add_mod_base]
    exact (actEquiv s.r s.ε).right_inv i
  · intro i b
    rw [matrix_eval, normal_branch]

private lemma semi_round (s : SemidirectAut F m) :
    toSemi (fromSemi (hm := hm) s) = s := by
  let _ : NeZero m := ⟨by omega⟩
  have hr : (toSemi (fromSemi (hm := hm) s)).r = s.r := by
    change dihedralAct m hm s.r s.ε (idx0 hm) = s.r
    rw [add_mod_base, show idx0 hm = (0 : Fin m) by
      apply Fin.ext
      simp [idx0]]
    cases s.ε <;> simp [signed]
  have he : flip (fromSemi (hm := hm) s) = s.ε := by
    change xor s.ε false = s.ε
    simp
  have hl : (toSemi (fromSemi (hm := hm) s)).lam = s.lam := by
    funext i
    apply Subtype.ext
    change coeff (flip (fromSemi (hm := hm) s)) (matrix s.ε (s.lam i)) = (s.lam i).1
    rw [he, matrix_coeff]
  exact semi_ext _ _ hr he hl

private lemma raw_round (g : NeronAutRaw F m hm) : NeronAutEq (fromSemi (toSemi g)) g := by
  constructor
  · intro i
    exact (raw_coords g i).2.symm
  · intro i p
    change (matrix (flip g) ((toSemi g).lam i)).eval p = (g.φ i).eval p
    rw [matrix_eval, eval_normal (g.φ i) _ (raw_shape g i)]
    rfl

private def classification (F : FinField K) (m : ℕ) (hm : m ≥ 1) :
    Bijection (NeronAut F m hm) (SemidirectAut F m) where
  toFun := Quot.lift toSemi (fun _ _ h => toSemi_congr h)
  invFun s := Quot.mk _ (fromSemi s)
  left_inv q := Quot.inductionOn q (fun g => Quot.sound (raw_round g))
  right_inv := semi_round

end Classification

section Multiplication

variable {K : Type} {F : FinField K} {m : ℕ} {hm : m ≥ 1}

private lemma classification_mul (g h : NeronAutRaw F m hm)
    (hdet : ∀ _i, _)
    (k : NeronAutRaw F m hm)
    (hs : ∀ i, k.σ i = g.σ (h.σ i))
    (hf : ∀ i, k.φ i = Mobius.comp (g.φ (h.σ i)) (h.φ i) (hdet i)) :
    toSemi k = SemidirectAut.mul hm (toSemi g) (toSemi h) := by
  have hc (i : Fin m) := comp_normal (g.φ (h.σ i)) (h.φ i) (hdet i)
    (flip g) (flip h) (raw_shape g _) (raw_shape h _)
  have he : flip k = xor (flip g) (flip h) := by
    let i := idx0 hm
    apply branch_inj (F := F)
    calc
      branchPt F (flip k) = (k.φ i).eval (branchPt F false) := (k.pres_branch i false).symm
      _ = branchPt F (xor (flip g) (flip h)) := by
        rw [hf, eval_normal _ _ (hc i).1, normal_branch]
        simp
  apply semi_ext
  · exact (hs _).trans (raw_coords g _).2
  · exact he
  · funext i
    apply Subtype.ext
    change coeff (flip k) (k.φ i) =
      if flip g then F.div
        (coeff (flip g) (g.φ (dihedralAct m hm (h.σ (idx0 hm)) (flip h) i)))
        (coeff (flip h) (h.φ i))
      else F.mul
        (coeff (flip g) (g.φ (dihedralAct m hm (h.σ (idx0 hm)) (flip h) i)))
        (coeff (flip h) (h.φ i))
    simp only [← (raw_coords h i).2]
    simpa only [he, hf] using (hc i).2

end Multiplication

section Counting

variable {K : Type}

private abbrev fieldEnum (F : FinField K) : Fintype K :=
  ⟨⟨F.elems, F.elems_nodup⟩, F.elems_complete⟩

private lemma unitCount (F : FinField K) [DecidableEq K] [Fintype K]
    (hc : Fintype.card K = F.card) : Fintype.card (UnitOf F) = F.card - 1 := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe F.zero)
  change Fintype.card (Option (UnitOf F)) = Fintype.card K at h
  rw [Fintype.card_option, hc] at h
  omega

private lemma card_ge_two (F : FinField K) : 2 ≤ F.card := by
  let _ := F.decEq
  let _ := fieldEnum F
  have hc : Fintype.card K = F.card := rfl
  have h := unitCount F hc
  have hp : 0 < Fintype.card (UnitOf F) :=
    Fintype.card_pos_iff.mpr ⟨⟨F.one, F.zero_ne_one.symm⟩⟩
  omega

private def semiEquiv (F : FinField K) (m : ℕ) :
    SemidirectAut F m ≃ Bool × Fin m × (Fin m → UnitOf F) where
  toFun s := (s.ε, s.r, s.lam)
  invFun p := ⟨p.2.1, p.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ofEquiv {α β : Type} (e : α ≃ β) : Bijection α β :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

private def bijTrans {α β γ : Type} (f : Bijection α β) (g : Bijection β γ) : Bijection α γ :=
  ⟨g.toFun ∘ f.toFun, f.invFun ∘ g.invFun,
   fun x => (congrArg f.invFun (g.left_inv _)).trans (f.left_inv x),
   fun x => (congrArg g.toFun (f.right_inv _)).trans (g.right_inv x)⟩

private theorem count (F : FinField K) (m : ℕ) (hm : m ≥ 1) :
    Nonempty (Bijection (NeronAut F m hm) (Fin (2 * m * (F.card - 1) ^ m))) := by
  let _ := F.decEq
  let _ := fieldEnum F
  have hc : Fintype.card K = F.card := rfl
  have h : Fintype.card (Bool × Fin m × (Fin m → UnitOf F)) =
      2 * m * (F.card - 1) ^ m := by
    simp [unitCount F hc, Nat.mul_assoc]
  exact ⟨bijTrans (classification F m hm)
    (ofEquiv ((semiEquiv F m).trans (Fintype.equivFinOfCardEq h)))⟩

end Counting

section Examples

private def two : FinField (Fin 2) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := id
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  inv_zero := by decide
  mul_inv_cancel := by decide
  elems := [0, 1]
  elems_nodup := by decide
  elems_complete := by decide

private def three : FinField (Fin 3) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := id
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  inv_zero := by decide
  mul_inv_cancel := by decide
  elems := [0, 1, 2]
  elems_nodup := by decide
  elems_complete := by decide

private lemma nonsplit_count : Nonempty (Bijection (NonSplitNodalAut three 2) (Fin 8)) := by
  let p (x : Fin 3 × Fin 3) :=
    three.sub (three.mul x.1 x.1) (three.mul 2 (three.mul x.2 x.2)) = three.one
  change Nonempty (Bijection ({x // p x} × Bool) (Fin 8))
  let _ : DecidablePred p := fun _ => inferInstanceAs (Decidable (_ = _))
  have h : Fintype.card ({x // p x} × Bool) = 8 := by decide
  exact ⟨ofEquiv (Fintype.equivFinOfCardEq h)⟩

private lemma norm_closed {K : Type} (F : FinField K) (d : K)
    (g h : NonSplitNodalAut F d) :
    ∃ hn, let _ := NonSplitNodalAut.mul g h hn; True := by
  refine ⟨?_, trivial⟩
  obtain ⟨⟨⟨a, b⟩, ha⟩, e⟩ := g
  obtain ⟨⟨⟨c, f⟩, hc⟩, t⟩ := h
  let _ := fieldOf F
  change a * a - d * (b * b) = 1 at ha
  change c * c - d * (f * f) = 1 at hc
  change
    let u := if e then -f else f
    let x := a * c + d * (b * u)
    let y := a * u + b * c
    x * x - d * (y * y) = 1
  calc
    _ = (a * a - d * (b * b)) * (c * c - d * (f * f)) := by
      cases e <;> dsimp <;> ring
    _ = 1 := by rw [ha, hc, one_mul]

private lemma noncomm :
    ∃ (g h : NonSplitNodalAut three 2) (h₁ : _) (h₂ : _),
      NonSplitNodalAut.mul g h h₁ ≠ NonSplitNodalAut.mul h g h₂ := by
  refine ⟨(⟨(0, 1), by decide⟩, false), (⟨(1, 0), by decide⟩, true),
    by decide, by decide, ?_⟩
  intro h
  have hf := congrArg (fun z : NonSplitNodalAut three 2 => z.1.1.2) h
  change (1 : Fin 3) = 2 at hf
  exact (by decide : (1 : Fin 3) ≠ 2) hf

end Examples

end Proof
end OMA.S_mo_337817

open OMA.S_mo_337817 OMA.S_mo_337817.Proof

theorem OMA.solution : type_of% @OMA.S_mo_337817.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K F m hm
    refine ⟨by simp [neronArithmeticGenus], ⟨classification F m hm, ?_⟩, count F m hm⟩
    intro g h hdet k hs hf
    exact classification_mul g h hdet k hs hf
  · intro K F B
    have hm : B + 1 ≥ 1 := by omega
    refine ⟨B + 1, hm, ?_, count F (B + 1) hm⟩
    have hpos : 0 < (F.card - 1) ^ (B + 1) :=
      Nat.pow_pos (by have := card_ge_two F; omega)
    have hle := Nat.mul_le_mul_left (2 * (B + 1)) hpos
    omega
  · exact ⟨two, three, 2, rfl, rfl, by decide,
      count two 1 (by decide), count two 3 (by decide),
      count three 1 (by decide), count three 2 (by decide), count three 3 (by decide),
      nonsplit_count, norm_closed three 2, noncomm⟩
