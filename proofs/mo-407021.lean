import OMAStatements.S_mo_407021
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Denumerable
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Lattice.Fold

namespace OMA.S_mo_407021.Helpers

variable {A B C : Type} {U : WellOrder A} {V : WellOrder B} {W : WellOrder C}

private theorem nondecreasing (U : WellOrder A) (f : A → A)
    (hf : ∀ {x y}, U.lt x y → U.lt (f x) (f y)) (x : A) : ¬ U.lt (f x) x :=
  U.wf.induction (C := fun z => ¬ U.lt (f z) z) x
    (fun z ih h => ih (f z) h (hf h))

private theorem rigid (U : WellOrder A) : ¬ ProperInitEmbed U U := by
  rintro ⟨b, ⟨e⟩⟩
  exact nondecreasing U (fun x => (e.toFun x).val) (fun h => e.strictMono h) b
    (e.toFun b).property

private theorem invMono (f : OrderIso U V) {x y : B} (h : V.lt x y) :
    U.lt (f.invFun x) (f.invFun y) := by
  rcases U.trichotomy (f.invFun x) (f.invFun y) with l | e | g
  · exact l
  · have he := congrArg f.toFun e
    rw [f.right_inv, f.right_inv] at he
    exact (V.irrefl y (he ▸ h)).elim
  · have hg := f.strictMono g
    rw [f.right_inv, f.right_inv] at hg
    exact (V.irrefl x (V.trans h hg)).elim

private theorem isoBound (f g : OrderIso U V) (x : A) :
    ¬ V.lt (f.toFun x) (g.toFun x) := by
  intro h
  have t := invMono g h
  rw [g.left_inv] at t
  exact nondecreasing U (fun z => g.invFun (f.toFun z))
    (fun l => invMono g (f.strictMono l)) x t

private theorem uniqueIso (f g : OrderIso U V) (x : A) : f.toFun x = g.toFun x :=
  ((V.trichotomy _ _).resolve_left (isoBound f g x)).resolve_right (isoBound g f x)

private def chain (e : OrderEmbed U V) (d : OrderEmbed V W) : OrderEmbed U W where
  toFun x := d.toFun (e.toFun x)
  strictMono h := d.strictMono (e.strictMono h)

private def lex : WellOrder (Nat × Nat) where
  lt x y := toLex x < toLex y
  irrefl x := lt_irrefl _
  trans h k := lt_trans h k
  trichotomy x y := by
    rcases lt_trichotomy (toLex x) (toLex y) with h | h | h
    · exact .inl h
    · exact .inr (.inl (congrArg ofLex h))
    · exact .inr (.inr h)
  wf := InvImage.wf toLex wellFounded_lt

private theorem firstLt {x y : Nat × Nat} (h : x.1 < y.1) : lex.lt x y :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

private def copyOrder (U : WellOrder A) (e : Nat ≃ A) : WellOrder Nat where
  lt x y := U.lt (e x) (e y)
  irrefl _ := U.irrefl _
  trans l r := U.trans l r
  trichotomy x y := (U.trichotomy (e x) (e y)).imp_right fun h =>
    h.imp_left (fun l => e.injective l)
  wf := InvImage.wf e U.wf

private theorem copySeg (b : Nat × Nat) (hb : 0 < b.1) :
    ∃ T : WellOrder Nat, Nonempty (OrderEmbed T (initSeg lex b)) ∧
      Nonempty (OrderEmbed (initSeg lex b) T) := by
  let D := {x // lex.lt x b}
  let _ : Infinite D := Infinite.of_injective
    (fun n : Nat => (⟨(0, n), firstLt hb⟩ : D))
    (fun _ _ h => congrArg (fun p : D => p.val.2) h)
  obtain ⟨e⟩ : Nonempty (Nat ≃ D) := nonempty_equiv_of_countable
  refine ⟨copyOrder (initSeg lex b) e, ⟨⟨e, fun h => h⟩⟩, ⟨⟨e.symm, ?_⟩⟩⟩
  intro x y h
  change (initSeg lex b).lt (e (e.symm x)) (e (e.symm y))
  simpa only [e.apply_symm_apply] using h

private def extendSeg {x y : A} (h : U.lt x y) : OrderEmbed (initSeg U x) (initSeg U y) where
  toFun p := ⟨p.val, U.trans p.property h⟩
  strictMono l := l

private def system (c : Nat → Nat × Nat) (pos : ∀ n, 0 < (c n).1)
    (inc : ∀ n, lex.lt (c n) (c (n + 1))) : AdmRecSystem where
  baseDom := Nat
  base := natWO
  nextDom := Nat × Nat
  nextAdm := lex
  base_lt_next := ⟨c 0, ⟨⟨fun n => ⟨(0, n), firstLt (pos 0)⟩,
    fun h => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)⟩⟩⟩
  RecWO T := ∃ i, Nonempty (OrderEmbed T (initSeg lex (c i)))
  rec_base := ⟨0, ⟨⟨fun n => ⟨(0, n), firstLt (pos 0)⟩,
    fun h => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)⟩⟩⟩
  rec_lt_next _ h := by
    obtain ⟨i, e⟩ := h
    exact ⟨c i, e⟩
  rec_closed_succ T h := by
    obtain ⟨i, ⟨e⟩⟩ := h
    obtain ⟨R, a, ⟨d⟩⟩ := copySeg _ (pos (i + 1))
    let f := chain e (extendSeg (U := lex) (inc i))
    let p : {x // lex.lt x (c (i + 1))} := ⟨c i, inc i⟩
    refine ⟨R, ⟨i + 1, a⟩, d.toFun p, ⟨⟨fun x => ⟨d.toFun (f.toFun x), ?_⟩,
      fun l => d.strictMono (f.strictMono l)⟩⟩⟩
    exact d.strictMono (x := f.toFun x) (y := p) (e.toFun x).property

private theorem cofinalSystem : ∃ S : AdmRecSystem, IsGandy S := by
  let c := fun n : Nat => (n + 1, 0)
  have pos : ∀ i, 0 < (c i).1 := fun i => Nat.succ_pos i
  have inc : ∀ i, lex.lt (c i) (c (i + 1)) := fun i => firstLt (Nat.lt_succ_self _)
  refine ⟨system c pos inc, ?_⟩
  intro b
  change Nat × Nat at b
  obtain ⟨T, a, ⟨d⟩⟩ := copySeg _ (pos b.1)
  have h : lex.lt b (c b.1) := firstLt (Nat.lt_succ_self _)
  exact ⟨T, ⟨b.1, a⟩, ⟨chain (extendSeg (U := lex) h) d⟩⟩

private theorem boundedSystem :
    ∃ S : AdmRecSystem, ¬ IsGandy S ∧
      ∃ b : S.nextDom, ∀ T, S.RecWO T → Nonempty (OrderEmbed T (initSeg S.nextAdm b)) := by
  let c := fun n : Nat => (1, n)
  have pos : ∀ i, 0 < (c i).1 := fun _ => Nat.zero_lt_one
  have inc : ∀ i, lex.lt (c i) (c (i + 1)) := fun i =>
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, Nat.lt_succ_self i⟩)
  let b : Nat × Nat := (2, 0)
  have hb : ∀ i, lex.lt (c i) b := fun _ => firstLt (Nat.lt_succ_self 1)
  refine ⟨system c pos inc, ?_, b, ?_⟩
  · intro hg
    obtain ⟨T, ⟨i, ⟨e⟩⟩, ⟨d⟩⟩ := hg b
    let f : OrderEmbed (initSeg lex b) (initSeg lex (c i)) := chain d e
    apply rigid (initSeg lex b)
    exact ⟨⟨c i, hb i⟩, ⟨⟨fun x => ⟨(extendSeg (U := lex) (hb i)).toFun (f.toFun x),
      (f.toFun x).property⟩, fun h => f.strictMono h⟩⟩⟩
  · rintro T ⟨i, ⟨e⟩⟩
    exact ⟨chain e (extendSeg (U := lex) (hb i))⟩

variable {α : Type} (S : AlphaCompSystem α) (X : α → Bool)

private theorem finiteEq (Y : α → Bool) (n : Nat) (h : S.degEq X Y) :
    S.degEq (iterJump S X (finNot n)) (iterJump S Y (finNot n)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨S.jump_mono ih.1, S.jump_mono ih.2⟩

private theorem jumpBound {a b : OrdNot} (hv : IsValidNot b) (h : NotLt a b) :
    S.le (S.jump (iterJump S X a)) (iterJump S X b) := by
  induction b generalizing a with
  | zero => cases h
  | succ b ih =>
    cases h with
    | succ_self => exact S.le_refl _
    | succ_trans l => exact S.jump_mono (S.le_trans (S.le_jump _) (ih hv l))
  | lim f ih =>
    rw [IsValidNot] at hv
    have ub := S.join_ub (fun j => iterJump S X (f j))
    cases h with
    | lim_mem _ i => exact S.le_trans (ih (i + 1) (hv.1 _) (hv.2 i)) (ub (i + 1))
    | lim_trans i l => exact S.le_trans (ih i (hv.1 i) l) (ub i)

private theorem strictJump (a b : OrdNot) (hv : IsValidNot b) (h : NotLt a b) :
    S.degLt (iterJump S X a) (iterJump S X b) := by
  have t := jumpBound S X hv h
  exact ⟨S.le_trans (S.le_jump _) t, fun l => S.jump_strict _ (S.le_trans t l)⟩

private theorem effective {a b : OrdNot} (h : EffLe S a b) :
    S.le (iterJump S X a) (iterJump S X b) := by
  induction h with
  | zero => exact S.le_refl X
  | succ _ ih => exact S.jump_mono ih
  | @lim f g r hr hu =>
    exact S.le_trans (S.join_uni_mono (hu X))
      (S.join_reindex (fun i => iterJump S X (g i)) hr)

private theorem validFin (n : Nat) : IsValidNot (finNot n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

private theorem representsRank (n : Nat) {D : Type} (T : WellOrder D) (r : D → Nat)
    (lt : ∀ x y, T.lt x y ↔ r x < r y) (bound : ∀ x, r x < n)
    (full : ∀ k, k < n → ∃ x, r x = k) : Represents (finNot n) T := by
  induction n generalizing D with
  | zero => exact fun x => Nat.not_lt_zero _ (bound x)
  | succ n ih =>
    obtain ⟨m, hm⟩ := full n (Nat.lt_succ_self n)
    refine ⟨m, ?_, ih (initSeg T m) (fun x => r x.val) (fun x y => lt x.val y.val) ?_ ?_⟩
    · intro x hx
      rcases T.trichotomy x m with h | h | h
      · exact h
      · exact (hx h).elim
      · have l := (lt m x).mp h
        have u := bound x
        omega
    · intro x
      exact hm ▸ (lt x.val m).mp x.property
    · intro k hk
      obtain ⟨x, e⟩ := full k (Nat.lt_succ_of_lt hk)
      exact ⟨⟨x, (lt x m).mpr (by omega)⟩, e⟩

private theorem representsFin (n : Nat) : Represents (finNot n) (initSeg natWO n) :=
  representsRank n _ Subtype.val (fun _ _ => Iff.rfl) (fun x => x.property)
    (fun k hk => ⟨⟨k, hk⟩, rfl⟩)

private def seqNot (k : Nat) : OrdNot := .lim (fun i => finNot (k + i))

private theorem seqValid (k : Nat) : IsValidNot (seqNot k) :=
  ⟨fun i => validFin (k + i), fun i => NotLt.succ_self (finNot (k + i))⟩

private theorem seqRep (k : Nat) : Represents (seqNot k) natWO :=
  ⟨fun i => ⟨k + i, representsFin _⟩,
    fun x => ⟨x + 1, k + (x + 1), show x < k + (x + 1) by omega, representsFin _⟩⟩

private def encode (f : Nat → Nat) (m : Nat) : Bool :=
  decide ((Nat.unpair m).2 = f (Nat.unpair m).1)

private theorem encInj : Function.Injective encode := by
  intro f g h
  funext i
  have t := congrFun h (Nat.pair i (f i))
  simpa [encode, Nat.unpair_pair] using t

private noncomputable def readFn := Function.invFun encode

private theorem readEnc (f : Nat → Nat) : readFn (encode f) = f :=
  Function.leftInverse_invFun encInj f

private noncomputable def diagonal (F : Nat → Nat → Bool) (n : Nat) : Nat :=
  (Finset.range (n + 1)).sup (fun i => readFn (F i) n)

private theorem diagBound (F : Nat → Nat → Bool) {i n : Nat} (h : i ≤ n) :
    readFn (F i) n ≤ diagonal F n :=
  Finset.le_sup (f := fun j => readFn (F j) n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

private theorem diagLeast (F : Nat → Nat → Bool) {n b : Nat}
    (h : ∀ i, i ≤ n → readFn (F i) n ≤ b) : diagonal F n ≤ b :=
  Finset.sup_le_iff.mpr fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private noncomputable def domSys : AlphaCompSystem Nat where
  le X Y := ∃ N : Nat, ∀ n, N ≤ n → readFn X n ≤ readFn Y n
  le_refl _ := ⟨0, fun _ _ => le_rfl⟩
  le_trans := by
    rintro X Y Z ⟨m, h⟩ ⟨k, l⟩
    exact ⟨max m k, fun n hn =>
      (h n (le_max_left _ _ |>.trans hn)).trans (l n (le_max_right _ _ |>.trans hn))⟩
  UniLe F G := ∃ N : Nat, ∀ i n, N ≤ n → readFn (F i) n ≤ readFn (G i) n
  uniLe_refl _ := ⟨0, fun _ _ _ => le_rfl⟩
  uniLe_trans := by
    rintro F G H ⟨m, h⟩ ⟨k, l⟩
    exact ⟨max m k, fun i n hn =>
      (h i n (le_max_left _ _ |>.trans hn)).trans (l i n (le_max_right _ _ |>.trans hn))⟩
  uniLe_const := by
    rintro X Y ⟨m, h⟩
    exact ⟨m, fun _ => h⟩
  CompFn r := r = id
  compFn_id := rfl
  compFn_comp := by
    rintro f g rfl rfl
    rfl
  jump X := encode (fun n => readFn X n + 1)
  le_jump X := ⟨0, fun n _ => by rw [readEnc]; exact Nat.le_succ _⟩
  jump_strict X := by
    rintro ⟨m, h⟩
    have l := h m le_rfl
    rw [readEnc] at l
    exact Nat.not_succ_le_self _ l
  jump_mono := by
    rintro X Y ⟨m, h⟩
    exact ⟨m, fun n hn => by rw [readEnc, readEnc]; exact Nat.succ_le_succ (h n hn)⟩
  uniLe_jump := by
    rintro F G ⟨m, h⟩
    exact ⟨m, fun i n hn => by rw [readEnc, readEnc]; exact Nat.succ_le_succ (h i n hn)⟩
  join F := encode (diagonal F)
  join_ub F i := ⟨i, fun n hn => by rw [readEnc]; exact diagBound F hn⟩
  join_uni_mono := by
    rintro F G ⟨m, h⟩
    refine ⟨m, fun n hn => ?_⟩
    rw [readEnc, readEnc]
    exact diagLeast F (fun i hi => (h i n hn).trans (diagBound G hi))
  join_reindex := by
    rintro F r rfl
    exact ⟨0, fun _ _ => le_rfl⟩

private def baseOracle := encode (fun _ => 0)

private theorem readFinite (k n : Nat) :
    readFn (iterJump domSys baseOracle (finNot k)) n = k := by
  induction k with
  | zero => exact congrFun (readEnc (fun _ => 0)) n
  | succ k ih =>
    change readFn (encode (fun j => readFn (iterJump domSys baseOracle (finNot k)) j + 1)) n
      = k + 1
    rw [readEnc, ih]

private theorem readLimit (k n : Nat) :
    readFn (iterJump domSys baseOracle (seqNot k)) n = k + n := by
  let F := fun i => iterJump domSys baseOracle (finNot (k + i))
  change readFn (encode (diagonal F)) n = k + n
  rw [readEnc]
  apply Nat.le_antisymm
  · apply diagLeast
    intro i hi
    exact (readFinite (k + i) n).le.trans (Nat.add_le_add_left hi k)
  · exact (readFinite (k + n) n).ge.trans (diagBound F le_rfl)

private theorem separate :
    ¬ domSys.degEq (iterJump domSys baseOracle (seqNot 0))
      (iterJump domSys baseOracle (seqNot 1)) := by
  intro h
  obtain ⟨m, hm⟩ := h.2
  have t := hm m le_rfl
  rw [readLimit, readLimit] at t
  omega

end OMA.S_mo_407021.Helpers

open OMA.S_mo_407021.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_407021.main :=
  ⟨fun U => rigid U, fun f g x => uniqueIso f g x,
    cofinalSystem, boundedSystem,
    fun S X Y n => finiteEq S X Y n,
    fun S X a b => strictJump S X a b,
    fun S X _ _ h => ⟨effective S X h.1, effective S X h.2⟩,
    ⟨domSys, baseOracle, seqNot 0, seqNot 1, seqValid 0, seqValid 1,
      seqRep 0, seqRep 1, separate⟩⟩
