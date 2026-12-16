import OMAStatements.S_mo_299149

open OMA.S_mo_299149

namespace OMA.S_mo_299149.Sol

private theorem elim_shift (c : SetCoding) (d k : Nat) (p : TwoSortedForm) :
    elimSort c (shift2 d k p) = shift1 d k (elimSort c p) := by
  have hz (n : Nat) : shiftIdx d (n + 1) 0 = 0 := by simp [shiftIdx]
  induction p generalizing k <;>
    simp only [shift2, elimSort, shift1, c.shift_dom, c.shift_isZero, c.shift_isSucc,
      c.shift_isAdd, c.shift_isMul, hz, *]

private theorem elim_subst (c : SetCoding) (k v : Nat) (p : TwoSortedForm) :
    elimSort c (subst2 k v p) = subst1 k v (elimSort c p) := by
  have hz (n w : Nat) : substIdx (n + 1) (w + 1) 0 = 0 := by simp [substIdx]
  induction p generalizing k v <;>
    simp only [subst2, elimSort, subst1, c.subst_dom, c.subst_isZero, c.subst_isSucc,
      c.subst_isAdd, c.subst_isMul, hz, *]

private theorem elim_embed (c : SetCoding) (p : SetForm) :
    elimSort c (embed1 p) = p := by
  induction p <;> simp only [embed1, elimSort, *]

private theorem embed_shift (d k : Nat) (p : SetForm) :
    embed1 (shift1 d k p) = shift2 d k (embed1 p) := by
  induction p generalizing k <;> simp only [shift1, embed1, shift2, *]

private theorem embed_subst (k v : Nat) (p : SetForm) :
    embed1 (subst1 k v p) = subst2 k v (embed1 p) := by
  induction p generalizing k v <;> simp only [subst1, embed1, subst2, *]

variable {S : SetForm → Prop} {Z : TwoSortedForm → Prop}

private theorem lower (c : SetCoding) (hax : ∀ p, Z p → IProv1 S (elimSort c p))
    (p : TwoSortedForm) (h : IProv2 Z p) : IProv1 S (elimSort c p) := by
  induction h with
  | ax hz => exact hax _ hz
  | k => exact IProv1.k
  | s => exact IProv1.s
  | efq => exact IProv1.efq
  | andIntro => exact IProv1.andIntro
  | andElimL => exact IProv1.andElimL
  | andElimR => exact IProv1.andElimR
  | orIntroL => exact IProv1.orIntroL
  | orIntroR => exact IProv1.orIntroR
  | orElim => exact IProv1.orElim
  | allSElim v =>
    simp only [elimSort, elim_subst]
    exact IProv1.allElim v
  | allSIntro _ ih | allNIntro _ ih =>
    simp only [elimSort, elim_shift] at ih ⊢
    exact IProv1.allIntro ih
  | exSIntro v =>
    simp only [elimSort, elim_subst]
    exact IProv1.exIntro v
  | exSElim _ ih | exNElim _ ih =>
    simp only [elimSort, elim_shift] at ih ⊢
    exact IProv1.exElim ih
  | @allNElim p v =>
    simpa only [elimSort, elim_subst, subst1, c.subst_dom, show substIdx 0 v 0 = v by rfl]
      using (IProv1.allElim (S := S) (p := .imp (c.dom 0) (elimSort c p)) v)
  | @exNIntro p v =>
    simpa only [elimSort, elim_subst, subst1, c.subst_dom, show substIdx 0 v 0 = v by rfl]
      using (IProv1.exIntro (S := S) (p := .and (c.dom 0) (elimSort c p)) v)
  | mp _ _ ih₁ ih₂ => exact IProv1.mp ih₁ ih₂

private theorem liftProof (hax : ∀ p, S p → IProv2 Z (embed1 p))
    (p : SetForm) (h : IProv1 S p) : IProv2 Z (embed1 p) := by
  induction h with
  | ax hs => exact hax _ hs
  | k => exact IProv2.k
  | s => exact IProv2.s
  | efq => exact IProv2.efq
  | andIntro => exact IProv2.andIntro
  | andElimL => exact IProv2.andElimL
  | andElimR => exact IProv2.andElimR
  | orIntroL => exact IProv2.orIntroL
  | orIntroR => exact IProv2.orIntroR
  | orElim => exact IProv2.orElim
  | allElim v =>
    simp only [embed1, embed_subst]
    exact IProv2.allSElim v
  | allIntro _ ih =>
    simp only [embed1, embed_shift] at ih ⊢
    exact IProv2.allSIntro ih
  | exIntro v =>
    simp only [embed1, embed_subst]
    exact IProv2.exSIntro v
  | exElim _ ih =>
    simp only [embed1, embed_shift] at ih ⊢
    exact IProv2.exSElim ih
  | mp _ _ ih₁ ih₂ => exact IProv2.mp ih₁ ih₂

private theorem transfer (c : SetCoding)
    (up : ∀ p, S p → IProv2 Z (embed1 p))
    (down : ∀ p, Z p → IProv1 S (elimSort c p))
    (bridge : ∀ p, IProv2 Z (iff2 (embedA p) (embed1 (arithCode c p))))
    (p : ArithForm) : IProv1 S (arithCode c p) ↔ IProv2 Z (embedA p) := by
  refine ⟨fun h => ?_, lower c down (embedA p)⟩
  have back : IProv2 Z (.imp (embed1 (arithCode c p)) (embedA p)) :=
    IProv2.mp IProv2.andElimR (bridge p)
  exact IProv2.mp back (liftProof up _ h)

private theorem cons_map {α β : Type} (f : α → β) (a : α) (ρ : Nat → α) :
    (fun n => f (consEnv a ρ n)) = consEnv (f a) (fun n => f (ρ n)) := by
  funext n
  cases n <;> rfl

private theorem categoricity {α β : Type} (P : PeanoStructure α) (Q : PeanoStructure β) :
    ∃ f : α → β, ∃ g : β → α,
      (∀ x, g (f x) = x) ∧
      (∀ y, f (g y) = y) ∧
      f P.zero = Q.zero ∧
      (∀ x, f (P.succ x) = Q.succ (f x)) ∧
      (∀ x y, f (P.add x y) = Q.add (f x) (f y)) ∧
      (∀ x y, f (P.mul x y) = Q.mul (f x) (f y)) ∧
      (∀ h : α → β, h P.zero = Q.zero → (∀ x, h (P.succ x) = Q.succ (h x)) → ∀ x, h x = f x) ∧
      (∀ p ρ, evalArith P.toArithStructure ρ p ↔
              evalArith Q.toArithStructure (fun n => f (ρ n)) p) := by
  let f : α → β := P.primRec Q.zero (fun _ b => Q.succ b)
  let g : β → α := Q.primRec P.zero (fun _ a => P.succ a)
  have fz : f P.zero = Q.zero := P.primRec_zero _ _
  have fs : ∀ x, f (P.succ x) = Q.succ (f x) := fun x => P.primRec_succ _ _ x
  have gz : g Q.zero = P.zero := Q.primRec_zero _ _
  have gs : ∀ y, g (Q.succ y) = P.succ (g y) := fun y => Q.primRec_succ _ _ y
  have gf : ∀ x, g (f x) = x :=
    P.ind (fun x => g (f x) = x) (by rw [fz, gz]) (fun x ih => by rw [fs, gs, ih])
  have fg : ∀ y, f (g y) = y :=
    Q.ind (fun y => f (g y) = y) (by rw [gz, fz]) (fun y ih => by rw [gs, fs, ih])
  have inj (x y : α) : f x = f y ↔ x = y := by
    refine ⟨fun h => ?_, congrArg f⟩
    exact (gf x).symm.trans ((congrArg g h).trans (gf y))
  have fa : ∀ x y, f (P.add x y) = Q.add (f x) (f y) := fun x =>
    P.ind (fun y => f (P.add x y) = Q.add (f x) (f y))
      (by rw [P.add_zero, fz, Q.add_zero])
      (fun y ih => by rw [P.add_succ, fs, ih, fs, Q.add_succ])
  have fm : ∀ x y, f (P.mul x y) = Q.mul (f x) (f y) := fun x =>
    P.ind (fun y => f (P.mul x y) = Q.mul (f x) (f y))
      (by rw [P.mul_zero, fz, Q.mul_zero])
      (fun y ih => by rw [P.mul_succ, fa, ih, fs, Q.mul_succ])
  refine ⟨f, g, gf, fg, fz, fs, fa, fm, ?_, ?_⟩
  · intro h h0 hs
    exact P.ind (fun x => h x = f x) (by rw [h0, fz]) (fun x ih => by rw [hs, fs, ih])
  · intro p ρ
    induction p generalizing ρ with
    | all p ih =>
      simp only [evalArith]
      constructor
      · intro h b
        have hb := (ih (consEnv (g b) ρ)).mp (h (g b))
        rwa [cons_map, fg] at hb
      · intro h a
        apply (ih (consEnv a ρ)).mpr
        rw [cons_map]
        exact h (f a)
    | ex p ih =>
      simp only [evalArith]
      constructor
      · intro ⟨a, ha⟩
        refine ⟨f a, ?_⟩
        rw [← cons_map]
        exact (ih (consEnv a ρ)).mp ha
      · intro ⟨b, hb⟩
        refine ⟨g b, (ih (consEnv (g b) ρ)).mpr ?_⟩
        rwa [cons_map, fg]
    | imp p q ih jh | and p q ih jh | or p q ih jh =>
      simp only [evalArith, ih, jh]
    | _ => simp only [evalArith, ← fz, ← fs, ← fa, ← fm, inj]

private def peanoOfEquiv {α : Type} (toNat : α → Nat) (ofNat : Nat → α)
    (left_inv : ∀ x, ofNat (toNat x) = x)
    (right_inv : ∀ n, toNat (ofNat n) = n) : PeanoStructure α where
  zero := ofNat 0
  succ x := ofNat (toNat x + 1)
  add x y := ofNat (toNat x + toNat y)
  mul x y := ofNat (toNat x * toNat y)
  succ_ne_zero x h := by
    have h' := congrArg toNat h
    rw [right_inv, right_inv] at h'
    exact Nat.succ_ne_zero _ h'
  succ_inj x y h := by
    have h' := congrArg toNat h
    rw [right_inv, right_inv] at h'
    have h'' : toNat x = toNat y := Nat.succ.inj h'
    rw [← left_inv x, ← left_inv y, h'']
  add_zero x := by rw [right_inv, Nat.add_zero, left_inv]
  add_succ x y := by rw [right_inv, right_inv, Nat.add_succ]
  mul_zero x := by rw [right_inv, Nat.mul_zero]
  mul_succ x y := by rw [right_inv, right_inv, Nat.mul_succ]
  ind P h0 hs x := by
    rw [← left_inv x]
    induction toNat x with
    | zero => exact h0
    | succ n ih =>
      have step := hs (ofNat n) ih
      rw [right_inv] at step
      exact step
  primRec z s x := Nat.rec z (fun n acc => s (ofNat n) acc) (toNat x)
  primRec_zero z s := by
    rw [right_inv]
    rfl
  primRec_succ z s x := by
    rw [right_inv]
    change s (ofNat (toNat x)) (Nat.rec z (fun n acc => s (ofNat n) acc) (toNat x)) =
      s x (Nat.rec z (fun n acc => s (ofNat n) acc) (toNat x))
    rw [left_inv]

private theorem card_vN (n : Nat) : hfCard (vN n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vN]
    cases h : vN n with
    | mk xs =>
      rw [h] at ih
      exact congrArg Nat.succ ih

private def depth : HFTree → Nat
  | .mk [t] => depth t + 1
  | .mk _ => 0

private theorem depth_zermelo (n : Nat) : depth (zermelo n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zermelo, depth, ih]

private def pv : PeanoStructure VNNum :=
  peanoOfEquiv (fun x => hfCard x.1) (fun n => ⟨vN n, n, rfl⟩)
    (fun ⟨t, n, hn⟩ => by
      apply Subtype.ext
      dsimp
      rw [← hn, card_vN])
    card_vN

private def pz : PeanoStructure ZermeloNum :=
  peanoOfEquiv (fun x => depth x.1) (fun n => ⟨zermelo n, n, rfl⟩)
    (fun ⟨t, n, hn⟩ => by
      apply Subtype.ext
      dsimp
      rw [← hn, depth_zermelo])
    depth_zermelo

private theorem ti_nat : TIPrinciple (fun m n : Nat => m < n) := by
  intro P step x
  exact Nat.strongRecOn x step

private theorem ti_lex : TIPrinciple lexLt := by
  intro P step x
  have aux : ∀ a b : Nat, P (a, b) := by
    apply ti_nat (fun a => ∀ b : Nat, P (a, b))
    intro a ia
    apply ti_nat (fun b => P (a, b))
    intro b ib
    apply step (a, b)
    intro ⟨c, d⟩ h
    change c < a ∨ (c = a ∧ d < b) at h
    rcases h with h | ⟨rfl, h⟩
    · exact ia c h d
    · exact ib d h
  exact aux x.1 x.2

private theorem shift_cons (k a : Nat) (ρ : Nat → Nat) :
    (fun x => consEnv a ρ (shiftIdx 1 (k + 1) x)) =
      consEnv a (fun x => ρ (shiftIdx 1 k x)) := by
  funext x
  cases x with
  | zero => rfl
  | succ n =>
    have e : shiftIdx 1 (k + 1) (n + 1) = shiftIdx 1 k n + 1 := by
      unfold shiftIdx
      repeat' first | split | omega
    rw [e]
    rfl

private theorem subst_cons (k v a : Nat) (ρ : Nat → Nat) :
    (fun x => consEnv a ρ (substIdx (k + 1) (v + 1) x)) =
      consEnv a (fun x => ρ (substIdx k v x)) := by
  funext x
  cases x with
  | zero => rfl
  | succ n =>
    have e : substIdx (k + 1) (v + 1) (n + 1) = substIdx k v n + 1 := by
      unfold substIdx
      repeat' first | split | omega
    rw [e]
    rfl

private theorem eval_shift (k : Nat) (ρ : Nat → Nat) (p : ArithForm) :
    evalArith natPeano.toArithStructure ρ (shiftA 1 k p) ↔
      evalArith natPeano.toArithStructure (fun x => ρ (shiftIdx 1 k x)) p := by
  induction p generalizing k ρ <;> simp only [shiftA, evalArith, *, shift_cons]

private theorem eval_subst (k v : Nat) (ρ : Nat → Nat) (p : ArithForm) :
    evalArith natPeano.toArithStructure ρ (substA k v p) ↔
      evalArith natPeano.toArithStructure (fun x => ρ (substIdx k v x)) p := by
  induction p generalizing k v ρ <;> simp only [substA, evalArith, *, subst_cons]

private theorem shift_zero (a : Nat) (ρ : Nat → Nat) (p : ArithForm) :
    evalArith natPeano.toArithStructure (consEnv a ρ) (shiftA 1 0 p) ↔
      evalArith natPeano.toArithStructure ρ p := by
  rw [eval_shift]
  rfl

private theorem subst_zero (v : Nat) (ρ : Nat → Nat) (p : ArithForm) :
    evalArith natPeano.toArithStructure ρ (substA 0 v p) ↔
      evalArith natPeano.toArithStructure (consEnv (ρ v) ρ) p := by
  have e : (fun x => ρ (substIdx 0 v x)) = consEnv (ρ v) ρ := by
    funext x
    cases x <;> rfl
  rw [eval_subst, e]

private theorem sound (p : ArithForm) (h : IProv HAStarAxioms p) :
    ∀ ρ, evalArith natPeano.toArithStructure ρ p := by
  induction h with
  | ax ha => exact ha
  | k => intro ρ hp _; exact hp
  | s => intro ρ h₁ h₂ hp; exact h₁ hp (h₂ hp)
  | efq => intro ρ hf; exact False.elim hf
  | andIntro => intro ρ hp hq; exact ⟨hp, hq⟩
  | andElimL => intro ρ h; exact h.1
  | andElimR => intro ρ h; exact h.2
  | orIntroL => intro ρ hp; exact Or.inl hp
  | orIntroR => intro ρ hq; exact Or.inr hq
  | orElim => intro ρ h₁ h₂ hor; exact hor.elim h₁ h₂
  | allElim v =>
    intro ρ hall
    exact (subst_zero v ρ _).mpr (hall (ρ v))
  | allIntro _ ih =>
    intro ρ hp a
    exact ih (consEnv a ρ) ((shift_zero a ρ _).mpr hp)
  | exIntro v =>
    intro ρ hp
    exact ⟨ρ v, (subst_zero v ρ _).mp hp⟩
  | exElim _ ih =>
    intro ρ ⟨a, ha⟩
    exact (shift_zero a ρ _).mp (ih (consEnv a ρ) ha)
  | mp _ _ ih₁ ih₂ =>
    intro ρ
    exact ih₁ ρ (ih₂ ρ)

end OMA.S_mo_299149.Sol

open OMA.S_mo_299149.Sol

theorem OMA.solution : type_of% @OMA.S_mo_299149.main := by
  refine ⟨?_, ?_, ?_, @categoricity, ?_, ?_, ti_nat, ti_lex, sound, ?_, ?_⟩
  · intro c S Z hax
    refine ⟨lower c hax, ?_⟩
    intro p h
    have hp := lower c hax _ h
    rwa [elim_embed] at hp
  · intro c T S Z up down cons bridge p
    have e := transfer c up down bridge p
    exact ⟨e, e.trans (cons p)⟩
  · intro c₁ c₂ S Z up down₁ down₂ b₁ b₂ p
    exact (transfer c₁ up down₁ b₁ p).trans (transfer c₂ up down₂ b₂ p).symm
  · obtain ⟨f, _, _, _, _, _, _, _, _, heval⟩ := categoricity pv pz
    refine ⟨pv, pz, f, rfl, rfl, ?_, heval⟩
    intro h
    have hc : 2 = 1 := congrArg hfCard h
    omega
  · constructor
    · intro ρ
      exact ⟨false, true, false, rfl, rfl, rfl, rfl⟩
    · intro ρ ⟨x, y, z, hx, hxy, hyz, hzx⟩
      simp only [evalArith, consEnv, natPeano] at hx hxy hyz hzx
      omega
  · intro h
    exact sound .bot h (fun _ => 0)
  · intro c S Z up down cons bridge h
    have e := (transfer c up down bridge .bot).trans (cons .bot)
    exact sound .bot (e.mp h) (fun _ => 0)
