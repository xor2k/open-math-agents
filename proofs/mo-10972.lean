import OMAStatements.S_mo_10972

namespace OMA.S_mo_10972.Sol

variable {a b q r u v : Ty} {σ : Type}

private def substAsk (g : Code u v q r) : ∀ {a b}, Code q r a b → Code u v a b
  | _, _, .ident => .ident
  | _, _, .const x => .const x
  | _, _, .prim p => .prim p
  | _, _, .fst => .fst
  | _, _, .snd => .snd
  | _, _, .seq f h => .seq (substAsk g f) (substAsk g h)
  | _, _, .pair f h => .pair (substAsk g f) (substAsk g h)
  | _, _, .branch t y n => .branch (substAsk g t) (substAsk g y) (substAsk g n)
  | _, _, .loop c w i s => .loop (substAsk g c) (substAsk g w) (substAsk g i) (substAsk g s)
  | _, _, .ask => g

private theorem run_subst {g : Code u v q r} {o : Oracle q r σ} {z : Oracle u v σ}
    (hg : ∀ x s, g.run z x s = o x s) (c : Code q r a b) (x : a.Val) (s : σ) :
    (substAsk g c).run z x s = c.run o x s := by
  induction c generalizing s with
  | loop cnt wd ini step hc hw hi hs =>
    have h : ∀ y, (substAsk g step).run z y = step.run o y := fun y => funext (hs y)
    simp only [substAsk, Code.run, hc, hw, hi, h]
  | _ => simp only [substAsk, Code.run, *]

private theorem loop_fst {β : Type}
    {f : β → Unit → β × Unit} {g : β → σ → β × σ}
    (h : ∀ x s, (g x s).1 = (f x ()).1) (clip : β → β) (start : β) (s : σ) (n : ℕ) :
    (runLoop g clip start s n).1 = (runLoop f clip start () n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runLoop, h, ih]

private theorem subst_fst {g : Code u v q r} {o : Oracle q r Unit} {z : Oracle u v σ}
    (hg : ∀ x s, (g.run z x s).1 = (o x ()).1) (c : Code q r a b) (x : a.Val) (s : σ) :
    ((substAsk g c).run z x s).1 = (c.run o x ()).1 := by
  induction c generalizing s with
  | seq f h hf hh =>
    simp only [substAsk, Code.run, hh, hf]
  | pair f h hf hh =>
    simp only [substAsk, Code.run, hh, hf]
  | branch t y n ht hy hn =>
    simp only [substAsk, Code.run, ht]
    split
    · exact hy x _
    · exact hn x _
  | loop cnt wd ini step hc hw hi hs =>
    simp only [substAsk, Code.run, hc, hw, hi]
    exact loop_fst (f := fun i => step.run o (x, i)) (fun i t => hs (x, i) t) _ _ _ _
  | ask => exact hg x s
  | _ => rfl

private def liftPure (p : Pure a b) : Code q r a b := substAsk .ident p

private theorem lift_run (o : Oracle q r Unit) (p : Pure a b) (x : a.Val) (s : Unit) :
    (liftPure p).run o x s = (p.eval x, ()) := by
  unfold liftPure Pure.eval
  cases s
  exact run_subst (g := (.ident : Code q r .unit .unit)) (z := o)
    (o := fun (_ : Unit) (t : Unit) => ((), t)) (by intro y t; cases y; rfl) p x ()

private theorem transfer {L : Set Word} {o : (ℕ → Bool) → Oracle q r ℕ}
    {z : (ℕ → Bool) → Oracle u v ℕ} (g : Code u v q r)
    (h : ∀ tape x s, g.run (z tape) x s = o tape x s) :
    BoundedError L o → BoundedError L z := by
  rintro ⟨c, p, hb, hs⟩
  refine ⟨substAsk g c, p, ?_, ?_⟩
  · intro x tape
    rw [run_subst (h tape)]
    exact hb x tape
  · intro x
    have he : successes L (substAsk g c) z x (p.eval x.length) =
        successes L c o x (p.eval x.length) := by
      ext seed
      simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and, run_subst (h _)]
    rw [he]
    exact hs x

private def collect : Code .unit .bit .word .word :=
  .loop .ident .ident (.const [])
    (.seq (.pair .snd (.seq (.const ()) .ask)) (.prim .snoc))

private theorem chunk_len (tape : ℕ → Bool) (s n : ℕ) : (chunk tape s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chunk, ih]

private theorem collect_run (tape : ℕ → Bool) (req : Word) (s : ℕ) :
    collect.run (coin tape) req s = batch tape req s := by
  let step : Word → ℕ → Word × ℕ := fun w i => (w ++ [tape i], i + 1)
  have aux (n : ℕ) (hn : n ≤ req.length) :
      runLoop step (fun w => w.take req.length) [] s n = (chunk tape s n, s + n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [runLoop, ih (Nat.le_of_succ_le hn)]
      change ((chunk tape s (n+1)).take req.length, s + n + 1) = _
      rw [List.take_of_length_le (by rw [chunk_len]; exact hn)]
      rfl
  simp only [collect, Code.run, coin, Prim.eval, batch, Ty.clip, List.take_nil]
  exact aux req.length le_rfl

private theorem random_eq : BunchOfMonkeys = BPP := by
  funext L
  apply propext
  constructor
  · exact transfer collect collect_run
  · apply transfer (.seq (.const [false]) (.seq .ask (.prim .head)))
    intro tape x s
    simp [Code.run, batch, chunk, Prim.eval, coin]

private def both (p t : Pure a .bit) : Pure a .bit := .branch p t (.const false)

private theorem both_true (p t : Pure a .bit) (x : a.Val) :
    (both p t).eval x = true ↔ p.eval x = true ∧ t.eval x = true := by
  simp only [both, Pure.eval, Code.run]
  split <;> simp_all

private def pref (V : Verifier q) : Verifier (.prod q .word) where
  bound := .seq .fst V.bound
  test := both
    (.seq (.pair (.seq .fst .snd) .snd) (.prim .initialSegment))
    (.seq (.pair (.seq .fst .fst) .snd) V.test)

private def extendsTo (V : Verifier q) (x : q.Val) (p : Word) : Prop :=
  ∃ w, V.accepts x w ∧ p <+: w

private theorem pref_ask (V : Verifier q) (x : q.Val) (p : Word) (s : Unit) :
    (membership (pref V) (x, p) s).1 = true ↔ extendsTo V x p := by
  simp only [membership, decide_eq_true_eq, extendsTo]
  apply exists_congr
  intro w
  unfold Verifier.accepts pref
  rw [both_true]
  simp only [Pure.eval, Code.run, Prim.eval]
  exact ⟨fun ⟨hl, hp, ht⟩ => ⟨⟨hl, ht⟩, of_decide_eq_true hp⟩,
    fun ⟨⟨hl, ht⟩, hp⟩ => ⟨hl, decide_eq_true hp, ht⟩⟩

private def extendStep (V : Verifier q) :
    Code (.prod q .word) .bit (.prod q .word) .word :=
  .branch (liftPure V.test) .snd
    (.branch
      (.seq (.pair .fst (.seq (.pair .snd (.const false)) (.prim .snoc))) .ask)
      (.seq (.pair .snd (.const false)) (.prim .snoc))
      (.seq (.pair .snd (.const true)) (.prim .snoc)))

private def search (V : Verifier q) : Code (.prod q .word) .bit q Reply :=
  .branch (.seq (.pair .ident (.const [])) .ask)
    (.pair (.const true)
      (.loop (liftPure V.bound) (liftPure V.bound) (.const []) (extendStep V)))
    (.const (false, []))

private theorem extend_ok (V : Verifier q) (x : q.Val) (p : Word) (s : Unit)
    (k : ℕ) (h : V.accepts x p ∨ (p.length = k ∧ extendsTo V x p)) :
    let t := ((extendStep V).run (membership (pref V)) (x, p) s).1
    let z := t.take (V.bound.eval x).length
    V.accepts x z ∨ (z.length = k + 1 ∧ extendsTo V x z) := by
  simp only [extendStep, Code.run, lift_run, Prim.eval]
  split
  · next ht =>
      have hl : p.length ≤ (V.bound.eval x).length := by
        rcases h with ha | ⟨_, w, hw, hp⟩
        · exact ha.1
        · exact hp.length_le.trans hw.1
      rw [List.take_of_length_le hl]
      exact Or.inl ⟨hl, ht⟩
  · next ht =>
      rcases h with ha | ⟨hk, w, hw, hp⟩
      · exact (ht ha.2).elim
      have aux (b : Bool) (he : extendsTo V x (p ++ [b])) :
          let z := (p ++ [b]).take (V.bound.eval x).length
          z.length = k + 1 ∧ extendsTo V x z := by
        obtain ⟨u, hu, hpu⟩ := he
        dsimp only
        rw [List.take_of_length_le (hpu.length_le.trans hu.1)]
        exact ⟨by simp [hk], u, hu, hpu⟩
      right
      split
      · exact aux false ((pref_ask V x _ ()).mp (by assumption))
      · next hf =>
          apply aux true
          obtain ⟨l, rfl⟩ := hp
          cases l with
          | nil => simp only [List.append_nil] at hw; exact (ht hw.2).elim
          | cons b l =>
            have he : extendsTo V x (p ++ [b]) := ⟨_, hw, l, by simp⟩
            cases b
            · exact (hf ((pref_ask V x _ ()).mpr he)).elim
            · exact he

private theorem search_ok (V : Verifier q) (x : q.Val) (s : Unit) :
    Response V.accepts x ((search V).run (membership (pref V)) x s).1 := by
  simp only [search, Code.run, lift_run]
  split
  · next he =>
      let N := (V.bound.eval x).length
      let f := fun i => (extendStep V).run (membership (pref V)) (x, i)
      let p := fun k => (runLoop f (Ty.clip .word N) (Ty.clip .word N []) () k).1
      have inv (k : ℕ) : V.accepts x (p k) ∨ ((p k).length = k ∧ extendsTo V x (p k)) := by
        induction k with
        | zero =>
          simp only [p, runLoop, Ty.clip, List.take_nil]
          exact Or.inr ⟨rfl, (pref_ask V x _ s).mp he⟩
        | succ k ih =>
          simp only [p, runLoop]
          exact extend_ok V x (p k) _ k ih
      change V.accepts x (p N)
      rcases inv N with h | ⟨hk, w, hw, hp⟩
      · exact h
      · obtain ⟨l, rfl⟩ := hp
        have hle : (p N ++ l).length ≤ N := hw.1
        rw [List.length_append, hk] at hle
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        simpa [hl] using hw
  · next he =>
      simp only [Response, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun ⟨w, hw⟩ => he ((pref_ask V x _ s).mpr ⟨w, hw, List.nil_prefix⟩)⟩

variable {L : Set Word}

private theorem toPNP {C : q.Val → Word → Prop} (V : Verifier u)
    (g : Code u .bit q Reply) (hg : ∀ x s, Response C x (g.run (membership V) x s).1)
    (h : WithSearch L C) : PNP L := by
  obtain ⟨c, hc⟩ := h
  let o : Oracle q Reply Unit := fun x s => g.run (membership V) x s
  refine ⟨u, V, substAsk g c, ?_⟩
  intro x s
  rw [run_subst (g := g) (o := o) (z := membership V) (fun _ _ => rfl)]
  exact hc Unit o hg x s

private theorem fromPNP (V : Verifier q) (c : Code q .bit .word .bit)
    (hc : Correct L c (membership V)) (C : q.Val → Word → Prop)
    (he : ∀ x, (∃ w, C x w) ↔ ∃ w, V.accepts x w) : WithSearch L C := by
  classical
  let g : Code q Reply q .bit := .seq .ask .fst
  refine ⟨substAsk g c, ?_⟩
  intro σ o ho x s
  have hg (y : q.Val) (t : σ) : (g.run o y t).1 = (membership V y ()).1 := by
    have hr := ho y t
    simp only [g, Code.run, membership]
    unfold Response at hr
    split at hr
    · next hy =>
      rw [hy]
      exact (decide_eq_true ((he y).mp ⟨_, hr⟩)).symm
    · next hy =>
      have hn := mt (he y).mpr hr.2
      simp [hy, hn]
  rw [subst_fst (g := g) (o := membership V) (z := o) hg]
  exact hc x ()

private theorem ask_eq : AskAndReceive = PNP := by
  funext L
  apply propext
  constructor
  · rintro ⟨q, V, h⟩
    exact toPNP (pref V) (search V) (search_ok V) h
  · rintro ⟨q, V, c, hc⟩
    exact ⟨q, V, fromPNP V c hc V.accepts (fun _ => Iff.rfl)⟩

private def branches (V : Verifier q) (W : Pure (.prod q .word) Reply) : Verifier q where
  bound := V.bound
  test := both
    (both (.seq (.pair (.seq .fst V.bound) .snd) (.prim .leLength)) (.seq W .fst))
    (both (.seq (.pair (.seq W .snd) (.seq .fst V.bound)) (.prim .leLength))
      (.seq (.pair .fst (.seq W .snd)) V.test))

private theorem branches_ok (V : Verifier q) (W : Pure (.prod q .word) Reply)
    (x : q.Val) (b : Word) :
    (branches V W).accepts x b ↔
      b.length = (V.bound.eval x).length ∧ (W.eval (x, b)).1 = true ∧
        V.accepts x (W.eval (x, b)).2 := by
  unfold Verifier.accepts branches
  rw [both_true, both_true, both_true]
  simp only [Pure.eval, Code.run, Prim.eval]
  constructor
  · rintro ⟨hle, ⟨hge, hok⟩, hw, ht⟩
    exact ⟨Nat.le_antisymm hle (of_decide_eq_true hge), hok, of_decide_eq_true hw, ht⟩
  · rintro ⟨he, hok, hw, ht⟩
    exact ⟨he.le, ⟨decide_eq_true he.ge, hok⟩, decide_eq_true hw, ht⟩

private def workerSearch (V : Verifier q) (W : Pure (.prod q .word) Reply) :
    Code (.prod q .word) .bit q Reply :=
  .seq (.pair .ident (search (branches V W)))
    (.branch (.seq .snd .fst)
      (.seq (.pair .fst (.seq .snd .snd)) (liftPure W))
      (.const (false, [])))

private theorem worker_ok (V : Verifier q) (W : Pure (.prod q .word) Reply)
    (x : q.Val) (s : Unit) :
    Response (ParallelCandidates V W) x
      ((workerSearch V W).run (membership (pref (branches V W))) x s).1 := by
  have hr := search_ok (branches V W) x s
  simp only [workerSearch, Code.run, lift_run]
  unfold Response at hr
  split
  · next hb =>
    rw [if_pos hb] at hr
    obtain ⟨hl, hok, hw⟩ := (branches_ok V W x _).mp hr
    unfold Response
    rw [if_pos hok]
    exact ⟨hw, _, hl, Prod.ext hok rfl⟩
  · next hb =>
    rw [if_neg hb] at hr
    refine ⟨rfl, ?_⟩
    rintro ⟨w, hw, b, hl, hW⟩
    apply hr.2
    refine ⟨b, (branches_ok V W x b).mpr ?_⟩
    rw [hW]
    exact ⟨hl, rfl, hw⟩

private def pad (V : Verifier q) : Verifier q where
  bound := .seq (.pair V.bound (.const false)) (.prim .snoc)
  test := both (.seq (.pair .snd (.seq .fst V.bound)) (.prim .leLength)) V.test

private theorem pad_length (V : Verifier q) (x : q.Val) :
    ((pad V).bound.eval x).length = (V.bound.eval x).length + 1 := by
  simp only [pad, Pure.eval, Code.run, Prim.eval, List.length_append, List.length_singleton]

private theorem pad_ok (V : Verifier q) (x : q.Val) (w : Word) :
    (pad V).accepts x w ↔ V.accepts x w := by
  unfold Verifier.accepts
  rw [pad_length]
  unfold pad
  rw [both_true]
  simp only [Pure.eval, Code.run, Prim.eval]
  constructor
  · rintro ⟨_, hl, ht⟩
    exact ⟨of_decide_eq_true hl, ht⟩
  · rintro ⟨hl, ht⟩
    exact ⟨Nat.le_succ_of_le hl, decide_eq_true hl, ht⟩

private def decode : Pure (.prod q .word) Reply :=
  .pair (.const true)
    (.seq (.loop .snd .snd .snd
      (.branch (.seq .snd (.prim .head)) .snd (.seq .snd (.prim .tail)))) (.prim .tail))

private def encode (m : ℕ) (w : Word) : Word := List.replicate m false ++ true :: w

private theorem enc_len (m : ℕ) (w : Word) :
    (encode m w).length = m + (w.length + 1) := by
  simp [encode]

private theorem decode_ok (x : q.Val) (m : ℕ) (w : Word) :
    (decode (q := q)).eval (x, encode m w) = (true, w) := by
  let N := (encode m w).length
  let step : Word → Unit → Word × Unit := fun p s =>
    if p.headD false then (p, s) else (p.drop 1, s)
  have short (k : ℕ) : (encode (m-k) w).length ≤ N := by
    unfold N
    rw [enc_len, enc_len]
    omega
  have inv (k : ℕ) :
      runLoop step (fun p => p.take N) ((encode m w).take N) () k =
        (encode (m-k) w, ()) := by
    induction k with
    | zero =>
      rw [runLoop, List.take_of_length_le (show (encode m w).length ≤ N from le_rfl)]
      rfl
    | succ k ih =>
      rw [runLoop, ih]
      have h : step (encode (m-k) w) () = (encode (m-(k+1)) w, ()) := by
        rw [← Nat.sub_sub]
        cases m-k with
        | zero => rfl
        | succ j => simp [step, encode, List.replicate_succ]
      simp only [h, List.take_of_length_le (short (k+1))]
  have h := inv N
  have hN : m ≤ N := by
    unfold N
    rw [enc_len]
    omega
  rw [Nat.sub_eq_zero_of_le hN] at h
  simp only [decode, Pure.eval, Code.run, Prim.eval, Ty.clip]
  change (true, (runLoop step (fun p => p.take N) ((encode m w).take N) () N).1.drop 1) =
    (true, w)
  rw [h]
  rfl

private theorem parallel_eq : Parallel = PNP := by
  funext L
  apply propext
  constructor
  · rintro ⟨q, V, W, h⟩
    exact toPNP (pref (branches V W)) (workerSearch V W) (worker_ok V W) h
  · rintro ⟨q, V, c, hc⟩
    refine ⟨q, pad V, decode, fromPNP V c hc _ ?_⟩
    intro x
    constructor
    · rintro ⟨w, hw, _⟩
      exact ⟨w, (pad_ok V x w).mp hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨w, (pad_ok V x w).mpr hw, encode ((V.bound.eval x).length - w.length) w,
        ?_, decode_ok x _ w⟩
      have hl : w.length ≤ (V.bound.eval x).length := hw.1
      rw [enc_len, pad_length]
      omega

end OMA.S_mo_10972.Sol

theorem OMA.solution : type_of% @OMA.S_mo_10972.main :=
  ⟨OMA.S_mo_10972.Sol.ask_eq, OMA.S_mo_10972.Sol.parallel_eq, OMA.S_mo_10972.Sol.random_eq⟩
