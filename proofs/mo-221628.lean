import OMAStatements.S_mo_221628
import Mathlib

open OMA.S_mo_221628

namespace Comparison

variable {M N : OrdinalModel} {a b c : M.Ord}

lemma trans (h : M.lt a b) (k : M.le b c) : M.lt a c :=
  k.elim (M.lt_trans h) (fun e => e ▸ h)

lemma inj (e : OrdinalEmbedding M N) (h : e.toFun a = e.toFun b) : a = b := by
  rcases M.lt_trichotomy a b with l | l | l
  · have t := e.map_lt l
    rw [h] at t
    exact False.elim (N.lt_irrefl _ t)
  · exact l
  · have t := e.map_lt l
    rw [h] at t
    exact False.elim (N.lt_irrefl _ t)

lemma reflLe (e : OrdinalEmbedding M N) (h : N.le (e.toFun a) (e.toFun b)) : M.le a b := by
  rcases M.lt_trichotomy a b with l | l | l
  · exact Or.inl l
  · exact Or.inr l
  · exact False.elim (N.lt_irrefl _ (trans (e.map_lt l) h))

lemma mapLe (e : OrdinalEmbedding M N) (h : M.le a b) : N.le (e.toFun a) (e.toFun b) :=
  h.imp (fun l => e.map_lt l) (congrArg _)

lemma nonsucc (e : OrdinalEmbedding M N) (h : ∀ x, a ≠ M.succ x) :
    ∀ y, e.toFun a ≠ N.succ y := by
  intro y k
  obtain ⟨x, _, rfl⟩ := e.downward_closed a y (k.symm ▸ N.lt_succ y)
  exact h x (inj e (k.trans (e.map_succ x).symm))

lemma move (e : OrdinalEmbedding M N) {d : MoveDir} {y : N.Ord}
    (h : MoveHead M d a b) (k : MoveHead N d (e.toFun a) y) : e.toFun b = y := by
  cases d <;> simp only [MoveHead] at h k
  · rcases h with ⟨x, hx, hb⟩ | ⟨u, hb⟩
    · rw [hx, e.map_succ] at k
      rcases k with ⟨z, hz, hy⟩ | ⟨u, _⟩
      · rw [hb, hy]
        rcases N.lt_trichotomy (e.toFun x) z with l | l | l
        · have t := N.lt_succ z
          rw [← hz] at t
          exact False.elim (N.lt_irrefl _ (trans t (N.succ_le_of_lt l).symm))
        · exact l
        · have t := N.lt_succ (e.toFun x)
          rw [hz] at t
          exact False.elim (N.lt_irrefl _ (trans t (N.succ_le_of_lt l).symm))
      · exact False.elim (u _ rfl)
    · rcases k with ⟨z, hz, _⟩ | ⟨_, hy⟩
      · exact False.elim (nonsucc e u z hz)
      · rw [hb, hy, e.map_zero]
  · rw [h, k]
  · rw [h, k, e.map_succ]

lemma limits {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
    (e : OrdinalEmbedding M N) (i : X → Y)
    (mono : ∀ {x y}, r x y → s (i x) (i y))
    (down : ∀ x y, s y (i x) → ∃ z, r z x ∧ i z = y)
    (tri : ∀ x y, s x y ∨ x = y ∨ s y x)
    (asym : ∀ {x y}, s x y → ¬ s y x)
    {f : M.Ord → X} {g : N.Ord → Y} {x : X} {y : Y}
    (h : IsLimInf M r a f x) (k : IsLimInf N s (e.toFun a) g y)
    (eq : ∀ t, M.lt t a → i (f t) = g (e.toFun t)) : i x = y := by
  rcases tri (i x) y with l | l | l
  · obtain ⟨u, hu, v⟩ := k.1 _ l
    obtain ⟨b, hb, rfl⟩ := e.downward_closed _ _ hu
    obtain ⟨t, ht, lt, w⟩ := h.2 b hb
    have p := v _ (mapLe e ht) (e.map_lt lt)
    rw [← eq t lt] at p
    rcases w with w | w
    · exact False.elim (asym p (mono w))
    · rw [w] at p
      exact False.elim (asym p p)
  · exact l
  · obtain ⟨z, hz, rfl⟩ := down _ _ l
    obtain ⟨b, hb, v⟩ := h.1 _ hz
    obtain ⟨u, hu, lu, w⟩ := k.2 _ (e.map_lt hb)
    obtain ⟨t, lt, rfl⟩ := e.downward_closed _ _ lu
    have p := mono (v t (reflLe e hu) lt)
    rw [eq t lt] at p
    rcases w with w | w
    · exact False.elim (asym p w)
    · rw [w] at p
      exact False.elim (asym p p)

variable {P : OTMProgram} {H : OTMTranscript M} {K : OTMTranscript N}

lemma compareRuns (e : OrdinalEmbedding M N) (h : OTMKleeneT M P a H)
    (k : OTMKleeneT N P (e.toFun a) K) :
    e.toFun H.haltTime = K.haltTime ∧
    ∀ t, M.le t H.haltTime → H.state t = K.state (e.toFun t) ∧
      e.toFun (H.head t) = K.head (e.toFun t) ∧
      ∀ x, H.tape t x = K.tape (e.toFun t) (e.toFun x) := by
  obtain ⟨hs, hh, ht, hw, hf, hn, hl⟩ := h
  obtain ⟨ks, kh, kt, kw, kf, kn, kl⟩ := k
  have aux : ∀ t, M.le t H.haltTime → N.le (e.toFun t) K.haltTime →
      H.state t = K.state (e.toFun t) ∧ e.toFun (H.head t) = K.head (e.toFun t) ∧
      ∀ x, H.tape t x = K.tape (e.toFun t) (e.toFun x) := by
    intro t
    induction t using M.wf.induction with
    | h t ih =>
      intro u v
      by_cases z : t = M.zero
      · rw [z, e.map_zero, hs, ks, hh, kh, e.map_zero]
        refine ⟨rfl, rfl, fun x => ?_⟩
        apply Bool.eq_iff_iff.mpr
        rw [ht, kt]
        exact ⟨congrArg _, inj e⟩
      by_cases s : ∃ b, t = M.succ b
      · obtain ⟨b, rfl⟩ := s
        have l := M.lt_succ b
        have p := trans l u
        have q := trans (e.map_lt l) v
        obtain ⟨r, d, w⟩ := ih b l (.inl p) (.inl q)
        have j := kn _ q
        dsimp only at j
        rw [← r, ← d, ← w, ← e.map_succ] at j
        obtain ⟨j₁, j₂, j₃, j₄⟩ := j
        obtain ⟨i₁, i₂, i₃, i₄⟩ := hn _ p
        refine ⟨i₁.trans j₁.symm, move e i₂ j₂, fun x => ?_⟩
        by_cases f : x = H.head b
        · rw [f, i₃, j₃]
        · rw [i₄ x f, j₄ _ (fun g => f (inj e g)), w]
      have m : M.IsLimit t := ⟨z, fun x f => s ⟨x, f⟩⟩
      have n : N.IsLimit (e.toFun t) :=
        ⟨fun f => z (inj e (f.trans e.map_zero.symm)), nonsucc e m.2⟩
      obtain ⟨i, j, w⟩ := hl t m u
      obtain ⟨i', j', w'⟩ := kl _ n v
      have prev := fun b (l : M.lt b t) =>
        ih b l (.inl (trans l u)) (.inl (trans (e.map_lt l) v))
      refine ⟨limits e id (fun p => p) (fun _ y p => ⟨y, p, rfl⟩)
        Nat.lt_trichotomy Nat.lt_asymm i i' (fun b l => (prev b l).1),
        limits e e.toFun e.map_lt e.downward_closed N.lt_trichotomy
          (fun p q => N.lt_irrefl _ (N.lt_trans p q)) j j' (fun b l => (prev b l).2.1),
        fun x => ?_⟩
      exact limits e id (fun p => p) (fun _ y p => ⟨y, p, rfl⟩)
        (by intro x y; cases x <;> cases y <;> simp [BoolLt])
        (by rintro x y ⟨rfl, rfl⟩; simp [BoolLt])
        (w x) (w' (e.toFun x)) (fun b l => (prev b l).2.2 x)
  have f : e.toFun H.haltTime = K.haltTime := by
    rcases N.lt_trichotomy (e.toFun H.haltTime) K.haltTime with l | l | l
    · rw [(aux _ (.inr rfl) (.inl l)).1] at hf
      exact False.elim (Nat.not_lt_of_le hf (kw _ l))
    · exact l
    · obtain ⟨b, hb, g⟩ := e.downward_closed _ _ l
      have p := hw b hb
      rw [(aux _ (.inl hb) (.inr g)).1, g] at p
      exact False.elim (Nat.not_lt_of_le kf p)
  exact ⟨f, fun t u => aux t u (f ▸ mapLe e u)⟩

lemma unique {J : OTMTranscript M} (h : OTMKleeneT M P a H) (k : OTMKleeneT M P a J) :
    H.haltTime = J.haltTime ∧ ∀ t, M.le t H.haltTime →
    H.state t = J.state t ∧ H.head t = J.head t ∧ ∀ x, H.tape t x = J.tape t x :=
  compareRuns (M := M) (N := M) ⟨id, rfl, fun _ => rfl, fun l => l,
    fun _ y l => ⟨y, l, rfl⟩⟩ h k

lemma below (h : OTMKleeneT M P a H) (p : 0 < P.numStates)
    (l : M.IsLimit b) (u : M.le b H.haltTime) : H.state b < P.numStates := by
  by_contra! f
  obtain ⟨t, ht, v⟩ := (h.2.2.2.2.2.2 b l u).1.1 (P.numStates - 1)
    (show P.numStates - 1 < H.state b by omega)
  have w : P.numStates - 1 < H.state t := v t (.inr rfl) ht
  have := h.2.2.2.1 t (trans ht u)
  omega

def change (P : OTMProgram) (f : ℕ → ℕ) : OTMProgram :=
  ⟨P.numStates, fun s b =>
    if s < P.numStates then { P.step s b with nextState := f (P.step s b).nextState }
    else ⟨b, .stay, s⟩⟩

def recode (H : OTMTranscript M) (f : ℕ → ℕ) : OTMTranscript M :=
  { H with state := fun t => f (H.state t) }

lemma convertRun (h : OTMKleeneT M P a H) (p : 0 < P.numStates)
    (f : ℕ → ℕ) (fix : ∀ i, i < P.numStates → f i = i)
    (high : ∀ i, P.numStates ≤ i → P.numStates ≤ f i) :
    OTMKleeneT M (change P f) a (recode H f) := by
  have w := h.2.2.2.1
  unfold OTMKleeneT
  simp only [recode, change]
  refine ⟨by rw [h.1, fix 0 p], h.2.1, h.2.2.1, ?_, high _ h.2.2.2.2.1, ?_, ?_⟩
  · intro t l
    rw [fix _ (w t l)]
    exact w t l
  · intro t l
    obtain ⟨i, j⟩ := h.2.2.2.2.2.1 t l
    simp only [fix _ (w t l), if_pos (w t l)]
    exact ⟨congrArg f i, j⟩
  · intro b l u
    obtain ⟨⟨i, j⟩, k⟩ := h.2.2.2.2.2.2 b l u
    rw [fix _ (below h p l u)]
    refine ⟨⟨?_, ?_⟩, k⟩
    · intro x hx
      obtain ⟨t, ht, v⟩ := i x hx
      refine ⟨t, ht, fun r hr lr => ?_⟩
      simp only [fix _ (w r (trans lr u))]
      exact v r hr lr
    · intro t ht
      obtain ⟨r, hr, lr, v⟩ := j t ht
      exact ⟨r, hr, lr, by simp only [fix _ (w r (trans lr u))]; exact v⟩

def raise (P : OTMProgram) : OTMProgram := { P with numStates := P.numStates + 1 }

lemma trap (loop : ∀ b, (P.step P.numStates b).nextState = P.numStates)
    (h : OTMKleeneT M (raise P) a H) : OTMKleeneT M P a H := by
  have w : ∀ t, M.lt t H.haltTime → H.state t < P.numStates + 1 := h.2.2.2.1
  have f : P.numStates + 1 ≤ H.state H.haltTime := h.2.2.2.2.1
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, by omega, h.2.2.2.2.2⟩
  intro t ht
  by_contra! bad
  have stay : ∀ b, M.le t b → M.le b H.haltTime → H.state b = P.numStates := by
    intro b
    induction b using M.wf.induction with
    | h b ih =>
      rintro (l | rfl) u
      · by_cases s : ∃ c, b = M.succ c
        · obtain ⟨c, rfl⟩ := s
          have tc : M.le t c := by
            rcases M.lt_trichotomy t c with d | d | d
            · exact .inl d
            · exact .inr d
            · exact False.elim (M.lt_irrefl _ (trans l (M.succ_le_of_lt d).symm))
          have v := M.lt_succ c
          have g := (h.2.2.2.2.2.1 c (trans v u)).1
          change H.state (M.succ c) = (P.step (H.state c) _).nextState at g
          rw [ih c v tc (.inl (trans v u)), loop] at g
          exact g
        have m : M.IsLimit b := by
          refine ⟨?_, fun x e => s ⟨x, e⟩⟩
          intro e
          rw [e] at l
          exact M.lt_irrefl _ (trans l ((M.zero_le t).symm.imp_right Eq.symm))
        have g : H.state b < P.numStates + 1 := below h (Nat.succ_pos _) m u
        obtain ⟨r, tr, rb, v⟩ := (h.2.2.2.2.2.2 b m u).1.2 t l
        change H.state r < H.state b ∨ H.state r = H.state b at v
        rw [ih r rb tr (.inl (trans rb u))] at v
        omega
      · have := w _ ht
        omega
  have := stay _ (.inl ht) (.inr rfl)
  omega

lemma semi {S : M.Ord → Prop} (d : OTMDecides M P S) (p : 0 < P.numStates) :
    OTMSemiDecidable M S := by
  let f := fun i => if i = P.numStates then i + 1 else min i P.numStates
  let R := change P f
  refine ⟨raise R, fun a => ?_⟩
  obtain ⟨H, h, v⟩ := d a
  have k : OTMKleeneT M R a (recode H f) :=
    convertRun h p f (by intros; unfold f; split <;> omega)
      (by intros; unfold f; split <;> omega)
  have eq : R.numStates + 1 ≤ (recode H f).state (recode H f).haltTime ↔ S a := by
    rw [← v]
    simp only [R, change, recode, f]
    split <;> omega
  constructor
  · intro s
    exact ⟨_, k.1, k.2.1, k.2.2.1, fun t l => Nat.lt_succ_of_lt (k.2.2.2.1 t l),
      eq.mpr s, k.2.2.2.2.2⟩
  · rintro ⟨J, j⟩
    have r := unique k (trap (P := R) (by simp [R, change]) j)
    apply eq.mp
    rw [(r.2 _ (.inr rfl)).1, r.1]
    exact j.2.2.2.2.1

def scan (stop : Bool) : OTMProgram :=
  ⟨1, fun _ bit => if stop || bit then ⟨bit, .stay, 1⟩ else ⟨bit, .right, 0⟩⟩

lemma before (h : M.lt a (M.succ b)) : M.le a b := by
  rcases M.lt_trichotomy a b with l | l | l
  · exact .inl l
  · exact .inr l
  · exact False.elim (M.lt_irrefl _ (trans h (M.succ_le_of_lt l).symm))

lemma runScan (a b : M.Ord) (stop : Bool)
    (mode : (stop = true ∧ b = M.zero) ∨ (stop = false ∧ b = a)) :
    ∃ H, OTMKleeneT M (scan stop) a H ∧ H.state H.haltTime = 1 ∧
      H.haltTime = M.succ b ∧ H.head H.haltTime = b := by
  classical
  let bit := fun x => decide (x = a)
  let H : OTMTranscript M := ⟨M.succ b, fun t => if t = M.succ b then 1 else 0,
    fun t => if t = M.succ b then b else t, fun _ => bit⟩
  have early : ∀ t, M.lt t (M.succ b) → H.state t = 0 ∧ H.head t = t := by
    intro t l
    have ne : t ≠ M.succ b := fun e => M.lt_irrefl _ (e ▸ l : M.lt (M.succ b) (M.succ b))
    simp [H, ne]
  have z := early M.zero (by
    rcases M.zero_le b with e | l
    · simpa [e] using M.lt_succ b
    · exact M.lt_trans l (M.lt_succ b))
  refine ⟨H, ⟨z.1, z.2, by simp [H, bit], ?_, by simp [H, scan], ?_, ?_⟩,
    by simp [H], rfl, by simp [H]⟩
  · intro t l
    rw [(early t l).1]
    exact Nat.zero_lt_one
  · intro t l
    dsimp only
    rw [(early t l).1, (early t l).2]
    rcases before l with lt | rfl
    · have off : stop = false ∧ t ≠ a := by
        rcases mode with ⟨_, e⟩ | ⟨f, e⟩
        · rw [e] at lt
          exact False.elim (M.lt_irrefl _ (trans lt ((M.zero_le t).symm.imp_right Eq.symm)))
        · exact ⟨f, fun g => M.lt_irrefl _ (by rw [← e] at g; rwa [g] at lt)⟩
      have u := early (M.succ t) (by
        rcases M.succ_le_of_lt lt with e | p
        · rw [e]; exact M.lt_succ _
        · exact M.lt_trans p (M.lt_succ _))
      rw [u.1, u.2]
      simp [scan, H, bit, off.1, off.2, MoveHead]
    · rcases mode with ⟨e, _⟩ | ⟨e, rfl⟩ <;> simp [H, scan, bit, e, MoveHead]
  · intro t m u
    have l : M.lt t (M.succ b) := u.resolve_right (m.2 b)
    rw [(early t l).1, (early t l).2]
    refine ⟨⟨fun x hx => False.elim (Nat.not_lt_zero x hx), ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · exact fun x hx => ⟨x, .inr rfl, hx, .inr (early x (M.lt_trans hx l)).1⟩
    · intro x hx
      have p := (M.succ_le_of_lt hx).resolve_left (Ne.symm (m.2 x))
      refine ⟨_, p, fun r hr lr => ?_⟩
      rw [(early r (M.lt_trans lr l)).2]
      exact trans (M.lt_succ _) hr
    · intro x hx
      exact ⟨x, .inr rfl, hx, .inl (by rw [(early x (M.lt_trans hx l)).2]; exact hx)⟩
    · intro x
      exact ⟨fun _ h => ⟨_, (M.zero_le t).resolve_left m.1, fun _ _ _ => h⟩,
        fun r hr => ⟨r, .inr rfl, hr, .inr rfl⟩⟩

def model : OrdinalModel where
  Ord := ℕ ×ₗ ℕ
  lt := (· < ·)
  zero := toLex (0, 0)
  succ x := toLex ((ofLex x).1, (ofLex x).2 + 1)
  lt_irrefl := lt_irrefl
  lt_trans := lt_trans
  lt_trichotomy := lt_trichotomy
  wf := wellFounded_lt
  zero_le := by
    intro x
    rw [Prod.Lex.lt_iff]
    by_cases h : (ofLex x).1 = 0 ∧ (ofLex x).2 = 0
    · exact .inl (ofLex.injective (Prod.ext h.1 h.2))
    · right
      change 0 < (ofLex x).1 ∨ 0 = (ofLex x).1 ∧ 0 < (ofLex x).2
      omega
  lt_succ := by
    intro x
    simp [Prod.Lex.lt_iff]
  succ_le_of_lt := by
    intro x y h
    rw [Prod.Lex.lt_iff] at h
    rw [Prod.Lex.lt_iff]
    by_cases g : (ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 + 1 = (ofLex y).2
    · exact .inl (ofLex.injective (Prod.ext g.1 g.2))
    · right
      simp only [ofLex_toLex]
      omega

lemma hasLimit : ∃ t, model.IsLimit t := by
  refine ⟨toLex (1, 0), ?_⟩
  constructor
  · intro h
    have := congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).1) h
    exact Nat.one_ne_zero this
  · intro x h
    have := congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).2) h
    exact Nat.zero_ne_add_one _ this

lemma positive {S : M.Ord → Prop} (d : OTMDecidable M S) :
    ∃ P, OTMDecides M P S ∧ 0 < P.numStates := by
  obtain ⟨P, h⟩ := d
  by_cases p : 0 < P.numStates
  · exact ⟨P, h, p⟩
  have z : P.numStates = 0 := by omega
  refine ⟨scan true, ?_, Nat.zero_lt_one⟩
  intro a
  obtain ⟨H, k, v⟩ := h a
  have g : H.haltTime = M.zero := (M.zero_le _).resolve_right (fun l =>
    Nat.not_lt_zero _ (z ▸ k.2.2.2.1 _ l))
  obtain ⟨J, j, f, _⟩ := runScan a M.zero true (.inl ⟨rfl, rfl⟩)
  exact ⟨J, j, fun _ => v.mp (by rw [g, k.1, z]), fun _ => f⟩

lemma closure {S : M.Ord → Prop} (d : OTMDecidable M S) :
    OTMDecidable M (fun x => ¬ S x) ∧ OTMSemiDecidable M S ∧ OTMCoSemiDecidable M S := by
  obtain ⟨P, h, p⟩ := positive d
  let f := fun i => if i = P.numStates then i + 1 else min i P.numStates
  have neg : OTMDecides M (change P f) (fun x => ¬ S x) := by
    intro a
    obtain ⟨H, k, v⟩ := h a
    refine ⟨_, convertRun k p f (by intros; unfold f; split <;> omega)
      (by intros; unfold f; split <;> omega), ?_⟩
    have := k.2.2.2.2.1
    simp only [← v, recode, change, f]
    split <;> omega
  obtain ⟨Q, q⟩ := semi neg p
  refine ⟨⟨_, neg⟩, semi h p, Q, fun x => ?_⟩
  rw [← q x, not_not]

lemma dual (M : OrdinalModel) (b : Bool) (n : ℕ) (R : (Fin n → M.Ord) → Prop) :
    EvalQ M (!b) n (fun v => ¬ R v) → ¬ EvalQ M b n R := by
  induction n generalizing b with
  | zero => simp [EvalQ]
  | succ n ih =>
    cases b <;> simp only [Bool.not_true, Bool.not_false, EvalQ]
    · rintro ⟨x, h⟩ k
      exact ih true (fun v => R (finCons x v)) h (k x)
    · rintro h ⟨x, k⟩
      exact ih false (fun v => R (finCons x v)) (h x) k

lemma cumulative (M : OrdinalModel) (b : Bool) (n : ℕ) (R : (Fin n → M.Ord) → Prop) :
    EvalQ M b n R ↔ EvalQ M (!b) (n + 1) (fun v => R (finTail v)) := by
  cases b <;> simp only [Bool.not_true, Bool.not_false, EvalQ]
  · exact ⟨fun h => ⟨M.zero, h⟩, fun ⟨_, h⟩ => h⟩
  · exact ⟨fun h _ => h, fun h => h M.zero⟩

end Comparison

open Comparison

theorem OMA.solution : type_of% @OMA.S_mo_221628.main := by
  refine ⟨fun _ _ _ _ _ h k => unique h k, ?_, ?_, ?_⟩
  · intro M N e P a H K h k
    obtain ⟨f, g⟩ := compareRuns e h k
    obtain ⟨s, d, _⟩ := g _ (.inr rfl)
    rw [f] at s d
    exact ⟨f, s, d⟩
  · intro M
    refine ⟨fun _ h => closure h, ?_, fun b n R => ⟨cumulative M b n R, dual M b n R⟩⟩
    intro enum sur d
    obtain ⟨P, p⟩ := (closure d).2.2
    obtain ⟨x, e⟩ := sur P
    have q := p x
    unfold HaltsOnSelf at q
    rw [e] at q
    exact (fun n => n (q.mpr n)) (fun h => q.mp h h)
  · obtain ⟨t, l⟩ := hasLimit
    obtain ⟨H, h, _, u, v⟩ := runScan t t false (.inr ⟨rfl, rfl⟩)
    exact ⟨model, t, scan false, H, l, h, by rw [u]; exact model.lt_succ _, v⟩
