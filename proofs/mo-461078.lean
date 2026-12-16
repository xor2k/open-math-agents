import OMAStatements.S_mo_461078

open OMA.S_mo_461078

namespace OMA.Mo461078Helper

variable {P : PCA} (M : RealizModel P) {m n : Nat}

theorem liftEnv {α : Type} (x : α) (ρ : Fin n → α) (σ : Fin m → Fin n) :
    (fun i : Fin (m + 1) => envCons x ρ (match i with
      | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ n⟩
      | ⟨k + 1, hk⟩ => ⟨(σ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
          Nat.succ_lt_succ (σ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩)) =
    envCons x (fun i => ρ (σ i)) := by
  funext ⟨k, hk⟩
  cases k <;> rfl

theorem subEnv {α : Type} (ρ : Fin n → α) (t : Fin n) :
    (fun i : Fin (n + 1) => ρ (match i with
      | ⟨0, _⟩ => t
      | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) =
    envCons (ρ t) ρ := by
  funext ⟨k, hk⟩
  cases k <;> rfl

theorem renT (φ : Formula m) (σ : Fin m → Fin n) (ρ : Fin n → M.V) :
    evalTrue M ρ (φ.ren σ) = evalTrue M (fun i => ρ (σ i)) φ := by
  induction φ generalizing n <;> simp only [Formula.ren, evalTrue, *]
  all_goals simp only [← liftEnv (ρ := ρ) (σ := σ)] <;> rfl

theorem renR (φ : Formula m) (σ : Fin m → Fin n) (ρ : Fin n → M.Vtr) (e : P.A) :
    Realizes M e ρ (φ.ren σ) = Realizes M e (fun i => ρ (σ i)) φ := by
  induction φ generalizing n e <;> simp only [Formula.ren, Realizes, *]
  all_goals simp only [← liftEnv (ρ := ρ) (σ := σ)] <;> rfl

theorem renRT (φ : Formula m) (σ : Fin m → Fin n) (ρ : Fin n → M.Vtr) (e : P.A) :
    RealizesRT M e ρ (φ.ren σ) = RealizesRT M e (fun i => ρ (σ i)) φ := by
  induction φ generalizing n e <;> simp only [Formula.ren, RealizesRT, renT, *]
  all_goals simp only [← liftEnv (ρ := ρ) (σ := σ),
    ← liftEnv (ρ := fun i => M.proj (ρ i)) (σ := σ)] <;> rfl

theorem sound (e : P.A) (ρ : Fin n → M.Vtr) (φ : Formula n) :
    RealizesRT M e ρ φ → evalTrue M (fun i => M.proj (ρ i)) φ := by
  induction φ generalizing e <;> simp only [RealizesRT, evalTrue]
  case atom p i => exact M.atomRealRT_sound p e (ρ i)
  case bot => exact id
  case and a b ha hb => exact fun h => ⟨ha _ _ h.1, hb _ _ h.2⟩
  case or a b ha hb =>
    exact fun h => h.elim (fun l => Or.inl (ha _ _ l.2)) (fun r => Or.inr (hb _ _ r.2))
  case imp => exact And.left
  case all => exact And.left
  case ex a ih =>
    rintro ⟨x, hx⟩
    refine ⟨M.proj x, ?_⟩
    have eq : (fun i => M.proj (envCons x ρ i)) = envCons (M.proj x) (fun i => M.proj (ρ i)) := by
      funext ⟨k, hk⟩
      cases k <;> rfl
    rw [← eq]
    exact ih e _ hx

theorem subT (a : Formula (n+1)) (t : Fin n) (ρ : Fin n → M.V) :
    evalTrue M ρ (a.subst0 t) = evalTrue M (envCons (ρ t) ρ) a := by
  rw [Formula.subst0, renT, ← subEnv ρ t]
  rfl

theorem subR (a : Formula (n+1)) (t : Fin n) (ρ : Fin n → M.Vtr) (e : P.A) :
    Realizes M e ρ (a.subst0 t) = Realizes M e (envCons (ρ t) ρ) a := by
  rw [Formula.subst0, renR, ← subEnv ρ t]
  rfl

theorem subRT (a : Formula (n+1)) (t : Fin n) (ρ : Fin n → M.Vtr) (e : P.A) :
    RealizesRT M e ρ (a.subst0 t) = RealizesRT M e (envCons (ρ t) ρ) a := by
  rw [Formula.subst0, renRT, ← subEnv ρ t]
  rfl

theorem ident (P : PCA) : ∃ i : P.A, ∀ c, P.App i c c := by
  obtain ⟨_, _, i, _, hi⟩ := P.s_spec P.k P.k
  refine ⟨i, fun c => ?_⟩
  obtain ⟨k, hk, h⟩ := P.k_spec c
  exact hi c k k c hk hk (h k)

theorem truth {a : Formula n} (h : IQCProof a) (ρ : Fin n → M.V) :
    evalTrue M ρ a := by
  induction h <;> simp only [evalTrue, subT, Formula.weaken, renT] at *
  case axK => exact fun x _ => x
  case axS => exact fun f g x => f x (g x)
  case axAndI => exact And.intro
  case axAndEL => exact And.left
  case axAndER => exact And.right
  case axOrIL => exact Or.inl
  case axOrIR => exact Or.inr
  case axOrE => exact fun f g h => h.elim f g
  case axBotE => exact False.elim
  case axAllE t => exact fun h => h (ρ t)
  case axExI t => exact fun h => ⟨ρ t, h⟩
  case mp f x => exact f ρ (x ρ)
  case allI ih => exact fun x v => ih (envCons v ρ) x
  case exE ih => exact fun ⟨v, h⟩ => ih (envCons v ρ) h

theorem iqcR {a : Formula n} (h : IQCProof a) :
    ∃ e, ∀ ρ, Realizes M e ρ a := by
  obtain ⟨i, hi⟩ := ident P
  induction h <;> simp only [Realizes, subR, Formula.weaken, renR] at *
  case axK =>
    refine ⟨P.k, fun _ x hx => ?_⟩
    obtain ⟨k, hk, h⟩ := P.k_spec x
    exact ⟨k, hk, fun y _ => ⟨x, h y, hx⟩⟩
  case axS =>
    refine ⟨P.s, fun _ f hf => ?_⟩
    obtain ⟨s, hs, _⟩ := P.s_spec f i
    refine ⟨s, hs, fun g hg => ?_⟩
    obtain ⟨s', hs', t, ht, H⟩ := P.s_spec f g
    refine ⟨t, P.app_func hs' hs ▸ ht, fun x hx => ?_⟩
    obtain ⟨u, hu, fu⟩ := hf x hx
    obtain ⟨v, hv, gv⟩ := hg x hx
    obtain ⟨w, hw, hw'⟩ := fu v gv
    exact ⟨w, H x u v w hu hv hw, hw'⟩
  case axAndI =>
    refine ⟨P.pPair, fun _ x hx => ?_⟩
    obtain ⟨p, hp, h⟩ := P.pPair_spec x
    refine ⟨p, hp, fun y hy => ⟨_, h y, ?_⟩⟩
    rw [P.fst_pair, P.snd_pair]
    exact ⟨hx, hy⟩
  case axAndEL => exact ⟨P.pFst, fun _ x h => ⟨_, P.pFst_spec x, h.1⟩⟩
  case axAndER => exact ⟨P.pSnd, fun _ x h => ⟨_, P.pSnd_spec x, h.2⟩⟩
  case axOrIL =>
    exact ⟨P.pInl, fun _ x h => ⟨_, P.pInl_spec x, Or.inl ⟨P.fst_pair _ _, by rwa [P.snd_pair]⟩⟩⟩
  case axOrIR =>
    exact ⟨P.pInr, fun _ x h => ⟨_, P.pInr_spec x, Or.inr ⟨P.fst_pair _ _, by rwa [P.snd_pair]⟩⟩⟩
  case axOrE =>
    refine ⟨P.pCase, fun _ f hf => ?_⟩
    obtain ⟨s, hs, _⟩ := P.pCase_spec f i
    refine ⟨s, hs, fun g hg => ?_⟩
    obtain ⟨s', hs', t, ht, l, r⟩ := P.pCase_spec f g
    refine ⟨t, P.app_func hs' hs ▸ ht, fun x hx => ?_⟩
    rcases hx with ⟨h, hx⟩ | ⟨h, hx⟩
    · obtain ⟨w, hw, hw'⟩ := hf _ hx
      exact ⟨w, l x w h hw, hw'⟩
    · obtain ⟨w, hw, hw'⟩ := hg _ hx
      exact ⟨w, r x w h hw, hw'⟩
  case axBotE => exact ⟨i, fun _ _ h => h.elim⟩
  case axAllE t => exact ⟨i, fun ρ x h => ⟨x, hi x, h (ρ t)⟩⟩
  case axExI t => exact ⟨i, fun ρ x h => ⟨x, hi x, ρ t, h⟩⟩
  case mp ih jh =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := jh
    obtain ⟨y, hy, _⟩ := hf (fun _ => M.inhab) x (hx _)
    refine ⟨y, fun ρ => ?_⟩
    obtain ⟨z, hz, h⟩ := hf ρ x (hx ρ)
    exact P.app_func hz hy ▸ h
  case allI ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f, fun ρ x hx => ?_⟩
    obtain ⟨y, hy, _⟩ := hf (envCons M.inhab ρ) x hx
    refine ⟨y, hy, fun v => ?_⟩
    obtain ⟨z, hz, h⟩ := hf (envCons v ρ) x hx
    exact P.app_func hz hy ▸ h
  case exE ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f, fun ρ x ⟨v, h⟩ => hf (envCons v ρ) x h⟩

theorem iqcRT {a : Formula n} (h : IQCProof a) :
    ∃ e, ∀ ρ, RealizesRT M e ρ a := by
  obtain ⟨i, hi⟩ := ident P
  induction h <;> simp only [RealizesRT, evalTrue, subT, subRT, Formula.weaken, renRT, renT] at *
  case axK a b =>
    refine ⟨P.k, fun ρ => ⟨fun x _ => x, fun x hx => ?_⟩⟩
    obtain ⟨k, hk, h⟩ := P.k_spec x
    exact ⟨k, hk, fun _ => sound M x ρ a hx, fun y _ => ⟨x, h y, hx⟩⟩
  case axS =>
    refine ⟨P.s, fun _ => ⟨fun f g x => f x (g x), fun f hf => ?_⟩⟩
    obtain ⟨s, hs, _⟩ := P.s_spec f i
    refine ⟨s, hs, fun g x => hf.1 x (g x), fun g hg => ?_⟩
    obtain ⟨s', hs', t, ht, H⟩ := P.s_spec f g
    refine ⟨t, P.app_func hs' hs ▸ ht, fun x => hf.1 x (hg.1 x), fun x hx => ?_⟩
    obtain ⟨u, hu, fu⟩ := hf.2 x hx
    obtain ⟨v, hv, gv⟩ := hg.2 x hx
    obtain ⟨w, hw, hw'⟩ := fu.2 v gv
    exact ⟨w, H x u v w hu hv hw, hw'⟩
  case axAndI a b =>
    refine ⟨P.pPair, fun ρ => ⟨And.intro, fun x hx => ?_⟩⟩
    obtain ⟨p, hp, h⟩ := P.pPair_spec x
    refine ⟨p, hp, fun y => ⟨sound M x ρ a hx, y⟩, fun y hy => ⟨_, h y, ?_⟩⟩
    rw [P.fst_pair, P.snd_pair]
    exact ⟨hx, hy⟩
  case axAndEL => exact ⟨P.pFst, fun _ => ⟨And.left, fun x h => ⟨_, P.pFst_spec x, h.1⟩⟩⟩
  case axAndER => exact ⟨P.pSnd, fun _ => ⟨And.right, fun x h => ⟨_, P.pSnd_spec x, h.2⟩⟩⟩
  case axOrIL =>
    exact ⟨P.pInl, fun _ => ⟨Or.inl, fun x h => ⟨_, P.pInl_spec x, Or.inl ⟨P.fst_pair _ _, by rwa [P.snd_pair]⟩⟩⟩⟩
  case axOrIR =>
    exact ⟨P.pInr, fun _ => ⟨Or.inr, fun x h => ⟨_, P.pInr_spec x, Or.inr ⟨P.fst_pair _ _, by rwa [P.snd_pair]⟩⟩⟩⟩
  case axOrE =>
    refine ⟨P.pCase, fun _ => ⟨fun f g x => x.elim f g, fun f hf => ?_⟩⟩
    obtain ⟨s, hs, _⟩ := P.pCase_spec f i
    refine ⟨s, hs, fun g x => x.elim hf.1 g, fun g hg => ?_⟩
    obtain ⟨s', hs', t, ht, l, r⟩ := P.pCase_spec f g
    refine ⟨t, P.app_func hs' hs ▸ ht, fun x => x.elim hf.1 hg.1, fun x hx => ?_⟩
    rcases hx with ⟨h, hx⟩ | ⟨h, hx⟩
    · obtain ⟨w, hw, hw'⟩ := hf.2 _ hx
      exact ⟨w, l x w h hw, hw'⟩
    · obtain ⟨w, hw, hw'⟩ := hg.2 _ hx
      exact ⟨w, r x w h hw, hw'⟩
  case axBotE => exact ⟨i, fun _ => ⟨False.elim, fun _ h => h.elim⟩⟩
  case axAllE t => exact ⟨i, fun ρ => ⟨fun h => h (M.proj (ρ t)), fun x h => ⟨x, hi x, h.2 (ρ t)⟩⟩⟩
  case axExI t => exact ⟨i, fun ρ => ⟨fun h => ⟨M.proj (ρ t), h⟩, fun x h => ⟨x, hi x, ρ t, h⟩⟩⟩
  case mp ih jh =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := jh
    obtain ⟨y, hy, _⟩ := (hf (fun _ => M.inhab)).2 x (hx _)
    refine ⟨y, fun ρ => ?_⟩
    obtain ⟨z, hz, h⟩ := (hf ρ).2 x (hx ρ)
    exact P.app_func hz hy ▸ h
  case allI a b h ih =>
    have H := truth M (IQCProof.allI h)
    simp only [evalTrue] at H
    obtain ⟨f, hf⟩ := ih
    refine ⟨f, fun ρ => ⟨H _, fun x hx => ?_⟩⟩
    obtain ⟨y, hy, _⟩ := (hf (envCons M.inhab ρ)).2 x hx
    refine ⟨y, hy, H _ (sound M x ρ a hx), fun v => ?_⟩
    obtain ⟨z, hz, h⟩ := (hf (envCons v ρ)).2 x hx
    exact P.app_func hz hy ▸ h
  case exE h ih =>
    have H := truth M (IQCProof.exE h)
    simp only [evalTrue] at H
    obtain ⟨f, hf⟩ := ih
    exact ⟨f, fun ρ => ⟨H _, fun x ⟨v, hv⟩ => (hf (envCons v ρ)).2 x hv⟩⟩

theorem closed (a : Formula 0) : InTheoryRT M a → evalTrue M envNil a := by
  rintro ⟨e, he⟩
  have eq : (fun i => M.proj (envNil i)) = (envNil : Fin 0 → M.V) :=
    funext fun i => nomatch i
  rw [← eq]
  exact sound M e envNil a he

theorem negR (a : Formula 0) : InTheoryR M a.neg ↔ ¬ InTheoryR M a := by
  simp only [InTheoryR, Formula.neg, Realizes]
  constructor
  · rintro ⟨_, h⟩ ⟨f, hf⟩
    exact (h f hf).elim fun _ r => r.2
  · exact fun h => ⟨P.k, fun f hf => (h ⟨f, hf⟩).elim⟩

theorem negRT (a : Formula 0) : InTheoryRT M a.neg ↔ ¬ evalTrue M envNil a := by
  constructor
  · exact closed M a.neg
  · intro hn
    have eq : (fun i => M.proj (envNil i)) = (envNil : Fin 0 → M.V) :=
      funext fun i => nomatch i
    simp only [InTheoryRT, Formula.neg, RealizesRT, evalTrue, eq]
    exact ⟨P.k, hn, fun f hf => (hn (closed M a ⟨f, hf⟩)).elim⟩

theorem dpRT (a b : Formula 0) :
    InTheoryRT M (.or a b) → InTheoryRT M a ∨ InTheoryRT M b := by
  rintro ⟨e, h⟩
  rcases h with h | h
  · exact Or.inl ⟨P.snd e, h.2⟩
  · exact Or.inr ⟨P.snd e, h.2⟩

theorem failure (a : Formula 0) (ht : evalTrue M envNil a) (hn : ¬ InTheoryRT M a) :
    ¬ InTheoryRT M (.or a a.neg) :=
  fun h => (dpRT M a a.neg h).elim hn (fun h' => (negRT M a).mp h' ht)

inductive Val where
  | k | k1 : Val → Val
  | s | s1 : Val → Val
  | s2 : Val → Val → Val
  | mkPair | partialPair : Val → Val
  | left | right | inl | inr
  | split | split1 : Val → Val
  | split2 : Val → Val → Val
  | zero | one
  | pair : Val → Val → Val

def Val.fst : Val → Val
  | .pair a _ => a
  | _ => .zero

def Val.snd : Val → Val
  | .pair _ b => b
  | _ => .zero

inductive Ap : Val → Val → Val → Prop where
  | k (a) : Ap .k a (.k1 a)
  | k1 (a b) : Ap (.k1 a) b a
  | s (a) : Ap .s a (.s1 a)
  | s1 (a b) : Ap (.s1 a) b (.s2 a b)
  | s2 {a b c u v w} : Ap a c u → Ap b c v → Ap u v w → Ap (.s2 a b) c w
  | mkPair (a) : Ap .mkPair a (.partialPair a)
  | partialPair (a b) : Ap (.partialPair a) b (.pair a b)
  | left (p : Val) : Ap .left p p.fst
  | right (p : Val) : Ap .right p p.snd
  | inl (a) : Ap .inl a (.pair .zero a)
  | inr (b) : Ap .inr b (.pair .one b)
  | split (f) : Ap .split f (.split1 f)
  | split1 (f g) : Ap (.split1 f) g (.split2 f g)
  | caseL {f g x r : Val} : x.fst = .zero → Ap f x.snd r → Ap (.split2 f g) x r
  | caseR {f g x r : Val} : x.fst = .one → Ap g x.snd r → Ap (.split2 f g) x r

theorem unique {a b c d : Val} (h : Ap a b c) (h' : Ap a b d) : c = d := by
  induction h generalizing d <;> cases h' <;> try rfl
  case s2.s2 ih1 ih2 ih3 _ _ h1 h2 h3 =>
    have e := ih1 h1
    have e' := ih2 h2
    subst e
    subst e'
    exact ih3 h3
  case caseL.caseL ih _ h => exact ih h
  case caseR.caseR ih _ h => exact ih h
  case caseL.caseR ht _ _ ht' _ => cases ht.symm.trans ht'
  case caseR.caseL ht _ _ ht' _ => cases ht.symm.trans ht'

def algebra : PCA where
  A := Val
  App := Ap
  app_func := unique
  k := .k
  k_spec a := ⟨.k1 a, .k a, fun b => .k1 a b⟩
  s := .s
  s_spec a b := ⟨.s1 a, .s a, .s2 a b, .s1 a b, fun _ _ _ _ h j l => .s2 h j l⟩
  pair := .pair
  fst := Val.fst
  snd := Val.snd
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  tag0 := .zero
  tag1 := .one
  tag_ne h := by cases h
  pPair := .mkPair
  pPair_spec a := ⟨.partialPair a, .mkPair a, fun b => .partialPair a b⟩
  pFst := .left
  pFst_spec p := .left p
  pSnd := .right
  pSnd_spec p := .right p
  pInl := .inl
  pInl_spec a := .inl a
  pInr := .inr
  pInr_spec b := .inr b
  pCase := .split
  pCase_spec f g :=
    ⟨.split1 f, .split f, .split2 f g, .split1 f g,
      fun _ _ ht hr => .caseL ht hr, fun _ _ ht hr => .caseR ht hr⟩

def model : RealizModel algebra where
  V := Bool
  Vtr := Unit
  inhab := ()
  proj _ := true
  atomTrue p v := v = decide (p = 0)
  atomReal p _ _ := p = 0
  atomRealRT p _ _ := p = 0
  atomRealRT_sound _ _ _ h := by cases h; rfl

def ct : Formula 0 := .all (.atom 0 ⟨0, Nat.zero_lt_one⟩)
def psi : Formula 0 := .ex (.atom 1 ⟨0, Nat.zero_lt_one⟩)

end OMA.Mo461078Helper

open OMA.Mo461078Helper

theorem OMA.solution : type_of% @OMA.S_mo_461078.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P M a h
    obtain ⟨e, he⟩ := iqcR M h
    obtain ⟨f, hf⟩ := iqcRT M h
    exact ⟨⟨e, he envNil⟩, ⟨f, hf envNil⟩⟩
  · intro P M n e ρ a
    exact sound M e ρ a
  · exact fun _ M a => ⟨negR M a, negRT M a⟩
  · intro P M a b
    refine ⟨?_, dpRT M a b⟩
    rintro ⟨e, h⟩
    rcases h with h | h
    · exact Or.inl ⟨P.snd e, h.2⟩
    · exact Or.inr ⟨P.snd e, h.2⟩
  · intro P M a
    exact ⟨fun ⟨e, v, h⟩ => ⟨v, e, h⟩, fun ⟨e, v, h⟩ => ⟨v, e, h⟩⟩
  · intro P M a
    refine ⟨?_, failure M a⟩
    rintro (⟨e, he⟩ | hn)
    · exact ⟨P.pair P.tag0 e, Or.inl ⟨P.fst_pair _ _, by rwa [P.snd_pair]⟩⟩
    · obtain ⟨e, he⟩ := (negR M a).mpr hn
      exact ⟨P.pair P.tag1 e, Or.inr ⟨P.fst_pair _ _, by rwa [P.snd_pair]⟩⟩
  · have hr : InTheoryR model ct := ⟨algebra.k, fun _ => rfl⟩
    have hn : ¬ evalTrue model envNil ct := by
      intro h
      have eq : false = true := h false
      cases eq
    have ht : evalTrue model envNil psi := ⟨false, rfl⟩
    refine ⟨algebra, model, ct, psi, hr, fun h => (negR model ct).mp h hr,
      (negRT model ct).mpr hn, fun h => hn (closed model ct h), ht, failure model psi ht ?_⟩
    rintro ⟨_, _, h⟩
    have eq : 1 = (0 : Nat) := h
    cases eq
