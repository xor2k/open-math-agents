import OMAStatements.S_mo_152703

open OMA.S_mo_152703

namespace Cut

variable {X I : Type} {D : I → Type}

structure W (X : Type) {I : Type} (D : I → Type) where
  l : Form X D → Prop
  r : Form X D → Prop

def Ext (w v : W X D) := (∀ a, w.l a → v.l a) ∧ (∀ a, w.r a → v.r a)

variable {w v u : W X D}

theorem same : Ext w w := ⟨fun _ h => h, fun _ h => h⟩

theorem Ext.comp (e : Ext w v) (d : Ext v u) : Ext w u :=
  ⟨fun a h => d.1 a (e.1 a h), fun a h => d.2 a (e.2 a h)⟩

def doneAt (w : W X D) := CFProof X D w.l w.r

structure PredW (X : Type) {I : Type} (D : I → Type) where
  holds : W X D → Prop
  up : ∀ {w v}, Ext w v → holds w → holds v

def opp (P : PredW X D) : PredW X D where
  holds w := ∀ v, Ext w v → P.holds v → doneAt v
  up e h _ d := h _ (e.comp d)

def meet {J : Type} (f : J → PredW X D) : PredW X D where
  holds w := ∀ j, (f j).holds w
  up e h j := (f j).up e (h j)

def rightSide (a : Form X D) : PredW X D :=
  ⟨fun w => w.r a, fun e => e.2 a⟩

def val : Form X D → PredW X D
  | .atom p => opp (rightSide (.atom p))
  | .neg a => opp (val a)
  | .conj _ f => meet (fun k => val (f k))
  | .disj _ f => opp (meet (fun k => opp (val (f k))))

theorem introOpp {P : PredW X D} (h : P.holds w) : (opp (opp P)).holds w :=
  fun v e q => q v same (P.up e h)

theorem triple {P : PredW X D} (h : (opp (opp (opp P))).holds w) : (opp P).holds w :=
  fun v e p => h v e (introOpp p)

theorem stable (a : Form X D) : (opp (opp (val a))).holds w → (val a).holds w := by
  induction a with
  | atom p => exact triple
  | neg a ih => exact triple
  | disj i f ih => exact triple
  | conj i f ih =>
    exact fun h k => ih k (fun v e q => h v e (fun u d p => q u d (p k)))

def left (w : W X D) (a : Form X D) : W X D := ⟨seqInsert a w.l, w.r⟩
def right (w : W X D) (a : Form X D) : W X D := ⟨w.l, seqInsert a w.r⟩

theorem el (a : Form X D) : Ext w (left w a) :=
  ⟨fun _ h => .inr h, fun _ h => h⟩
theorem er (a : Form X D) : Ext w (right w a) :=
  ⟨fun _ h => h, fun _ h => .inr h⟩

theorem reflectForm (a : Form X D) (w : W X D) :
    (w.l a → (val a).holds w) ∧ (w.r a → (opp (val a)).holds w) := by
  induction a generalizing w with
  | atom p =>
    exact ⟨fun h v e q => .ax p (e.1 _ h) q, fun h v e q => q v same (e.2 _ h)⟩
  | neg a ih =>
    constructor
    · intro h v e p
      exact CFProof.negL a (e.1 _ h)
        ((ih (right v a)).2 (.inl rfl) _ same ((val a).up (er a) p))
    · intro h v e q
      exact CFProof.negR a (e.2 _ h)
        (q (left v a) (el a) ((ih _).1 (.inl rfl)))
  | conj i f ih =>
    constructor
    · intro h k
      apply stable
      intro v e q
      exact CFProof.conjL i f k (e.1 _ h)
        (q (left v (f k)) (el _) ((ih k _).1 (.inl rfl)))
    · intro h v e p
      exact CFProof.conjR i f (e.2 _ h) (fun k =>
        (ih k (right v (f k))).2 (.inl rfl) _ same ((val (f k)).up (er _) (p k)))
  | disj i f ih =>
    constructor
    · intro h v e q
      exact CFProof.disjL i f (e.1 _ h) (fun k =>
        q k (left v (f k)) (el _) ((ih k _).1 (.inl rfl)))
    · intro h v e p
      apply p v same
      intro k u d t
      exact CFProof.disjR i f k (d.2 _ (e.2 _ h))
        ((ih k (right u (f k))).2 (.inl rfl) _ same ((val (f k)).up (er _) t))

variable {G H : Form X D → Prop}

def accepts (G : Form X D → Prop) (w : W X D) :=
  ∀ a, G a → (val a).holds w

def rejects (H : Form X D → Prop) (w : W X D) :=
  ∀ a, H a → (opp (val a)).holds w

theorem accepts.up (h : accepts G w) (e : Ext w v) : accepts G v :=
  fun a t => (val a).up e (h a t)

theorem rejects.up (h : rejects H w) (e : Ext w v) : rejects H v :=
  fun a t => (opp (val a)).up e (h a t)

theorem accepts.add (h : accepts G w) {a} (p : (val a).holds w) :
    accepts (seqInsert a G) w := by
  rintro b (rfl | t)
  · exact p
  · exact h b t

theorem rejects.add (h : rejects H w) {a} (p : (opp (val a)).holds w) :
    rejects (seqInsert a H) w := by
  rintro b (rfl | t)
  · exact p
  · exact h b t

theorem sound (d : Proof X D G H) :
    ∀ w, accepts G w → rejects H w → doneAt w := by
  induction d with
  | ax p l r => exact fun w g h => h _ r w same (g _ l)
  | negL a l _ ih =>
    exact fun w g h => ih w g (h.add (a := a) (g _ l))
  | negR a r _ ih =>
    exact fun w g h => ih w (g.add (stable a (h _ r))) h
  | conjL i f k l _ ih =>
    exact fun w g h => ih w (g.add (a := f k) (g _ l k)) h
  | conjR i f r _ ih =>
    exact fun w g h => h _ r w same (fun k => stable (f k)
      (fun v e q => ih k v (g.up e) ((h.up e).add q)))
  | disjL i f l _ ih =>
    exact fun w g h => g _ l w same (fun k v e p =>
      ih k v ((g.up e).add p) (h.up e))
  | disjR i f k r _ ih =>
    intro w g h
    apply ih w g
    apply h.add (a := f k)
    exact fun v e p => h _ r v e (fun u d q => q k u same ((val (f k)).up d p))
  | @simCut G H T L J A _ _ ih ih' =>
    intro w g h
    have gl : accepts G w := fun a t => g a (.inl t)
    have hr : rejects H w := fun a t => h a (.inl t)
    apply ih' w _ (fun a t => h a (.inr t))
    rintro a (⟨j, rfl⟩ | t)
    · exact stable (A j) (fun v e q => ih j v (gl.up e) ((hr.up e).add q))
    · exact g a (.inr t)

theorem elimCut (d : Proof X D G H) : CFProof X D G H :=
  sound d ⟨G, H⟩ (fun a => (reflectForm a ⟨G, H⟩).1) (fun a => (reflectForm a ⟨G, H⟩).2)

theorem liftCF (d : CFProof X D G H) : Proof X D G H := by
  induction d with
  | ax p l r => exact .ax p l r
  | negL a h _ ih => exact .negL a h ih
  | negR a h _ ih => exact .negR a h ih
  | conjL i f k h _ ih => exact .conjL i f k h ih
  | conjR i f h _ ih => exact .conjR i f h ih
  | disjL i f h _ ih => exact .disjL i f h ih
  | disjR i f k h _ ih => exact .disjR i f k h ih

variable {P : Form X D → Prop}

def covered (P G : Form X D → Prop) :=
  ∀ a, G a → ∀ {b}, Subform b a → P b

theorem covered.add (h : covered P G) {a} (p : ∀ {b}, Subform b a → P b) :
    covered P (seqInsert a G) := by
  rintro c (rfl | t) b s
  · exact p s
  · exact h c t s

theorem restrictCF (d : CFProof X D G H) :
    covered P G → covered P H → CFProofIn X D P G H := by
  induction d with
  | ax p l r => exact fun g _ => .ax p (g _ l (.refl _)) l r
  | negL a l _ ih =>
    exact fun g h => .negL a (g _ l (.refl _)) (g _ l (.neg (.refl _))) l
      (ih g (h.add (fun s => g _ l (.neg s))))
  | negR a r _ ih =>
    exact fun g h => .negR a (h _ r (.refl _)) (h _ r (.neg (.refl _))) r
      (ih (g.add (fun s => h _ r (.neg s))) h)
  | conjL i f k l _ ih =>
    exact fun g h => .conjL i f k (g _ l (.refl _)) (g _ l (.conj k (.refl _))) l
      (ih (g.add (fun s => g _ l (.conj k s))) h)
  | conjR i f r _ ih =>
    exact fun g h => .conjR i f (h _ r (.refl _)) (fun k => h _ r (.conj k (.refl _))) r
      (fun k => ih k g (h.add (fun s => h _ r (.conj k s))))
  | disjL i f l _ ih =>
    exact fun g h => .disjL i f (g _ l (.refl _)) (fun k => g _ l (.disj k (.refl _))) l
      (fun k => ih k (g.add (fun s => g _ l (.disj k s))) h)
  | disjR i f k r _ ih =>
    exact fun g h => .disjR i f k (h _ r (.refl _)) (h _ r (.disj k (.refl _))) r
      (ih g (h.add (fun s => h _ r (.disj k s))))

end Cut

open Cut

theorem OMA.solution : type_of% @OMA.S_mo_152703.main := by
  intro X I D
  refine ⟨fun _ _ => ⟨elimCut, liftCF⟩, ?_, ?_, ?_, ?_⟩
  · intro G H T L J A p q
    exact elimCut (.simCut A (fun j => liftCF (p j)) (liftCF q))
  · intro G H a l r
    have t := reflectForm a ⟨G, H⟩
    exact t.2 r _ same (t.1 l)
  · intro G H d
    apply restrictCF (elimCut d)
    · intro a h b s
      exact ⟨a, .inl h, s⟩
    · intro a h b s
      exact ⟨a, .inr h, s⟩
  · intro d
    cases elimCut d <;> contradiction
