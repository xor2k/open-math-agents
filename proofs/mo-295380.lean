import OMAStatements.S_mo_295380

open OMA.S_mo_295380

namespace Mo295380

abbrev SN (t : Term) := Acc (fun u v => Beta v u) t
abbrev Red := Relation.ReflTransGen Beta

def up (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ρ n + 1

def ren (ρ : ℕ → ℕ) : Term → Term
  | .var n => .var (ρ n)
  | .app a b => .app (ren ρ a) (ren ρ b)
  | .lam a => .lam (ren (up ρ) a)

def upS (σ : ℕ → Term) : ℕ → Term
  | 0 => .var 0
  | n+1 => ren Nat.succ (σ n)

def sub (σ : ℕ → Term) : Term → Term
  | .var n => σ n
  | .app a b => .app (sub σ a) (sub σ b)
  | .lam a => .lam (sub (upS σ) a)

def cons (a : Term) (σ : ℕ → Term) : ℕ → Term
  | 0 => a
  | n+1 => σ n

abbrev one (a : Term) := cons a Term.var

lemma ren_comp (t : Term) (ρ τ : ℕ → ℕ) :
    ren ρ (ren τ t) = ren (ρ ∘ τ) t := by
  induction t generalizing ρ τ with
  | var n => rfl
  | app a b ha hb => simp only [ren, ha, hb]
  | lam a ha =>
    simp only [ren, ha]
    congr 2
    funext n
    cases n <;> rfl

lemma sub_ren (t : Term) (σ : ℕ → Term) (ρ : ℕ → ℕ) :
    sub σ (ren ρ t) = sub (σ ∘ ρ) t := by
  induction t generalizing σ ρ with
  | var n => rfl
  | app a b ha hb => simp only [ren, sub, ha, hb]
  | lam a ha =>
    simp only [ren, sub, ha]
    congr 2
    funext n
    cases n <;> rfl

lemma ren_sub (t : Term) (ρ : ℕ → ℕ) (σ : ℕ → Term) :
    ren ρ (sub σ t) = sub (ren ρ ∘ σ) t := by
  induction t generalizing ρ σ with
  | var n => rfl
  | app a b ha hb => simp only [ren, sub, ha, hb]
  | lam a ha =>
    simp only [ren, sub, ha]
    congr 2
    funext n
    cases n with
    | zero => rfl
    | succ n => simp only [Function.comp_apply, upS, ren_comp]; rfl

@[simp] lemma sub_var (t : Term) : sub Term.var t = t := by
  have h : upS Term.var = Term.var := by
    funext n
    cases n <;> rfl
  induction t <;> simp_all [sub]

lemma sub_sub (t : Term) (σ τ : ℕ → Term) :
    sub σ (sub τ t) = sub (sub σ ∘ τ) t := by
  induction t generalizing σ τ with
  | var n => rfl
  | app a b ha hb => simp only [sub, ha, hb]
  | lam a ha =>
    simp only [sub, ha]
    congr 2
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Function.comp_apply, upS, sub_ren, ren_sub]
      rfl

lemma lift_ren (t : Term) (k : ℕ) :
    liftIndices k t = ren (fun n => if n < k then n else n+1) t := by
  induction t generalizing k with
  | var n => rfl
  | app a b ha hb => simp only [liftIndices, ren, ha, hb]
  | lam a ha =>
    simp only [liftIndices, ren, ha]
    congr 2
    funext n
    cases n with
    | zero => simp [up]
    | succ n => simp [up]; split <;> rfl

@[simp] lemma lift_zero (t : Term) : liftIndices 0 t = ren Nat.succ t := by
  simp [lift_ren]

def atIndex (k : ℕ) (a : Term) (n : ℕ) : Term :=
  if n < k then .var n else if n = k then a else .var (n-1)

lemma atIndex_up (k : ℕ) (a : Term) :
    atIndex (k+1) (ren Nat.succ a) = upS (atIndex k a) := by
  funext n
  cases n with
  | zero => simp [atIndex, upS]
  | succ n =>
    by_cases h : n < k
    · simp [atIndex, upS, h, Nat.succ_lt_succ_iff, ren]
    by_cases h' : n = k
    · simp [atIndex, upS, h, h', Nat.succ_lt_succ_iff]
    · have hp : n - 1 + 1 = n := by omega
      simp [atIndex, upS, h, h', Nat.succ_lt_succ_iff, ren, hp]

lemma substitute_sub (t a : Term) (k : ℕ) :
    substitute k a t = sub (atIndex k a) t := by
  induction t generalizing k a with
  | var n => rfl
  | app f x hf hx => simp only [substitute, sub, hf, hx]
  | lam b hb => simp only [substitute, sub, hb, lift_zero, atIndex_up]

lemma subst_one (t a : Term) : substitute 0 a t = sub (one a) t := by
  rw [substitute_sub]
  congr 1
  funext n
  cases n <;> simp [atIndex, cons]

lemma sub_top (b a : Term) (σ : ℕ → Term) :
    sub (one (sub σ a)) (sub (upS σ) b) = sub σ (sub (one a) b) := by
  simp only [sub_sub]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Function.comp_apply, upS, cons, sub_ren]
    exact sub_var _

lemma beta_sub {t u : Term} (h : Beta t u) (σ : ℕ → Term) :
    Beta (sub σ t) (sub σ u) := by
  induction h generalizing σ with
  | contract b a =>
    simp only [sub, subst_one, ← sub_top]
    simpa only [subst_one] using Beta.contract (sub (upS σ) b) (sub σ a)
  | underLam h ih => exact Beta.underLam (ih _)
  | appLeft a h ih => exact Beta.appLeft _ (ih _)
  | appRight f h ih => exact Beta.appRight _ (ih _)

lemma ren_as_sub (t : Term) (ρ : ℕ → ℕ) : ren ρ t = sub (Term.var ∘ ρ) t := by
  rw [← sub_ren, sub_var]

lemma red_map {t u : Term} (h : Red t u) (f : Term → Term)
    (hf : ∀ {a b}, Beta a b → Beta (f a) (f b)) : Red (f t) (f u) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hf h)

lemma red_left {t u : Term} (h : Red t u) (a : Term) : Red (t.app a) (u.app a) :=
  red_map h (fun x => x.app a) (Beta.appLeft a)

lemma red_right {t u : Term} (h : Red t u) (f : Term) : Red (f.app t) (f.app u) :=
  red_map h f.app (Beta.appRight f)

lemma red_lam {t u : Term} (h : Red t u) : Red (.lam t) (.lam u) :=
  red_map h Term.lam Beta.underLam

lemma red_ren {t u : Term} (h : Red t u) (ρ : ℕ → ℕ) : Red (ren ρ t) (ren ρ u) :=
  red_map h (ren ρ) (by intro a b h; simp only [ren_as_sub]; exact beta_sub h _)

lemma sub_congr_red (t : Term) {σ τ : ℕ → Term}
    (h : ∀ n, Red (σ n) (τ n)) : Red (sub σ t) (sub τ t) := by
  induction t generalizing σ τ with
  | var n => exact h n
  | app a b ha hb =>
    exact (red_left (ha h) _).trans (red_right (hb h) _)
  | lam a ha =>
    apply red_lam
    apply ha
    intro n
    cases n with
    | zero => exact .refl
    | succ n => exact red_ren (h n) _

lemma red_one (b : Term) {a a' : Term} (h : Beta a a') :
    Red (sub (one a) b) (sub (one a') b) := by
  apply sub_congr_red
  intro n
  cases n
  · exact .single h
  · exact .refl

lemma sn_red {a b : Term} (h : Red a b) (ha : SN a) : SN b := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact ih.inv h

lemma sn_reflect (f : Term → Term) (hf : ∀ {a b}, Beta a b → Beta (f a) (f b))
    (t : Term) (h : SN (f t)) : SN t := by
  generalize he : f t = u at h
  induction h generalizing t with
  | intro u _ ih =>
    constructor
    intro v hv
    exact ih (f v) (he ▸ hf hv) v rfl

lemma sn_sub_reflect (t : Term) (σ : ℕ → Term) : SN (sub σ t) → SN t :=
  sn_reflect (sub σ) (fun h => beta_sub h σ) t

lemma sn_lam {t : Term} (h : SN t) : SN (.lam t) := by
  induction h with
  | intro t _ ih =>
    constructor
    intro u hu
    cases hu with
    | underLam h => exact ih _ h

def spine : Term → List Term → Term
  | t, [] => t
  | t, a :: as => spine (t.app a) as

lemma spine_beta {a b : Term} (h : Beta a b) (l : List Term) :
    Beta (spine a l) (spine b l) := by
  induction l generalizing a b with
  | nil => exact h
  | cons x l ih => exact ih (Beta.appLeft x h)

lemma spine_red {a b : Term} (h : Red a b) (l : List Term) :
    Red (spine a l) (spine b l) :=
  red_map h (fun t => spine t l) (fun h => spine_beta h l)

lemma spine_append (t : Term) (l r : List Term) :
    spine t (l ++ r) = spine (spine t l) r := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => exact ih _

lemma spine_cases {t u : Term} {l : List Term} (h : Beta (spine t l) u)
    (hn : ∀ b, t ≠ Term.lam b) :
    (∃ t', Beta t t' ∧ u = spine t' l) ∨
    (∃ l', (∀ s : Term, Beta (spine s l) (spine s l')) ∧ u = spine t l') := by
  induction l generalizing t u with
  | nil => exact Or.inl ⟨u, h, rfl⟩
  | cons a l ih =>
    rcases ih h (by intro b e; cases e) with ⟨t', ht, rfl⟩ | ⟨l', hl, rfl⟩
    · cases ht with
      | contract b x =>
        exact (hn b rfl).elim
      | appLeft x hb =>
        exact Or.inl ⟨_, hb, rfl⟩
      | appRight f ha =>
        exact Or.inr ⟨_ :: l, fun s => spine_beta (Beta.appRight s ha) l, rfl⟩
    · exact Or.inr ⟨a :: l', fun s => hl (s.app a), rfl⟩


lemma sn_of_trans {t : Term} (h : Acc (Relation.TransGen (fun u v => Beta v u)) t) : SN t := by
  induction h with
  | intro t _ ih => exact Acc.intro t fun u h => ih u (.single h)

lemma rev_red {t u : Term} (h : Red t u) :
    t = u ∨ Relation.TransGen (fun u v => Beta v u) u t := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    rcases ih with rfl | ih
    · exact Or.inr (.single h)
    · exact Or.inr ((Relation.TransGen.single (r := fun u v => Beta v u) h).trans ih)

lemma sn_expand (a b : Term) (l : List Term) (ha : SN a)
    (h : SN (spine (sub (one a) b) l)) : SN (spine (.app (.lam b) a) l) := by
  have hh := h.transGen
  clear h
  generalize he : spine (sub (one a) b) l = u at hh
  induction hh generalizing a b l with
  | intro u hu ih =>
    induction ha generalizing b l with
    | intro a ha ia =>
      constructor
      intro v hv
      rcases spine_cases hv (by intro b e; cases e) with ⟨t', ht, rfl⟩ | ⟨l', hl, rfl⟩
      · cases ht with
        | contract =>
          rw [subst_one, he]
          exact sn_of_trans (Acc.intro u hu)
        | appLeft _ hb =>
          cases hb with
          | underLam hb =>
            exact ih _ (.single (he ▸ spine_beta (beta_sub hb _) l)) a _ l (Acc.intro a ha) rfl
        | appRight _ hb =>
          have hr := spine_red (red_one b hb) l
          rw [he] at hr
          rcases rev_red hr with he' | ht'
          · exact ia _ hb b l he'.symm
          · exact ih _ ht' _ b l (ha _ hb) rfl
      · exact ih _ (.single (he ▸ hl _)) a b l' (Acc.intro a ha) rfl

lemma sn_left {a b : Term} (h : SN (a.app b)) : SN a :=
  sn_reflect (fun a => a.app b) (Beta.appLeft b) a h

inductive Neutral : Term → Prop
  | var (v) : Neutral (.var v)
  | app {a} (b) : Neutral a → Neutral (.app a b)

lemma neutral_red {t u : Term} (h : Beta t u) : Neutral t → Neutral u := by
  induction h with
  | contract => intro h; cases h with | app _ h => cases h
  | underLam => intro h; cases h
  | appLeft a _ ih => intro h; cases h with | app _ h => exact .app a (ih h)
  | appRight _ _ _ => intro h; cases h with | app _ h => exact .app _ h

lemma sn_var (v : ℕ) : SN (.var v) := by
  constructor
  intro u h
  cases h

lemma sn_app_neutral {x y : Term} (hx : SN x) (hy : SN y) (hn : Neutral x) :
    SN (.app x y) := by
  induction hx generalizing y with
  | intro x hx ix =>
    induction hy with
    | intro y hy iy =>
      constructor
      intro u hu
      cases hu with
      | contract => cases hn
      | appLeft _ hh => exact ix _ hh (Acc.intro y hy) (neutral_red hh hn)
      | appRight _ hh => exact iy _ hh

structure Sat (α : Type) where
  R : α → Term → Prop
  sn : ∀ {x t}, R x t → SN t
  exp : ∀ {x b a l}, SN a → R x (spine (sub (one a) b) l) →
    R x (spine (.app (.lam b) a) l)

lemma spine_snoc (t a : Term) (l : List Term) :
    (spine t l).app a = spine t (l ++ [a]) := by rw [spine_append]; rfl

def arr {α β : Type} (P : Sat α) (Q : Sat β) : Sat (α → β) where
  R f t := SN t ∧ ∀ x a, P.R x a → Q.R (f x) (t.app a)
  sn := And.left
  exp := by
    intro f b a l ha ⟨ht, h⟩
    refine ⟨sn_expand a b l ha ht, fun x y hy => ?_⟩
    simpa only [← spine_snoc] using Q.exp (l := l ++ [y]) ha
      (by simpa only [← spine_snoc] using h x y hy)


def normal (v : ℕ) (s z : Term) : Term :=
  Nat.rec z (fun _ t => s.app t) v

def natR : Sat ℕ where
  R n t := SN t ∧ ∀ (α : Type) (P : Sat α) (f : α → α) (x : α) (s z : Term),
    (arr P P).R f s → P.R x z → P.R ((f^[n]) x) ((t.app s).app z)
  sn := And.left
  exp := by
    intro n b a l ha ⟨ht, h⟩
    refine ⟨sn_expand a b l ha ht, fun α P f x s z hs hz => ?_⟩
    simpa only [← spine_snoc] using P.exp (l := (l ++ [s]) ++ [z]) ha
      (by simpa only [← spine_snoc] using h α P f x s z hs hz)

@[simp] lemma one_shift (a : Term) : one a ∘ Nat.succ = Term.var := rfl

@[simp] lemma two_shift (a b : Term) :
    cons a (one b) ∘ Nat.succ ∘ Nat.succ = Term.var := rfl

@[simp] lemma sub_consShift (b a : Term) (σ : ℕ → Term) :
    sub (one a) (sub (upS σ) b) = sub (cons a σ) b := by
  rw [sub_sub]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n => simp only [Function.comp_apply, upS, sub_ren, cons]; exact sub_var _

lemma arr_intro {α β} {P : Sat α} {Q : Sat β} {f : α → β} {b : Term}
    (hex : ∃ x a, P.R x a) (h : ∀ x a, P.R x a → Q.R (f x) (sub (one a) b)) :
    (arr P Q).R f (.lam b) := by
  obtain ⟨x, a, ha⟩ := hex
  refine ⟨sn_lam (sn_sub_reflect b _ (Q.sn (h x a ha))), fun y t ht => ?_⟩
  exact Q.exp (l := []) (P.sn ht) (h y t ht)

lemma arr_elim {α β} {P : Sat α} {Q : Sat β} {f : α → β} {t a : Term} {x : α}
    (h : (arr P Q).R f t) (ha : P.R x a) : Q.R (f x) (t.app a) :=
  h.2 x a ha

@[simp] lemma sub_normal (σ : ℕ → Term) (n : ℕ) (s z : Term) :
    sub σ (normal n s z) = normal n (sub σ s) (sub σ z) := by
  induction n with
  | zero => rfl
  | succ n ih => change sub σ (s.app (normal n s z)) = _; simp only [sub, ih]; rfl

lemma normal_rel {α} (P : Sat α) (f : α → α) (x : α) (s z : Term)
    (hs : (arr P P).R f s) (hz : P.R x z) (n : ℕ) :
    P.R ((f^[n]) x) (normal n s z) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact arr_elim hs ih

lemma normal_sn (n : ℕ) (s z : ℕ) : SN (normal n (.var s) (.var z)) := by
  induction n with
  | zero => exact sn_var _
  | succ n ih => exact sn_app_neutral (sn_var _) ih (.var _)

lemma church_eq (n : ℕ) : church n = .lam (.lam (normal n (.var 1) (.var 0))) := rfl

lemma church_rel (n : ℕ) : natR.R n (church n) := by
  rw [church_eq]
  refine ⟨sn_lam (sn_lam (normal_sn n 1 0)), fun α P f x s z hs hz => ?_⟩
  apply P.exp (l := [z]) (arr P P |>.sn hs)
  change P.R _ ((Term.lam (sub (upS (one s)) (normal n (.var 1) (.var 0)))).app z)
  apply P.exp (l := []) (P.sn hz)
  simp only [sub_normal, sub, upS, cons, sub_ren, one_shift, sub_var, spine]
  change P.R _ (normal n s z)
  exact normal_rel P f x s z hs hz n

lemma red_expand (a b : Term) (l : List Term) :
    Red (spine (.app (.lam b) a) l) (spine (sub (one a) b) l) := by
  apply spine_red
  exact .single (by rw [← subst_one]; exact Beta.contract _ _)

def observe (w : ℕ → Term) : Sat ℕ where
  R n t := SN t ∧ Red t (w n)
  sn := And.left
  exp := fun ha h => ⟨sn_expand _ _ _ ha h.1, (red_expand _ _ _).trans h.2⟩

lemma read_nat {n t} (h : natR.R n t) :
    (observe (fun n => normal n (.var 1) (.var 0))).R n ((t.app (.var 1)).app (.var 0)) := by
  let P := observe (fun n => normal n (.var 1) (.var 0))
  have hs : (arr P P).R Nat.succ (.var 1) :=
    ⟨sn_var _, fun _ a ha => ⟨sn_app_neutral (sn_var _) ha.1 (.var _), red_right ha.2 _⟩⟩
  have hz : P.R 0 (.var 0) := ⟨sn_var _, .refl⟩
  have hi : (Nat.succ^[n]) 0 = n := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  simpa only [hi] using h.2 ℕ P Nat.succ 0 (.var 1) (.var 0) hs hz


@[simp] lemma sub_church (σ : ℕ → Term) (n : ℕ) : sub σ (church n) = church n := by
  rw [church_eq]
  simp only [sub, sub_normal, upS, ren]

def prodR {α β} (P : Sat α) (Q : Sat β) : Sat (α × β) where
  R p t := SN t ∧ ∀ (γ : Type) (R : Sat γ) (f : α → β → γ) (k : Term),
    (arr P (arr Q R)).R f k → R.R (f p.1 p.2) (t.app k)
  sn := And.left
  exp := by
    intro p b a l ha ⟨ht, h⟩
    refine ⟨sn_expand a b l ha ht, fun γ R f k hk => ?_⟩
    simpa only [← spine_snoc] using R.exp (l := l ++ [k]) ha
      (by simpa only [← spine_snoc] using h γ R f k hk)

abbrev Has {α} (P : Sat α) (x : α) (t : Term) := ∀ σ, P.R x (sub σ t)

lemma bind_rel {α β} {P : Sat α} {Q : Sat β} {f : α → β} {b : Term} (σ : ℕ → Term)
    (hex : ∃ x a, P.R x a) (h : ∀ x a, P.R x a → Q.R (f x) (sub (cons a σ) b)) :
    (arr P Q).R f (sub σ (.lam b)) := by
  apply arr_intro hex
  simpa only [sub_consShift] using h

lemma nat_ex : ∃ n t, natR.R n t := ⟨0, _, church_rel 0⟩

def mkprod (a b : Term) : Term :=
  .lam ((Term.var 0 |>.app (ren Nat.succ a)).app (ren Nat.succ b))

@[simp] lemma sub_mkprod (σ : ℕ → Term) (a b : Term) :
    sub σ (mkprod a b) = mkprod (sub σ a) (sub σ b) := by
  simp only [mkprod, sub, upS, sub_ren, ren_sub]
  rfl

lemma prod_mk {α β} {P : Sat α} {Q : Sat β} {x y a b}
    (ha : P.R x a) (hb : Q.R y b) : (prodR P Q).R (x,y) (mkprod a b) := by
  have H (k : Term) : sub (one k) ((Term.var 0 |>.app (ren Nat.succ a)).app (ren Nat.succ b))
      = (k.app a).app b := by simp only [sub, cons, sub_ren, one_shift, sub_var]
  refine ⟨sn_lam (sn_sub_reflect _ (one (.var 0)) ?_),
    fun γ R f k hk => ?_⟩
  · rw [H]
    exact sn_app_neutral (sn_app_neutral (sn_var _) (P.sn ha) (.var _)) (Q.sn hb) (.app _ (.var _))
  · apply R.exp (l := []) ((arr P (arr Q R)).sn hk)
    rw [H]
    exact arr_elim (arr_elim hk ha) hb

def fstT : Term := .lam (.lam (.var 1))
def sndT : Term := .lam (.lam (.var 0))

@[simp] lemma sub_fstT (σ : ℕ → Term) : sub σ fstT = fstT := rfl
@[simp] lemma sub_sndT (σ : ℕ → Term) : sub σ sndT = sndT := rfl

lemma fst_rel {α β} {P : Sat α} {Q : Sat β}
    (hp : ∃ x a, P.R x a) (hq : ∃ x a, Q.R x a) :
    (arr P (arr Q P)).R (fun x _ => x) fstT := by
  apply arr_intro hp
  intro x a ha
  apply arr_intro hq
  intro y b hb
  change P.R x (sub (one b) (ren Nat.succ a))
  simpa only [sub_ren, one_shift, sub_var] using ha

lemma snd_rel {α β} {P : Sat α} {Q : Sat β}
    (hp : ∃ x a, P.R x a) (hq : ∃ x a, Q.R x a) :
    (arr P (arr Q Q)).R (fun _ y => y) sndT := by
  apply arr_intro hp
  intro x a ha
  exact arr_intro hq fun y b hb => hb

lemma prod_fst {α β} {P : Sat α} {Q : Sat β} {p t}
    (hp : ∃ x a, P.R x a) (hq : ∃ x a, Q.R x a)
    (h : (prodR P Q).R p t) : P.R p.1 (t.app fstT) :=
  h.2 α P _ _ (fst_rel hp hq)

lemma prod_snd {α β} {P : Sat α} {Q : Sat β} {p t}
    (hp : ∃ x a, P.R x a) (hq : ∃ x a, Q.R x a)
    (h : (prodR P Q).R p t) : Q.R p.2 (t.app sndT) :=
  h.2 β Q _ _ (snd_rel hp hq)

abbrev npR := prodR natR natR

lemma np_ex : ∃ p t, npR.R p t := ⟨_, _, prod_mk (church_rel 0) (church_rel 0)⟩

def sucT : Term := .lam (.lam (.lam ((Term.var 1).app
  (((Term.var 2).app (.var 1)).app (.var 0)))))

lemma suc_has : Has (arr natR natR) Nat.succ sucT := by
  intro σ
  apply bind_rel σ nat_ex
  intro n a ha
  have hn : SN (.lam (.lam ((Term.var 1).app
      (((ren Nat.succ (ren Nat.succ a)).app (.var 1)).app (.var 0))))) := by
    have H := (read_nat ha).1
    have H' := sn_app_neutral (sn_var 1) H (.var 1)
    apply sn_lam
    apply sn_lam
    apply sn_sub_reflect _ (cons (.var 0) (one (.var 1)))
    simpa only [sub, cons, sub_ren, Function.comp_assoc, two_shift, sub_var] using H'
  refine ⟨hn, fun α P f x s z hs hz => ?_⟩
  change P.R _ (((Term.lam (Term.lam _)).app s).app z)
  apply P.exp (l := [z]) ((arr P P).sn hs)
  apply P.exp (l := []) (P.sn hz)
  change P.R _ (sub (one z) (sub (upS (one s))
    ((Term.var 1).app (((ren Nat.succ (ren Nat.succ a)).app (.var 1)).app (.var 0)))))
  rw [sub_consShift]
  simp only [sub, cons, sub_ren, Function.comp_assoc, two_shift, sub_var]
  rw [Function.iterate_succ_apply']
  exact arr_elim hs (ha.2 α P f x s z hs hz)

lemma iter_rel {α} {P : Sat α} {n a f s x z}
    (hn : natR.R n a) (hs : (arr P P).R f s) (hz : P.R x z) :
    P.R ((f^[n]) x) ((a.app s).app z) := hn.2 α P f x s z hs hz

def pairT : Term := .lam (.lam (mkprod (.var 1) (.var 0)))

lemma pair_has : Has (arr natR (arr natR npR)) Prod.mk pairT := by
  intro σ
  apply bind_rel σ nat_ex
  intro x a ha
  apply bind_rel _ nat_ex
  intro y b hb
  rw [sub_mkprod]
  exact prod_mk ha hb

def fstN : Term := .lam ((Term.var 0).app fstT)
def sndN : Term := .lam ((Term.var 0).app sndT)

lemma fst_has : Has (arr npR natR) Prod.fst fstN := by
  intro σ
  apply bind_rel σ np_ex
  intro p t hp
  simpa only [sub, sub_fstT, cons] using prod_fst nat_ex nat_ex hp

lemma snd_has : Has (arr npR natR) Prod.snd sndN := by
  intro σ
  apply bind_rel σ np_ex
  intro p t hp
  simpa only [sub, sub_sndT, cons] using prod_snd nat_ex nat_ex hp


def addT  : Term := (Term.lam (Term.lam (((Term.var 1).app sucT).app (Term.var 0))))

lemma addT_has   : Has (arr natR (arr natR natR)) (fun x => (fun y => ((Nat.succ^[x]) y))) (addT) := by
  intro σ
  exact (bind_rel (b := (Term.lam (((Term.var 1).app sucT).app (Term.var 0)))) (f := (fun x => (fun y => ((Nat.succ^[x]) y)))) σ nat_ex (fun x ax hx => (bind_rel (b := (((Term.var 1).app sucT).app (Term.var 0))) (f := (fun y => ((Nat.succ^[x]) y))) (cons ax σ) nat_ex (fun y ay hy => (iter_rel (P := natR) (n := x) (f := Nat.succ) (x := y) hx (suc_has (cons ay (cons ax σ))) hy)))))

lemma add_has : Has (arr natR (arr natR natR)) Nat.add addT := by
  have H (x y : ℕ) : (Nat.succ^[x]) y = x + y := by
    induction x with
    | zero => simp
    | succ x ih => rw [Function.iterate_succ_apply', ih]; omega
  convert addT_has using 1
  funext x y
  exact (H x y).symm

def mulT  : Term := (Term.lam (Term.lam (((Term.var 1).app (addT.app (Term.var 0))).app (church 0))))

lemma mulT_has   : Has (arr natR (arr natR natR)) (fun x => (fun y => (((Nat.add y)^[x]) 0))) (mulT) := by
  intro σ
  exact (bind_rel (b := (Term.lam (((Term.var 1).app (addT.app (Term.var 0))).app (church 0)))) (f := (fun x => (fun y => (((Nat.add y)^[x]) 0)))) σ nat_ex (fun x ax hx => (bind_rel (b := (((Term.var 1).app (addT.app (Term.var 0))).app (church 0))) (f := (fun y => (((Nat.add y)^[x]) 0))) (cons ax σ) nat_ex (fun y ay hy => (iter_rel (P := natR) (n := x) (f := (Nat.add y)) (x := 0) hx (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.add) (x := y) (add_has (cons ay (cons ax σ))) hy) (show natR.R 0 (sub (cons ay (cons ax σ)) (church 0)) by rw [sub_church]; exact church_rel 0))))))

lemma mul_has : Has (arr natR (arr natR natR)) Nat.mul mulT := by
  have H (x y : ℕ) : ((Nat.add y)^[x]) 0 = x * y := by
    induction x with
    | zero => simp
    | succ x ih => rw [Function.iterate_succ_apply', ih, Nat.succ_mul, Nat.add_comm]; rfl
  convert mulT_has using 1
  funext x y
  exact (H x y).symm

def predT  : Term := (Term.lam (fstN.app (((Term.var 0).app (Term.lam ((pairT.app (sndN.app (Term.var 0))).app (sucT.app (sndN.app (Term.var 0)))))).app ((pairT.app (church 0)).app (church 0)))))

lemma predT_has   : Has (arr natR natR) (fun x => (Prod.fst (((fun u => ((Prod.mk (Prod.snd u)) (Nat.succ (Prod.snd u))))^[x]) ((Prod.mk 0) 0)))) (predT) := by
  intro σ
  exact (bind_rel (b := (fstN.app (((Term.var 0).app (Term.lam ((pairT.app (sndN.app (Term.var 0))).app (sucT.app (sndN.app (Term.var 0)))))).app ((pairT.app (church 0)).app (church 0))))) (f := (fun x => (Prod.fst (((fun u => ((Prod.mk (Prod.snd u)) (Nat.succ (Prod.snd u))))^[x]) ((Prod.mk 0) 0))))) σ nat_ex (fun x ax hx => (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := (((fun u => ((Prod.mk (Prod.snd u)) (Nat.succ (Prod.snd u))))^[x]) ((Prod.mk 0) 0))) (fst_has (cons ax σ)) (iter_rel (P := npR) (n := x) (f := (fun u => ((Prod.mk (Prod.snd u)) (Nat.succ (Prod.snd u))))) (x := ((Prod.mk 0) 0)) hx (bind_rel (b := ((pairT.app (sndN.app (Term.var 0))).app (sucT.app (sndN.app (Term.var 0))))) (f := (fun u => ((Prod.mk (Prod.snd u)) (Nat.succ (Prod.snd u))))) (cons ax σ) np_ex (fun u au hu => (arr_elim (P := natR) (Q := npR) (f := (Prod.mk (Prod.snd u))) (x := (Nat.succ (Prod.snd u))) (arr_elim (P := natR) (Q := (arr natR npR)) (f := Prod.mk) (x := (Prod.snd u)) (pair_has (cons au (cons ax σ))) (arr_elim (P := npR) (Q := natR) (f := Prod.snd) (x := u) (snd_has (cons au (cons ax σ))) hu)) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := (Prod.snd u)) (suc_has (cons au (cons ax σ))) (arr_elim (P := npR) (Q := natR) (f := Prod.snd) (x := u) (snd_has (cons au (cons ax σ))) hu))))) (arr_elim (P := natR) (Q := npR) (f := (Prod.mk 0)) (x := 0) (arr_elim (P := natR) (Q := (arr natR npR)) (f := Prod.mk) (x := 0) (pair_has (cons ax σ)) (show natR.R 0 (sub (cons ax σ) (church 0)) by rw [sub_church]; exact church_rel 0)) (show natR.R 0 (sub (cons ax σ) (church 0)) by rw [sub_church]; exact church_rel 0))))))

lemma pred_has : Has (arr natR natR) Nat.pred predT := by
  have H (x : ℕ) : ((fun u : ℕ × ℕ => (u.2, u.2.succ))^[x]) (0,0) = (x.pred,x) := by
    induction x with
    | zero => rfl
    | succ x ih => rw [Function.iterate_succ_apply', ih]; rfl
  convert predT_has using 1
  funext x
  rw [H]

def subT  : Term := (Term.lam (Term.lam (((Term.var 0).app predT).app (Term.var 1))))

lemma subT_has   : Has (arr natR (arr natR natR)) (fun x => (fun y => ((Nat.pred^[y]) x))) (subT) := by
  intro σ
  exact (bind_rel (b := (Term.lam (((Term.var 0).app predT).app (Term.var 1)))) (f := (fun x => (fun y => ((Nat.pred^[y]) x)))) σ nat_ex (fun x ax hx => (bind_rel (b := (((Term.var 0).app predT).app (Term.var 1))) (f := (fun y => ((Nat.pred^[y]) x))) (cons ax σ) nat_ex (fun y ay hy => (iter_rel (P := natR) (n := y) (f := Nat.pred) (x := x) hy (pred_has (cons ay (cons ax σ))) hx)))))

lemma sub_has : Has (arr natR (arr natR natR)) Nat.sub subT := by
  have H (x y : ℕ) : (Nat.pred^[y]) x = x - y := by
    induction y with
    | zero => simp
    | succ y ih => rw [Function.iterate_succ_apply', ih]; simp only [Nat.pred_eq_sub_one]; omega
  convert subT_has using 1
  funext x y
  exact (H x y).symm

def ifT  : Term := (Term.lam (Term.lam (Term.lam (((Term.var 2).app (Term.lam (Term.var 1))).app (Term.var 1)))))

lemma ifT_has   : Has (arr natR (arr natR (arr natR natR))) (fun x => (fun y => (fun z => (((fun q => z)^[x]) y)))) (ifT) := by
  intro σ
  exact (bind_rel (b := (Term.lam (Term.lam (((Term.var 2).app (Term.lam (Term.var 1))).app (Term.var 1))))) (f := (fun x => (fun y => (fun z => (((fun q => z)^[x]) y))))) σ nat_ex (fun x ax hx => (bind_rel (b := (Term.lam (((Term.var 2).app (Term.lam (Term.var 1))).app (Term.var 1)))) (f := (fun y => (fun z => (((fun q => z)^[x]) y)))) (cons ax σ) nat_ex (fun y ay hy => (bind_rel (b := (((Term.var 2).app (Term.lam (Term.var 1))).app (Term.var 1))) (f := (fun z => (((fun q => z)^[x]) y))) (cons ay (cons ax σ)) nat_ex (fun z az hz => (iter_rel (P := natR) (n := x) (f := (fun q => z)) (x := y) hx (bind_rel (b := (Term.var 1)) (f := (fun q => z)) (cons az (cons ay (cons ax σ))) nat_ex (fun q aq hq => hz)) hy)))))))

def chooseZero (x y z : ℕ) := if x = 0 then y else z

lemma if_has : Has (arr natR (arr natR (arr natR natR))) chooseZero ifT := by
  convert ifT_has using 1
  funext x y z
  cases x with
  | zero => rfl
  | succ x => simp [chooseZero, Function.iterate_succ_apply']

def natPairT  : Term := (Term.lam (Term.lam (((ifT.app ((subT.app (sucT.app (Term.var 1))).app (Term.var 0))).app ((addT.app ((mulT.app (Term.var 0)).app (Term.var 0))).app (Term.var 1))).app ((addT.app ((addT.app ((mulT.app (Term.var 1)).app (Term.var 1))).app (Term.var 1))).app (Term.var 0)))))

lemma natPairT_has   : Has (arr natR (arr natR natR)) (fun x => (fun y => (((chooseZero ((Nat.sub (Nat.succ x)) y)) ((Nat.add ((Nat.mul y) y)) x)) ((Nat.add ((Nat.add ((Nat.mul x) x)) x)) y)))) (natPairT) := by
  intro σ
  exact (bind_rel (b := (Term.lam (((ifT.app ((subT.app (sucT.app (Term.var 1))).app (Term.var 0))).app ((addT.app ((mulT.app (Term.var 0)).app (Term.var 0))).app (Term.var 1))).app ((addT.app ((addT.app ((mulT.app (Term.var 1)).app (Term.var 1))).app (Term.var 1))).app (Term.var 0))))) (f := (fun x => (fun y => (((chooseZero ((Nat.sub (Nat.succ x)) y)) ((Nat.add ((Nat.mul y) y)) x)) ((Nat.add ((Nat.add ((Nat.mul x) x)) x)) y))))) σ nat_ex (fun x ax hx => (bind_rel (b := (((ifT.app ((subT.app (sucT.app (Term.var 1))).app (Term.var 0))).app ((addT.app ((mulT.app (Term.var 0)).app (Term.var 0))).app (Term.var 1))).app ((addT.app ((addT.app ((mulT.app (Term.var 1)).app (Term.var 1))).app (Term.var 1))).app (Term.var 0)))) (f := (fun y => (((chooseZero ((Nat.sub (Nat.succ x)) y)) ((Nat.add ((Nat.mul y) y)) x)) ((Nat.add ((Nat.add ((Nat.mul x) x)) x)) y)))) (cons ax σ) nat_ex (fun y ay hy => (arr_elim (P := natR) (Q := natR) (f := ((chooseZero ((Nat.sub (Nat.succ x)) y)) ((Nat.add ((Nat.mul y) y)) x))) (x := ((Nat.add ((Nat.add ((Nat.mul x) x)) x)) y)) (arr_elim (P := natR) (Q := (arr natR natR)) (f := (chooseZero ((Nat.sub (Nat.succ x)) y))) (x := ((Nat.add ((Nat.mul y) y)) x)) (arr_elim (P := natR) (Q := (arr natR (arr natR natR))) (f := chooseZero) (x := ((Nat.sub (Nat.succ x)) y)) (if_has (cons ay (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := (Nat.sub (Nat.succ x))) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.sub) (x := (Nat.succ x)) (sub_has (cons ay (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := x) (suc_has (cons ay (cons ax σ))) hx)) hy)) (arr_elim (P := natR) (Q := natR) (f := (Nat.add ((Nat.mul y) y))) (x := x) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.add) (x := ((Nat.mul y) y)) (add_has (cons ay (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := (Nat.mul y)) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.mul) (x := y) (mul_has (cons ay (cons ax σ))) hy) hy)) hx)) (arr_elim (P := natR) (Q := natR) (f := (Nat.add ((Nat.add ((Nat.mul x) x)) x))) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.add) (x := ((Nat.add ((Nat.mul x) x)) x)) (add_has (cons ay (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := (Nat.add ((Nat.mul x) x))) (x := x) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.add) (x := ((Nat.mul x) x)) (add_has (cons ay (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := (Nat.mul x)) (x := x) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.mul) (x := x) (mul_has (cons ay (cons ax σ))) hx) hx)) hx)) hy))))))

lemma natPair_has : Has (arr natR (arr natR natR)) Nat.pair natPairT := by
  convert natPairT_has using 1
  funext x y
  simp [Nat.pair, chooseZero, Nat.sub_eq_zero_iff_le, Nat.succ_le_iff]

def sqrtT  : Term := (Term.lam (sndN.app (((Term.var 0).app (Term.lam ((pairT.app (sucT.app (fstN.app (Term.var 0)))).app (((ifT.app ((subT.app ((mulT.app (sucT.app (fstN.app (Term.var 0)))).app (sucT.app (fstN.app (Term.var 0))))).app (Term.var 1))).app (sucT.app (fstN.app (Term.var 0)))).app (sndN.app (Term.var 0)))))).app ((pairT.app (church 0)).app (church 0)))))

lemma sqrtT_has   : Has (arr natR natR) (fun x => (Prod.snd (((fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (((chooseZero ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x)) (Nat.succ (Prod.fst u))) (Prod.snd u))))^[x]) ((Prod.mk 0) 0)))) (sqrtT) := by
  intro σ
  exact (bind_rel (b := (sndN.app (((Term.var 0).app (Term.lam ((pairT.app (sucT.app (fstN.app (Term.var 0)))).app (((ifT.app ((subT.app ((mulT.app (sucT.app (fstN.app (Term.var 0)))).app (sucT.app (fstN.app (Term.var 0))))).app (Term.var 1))).app (sucT.app (fstN.app (Term.var 0)))).app (sndN.app (Term.var 0)))))).app ((pairT.app (church 0)).app (church 0))))) (f := (fun x => (Prod.snd (((fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (((chooseZero ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x)) (Nat.succ (Prod.fst u))) (Prod.snd u))))^[x]) ((Prod.mk 0) 0))))) σ nat_ex (fun x ax hx => (arr_elim (P := npR) (Q := natR) (f := Prod.snd) (x := (((fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (((chooseZero ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x)) (Nat.succ (Prod.fst u))) (Prod.snd u))))^[x]) ((Prod.mk 0) 0))) (snd_has (cons ax σ)) (iter_rel (P := npR) (n := x) (f := (fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (((chooseZero ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x)) (Nat.succ (Prod.fst u))) (Prod.snd u))))) (x := ((Prod.mk 0) 0)) hx (bind_rel (b := ((pairT.app (sucT.app (fstN.app (Term.var 0)))).app (((ifT.app ((subT.app ((mulT.app (sucT.app (fstN.app (Term.var 0)))).app (sucT.app (fstN.app (Term.var 0))))).app (Term.var 1))).app (sucT.app (fstN.app (Term.var 0)))).app (sndN.app (Term.var 0))))) (f := (fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (((chooseZero ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x)) (Nat.succ (Prod.fst u))) (Prod.snd u))))) (cons ax σ) np_ex (fun u au hu => (arr_elim (P := natR) (Q := npR) (f := (Prod.mk (Nat.succ (Prod.fst u)))) (x := (((chooseZero ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x)) (Nat.succ (Prod.fst u))) (Prod.snd u))) (arr_elim (P := natR) (Q := (arr natR npR)) (f := Prod.mk) (x := (Nat.succ (Prod.fst u))) (pair_has (cons au (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := (Prod.fst u)) (suc_has (cons au (cons ax σ))) (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := u) (fst_has (cons au (cons ax σ))) hu))) (arr_elim (P := natR) (Q := natR) (f := ((chooseZero ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x)) (Nat.succ (Prod.fst u)))) (x := (Prod.snd u)) (arr_elim (P := natR) (Q := (arr natR natR)) (f := (chooseZero ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x))) (x := (Nat.succ (Prod.fst u))) (arr_elim (P := natR) (Q := (arr natR (arr natR natR))) (f := chooseZero) (x := ((Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) x)) (if_has (cons au (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := (Nat.sub ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u))))) (x := x) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.sub) (x := ((Nat.mul (Nat.succ (Prod.fst u))) (Nat.succ (Prod.fst u)))) (sub_has (cons au (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := (Nat.mul (Nat.succ (Prod.fst u)))) (x := (Nat.succ (Prod.fst u))) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.mul) (x := (Nat.succ (Prod.fst u))) (mul_has (cons au (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := (Prod.fst u)) (suc_has (cons au (cons ax σ))) (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := u) (fst_has (cons au (cons ax σ))) hu))) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := (Prod.fst u)) (suc_has (cons au (cons ax σ))) (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := u) (fst_has (cons au (cons ax σ))) hu)))) hx)) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := (Prod.fst u)) (suc_has (cons au (cons ax σ))) (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := u) (fst_has (cons au (cons ax σ))) hu))) (arr_elim (P := npR) (Q := natR) (f := Prod.snd) (x := u) (snd_has (cons au (cons ax σ))) hu))))) (arr_elim (P := natR) (Q := npR) (f := (Prod.mk 0)) (x := 0) (arr_elim (P := natR) (Q := (arr natR npR)) (f := Prod.mk) (x := 0) (pair_has (cons ax σ)) (show natR.R 0 (sub (cons ax σ) (church 0)) by rw [sub_church]; exact church_rel 0)) (show natR.R 0 (sub (cons ax σ) (church 0)) by rw [sub_church]; exact church_rel 0))))))

lemma sqrt_has : Has (arr natR natR) Nat.sqrt sqrtT := by
  let step (x : ℕ) (u : ℕ × ℕ) :=
    (u.1.succ, chooseZero (u.1.succ * u.1.succ - x) u.1.succ u.2)
  have H (x n : ℕ) : ((step x)^[n]) (0,0) = (n, min n x.sqrt) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, chooseZero, Nat.sub_eq_zero_iff_le, ← Nat.le_sqrt, Prod.mk.injEq, true_and]
      split <;> omega
  convert sqrtT_has using 1
  funext x
  change x.sqrt = (((step x)^[x]) (0,0)).2
  rw [H, min_eq_right (Nat.sqrt_le_self x)]

def unpairT  : Term := (Term.lam ((Term.lam ((Term.lam ((pairT.app (((ifT.app ((subT.app (sucT.app (Term.var 0))).app (Term.var 1))).app (Term.var 0)).app (Term.var 1))).app (((ifT.app ((subT.app (sucT.app (Term.var 0))).app (Term.var 1))).app (Term.var 1)).app ((subT.app (Term.var 0)).app (Term.var 1))))).app ((subT.app (Term.var 1)).app ((mulT.app (Term.var 0)).app (Term.var 0))))).app (sqrtT.app (Term.var 0))))

lemma unpairT_has   : Has (arr natR npR) (fun x => ((fun y => ((fun z => ((Prod.mk (((chooseZero ((Nat.sub (Nat.succ z)) y)) z) y)) (((chooseZero ((Nat.sub (Nat.succ z)) y)) y) ((Nat.sub z) y)))) ((Nat.sub x) ((Nat.mul y) y)))) (Nat.sqrt x))) (unpairT) := by
  intro σ
  exact (bind_rel (b := ((Term.lam ((Term.lam ((pairT.app (((ifT.app ((subT.app (sucT.app (Term.var 0))).app (Term.var 1))).app (Term.var 0)).app (Term.var 1))).app (((ifT.app ((subT.app (sucT.app (Term.var 0))).app (Term.var 1))).app (Term.var 1)).app ((subT.app (Term.var 0)).app (Term.var 1))))).app ((subT.app (Term.var 1)).app ((mulT.app (Term.var 0)).app (Term.var 0))))).app (sqrtT.app (Term.var 0)))) (f := (fun x => ((fun y => ((fun z => ((Prod.mk (((chooseZero ((Nat.sub (Nat.succ z)) y)) z) y)) (((chooseZero ((Nat.sub (Nat.succ z)) y)) y) ((Nat.sub z) y)))) ((Nat.sub x) ((Nat.mul y) y)))) (Nat.sqrt x)))) σ nat_ex (fun x ax hx => (arr_elim (P := natR) (Q := npR) (f := (fun y => ((fun z => ((Prod.mk (((chooseZero ((Nat.sub (Nat.succ z)) y)) z) y)) (((chooseZero ((Nat.sub (Nat.succ z)) y)) y) ((Nat.sub z) y)))) ((Nat.sub x) ((Nat.mul y) y))))) (x := (Nat.sqrt x)) (bind_rel (b := ((Term.lam ((pairT.app (((ifT.app ((subT.app (sucT.app (Term.var 0))).app (Term.var 1))).app (Term.var 0)).app (Term.var 1))).app (((ifT.app ((subT.app (sucT.app (Term.var 0))).app (Term.var 1))).app (Term.var 1)).app ((subT.app (Term.var 0)).app (Term.var 1))))).app ((subT.app (Term.var 1)).app ((mulT.app (Term.var 0)).app (Term.var 0))))) (f := (fun y => ((fun z => ((Prod.mk (((chooseZero ((Nat.sub (Nat.succ z)) y)) z) y)) (((chooseZero ((Nat.sub (Nat.succ z)) y)) y) ((Nat.sub z) y)))) ((Nat.sub x) ((Nat.mul y) y))))) (cons ax σ) nat_ex (fun y ay hy => (arr_elim (P := natR) (Q := npR) (f := (fun z => ((Prod.mk (((chooseZero ((Nat.sub (Nat.succ z)) y)) z) y)) (((chooseZero ((Nat.sub (Nat.succ z)) y)) y) ((Nat.sub z) y))))) (x := ((Nat.sub x) ((Nat.mul y) y))) (bind_rel (b := ((pairT.app (((ifT.app ((subT.app (sucT.app (Term.var 0))).app (Term.var 1))).app (Term.var 0)).app (Term.var 1))).app (((ifT.app ((subT.app (sucT.app (Term.var 0))).app (Term.var 1))).app (Term.var 1)).app ((subT.app (Term.var 0)).app (Term.var 1))))) (f := (fun z => ((Prod.mk (((chooseZero ((Nat.sub (Nat.succ z)) y)) z) y)) (((chooseZero ((Nat.sub (Nat.succ z)) y)) y) ((Nat.sub z) y))))) (cons ay (cons ax σ)) nat_ex (fun z az hz => (arr_elim (P := natR) (Q := npR) (f := (Prod.mk (((chooseZero ((Nat.sub (Nat.succ z)) y)) z) y))) (x := (((chooseZero ((Nat.sub (Nat.succ z)) y)) y) ((Nat.sub z) y))) (arr_elim (P := natR) (Q := (arr natR npR)) (f := Prod.mk) (x := (((chooseZero ((Nat.sub (Nat.succ z)) y)) z) y)) (pair_has (cons az (cons ay (cons ax σ)))) (arr_elim (P := natR) (Q := natR) (f := ((chooseZero ((Nat.sub (Nat.succ z)) y)) z)) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := (chooseZero ((Nat.sub (Nat.succ z)) y))) (x := z) (arr_elim (P := natR) (Q := (arr natR (arr natR natR))) (f := chooseZero) (x := ((Nat.sub (Nat.succ z)) y)) (if_has (cons az (cons ay (cons ax σ)))) (arr_elim (P := natR) (Q := natR) (f := (Nat.sub (Nat.succ z))) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.sub) (x := (Nat.succ z)) (sub_has (cons az (cons ay (cons ax σ)))) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := z) (suc_has (cons az (cons ay (cons ax σ)))) hz)) hy)) hz) hy)) (arr_elim (P := natR) (Q := natR) (f := ((chooseZero ((Nat.sub (Nat.succ z)) y)) y)) (x := ((Nat.sub z) y)) (arr_elim (P := natR) (Q := (arr natR natR)) (f := (chooseZero ((Nat.sub (Nat.succ z)) y))) (x := y) (arr_elim (P := natR) (Q := (arr natR (arr natR natR))) (f := chooseZero) (x := ((Nat.sub (Nat.succ z)) y)) (if_has (cons az (cons ay (cons ax σ)))) (arr_elim (P := natR) (Q := natR) (f := (Nat.sub (Nat.succ z))) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.sub) (x := (Nat.succ z)) (sub_has (cons az (cons ay (cons ax σ)))) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := z) (suc_has (cons az (cons ay (cons ax σ)))) hz)) hy)) hy) (arr_elim (P := natR) (Q := natR) (f := (Nat.sub z)) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.sub) (x := z) (sub_has (cons az (cons ay (cons ax σ)))) hz) hy))))) (arr_elim (P := natR) (Q := natR) (f := (Nat.sub x)) (x := ((Nat.mul y) y)) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.sub) (x := x) (sub_has (cons ay (cons ax σ))) hx) (arr_elim (P := natR) (Q := natR) (f := (Nat.mul y)) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.mul) (x := y) (mul_has (cons ay (cons ax σ))) hy) hy))))) (arr_elim (P := natR) (Q := natR) (f := Nat.sqrt) (x := x) (sqrt_has (cons ax σ)) hx))))

lemma unpair_has : Has (arr natR npR) Nat.unpair unpairT := by
  convert unpairT_has using 1
  funext x
  simp [Nat.unpair, chooseZero, Nat.sub_eq_zero_iff_le, Nat.succ_le_iff]
  split <;> rfl


def leftT  : Term := (Term.lam (fstN.app (unpairT.app (Term.var 0))))

lemma leftT_has   : Has (arr natR natR) (fun x => (Prod.fst (Nat.unpair x))) (leftT) := by
  intro σ
  exact (bind_rel (b := (fstN.app (unpairT.app (Term.var 0)))) (f := (fun x => (Prod.fst (Nat.unpair x)))) σ nat_ex (fun x ax hx => (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := (Nat.unpair x)) (fst_has (cons ax σ)) (arr_elim (P := natR) (Q := npR) (f := Nat.unpair) (x := x) (unpair_has (cons ax σ)) hx))))

def rightT  : Term := (Term.lam (sndN.app (unpairT.app (Term.var 0))))

lemma rightT_has   : Has (arr natR natR) (fun x => (Prod.snd (Nat.unpair x))) (rightT) := by
  intro σ
  exact (bind_rel (b := (sndN.app (unpairT.app (Term.var 0)))) (f := (fun x => (Prod.snd (Nat.unpair x)))) σ nat_ex (fun x ax hx => (arr_elim (P := npR) (Q := natR) (f := Prod.snd) (x := (Nat.unpair x)) (snd_has (cons ax σ)) (arr_elim (P := natR) (Q := npR) (f := Nat.unpair) (x := x) (unpair_has (cons ax σ)) hx))))

def pairOp (ft gt : Term) : Term := (Term.lam ((natPairT.app (ft.app (Term.var 0))).app (gt.app (Term.var 0))))

lemma pairOp_has (ft gt : Term) {f g : ℕ → ℕ} (hf : Has (arr natR natR) f ft) (hg : Has (arr natR natR) g gt) : Has (arr natR natR) (fun x => ((Nat.pair (f x)) (g x))) (pairOp ft gt) := by
  intro σ
  exact (bind_rel (b := ((natPairT.app (ft.app (Term.var 0))).app (gt.app (Term.var 0)))) (f := (fun x => ((Nat.pair (f x)) (g x)))) σ nat_ex (fun x ax hx => (arr_elim (P := natR) (Q := natR) (f := (Nat.pair (f x))) (x := (g x)) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.pair) (x := (f x)) (natPair_has (cons ax σ)) (arr_elim (P := natR) (Q := natR) (f := f) (x := x) (hf (cons ax σ)) hx)) (arr_elim (P := natR) (Q := natR) (f := g) (x := x) (hg (cons ax σ)) hx))))

def compOp (ft gt : Term) : Term := (Term.lam (ft.app (gt.app (Term.var 0))))

lemma compOp_has (ft gt : Term) {f g : ℕ → ℕ} (hf : Has (arr natR natR) f ft) (hg : Has (arr natR natR) g gt) : Has (arr natR natR) (fun x => (f (g x))) (compOp ft gt) := by
  intro σ
  exact (bind_rel (b := (ft.app (gt.app (Term.var 0)))) (f := (fun x => (f (g x)))) σ nat_ex (fun x ax hx => (arr_elim (P := natR) (Q := natR) (f := f) (x := (g x)) (hf (cons ax σ)) (arr_elim (P := natR) (Q := natR) (f := g) (x := x) (hg (cons ax σ)) hx))))

def precOp (ft gt : Term) : Term := (Term.lam ((Term.lam (sndN.app (((sndN.app (Term.var 0)).app (Term.lam ((pairT.app (sucT.app (fstN.app (Term.var 0)))).app (gt.app ((natPairT.app (fstN.app (Term.var 1))).app ((natPairT.app (fstN.app (Term.var 0))).app (sndN.app (Term.var 0)))))))).app ((pairT.app (church 0)).app (ft.app (fstN.app (Term.var 0))))))).app (unpairT.app (Term.var 0))))

lemma precOp_has (ft gt : Term) {f g : ℕ → ℕ} (hf : Has (arr natR natR) f ft) (hg : Has (arr natR natR) g gt) : Has (arr natR natR) (fun x => ((fun p => (Prod.snd (((fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (g ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u))))))^[(Prod.snd p)]) ((Prod.mk 0) (f (Prod.fst p)))))) (Nat.unpair x))) (precOp ft gt) := by
  intro σ
  exact (bind_rel (b := ((Term.lam (sndN.app (((sndN.app (Term.var 0)).app (Term.lam ((pairT.app (sucT.app (fstN.app (Term.var 0)))).app (gt.app ((natPairT.app (fstN.app (Term.var 1))).app ((natPairT.app (fstN.app (Term.var 0))).app (sndN.app (Term.var 0)))))))).app ((pairT.app (church 0)).app (ft.app (fstN.app (Term.var 0))))))).app (unpairT.app (Term.var 0)))) (f := (fun x => ((fun p => (Prod.snd (((fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (g ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u))))))^[(Prod.snd p)]) ((Prod.mk 0) (f (Prod.fst p)))))) (Nat.unpair x)))) σ nat_ex (fun x ax hx => (arr_elim (P := npR) (Q := natR) (f := (fun p => (Prod.snd (((fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (g ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u))))))^[(Prod.snd p)]) ((Prod.mk 0) (f (Prod.fst p))))))) (x := (Nat.unpair x)) (bind_rel (b := (sndN.app (((sndN.app (Term.var 0)).app (Term.lam ((pairT.app (sucT.app (fstN.app (Term.var 0)))).app (gt.app ((natPairT.app (fstN.app (Term.var 1))).app ((natPairT.app (fstN.app (Term.var 0))).app (sndN.app (Term.var 0)))))))).app ((pairT.app (church 0)).app (ft.app (fstN.app (Term.var 0))))))) (f := (fun p => (Prod.snd (((fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (g ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u))))))^[(Prod.snd p)]) ((Prod.mk 0) (f (Prod.fst p))))))) (cons ax σ) np_ex (fun p ap hp => (arr_elim (P := npR) (Q := natR) (f := Prod.snd) (x := (((fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (g ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u))))))^[(Prod.snd p)]) ((Prod.mk 0) (f (Prod.fst p))))) (snd_has (cons ap (cons ax σ))) (iter_rel (P := npR) (n := (Prod.snd p)) (f := (fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (g ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u))))))) (x := ((Prod.mk 0) (f (Prod.fst p)))) (arr_elim (P := npR) (Q := natR) (f := Prod.snd) (x := p) (snd_has (cons ap (cons ax σ))) hp) (bind_rel (b := ((pairT.app (sucT.app (fstN.app (Term.var 0)))).app (gt.app ((natPairT.app (fstN.app (Term.var 1))).app ((natPairT.app (fstN.app (Term.var 0))).app (sndN.app (Term.var 0))))))) (f := (fun u => ((Prod.mk (Nat.succ (Prod.fst u))) (g ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u))))))) (cons ap (cons ax σ)) np_ex (fun u au hu => (arr_elim (P := natR) (Q := npR) (f := (Prod.mk (Nat.succ (Prod.fst u)))) (x := (g ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u))))) (arr_elim (P := natR) (Q := (arr natR npR)) (f := Prod.mk) (x := (Nat.succ (Prod.fst u))) (pair_has (cons au (cons ap (cons ax σ)))) (arr_elim (P := natR) (Q := natR) (f := Nat.succ) (x := (Prod.fst u)) (suc_has (cons au (cons ap (cons ax σ)))) (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := u) (fst_has (cons au (cons ap (cons ax σ)))) hu))) (arr_elim (P := natR) (Q := natR) (f := g) (x := ((Nat.pair (Prod.fst p)) ((Nat.pair (Prod.fst u)) (Prod.snd u)))) (hg (cons au (cons ap (cons ax σ)))) (arr_elim (P := natR) (Q := natR) (f := (Nat.pair (Prod.fst p))) (x := ((Nat.pair (Prod.fst u)) (Prod.snd u))) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.pair) (x := (Prod.fst p)) (natPair_has (cons au (cons ap (cons ax σ)))) (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := p) (fst_has (cons au (cons ap (cons ax σ)))) hp)) (arr_elim (P := natR) (Q := natR) (f := (Nat.pair (Prod.fst u))) (x := (Prod.snd u)) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.pair) (x := (Prod.fst u)) (natPair_has (cons au (cons ap (cons ax σ)))) (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := u) (fst_has (cons au (cons ap (cons ax σ)))) hu)) (arr_elim (P := npR) (Q := natR) (f := Prod.snd) (x := u) (snd_has (cons au (cons ap (cons ax σ)))) hu))))))) (arr_elim (P := natR) (Q := npR) (f := (Prod.mk 0)) (x := (f (Prod.fst p))) (arr_elim (P := natR) (Q := (arr natR npR)) (f := Prod.mk) (x := 0) (pair_has (cons ap (cons ax σ))) (show natR.R 0 (sub (cons ap (cons ax σ)) (church 0)) by rw [sub_church]; exact church_rel 0)) (arr_elim (P := natR) (Q := natR) (f := f) (x := (Prod.fst p)) (hf (cons ap (cons ax σ))) (arr_elim (P := npR) (Q := natR) (f := Prod.fst) (x := p) (fst_has (cons ap (cons ax σ))) hp))))))) (arr_elim (P := natR) (Q := npR) (f := Nat.unpair) (x := x) (unpair_has (cons ax σ)) hx))))

def curryOp (ft : Term) : Term := (Term.lam (Term.lam (ft.app ((natPairT.app (Term.var 1)).app (Term.var 0)))))

lemma curryOp_has (ft : Term) {f : ℕ → ℕ} (hf : Has (arr natR natR) f ft) : Has (arr natR (arr natR natR)) (fun x => (fun y => (f ((Nat.pair x) y)))) (curryOp ft) := by
  intro σ
  exact (bind_rel (b := (Term.lam (ft.app ((natPairT.app (Term.var 1)).app (Term.var 0))))) (f := (fun x => (fun y => (f ((Nat.pair x) y))))) σ nat_ex (fun x ax hx => (bind_rel (b := (ft.app ((natPairT.app (Term.var 1)).app (Term.var 0)))) (f := (fun y => (f ((Nat.pair x) y)))) (cons ax σ) nat_ex (fun y ay hy => (arr_elim (P := natR) (Q := natR) (f := f) (x := ((Nat.pair x) y)) (hf (cons ay (cons ax σ))) (arr_elim (P := natR) (Q := natR) (f := (Nat.pair x)) (x := y) (arr_elim (P := natR) (Q := (arr natR natR)) (f := Nat.pair) (x := x) (natPair_has (cons ay (cons ax σ))) hx) hy))))))

lemma precOp_correct (ft gt : Term) {f g : ℕ → ℕ}
    (hf : Has (arr natR natR) f ft) (hg : Has (arr natR natR) g gt) :
    Has (arr natR natR)
      (Nat.unpaired fun a n => n.rec (f a) fun y i => g (Nat.pair a (Nat.pair y i)))
      (precOp ft gt) := by
  convert precOp_has ft gt hf hg using 1
  funext x
  simp only [Nat.unpaired]
  generalize (Nat.unpair x).1 = a
  generalize (Nat.unpair x).2 = n
  let step (u : ℕ × ℕ) := (u.1.succ, g (Nat.pair a (Nat.pair u.1 u.2)))
  have H (n : ℕ) : (step^[n]) (0,f a) =
      (n, n.rec (f a) fun y i => g (Nat.pair a (Nat.pair y i))) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  change _ = ((step^[n]) (0,f a)).2
  rw [H]

lemma prim_has {f : ℕ → ℕ} (h : Nat.Primrec f) :
    ∃ t, Has (arr natR natR) f t := by
  induction h with
  | zero =>
    exact ⟨Term.lam (church 0), fun σ => bind_rel σ nat_ex fun x a ha => by
      rw [sub_church]; exact church_rel 0⟩
  | succ => exact ⟨_, suc_has⟩
  | left => exact ⟨_, leftT_has⟩
  | right => exact ⟨_, rightT_has⟩
  | pair _ _ hf hg =>
    obtain ⟨ft,hf⟩ := hf
    obtain ⟨gt,hg⟩ := hg
    exact ⟨_, pairOp_has ft gt hf hg⟩
  | comp _ _ hf hg =>
    obtain ⟨ft,hf⟩ := hf
    obtain ⟨gt,hg⟩ := hg
    exact ⟨_, compOp_has ft gt hf hg⟩
  | prec _ _ hf hg =>
    obtain ⟨ft,hf⟩ := hf
    obtain ⟨gt,hg⟩ := hg
    exact ⟨_, precOp_correct ft gt hf hg⟩


def konst (a : Term) := Term.lam (ren Nat.succ a)

@[simp] lemma sub_konst (σ : ℕ → Term) (a : Term) :
    sub σ (konst a) = konst (sub σ a) := by
  simp only [konst, sub, ren_sub, sub_ren]
  rfl

lemma konst_app {α} (P : Sat α) {v a b} (ha : P.R v a) (hb : SN b) :
    P.R v ((konst a).app b) := by
  apply P.exp (l := []) hb
  simpa only [spine, sub_ren, one_shift, sub_var] using ha

def call (a b : Term) := Term.lam
  ((((Term.var 0).app (ren Nat.succ a)).app (ren Nat.succ b)).app (.var 0))

@[simp] lemma sub_call (σ : ℕ → Term) (a b : Term) :
    sub σ (call a b) = call (sub σ a) (sub σ b) := by
  simp only [call, sub, upS, ren_sub, sub_ren]
  rfl

lemma call_sub (a b d : Term) :
    sub (one d) ((((Term.var 0).app (ren Nat.succ a)).app (ren Nat.succ b)).app (.var 0))
    = (((d.app a).app b).app d) := by
  simp only [sub, sub_ren, one_shift, sub_var, cons]

lemma call_sn {a b} (ha : SN a) (hb : SN b) : SN (call a b) := by
  apply sn_lam
  apply sn_sub_reflect _ (one (.var 0))
  rw [call_sub]
  exact sn_app_neutral (sn_app_neutral (sn_app_neutral (sn_var _) ha (.var _)) hb
    (.app _ (.var _))) (sn_var _) (.app _ (.app _ (.var _)))

def driver (p o : Term) := Term.lam (Term.lam
  (((p.app (.var 1)).app (.var 0)).app (konst (call (.var 1) (sucT.app (.var 0)))) |>.app
    (konst ((o.app (.var 1)).app (.var 0)))))

def branch (Q : Sat ℕ) (n : ℕ) (d : Term) (wanted : Bool) : Sat Bool where
  R b t := SN t ∧ (b = wanted → Q.R n (t.app d))
  sn := And.left
  exp := by
    intro b c a l ha h
    exact ⟨sn_expand _ _ _ ha h.1, fun e => by
      simpa only [← spine_snoc] using Q.exp (l := l ++ [d]) ha
        (by simpa only [← spine_snoc] using h.2 e)⟩

def snOnly : Sat Bool where
  R _ t := SN t
  sn := id
  exp := fun ha h => sn_expand _ _ _ ha h

lemma konst_sn {a} (h : SN a) : SN (konst a) := by
  apply sn_lam
  apply sn_sub_reflect _ (one (.var 0))
  simpa only [sub_ren, one_shift, sub_var] using h

lemma const_branch {P : Sat Bool} {v a} (ha : P.R v a) :
    (arr P P).R (fun _ => v) (konst a) :=
  ⟨konst_sn (P.sn ha), fun _ _ hb => konst_app P ha (P.sn hb)⟩

lemma itr_bool (n : ℕ) : ((fun _ : Bool => true)^[n]) false = (n != 0) := by
  cases n with
  | zero => rfl
  | succ n => simp [Function.iterate_succ_apply']

lemma driver_expand {α} (P : Sat α) {v p o σ a b} (l : List Term) (ha : SN a) (hb : SN b)
    (h : let τ := cons b (cons a σ)
         let m := ((sub τ p).app a).app b
         let c := call a ((sub τ sucT).app b)
         let z := ((sub τ o).app a).app b
         P.R v (spine ((m.app (konst c)).app (konst z)) l)) :
    P.R v (spine (((sub σ (driver p o)).app a).app b) l) := by
  apply P.exp (l := b :: l) ha
  change P.R v (spine ((sub (one a) (sub (upS σ) (Term.lam _))).app b) l)
  rw [sub_consShift]
  apply P.exp (l := l) hb
  rw [sub_consShift]
  simpa only [sub, sub_konst, sub_call, cons] using h

lemma driver_sn {p o : Term} {pred out : ℕ → ℕ → ℕ}
    (hp : Has (arr natR (arr natR natR)) pred p) (ho : Has (arr natR (arr natR natR)) out o)
    (σ : ℕ → Term) : SN (sub σ (driver p o)) := by
  apply sn_left (b := church 0)
  apply sn_left (b := church 0)
  apply driver_expand snOnly (v := false) []
    (natR.sn (church_rel 0)) (natR.sn (church_rel 0))
  dsimp only
  let τ := cons (church 0) (cons (church 0) σ)
  have hz := arr_elim (arr_elim (ho τ) (church_rel 0)) (church_rel 0)
  have hc := call_sn (natR.sn (church_rel 0)) (natR.sn (arr_elim (suc_has τ) (church_rel 0)))
  exact iter_rel (P := snOnly)
    (arr_elim (arr_elim (hp τ) (church_rel 0)) (church_rel 0))
    (const_branch (P := snOnly) (v := true) hc) (x := false) (konst_sn (natR.sn hz))

lemma run_driver {p o : Term} {pred out : ℕ → ℕ → ℕ}
    (hp : Has (arr natR (arr natR natR)) pred p) (ho : Has (arr natR (arr natR natR)) out o)
    (σ : ℕ → Term) (x n : ℕ)
    (hval : ∀ i, pred x i = 0 → out x i = n)
    (i fuel : ℕ) (hend : pred x (i + fuel) = 0)
    {a b : Term} (ha : natR.R x a) (hb : natR.R i b) :
    natR.R n ((((sub σ (driver p o)).app a).app b).app (sub σ (driver p o))) := by
  let d := sub σ (driver p o)
  have hd : SN d := driver_sn hp ho σ
  induction fuel generalizing i b with
  | zero | succ fuel ih =>
    all_goals
      apply driver_expand natR [d] (natR.sn ha) (natR.sn hb)
      dsimp only
      let τ := cons b (cons a σ)
      have hm := arr_elim (arr_elim (hp τ) ha) hb
      have hz := arr_elim (arr_elim (ho τ) ha) hb
      have hs := arr_elim (suc_has τ) hb
      let W := branch natR n d (pred x i != 0)
      have hstop : W.R false (konst (((sub τ o).app a).app b)) := by
        refine ⟨konst_sn (natR.sn hz), fun e => ?_⟩
        have hzero : pred x i = 0 := by simpa using e.symm
        exact konst_app natR (hval i hzero ▸ hz) hd
      have hcont : W.R true (call a ((sub τ sucT).app b)) := by
        refine ⟨call_sn (natR.sn ha) (natR.sn hs), fun e => ?_⟩
        have hne : pred x i ≠ 0 := by simpa using e.symm
        first
        | exact (hne (by simpa using hend)).elim
        | apply natR.exp (l := []) hd
          rw [call_sub]
          exact ih (i+1) (by rwa [show i+1+fuel = i+(fuel+1) by omega]) hs
      have h := iter_rel hm (const_branch hcont) hstop
      rw [itr_bool] at h
      exact h.2 rfl


open Nat.Partrec.Code in
lemma realize_total (f : ℕ → ℕ) (hf : Computable f) :
    ∃ (p o : Term) (pred out : ℕ → ℕ → ℕ),
      Has (arr natR (arr natR natR)) pred p ∧ Has (arr natR (arr natR natR)) out o ∧
      ∀ x, (∃ i, pred x i = 0) ∧ (∀ i, pred x i = 0 → out x i = f x) := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp hf)
  let e (x i : ℕ) := evaln i c x
  have he : Primrec₂ e :=
    (primrec_evaln.comp (((Primrec.snd.pair (Primrec.const c))).pair Primrec.fst)).to₂
  let pred (x i : ℕ) := bif (e x i).isSome then 0 else 1
  let out (x i : ℕ) := (e x i).getD 0
  have hp : Primrec₂ pred :=
    (Primrec.cond (Primrec.option_isSome.comp he) (Primrec.const 0) (Primrec.const 1)).to₂
  have ho : Primrec₂ out :=
    (Primrec.option_getD.comp he (Primrec.const 0)).to₂
  obtain ⟨p,hp⟩ := prim_has (Primrec.nat_iff.mp (Primrec₂.unpaired.2 hp))
  obtain ⟨o,ho⟩ := prim_has (Primrec.nat_iff.mp (Primrec₂.unpaired.2 ho))
  refine ⟨curryOp p, curryOp o, pred, out, ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · have eq : (fun x y => Nat.unpaired pred (Nat.pair x y)) = pred := by
      funext x y
      unfold Nat.unpaired
      rw [Nat.unpair_pair]
    exact eq ▸ curryOp_has p hp
  · simpa only [Nat.unpaired, Nat.unpair_pair] using curryOp_has o ho
  · have h : f x ∈ eval c x := by rw [hc]; simp
    obtain ⟨k,hk⟩ := evaln_complete.mp h
    exact ⟨k, by simp [pred, e, (show evaln k c x = some (f x) from hk)]⟩
  · intro i hi
    cases hh : e x i with
    | none => simp [pred, hh] at hi
    | some y =>
      have h : y ∈ eval c x := evaln_sound (show y ∈ evaln i c x from hh)
      rw [hc] at h
      simpa [out, hh] using h

end Mo295380

open Mo295380

theorem OMA.solution : type_of% @OMA.S_mo_295380.main := by
  intro f hf
  obtain ⟨p,o,g,j,hp,ho,h⟩ := realize_total f hf
  let d := driver p o
  let body := (((((d.app (.var 2)).app (church 0)).app d).app (.var 1)).app (.var 0))
  refine ⟨Term.lam (Term.lam (Term.lam body)), ?_⟩
  have H (n : ℕ) : (observe (fun n => church n)).R (f n)
      (sub (one (church n)) (Term.lam (Term.lam body))) := by
    let σ := upS (upS (one (church n)))
    obtain ⟨fuel, hfuel⟩ := (h n).1
    have H := read_nat (run_driver hp ho σ n (f n) (h n).2 0 fuel
      (by simpa using hfuel) (church_rel n) (church_rel 0))
    have hr (k : ℕ) : ren Nat.succ (church k) = church k := by
      rw [ren_as_sub, sub_church]
    have hb : sub σ body =
        (((((sub σ d).app (church n)).app (church 0)).app (sub σ d)).app (.var 1)).app (.var 0) := by
      simp only [body, σ, sub, upS, cons, hr, sub_church, ren]
    change SN (Term.lam (Term.lam (sub σ body))) ∧ Red (Term.lam (Term.lam (sub σ body))) _
    rw [hb]
    exact ⟨sn_lam (sn_lam H.1), red_lam (red_lam H.2)⟩
  have HH (n : ℕ) := (observe church).exp (l := []) (natR.sn (church_rel n)) (H n)
  exact ⟨fun n => (HH n).2, fun n => (HH n).1⟩
