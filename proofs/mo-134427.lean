import OMAStatements.S_mo_134427

/-
Source: https://mathoverflow.net/questions/134427
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The interpretation has one object, and its membership relation takes the value both.
Over a one point domain both quantifiers are the identity on values, every identity atom is
true only, and every formula of the pure membership language takes the value both by
induction, since both is a fixed point of all connectives.
-/

open OMA.S_mo_134427

/-- The one point interpretation whose only membership fact is a glut. -/
private def glut : Interp := ⟨Unit, fun _ _ => TV.b⟩

private theorem glb_unit (F : Unit → TV) : TV.glb F = F () := by
  unfold TV.glb
  rcases h : F () with _ | _ | _
  · rw [if_pos ⟨(), h⟩]
  · have h1 : ¬ ∃ d, F d = TV.f := by
      rintro ⟨⟨⟩, hd⟩
      have h2 : TV.f = TV.b := hd.symm.trans h
      exact absurd h2 (by decide)
    rw [if_neg h1, if_pos ⟨(), h⟩]
  · have h1 : ¬ ∃ d, F d = TV.f := by
      rintro ⟨⟨⟩, hd⟩
      have h2 : TV.f = TV.t := hd.symm.trans h
      exact absurd h2 (by decide)
    have h3 : ¬ ∃ d, F d = TV.b := by
      rintro ⟨⟨⟩, hd⟩
      have h2 : TV.b = TV.t := hd.symm.trans h
      exact absurd h2 (by decide)
    rw [if_neg h1, if_neg h3]

private theorem lub_unit (F : Unit → TV) : TV.lub F = F () := by
  unfold TV.lub
  rcases h : F () with _ | _ | _
  · have h1 : ¬ ∃ d, F d = TV.t := by
      rintro ⟨⟨⟩, hd⟩
      have h2 : TV.t = TV.f := hd.symm.trans h
      exact absurd h2 (by decide)
    have h3 : ¬ ∃ d, F d = TV.b := by
      rintro ⟨⟨⟩, hd⟩
      have h2 : TV.b = TV.f := hd.symm.trans h
      exact absurd h2 (by decide)
    rw [if_neg h1, if_neg h3]
  · have h1 : ¬ ∃ d, F d = TV.t := by
      rintro ⟨⟨⟩, hd⟩
      have h2 : TV.t = TV.b := hd.symm.trans h
      exact absurd h2 (by decide)
    rw [if_neg h1, if_pos ⟨(), h⟩]
  · rw [if_pos ⟨(), h⟩]

private theorem assign_eq (s s' : ℕ → glut.D) : s = s' := by
  funext n
  exact Subsingleton.elim (α := Unit) (s n) (s' n)

private theorem eval_all (i : ℕ) (p : Fm) (s : ℕ → glut.D) :
    eval glut (.all i p) s = eval glut p s := by
  have h : eval glut (.all i p) s
      = TV.glb (fun d : Unit => eval glut p (Function.update s i d)) := rfl
  have h2 : TV.glb (fun d : Unit => eval glut p (Function.update s i d))
      = eval glut p (Function.update s i ()) :=
    glb_unit (fun d : Unit => eval glut p (Function.update s i d))
  exact h.trans (h2.trans (congrArg (eval glut p) (assign_eq _ _)))

private theorem eval_ex (i : ℕ) (p : Fm) (s : ℕ → glut.D) :
    eval glut (.ex i p) s = eval glut p s := by
  have h : eval glut (.ex i p) s
      = TV.lub (fun d : Unit => eval glut p (Function.update s i d)) := rfl
  have h2 : TV.lub (fun d : Unit => eval glut p (Function.update s i d))
      = eval glut p (Function.update s i ()) :=
    lub_unit (fun d : Unit => eval glut p (Function.update s i d))
  exact h.trans (h2.trans (congrArg (eval glut p) (assign_eq _ _)))

open Classical in
private theorem eval_eq_gen (M : Interp) (i j : ℕ) (s : ℕ → M.D) (h : s i = s j) :
    eval M (.eq i j) s = TV.t := by
  have h0 : eval M (.eq i j) s = if s i = s j then TV.t else TV.f := rfl
  rw [h0]
  exact if_pos h

private theorem eval_eq (i j : ℕ) (s : ℕ → glut.D) :
    eval glut (.eq i j) s = TV.t :=
  eval_eq_gen glut i j s (Subsingleton.elim (α := Unit) (s i) (s j))

private theorem eval_idfree (p : Fm) :
    ∀ s : ℕ → glut.D, IdFree p → eval glut p s = TV.b := by
  induction p with
  | mem i j =>
    intro s _
    rfl
  | eq i j =>
    intro s h
    exact False.elim h
  | neg p ih =>
    intro s h
    have h' : IdFree p := h
    exact congrArg TV.neg (ih s h')
  | conj p q ihp ihq =>
    intro s h
    have h' : IdFree p ∧ IdFree q := h
    exact congrArg₂ TV.conj (ihp s h'.1) (ihq s h'.2)
  | disj p q ihp ihq =>
    intro s h
    have h' : IdFree p ∧ IdFree q := h
    exact congrArg₂ TV.disj (ihp s h'.1) (ihq s h'.2)
  | arrow p q ihp ihq =>
    intro s h
    have h' : IdFree p ∧ IdFree q := h
    exact congrArg₂ TV.arrow (ihp s h'.1) (ihq s h'.2)
  | all i p ih =>
    intro s h
    have h' : IdFree p := h
    exact (eval_all i p s).trans (ih s h')
  | ex i p ih =>
    intro s h
    have h' : IdFree p := h
    exact (eval_ex i p s).trans (ih s h')

private theorem miff_b (v : TV) :
    ((TV.b.neg).disj v).conj ((v.neg).disj TV.b) = TV.b := by
  cases v <;> rfl

private theorem riff_b (v : TV) (h : v = TV.b) :
    (TV.b.arrow v).conj (v.arrow TV.b) = TV.b := by
  subst h
  rfl

private theorem mimp_bt (v w : TV) (hv : v = TV.b) (hw : w = TV.t) :
    (v.neg).disj w = TV.t := by
  subst hv
  subst hw
  rfl

private theorem arrow_bt (v w : TV) (hv : v = TV.b) (hw : w = TV.t) :
    v.arrow w = TV.t := by
  subst hv
  subst hw
  rfl

private theorem neg_t (w : TV) (hw : w = TV.t) : w.neg = TV.f := by
  subst hw
  rfl

private theorem des_of_b {v : TV} (h : v = TV.b) : v.Designated := by
  subst h
  show TV.b ≠ TV.f
  decide

private theorem des_of_t {v : TV} (h : v = TV.t) : v.Designated := by
  subst h
  show TV.t ≠ TV.f
  decide

private theorem not_des_of_f {v : TV} (h : v = TV.f) : ¬ v.Designated := by
  subst h
  intro h'
  have h2 : TV.f ≠ TV.f := h'
  exact h2 rfl

private theorem eval_comprM (x y : ℕ) (p : Fm) (s : ℕ → glut.D) :
    eval glut (comprM x y p) s = TV.b := by
  have h1 := eval_ex y (.all x (Fm.miff (.mem x y) p)) s
  have h2 := eval_all x (Fm.miff (.mem x y) p) s
  have h3 : eval glut (Fm.miff (.mem x y) p) s
      = ((TV.b.neg).disj (eval glut p s)).conj (((eval glut p s).neg).disj TV.b) := rfl
  exact h1.trans (h2.trans (h3.trans (miff_b _)))

private theorem eval_comprR (x y : ℕ) (p : Fm) (s : ℕ → glut.D) (hp : IdFree p) :
    eval glut (comprR x y p) s = TV.b := by
  have h1 := eval_ex y (.all x (Fm.riff (.mem x y) p)) s
  have h2 := eval_all x (Fm.riff (.mem x y) p) s
  have h3 : eval glut (Fm.riff (.mem x y) p) s
      = (TV.b.arrow (eval glut p s)).conj ((eval glut p s).arrow TV.b) := rfl
  exact h1.trans (h2.trans (h3.trans (riff_b _ (eval_idfree p s hp))))

private theorem eval_extM (s : ℕ → glut.D) : eval glut extM s = TV.t := by
  have h1 := eval_all 0
    (.all 1 (Fm.mimp (.all 2 (Fm.miff (.mem 2 0) (.mem 2 1))) (.eq 0 1))) s
  have h2 := eval_all 1 (Fm.mimp (.all 2 (Fm.miff (.mem 2 0) (.mem 2 1))) (.eq 0 1)) s
  have h3 : eval glut (Fm.mimp (.all 2 (Fm.miff (.mem 2 0) (.mem 2 1))) (.eq 0 1)) s
      = ((eval glut (.all 2 (Fm.miff (.mem 2 0) (.mem 2 1))) s).neg).disj
          (eval glut (.eq 0 1) s) := rfl
  have h4 := eval_all 2 (Fm.miff (.mem 2 0) (.mem 2 1)) s
  have h5 : eval glut (Fm.miff (.mem 2 0) (.mem 2 1)) s = TV.b := rfl
  exact h1.trans (h2.trans (h3.trans (mimp_bt _ _ (h4.trans h5) (eval_eq 0 1 s))))

private theorem eval_extR (s : ℕ → glut.D) : eval glut extR s = TV.t := by
  have h1 := eval_all 0
    (.all 1 (.arrow (.all 2 (Fm.riff (.mem 2 0) (.mem 2 1))) (.eq 0 1))) s
  have h2 := eval_all 1 (.arrow (.all 2 (Fm.riff (.mem 2 0) (.mem 2 1))) (.eq 0 1)) s
  have h3 : eval glut (Fm.arrow (.all 2 (Fm.riff (.mem 2 0) (.mem 2 1))) (.eq 0 1)) s
      = (eval glut (.all 2 (Fm.riff (.mem 2 0) (.mem 2 1))) s).arrow
          (eval glut (.eq 0 1) s) := rfl
  have h4 := eval_all 2 (Fm.riff (.mem 2 0) (.mem 2 1)) s
  have h5 : eval glut (Fm.riff (.mem 2 0) (.mem 2 1)) s = TV.b := rfl
  exact h1.trans (h2.trans (h3.trans (arrow_bt _ _ (h4.trans h5) (eval_eq 0 1 s))))

private theorem eval_two (s : ℕ → glut.D) : eval glut twoObjects s = TV.f := by
  have h1 := eval_ex 0 (.ex 1 (.neg (.eq 0 1))) s
  have h2 := eval_ex 1 (.neg (.eq 0 1)) s
  have h3 : eval glut (Fm.neg (.eq 0 1)) s = (eval glut (.eq 0 1) s).neg := rfl
  exact h1.trans (h2.trans (h3.trans (neg_t _ (eval_eq 0 1 s))))

theorem OMA.solution : type_of% @OMA.S_mo_134427.main := by
  refine ⟨glut, ?_, ?_, ?_, ?_, ?_⟩
  · intro s x y p
    exact des_of_b (eval_comprM x y p s)
  · intro s x y p hp
    exact des_of_b (eval_comprR x y p s hp)
  · intro s
    exact ⟨des_of_t (eval_extM s), des_of_t (eval_extR s)⟩
  · intro s
    exact not_des_of_f (eval_two s)
  · intro s p hp
    have hn : IdFree (Fm.neg p) := hp
    exact ⟨eval_idfree p s hp, des_of_b (eval_idfree p s hp),
      des_of_b (eval_idfree (Fm.neg p) s hn)⟩
