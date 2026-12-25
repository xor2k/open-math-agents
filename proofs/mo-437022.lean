import OMAStatements.S_mo_437022

namespace OMA.P_mo_437022

open OMA.S_mo_437022

universe u v

section
variable {H : Type v} [Order.Frame H]

/-- The composite of the first shifts. -/
def g {T : ℕ → Type u} (f : ∀ n, T n ≃ T (n + 1)) : ∀ n, T 0 ≃ T n
  | 0 => Equiv.refl _
  | n + 1 => (g f n).trans (f n)

lemma g_mem {T : ℕ → Type u} {E : ∀ n, T n → T (n + 1) → H} {Q : ∀ n, T n → T n → H} {f : ∀ n, T n ≃ T (n + 1)}
    (h : Shift E Q f) (x y : T 0) : ∀ n, E n (g f n x) (g f (n + 1) y) = E 0 x (f 0 y)
  | 0 => rfl
  | n + 1 => (h.2 n _ _).trans (g_mem h x y n)

lemma g_eq {T : ℕ → Type u} {E : ∀ n, T n → T (n + 1) → H} {Q : ∀ n, T n → T n → H} {f : ∀ n, T n ≃ T (n + 1)}
    (h : Shift E Q f) (x y : T 0) : ∀ n, Q n (g f n x) (g f n y) = Q 0 x y
  | 0 => rfl
  | n + 1 => (h.1 n _ _).trans (g_eq h x y n)

lemma cast_g {T : ℕ → Type u} (f : ∀ n, T n ≃ T (n + 1)) (y : T 0) {m n : ℕ} (h : m = n) :
    cast (congrArg T h) (g f m y) = g f n y := by
  subst h; rfl

lemma cons_g {T : ℕ → Type u} (f : ∀ n, T n ≃ T (n + 1)) {s : ℕ → ℕ} {n : ℕ} (x : T 0) (w : ℕ → T 0) :
    (cons (s := s) (g f n x) fun k => g f (s k) (w k)) = fun k => g f (scons n s k) (cons0 x w k) := by
  funext k; cases k <;> rfl

lemma tval_g {T : ℕ → Type u} {E : ∀ n, T n → T (n + 1) → H} {Q : ∀ n, T n → T n → H} {f : ∀ n, T n ≃ T (n + 1)}
    (h : Shift E Q f) {s : ℕ → ℕ} (p : F s) : ∀ w : ℕ → T 0,
    tval E Q p (fun k => g f (s k) (w k)) = val (fun x y => E 0 x (f 0 y)) (Q 0) p w := by
  induction p with
  | mem i j h' => intro w; simp only [tval, val]; rw [cast_g f _ h', g_mem h]
  | eq i j h' => intro w; simp only [tval, val]; rw [cast_g f _ h', g_eq h]
  | bot => intro w; rfl
  | and p q h1 h2 => intro w; simp only [tval, val, h1, h2]
  | or p q h1 h2 => intro w; simp only [tval, val, h1, h2]
  | imp p q h1 h2 => intro w; simp only [tval, val, h1, h2]
  | all n p ih =>
    intro w
    simp only [tval, val]
    rw [← (g f n).iInf_comp]
    exact iInf_congr fun x => by rw [cons_g, ih]
  | ex n p ih =>
    intro w
    simp only [tval, val]
    rw [← (g f n).iSup_comp]
    exact iSup_congr fun x => by rw [cons_g, ih]

theorem typed_to_nf {T : ℕ → Type u} {E : ∀ n, T n → T (n + 1) → H} {Q : ∀ n, T n → T n → H}
    {f : ∀ n, T n ≃ T (n + 1)} (hT : Typed E Q) (h : Shift E Q f) : NF (fun x y => E 0 x (f 0 y)) (Q 0) := by
  refine ⟨hT.inh 0, hT.eq 0, fun x x' y y' => ?_, fun x y => ?_, fun n s p w => ?_⟩
  · have := hT.cong 0 x x' (f 0 y) (f 0 y')
    rwa [h.1] at this
  · have := hT.ext 0 (f 0 x) (f 0 y)
    rwa [h.1] at this
  · have h1 := hT.comp n s p fun k => g f (s k) (w k)
    rw [← (g f (n + 1)).iSup_comp] at h1
    rw [← h1]
    refine iSup_congr fun y => ?_
    rw [← (g f n).iInf_comp]
    exact iInf_congr fun x => by rw [cons_g, tval_g h, g_mem h]

lemma cons_const {M : Type u} {s : ℕ → ℕ} {n : ℕ} (x : M) (w : ℕ → M) :
    (cons (T := fun _ => M) (s := s) (n := n) x w) = cons0 x w := by
  funext k; cases k <;> rfl

lemma tval_const {M : Type u} (E Q : M → M → H) {s : ℕ → ℕ} (p : F s) : ∀ w : ℕ → M,
    tval (T := fun _ => M) (fun _ => E) (fun _ => Q) p w = val E Q p w := by
  induction p with
  | mem i j h' => intro w; rfl
  | eq i j h' => intro w; rfl
  | bot => intro w; rfl
  | and p q h1 h2 => intro w; simp only [tval, val, h1, h2]
  | or p q h1 h2 => intro w; simp only [tval, val, h1, h2]
  | imp p q h1 h2 => intro w; simp only [tval, val, h1, h2]
  | all n p ih =>
    intro w
    simp only [tval, val]
    exact iInf_congr fun x => by rw [cons_const, ih]
  | ex n p ih =>
    intro w
    simp only [tval, val]
    exact iSup_congr fun x => by rw [cons_const, ih]

theorem nf_to_typed {M : Type u} {E Q : M → M → H} (h : NF E Q) :
    Typed (T := fun _ => M) (fun _ => E) (fun _ => Q) ∧
        Shift (T := fun _ => M) (fun _ => E) (fun _ => Q) (fun _ => Equiv.refl M) := by
  refine ⟨⟨fun _ => h.inh, fun _ => h.eq, fun _ => h.cong, fun _ => h.ext, fun n s p w => ?_⟩, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  rw [← h.comp n s p w]
  exact iSup_congr fun y => iInf_congr fun x => by rw [cons_const, tval_const]

/-! ### Membership is not coded by a set -/

/-- Types of the variables: x has type 0 and the parameter e has type 3. -/
abbrev s0 : ℕ → ℕ := fun _ => 3

/-- For variables a (type t), b, c (type t'): a is the unordered pair of b and c, as a formula. -/
def upF {s : ℕ → ℕ} (a b c : ℕ) (n : ℕ) (h1 : s a = n + 1) (h2 : s b = n) (h3 : s c = n) : F s :=
  .all n (.and (.imp (.mem 0 (a + 1) h1) (.or (.eq 0 (b + 1) h2) (.eq 0 (c + 1) h3)))
    (.imp (.or (.eq 0 (b + 1) h2) (.eq 0 (c + 1) h3)) (.mem 0 (a + 1) h1)))

lemma val_upF {M : Type u} (E Q : M → M → H) {s : ℕ → ℕ} (a b c : ℕ) (n : ℕ) (h1 : s a = n + 1) (h2 : s b = n)
    (h3 : s c = n) (w : ℕ → M) : val E Q (upF a b c n h1 h2 h3) w = isUPair E Q (w a) (w b) (w c) := rfl

/-- The formula: some Kuratowski pair (x, x) belongs to e, where x is the variable 0 and e the variable 1. -/
def diagF : F (scons 0 s0) :=
  .ex 2 (.and
    (.all 1 (.and
      (.imp (.mem 0 1 rfl) (.or (upF 0 2 2 0 rfl rfl rfl) (upF 0 2 2 0 rfl rfl rfl)))
      (.imp (.or (upF 0 2 2 0 rfl rfl rfl) (upF 0 2 2 0 rfl rfl rfl)) (.mem 0 1 rfl))))
    (.mem 0 2 rfl))

lemma val_diagF {M : Type u} (E Q : M → M → H) (x e : M) :
    val E Q diagF (cons0 x fun _ => e) = ⨆ z, isPair E Q z x x ⊓ E z e := rfl

theorem no_eval {M : Type u} {E Q : M → M → H} (h : NF E Q) (e : M) :
    ⨅ x, ⨅ y, eqv (⨆ z, isPair E Q z x y ⊓ E z e) (E x y) = ⊥ := by
  set a : H := ⨅ x, ⨅ y, eqv (⨆ z, isPair E Q z x y ⊓ E z e) (E x y) with ha
  have h1 := h.comp 0 s0 (.imp diagF .bot) fun _ => e
  have h2 : ∀ y, a ⊓ (⨅ x : M, eqv (E x y) (val E Q (.imp diagF .bot) (cons0 x fun _ => e))) ≤ ⊥ := by
    intro y
    have h3 : a ≤ eqv (⨆ z, isPair E Q z y y ⊓ E z e) (E y y) := (iInf_le _ y).trans (iInf_le _ y)
    have h4 : (⨅ x : M, eqv (E x y) (val E Q (.imp diagF .bot) (cons0 x fun _ => e))) ≤
        eqv (E y y) ((⨆ z, isPair E Q z y y ⊓ E z e) ⇨ ⊥) := iInf_le _ y
    refine (inf_le_inf h3 h4).trans ?_
    generalize (⨆ z, isPair E Q z y y ⊓ E z e) = t
    generalize E y y = r
    unfold eqv
    -- the liar argument
    have k1 : ((t ⇨ r) ⊓ (r ⇨ t)) ⊓ ((r ⇨ (t ⇨ ⊥)) ⊓ ((t ⇨ ⊥) ⇨ r)) ⊓ r ≤ ⊥ := by
      set b := ((t ⇨ r) ⊓ (r ⇨ t)) ⊓ ((r ⇨ (t ⇨ ⊥)) ⊓ ((t ⇨ ⊥) ⇨ r)) ⊓ r with hb
      have b1 : b ≤ r := inf_le_right
      have b2 : b ≤ r ⇨ t := inf_le_left.trans (inf_le_left.trans inf_le_right)
      have b3 : b ≤ r ⇨ (t ⇨ ⊥) := inf_le_left.trans (inf_le_right.trans inf_le_left)
      have b4 : b ≤ t := (le_inf b2 b1).trans himp_inf_le
      have b5 : b ≤ t ⇨ ⊥ := (le_inf b3 b1).trans himp_inf_le
      exact (le_inf b5 b4).trans himp_inf_le
    set b := ((t ⇨ r) ⊓ (r ⇨ t)) ⊓ ((r ⇨ (t ⇨ ⊥)) ⊓ ((t ⇨ ⊥) ⇨ r)) with hb
    have b1 : b ≤ t ⇨ ⊥ := by
      rw [le_himp_iff]
      refine le_trans ?_ k1
      refine le_inf inf_le_left ?_
      exact (inf_le_inf_right t (inf_le_left.trans inf_le_left)).trans himp_inf_le
    have b2 : b ≤ r := (le_inf (inf_le_right.trans inf_le_right) b1).trans himp_inf_le
    exact (le_inf le_rfl b2).trans k1
  rw [eq_bot_iff]
  calc a = a ⊓ ⊤ := (inf_top_eq a).symm
    _ = a ⊓ ⨆ y, ⨅ x : M, eqv (E x y) (val E Q (.imp diagF .bot) (cons0 x fun _ => e)) := by rw [h1]
    _ ≤ ⊥ := by rw [inf_iSup_eq]; exact iSup_le h2

end

theorem main : ∀ (H : Type v) [Order.Frame H],
    (∀ (T : ℕ → Type u) (E : ∀ n, T n → T (n + 1) → H) (Q : ∀ n, T n → T n → H) (f : ∀ n, T n ≃ T (n + 1)),
      Typed E Q → Shift E Q f → NF (fun x y => E 0 x (f 0 y)) (Q 0)) ∧
    (∀ (M : Type u) (E Q : M → M → H), NF E Q →
      Typed (T := fun _ => M) (fun _ => E) (fun _ => Q) ∧
        Shift (T := fun _ => M) (fun _ => E) (fun _ => Q) (fun _ => Equiv.refl M)) ∧
    ((∃ (M : Type u) (E Q : M → M → H), NF E Q) ↔
      ∃ (T : ℕ → Type u) (E : ∀ n, T n → T (n + 1) → H) (Q : ∀ n, T n → T n → H) (f : ∀ n, T n ≃ T (n + 1)),
        Typed E Q ∧ Shift E Q f) ∧
    (∀ (M : Type u) (E Q : M → M → H), NF E Q →
      ∀ e : M, ⨅ x, ⨅ y, eqv (⨆ z, isPair E Q z x y ⊓ E z e) (E x y) = ⊥) := by
  intro H _
  refine ⟨fun T E Q f hT h => typed_to_nf hT h, fun M E Q h => nf_to_typed h, ⟨?_, ?_⟩, fun M E Q h e => no_eval h e⟩
  · rintro ⟨M, E, Q, h⟩
    exact ⟨_, _, _, _, nf_to_typed h⟩
  · rintro ⟨T, E, Q, f, hT, h⟩
    exact ⟨_, _, _, typed_to_nf hT h⟩

end OMA.P_mo_437022

theorem OMA.solution : type_of% @OMA.S_mo_437022.main := by
  exact OMA.P_mo_437022.main
