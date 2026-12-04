import OMAStatements.S_mo_289470
open OMA.S_mo_289470

variable {A : Type} [CommRing A] [Algebra ℝ A]

lemma mo289470_sh_sub_left (s : ℤ) (f g h : F A) (l : List (X A)) :
    sh s (fun w => f w - g w) h l = sh s f h l - sh s g h l := by
  induction l generalizing s f g h with
  | nil => simp only [sh]; ring
  | cons x l ih =>
    simp only [sh]
    rw [show ins x (fun w => f w - g w) = (fun w => ins x f w - ins x g w) from rfl]
    simp only [ih]
    ring

lemma mo289470_sh_sub_right (s : ℤ) (f g h : F A) (l : List (X A)) :
    sh s f (fun w => g w - h w) l = sh s f g l - sh s f h l := by
  induction l generalizing s f g h with
  | nil => simp only [sh]; ring
  | cons x l ih =>
    simp only [sh]
    rw [show ins x (fun w => g w - h w) = (fun w => ins x g w - ins x h w) from rfl]
    simp only [ih]
    ring

lemma mo289470_der_int (x : X A) (s : ℤ) : x (s : A) = 0 := by
  exact?

lemma mo289470_lie_add (x : X A) (f g : F A) (l : List (X A)) :
    lie x (fun w => f w + g w) l = lie x f l + lie x g l := by
  induction l generalizing f g with
  | nil => simp [lie]
  | cons y l ih =>
    simp only [lie]
    rw [show ins y (fun w => f w + g w) = (fun w => ins y f w + ins y g w) from rfl, ih]
    simp only [ins]
    ring

lemma mo289470_lie_scale (x : X A) (s : ℤ) (f : F A) (l : List (X A)) :
    lie x (fun w => (s : A) * f w) l = (s : A) * lie x f l := by
  induction l generalizing f with
  | nil => simp [lie, Derivation.leibniz, mo289470_der_int]
  | cons y l ih =>
    simp only [lie]
    rw [show ins y (fun w => (s : A) * f w) = (fun w => (s : A) * ins y f w) from rfl, ih]
    simp only [ins]
    ring

lemma mo289470_d_add (f g : F A) (l : List (X A)) :
    extD (fun w => f w + g w) l = extD f l + extD g l := by
  induction l generalizing f g with
  | nil => simp [extD]
  | cons y l ih =>
    simp only [extD, mo289470_lie_add]
    rw [show ins y (fun w => f w + g w) = (fun w => ins y f w + ins y g w) from rfl, ih]
    ring

lemma mo289470_d_scale (s : ℤ) (f : F A) (l : List (X A)) :
    extD (fun w => (s : A) * f w) l = (s : A) * extD f l := by
  induction l generalizing f with
  | nil => simp [extD]
  | cons y l ih =>
    simp only [extD, mo289470_lie_scale]
    rw [show ins y (fun w => (s : A) * f w) = (fun w => (s : A) * ins y f w) from rfl, ih]
    ring

lemma mo289470_ins_sh (x : X A) (s : ℤ) (f g : F A) :
    ins x (sh s f g) =
      fun l => sh (-s) (ins x f) g l + (s : A) * sh s f (ins x g) l := by
  funext l
  change sh s f g (x :: l) = _
  rw [sh]

lemma mo289470_ins_lie (x y : X A) (f : F A) :
    ins y (lie x f) = fun l => lie x (ins y f) l - ins ⁅x,y⁆ f l := by
  funext l
  change lie x f (y :: l) = _
  rw [lie]

lemma mo289470_ins_d (x : X A) (f : F A) :
    ins x (extD f) = fun l => lie x f l - extD (ins x f) l := by
  funext l
  change extD f (x :: l) = _
  rw [extD]

lemma mo289470_lie_sh (x : X A) (s : ℤ) (f g : F A) (l : List (X A)) :
    lie x (sh s f g) l = sh s (lie x f) g l + sh s f (lie x g) l := by
  induction l generalizing s f g with
  | nil =>
    simp only [sh, lie, Derivation.leibniz, smul_eq_mul]
    ring
  | cons y l ih =>
    simp only [lie, sh, mo289470_ins_sh, mo289470_ins_lie,
      mo289470_lie_add, mo289470_lie_scale, ih,
      mo289470_sh_sub_left, mo289470_sh_sub_right]
    ring

lemma mo289470_d_sh (s : ℤ) (f g : F A) (l : List (X A))
    (hs : (s : A) * (s : A) = 1) :
    extD (sh s f g) l = sh (-s) (extD f) g l + (s : A) * sh s f (extD g) l := by
  induction l generalizing s f g with
  | nil => simp [extD, sh]
  | cons x l ih =>
    have hneg : ((-s : ℤ) : A) * ((-s : ℤ) : A) = 1 := by simpa using hs
    have h₁ := ih (-s) (ins x f) g hneg
    have h₂ := ih s f (ins x g) hs
    simp only [extD, mo289470_ins_sh, mo289470_ins_d, mo289470_lie_sh,
      mo289470_d_add, mo289470_d_scale, sh, mo289470_sh_sub_left,
      mo289470_sh_sub_right, h₁, h₂, neg_neg, Int.cast_neg]
    simp only [mul_add, mul_sub, ← mul_assoc, hs, one_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_289470.main := by
  intro A _ _ p q a b l hl
  have hs : (((-1 : ℤ) ^ p : ℤ) : A) * (((-1 : ℤ) ^ p : ℤ) : A) = 1 := by
    rw [← Int.cast_mul, ← mul_pow]
    simp
  simpa only [pow_succ, mul_neg, mul_one] using
    mo289470_d_sh ((-1 : ℤ) ^ p) (ev a) (ev b) l hs
