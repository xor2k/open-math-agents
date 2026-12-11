import OMAStatements.S_mo_289470

namespace OMA.H289470
open OMA.S_mo_289470

variable {A : Type} [CommRing A] [Algebra ℝ A]

lemma ins_sh (s : ℤ) (x : X A) (f g : F A) :
    ins x (sh s f g) = fun m => sh (-s) (ins x f) g m + (s:A) * sh s f (ins x g) m := by
  funext m; show sh s f g (x::m) = _; rw [sh.eq_2]

lemma ins_lie (x y : X A) (f : F A) :
    ins y (lie x f) = fun m => lie x (ins y f) m + ((-1:ℤ):A) * ins ⁅x,y⁆ f m := by
  funext m; show lie x f (y::m) = _; rw [lie.eq_2]; push_cast; ring

lemma ins_extD (x : X A) (f : F A) :
    ins x (extD f) = fun m => lie x f m + ((-1:ℤ):A) * extD (ins x f) m := by
  funext m; show extD f (x::m) = _; rw [extD.eq_2]; push_cast; ring

lemma ins_lin (y : X A) (c : ℤ) (f1 f2 : F A) :
    (ins y fun m => f1 m + (c:A) * f2 m) = fun m => ins y f1 m + (c:A) * ins y f2 m := rfl

lemma lie_lin (x : X A) (c : ℤ) : ∀ (l : List (X A)) (f1 f2 : F A),
    lie x (fun m => f1 m + (c:A) * f2 m) l = lie x f1 l + (c:A) * lie x f2 l
  | [], f1, f2 => by
      simp only [lie.eq_1, map_add]
      rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  | y::l, f1, f2 => by
      simp only [lie.eq_2]
      rw [ins_lin, lie_lin x c l (ins y f1) (ins y f2)]
      simp only [ins]; ring

lemma sh_lin_l (c : ℤ) : ∀ (l : List (X A)) (s : ℤ) (f1 f2 g : F A),
    sh s (fun m => f1 m + (c:A) * f2 m) g l = sh s f1 g l + (c:A) * sh s f2 g l
  | [], s, f1, f2, g => by simp only [sh.eq_1]; ring
  | y::l, s, f1, f2, g => by
      simp only [sh.eq_2]
      rw [ins_lin, sh_lin_l c l (-s) (ins y f1) (ins y f2) g, sh_lin_l c l s f1 f2 (ins y g)]
      ring

lemma sh_lin_r (c : ℤ) : ∀ (l : List (X A)) (s : ℤ) (f g1 g2 : F A),
    sh s f (fun m => g1 m + (c:A) * g2 m) l = sh s f g1 l + (c:A) * sh s f g2 l
  | [], s, f, g1, g2 => by simp only [sh.eq_1]; ring
  | y::l, s, f, g1, g2 => by
      simp only [sh.eq_2]
      rw [ins_lin, sh_lin_r c l (-s) (ins y f) g1 g2, sh_lin_r c l s f (ins y g1) (ins y g2)]
      ring

lemma extD_lin (c : ℤ) : ∀ (l : List (X A)) (f1 f2 : F A),
    extD (fun m => f1 m + (c:A) * f2 m) l = extD f1 l + (c:A) * extD f2 l
  | [], f1, f2 => by simp only [extD.eq_1]; ring
  | y::l, f1, f2 => by
      simp only [extD.eq_2]
      rw [lie_lin, ins_lin, extD_lin c l (ins y f1) (ins y f2)]
      ring

lemma lie_sh (x : X A) : ∀ (l : List (X A)) (s : ℤ) (f g : F A),
    lie x (sh s f g) l = sh s (lie x f) g l + sh s f (lie x g) l
  | [], s, f, g => by
      simp only [lie.eq_1, sh.eq_1, Derivation.leibniz, smul_eq_mul]; ring
  | y::l, s, f, g => by
      have e1 : lie x (sh s f g) (y::l) = lie x (ins y (sh s f g)) l - ins ⁅x,y⁆ (sh s f g) l := by
        rw [lie.eq_2]
      have e2 : lie x (ins y (sh s f g)) l = lie x (sh (-s) (ins y f) g) l + (s:A) * lie x (sh s f (ins y g)) l := by
        rw [ins_sh, lie_lin]
      have e3 : ins ⁅x,y⁆ (sh s f g) l = sh (-s) (ins ⁅x,y⁆ f) g l + (s:A) * sh s f (ins ⁅x,y⁆ g) l := by
        rw [ins_sh]
      have e4 := lie_sh x l (-s) (ins y f) g
      have e5 := lie_sh x l s f (ins y g)
      have e6 : sh s (lie x f) g (y::l) = sh (-s) (ins y (lie x f)) g l + (s:A) * sh s (lie x f) (ins y g) l := by
        rw [sh.eq_2]
      have e7 : sh s f (lie x g) (y::l) = sh (-s) (ins y f) (lie x g) l + (s:A) * sh s f (ins y (lie x g)) l := by
        rw [sh.eq_2]
      have e8 : sh (-s) (ins y (lie x f)) g l = sh (-s) (lie x (ins y f)) g l - sh (-s) (ins ⁅x,y⁆ f) g l := by
        rw [ins_lie, sh_lin_l]; push_cast; ring
      have e9 : sh s f (ins y (lie x g)) l = sh s f (lie x (ins y g)) l - sh s f (ins ⁅x,y⁆ g) l := by
        rw [ins_lie, sh_lin_r]; push_cast; ring
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]; ring

lemma main_gen : ∀ (l : List (X A)) (s : ℤ) (f g : F A), s * s = 1 →
    extD (sh s f g) l = sh (-s) (extD f) g l + (s:A) * sh s f (extD g) l
  | [], s, f, g, _ => by simp only [extD.eq_1, sh.eq_1]; ring
  | x::l, s, f, g, hs => by
      have hs' : (-s) * (-s) = 1 := by rw [neg_mul_neg]; exact hs
      have hsA : (s:A) * (s:A) = 1 := by exact_mod_cast congrArg (Int.cast (R := A)) hs
      have e1 : extD (sh s f g) (x::l) = lie x (sh s f g) l - extD (ins x (sh s f g)) l := by
        rw [extD.eq_2]
      have e2 : extD (ins x (sh s f g)) l = extD (sh (-s) (ins x f) g) l + (s:A) * extD (sh s f (ins x g)) l := by
        rw [ins_sh, extD_lin]
      have e3 := main_gen l (-s) (ins x f) g hs'
      rw [neg_neg] at e3
      have e4 := main_gen l s f (ins x g) hs
      have e5 := lie_sh x l s f g
      have e6 : sh (-s) (extD f) g (x::l) = sh s (ins x (extD f)) g l + ((-s:ℤ):A) * sh (-s) (extD f) (ins x g) l := by
        rw [sh.eq_2, neg_neg]
      have e7 : sh s f (extD g) (x::l) = sh (-s) (ins x f) (extD g) l + (s:A) * sh s f (ins x (extD g)) l := by
        rw [sh.eq_2]
      have e8 : sh s (ins x (extD f)) g l = sh s (lie x f) g l - sh s (extD (ins x f)) g l := by
        rw [ins_extD, sh_lin_l]; push_cast; ring
      have e9 : sh s f (ins x (extD g)) l = sh s f (lie x g) l - sh s f (extD (ins x g)) l := by
        rw [ins_extD, sh_lin_r]; push_cast; ring
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
      push_cast
      linear_combination (-(sh s f (lie x g) l)) * hsA

end OMA.H289470

theorem OMA.solution : type_of% @OMA.S_mo_289470.main := by
  intro A _ _ p q a b l _
  have hs : ((-1:ℤ)^p) * ((-1)^p) = 1 := by rw [← mul_pow]; simp
  have h2 : ((-1:ℤ)^(p+1)) = -((-1)^p) := by ring
  rw [h2]
  exact OMA.H289470.main_gen l ((-1)^p) _ _ hs
