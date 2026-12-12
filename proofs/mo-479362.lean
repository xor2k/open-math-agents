import OMAStatements.S_mo_479362
import Mathlib

open OMA.S_mo_479362

namespace OMA.Checked

local instance homGroup (C : DGCat) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) :=
  letI : Add (C.Hom X Y) := ⟨C.add⟩
  letI : Zero (C.Hom X Y) := ⟨C.zero⟩
  letI : Neg (C.Hom X Y) := ⟨C.neg⟩
  { AddGroup.ofLeftAxioms C.add_assoc C.zero_add
      (fun a => (C.add_comm (C.neg a) a).trans (C.add_neg_cancel a)) with
    add_comm := C.add_comm }

variable {C : DGCat}

private lemma add_eq {X Y : C.Obj} (a b : C.Hom X Y) : C.add a b = a + b := rfl
private lemma neg_eq {X Y : C.Obj} (a : C.Hom X Y) : C.neg a = -a := rfl
private lemma zero_eq {X Y : C.Obj} : (C.zero : C.Hom X Y) = 0 := rfl

private def differential (X Y : C.Obj) : C.Hom X Y →+ C.Hom X Y :=
  AddMonoidHom.mk' C.d (by exact C.d_add)

private def postcomp {X Y Z : C.Obj} (a : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z :=
  AddMonoidHom.mk' (C.comp a) (by exact C.comp_add_right a)

private def precomp {X Y Z : C.Obj} (a : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun b => C.comp b a) (fun b c => C.comp_add_left b c a)

private lemma d_zero {X Y : C.Obj} : C.d (0 : C.Hom X Y) = 0 :=
  (differential X Y).map_zero

private lemma d_neg {X Y : C.Obj} (a : C.Hom X Y) : C.d (-a) = -C.d a :=
  (differential X Y).map_neg a

private lemma d_sum {X Y : C.Obj} (a b : C.Hom X Y) : C.d (a+b) = C.d a + C.d b :=
  C.d_add a b

private lemma comp_zero {X Y Z : C.Obj} (a : C.Hom Y Z) : C.comp a (0 : C.Hom X Y) = 0 :=
  (postcomp a).map_zero

private lemma zero_comp {X Y Z : C.Obj} (a : C.Hom X Y) : C.comp (0 : C.Hom Y Z) a = 0 :=
  (precomp a).map_zero

private lemma comp_neg {X Y Z : C.Obj} (a : C.Hom Y Z) (b : C.Hom X Y) :
    C.comp a (-b) = -C.comp a b :=
  (postcomp a).map_neg b

private lemma neg_comp {X Y Z : C.Obj} (a : C.Hom Y Z) (b : C.Hom X Y) :
    C.comp (-a) b = -C.comp a b :=
  (precomp b).map_neg a

private lemma comp_sum {X Y Z : C.Obj} (a : C.Hom Y Z) (b c : C.Hom X Y) :
    C.comp a (b+c) = C.comp a b + C.comp a c :=
  C.comp_add_right a b c

private lemma sum_comp {X Y Z : C.Obj} (a b : C.Hom Y Z) (c : C.Hom X Y) :
    C.comp (a+b) c = C.comp a c + C.comp b c :=
  C.comp_add_left a b c

private abbrev sign {X Y : C.Obj} (n : Int) (a : C.Hom X Y) :=
  koszulSign C.neg n a

private lemma sign_def {X Y : C.Obj} (n : Int) (a : C.Hom X Y) :
    sign n a = if n % 2 = 0 then a else -a := by
  simp [sign, koszulSign, neg_eq]

private lemma sign_map {X Y U V : C.Obj} (F : C.Hom X Y →+ C.Hom U V)
    (n : Int) (a : C.Hom X Y) : F (sign n a) = sign n (F a) := by
  simp only [sign_def]
  split <;> simp

private lemma d_sign {X Y : C.Obj} (n : Int) (a : C.Hom X Y) :
    C.d (sign n a) = sign n (C.d a) :=
  sign_map (differential X Y) n a

private lemma comp_sign {X Y Z : C.Obj} (n : Int)
    (a : C.Hom Y Z) (b : C.Hom X Y) :
    C.comp a (sign n b) = sign n (C.comp a b) :=
  sign_map (postcomp a) n b

private lemma sign_comp {X Y Z : C.Obj} (n : Int)
    (a : C.Hom Y Z) (b : C.Hom X Y) :
    C.comp (sign n a) b = sign n (C.comp a b) :=
  sign_map (precomp b) n a

private lemma sign_deg {X Y : C.Obj} {m : Int} (n : Int) {a : C.Hom X Y}
    (h : C.isDeg m a) : C.isDeg m (sign n a) := by
  rw [sign_def]
  split
  · exact h
  · exact C.isDeg_neg h

private lemma sign_zero {X Y : C.Obj} (n : Int) :
    sign n (0 : C.Hom X Y) = 0 := by
  rw [sign_def]
  split <;> simp

private lemma diff_comp {X Y Z : C.Obj} {n : Int}
    {a : C.Hom Y Z} (b : C.Hom X Y) (ha : C.isDeg n a) :
    C.d (C.comp a b) = C.comp (C.d a) b + sign n (C.comp a (C.d b)) :=
  C.d_comp b ha

private lemma rep_eq {W X Y Z : C.Obj} (p : Int)
    (a : C.Hom Y Z) (h₁ : C.Hom X Z) (h₂ : C.Hom W Y) (c : C.Hom W X) :
    todaRep C p a h₁ h₂ c = sign p (C.comp a h₂) + -C.comp h₁ c := rfl

private lemma rep_mem {W X Y Z : C.Obj} {p q r : Int}
    {a : C.Hom Y Z} {b : C.Hom X Y} {c : C.Hom W X}
    {h₁ : C.Hom X Z} {h₂ : C.Hom W Y}
    (ha : IsCocycle C p a) (hc : IsCocycle C r c)
    (hd₁ : C.isDeg (p+q-1) h₁) (hh₁ : C.d h₁ = C.comp a b)
    (hd₂ : C.isDeg (q+r-1) h₂) (hh₂ : C.d h₂ = C.comp b c) :
    InTodaBracket C p q r a b c (todaRep C p a h₁ h₂ c) := by
  have hcoc : IsCocycle C (p+q+r-1) (todaRep C p a h₁ h₂ c) := by
    refine ⟨?_, ?_⟩
    · rw [rep_eq]
      apply C.isDeg_add
      · rw [show p+q+r-1 = p+(q+r-1) by omega]
        exact sign_deg p (C.comp_deg ha.1 hd₂)
      · rw [show p+q+r-1 = (p+q-1)+r by omega]
        exact C.isDeg_neg (C.comp_deg hd₁ hc.1)
    · rw [rep_eq, d_sum, d_sign, d_neg, diff_comp _ ha.1, diff_comp _ hd₁,
          ha.2, hc.2, hh₁, hh₂, C.comp_assoc]
      simp only [zero_eq, zero_comp, comp_zero, sign_zero, zero_add]
      simp only [sign_def]
      split <;> abel
  refine ⟨hcoc, h₁, h₂, hd₁, hh₁, hd₂, hh₂, hcoc, hcoc, ?_⟩
  change C.isDeg _ (_ + -_) ∧ ∃ h, C.isDeg _ h ∧ C.d h = _ + -_
  rw [add_neg_cancel]
  exact ⟨C.isDeg_zero _, 0, C.isDeg_zero _, d_zero⟩

private lemma sign_sum {X Y : C.Obj} (n : Int) (a b : C.Hom X Y) :
    sign n (a+b) = sign n a + sign n b := by
  simp only [sign_def]
  split <;> simp [add_comm]

private lemma sign_neg {X Y : C.Obj} (n : Int) (a : C.Hom X Y) :
    sign n (-a) = -sign n a := by
  simp only [sign_def]
  split <;> rfl

private lemma sign_sign {X Y : C.Obj} (n m : Int) (a : C.Hom X Y) :
    sign n (sign m a) = sign (n+m) a := by
  simp only [sign_def]
  split_ifs <;> first | rfl | omega | simp only [neg_neg]

private lemma sign_congr {X Y : C.Obj} {n m : Int} (h : n % 2 = m % 2) (a : C.Hom X Y) :
    sign n a = sign m a := by
  simp only [sign_def, h]

private lemma sign_even {X Y : C.Obj} {n : Int} (h : n % 2 = 0) (a : C.Hom X Y) :
    sign n a = a := by
  simp [sign_def, h]

private lemma sign_odd {X Y : C.Obj} {n : Int} (h : n % 2 = 1) (a : C.Hom X Y) :
    sign n a = -a := by
  simp [sign_def, h]

private lemma peterson {V W X Y Z : C.Obj} {p q : Int}
    (a : C.Hom Y Z) (b : C.Hom X Y) (c : C.Hom W X) (e : C.Hom V W)
    (h₁ : C.Hom X Z) (h₂ : C.Hom W Y) (h₃ : C.Hom V X)
    (hd₁ : C.isDeg (p+q-1) h₁) (hh₁ : C.d h₁ = C.comp a b)
    (hh₃ : C.d h₃ = C.comp c e) :
    sign (p+q) (C.comp (todaRep C p a h₁ h₂ c) e) +
      sign q (C.comp a (todaRep C q b h₂ h₃ e)) = C.d (C.comp h₁ h₃) := by
  simp only [rep_eq, sum_comp, comp_sum, neg_comp, comp_neg, sign_comp, comp_sign,
    diff_comp _ hd₁, hh₁, hh₃, C.comp_assoc, sign_sum, sign_neg, sign_sign]
  rw [sign_congr (show (p+q+p) % 2 = q % 2 by omega),
      sign_even (show (q+q) % 2 = 0 by omega)]
  have hs : ∀ a : C.Hom V Z, sign (p+q-1) a = -sign (p+q) a := by
    intro a
    calc
      sign (p+q-1) a = sign ((p+q)+(-1)) a := by congr 1
      _ = sign (p+q) (sign (-1) a) := (sign_sign _ _ _).symm
      _ = -sign (p+q) a := by rw [sign_odd (n := -1) (by decide), sign_neg]
  rw [hs]
  abel

private lemma paired {X Y : C.Obj} (n m : Int) (x y v : C.Hom X Y)
    (h : sign n x + sign m y = v) :
    sign m v + -sign (m+n) x = y := by
  rw [← h, sign_sum, sign_sign, sign_sign, sign_even (show (m+m) % 2 = 0 by omega)]
  abel

private lemma subtract_cocycle {X Y : C.Obj} {n : Int} {a b : C.Hom X Y}
    (ha : C.isDeg n a) (hb : C.isDeg n b) (h : C.d a = C.d b) :
    IsCocycle C n (a + -b) := by
  refine ⟨C.isDeg_add ha (C.isDeg_neg hb), ?_⟩
  rw [d_sum, d_neg, h, add_neg_cancel]
  rfl

set_option maxHeartbeats 1500000 in
private lemma general (C : DGCat) : TodaJacobiGeneral C := by
  intro X1 X2 X3 X4 X5 X6 p q r s u a b c e f hab hbc hcd hde k1 k4
    ha hb hc he hf dab ab dbc bc dcd cd dde de
  dsimp only
  intro dk1 hk1 dk4 hk4
  let m1 := todaRep C p a hab hbc c
  let m2 := todaRep C q b hbc hcd e
  let m3 := todaRep C r c hcd hde f
  change C.d k1 = C.comp m1 e at hk1
  change C.d k4 = C.comp b m3 at hk4
  have hm1 := rep_mem ha hc dab ab dbc bc
  have hm2 := rep_mem hb he dbc bc dcd cd
  have hm3 := rep_mem hc hf dcd cd dde de
  have ps1 : sign (p+q) (C.comp m1 e) + sign q (C.comp a m2) = C.d (C.comp hab hcd) :=
    peterson a b c e hab hbc hcd dab ab cd
  have ps2 : sign (q+r) (C.comp m2 f) + sign r (C.comp b m3) = C.d (C.comp hbc hde) :=
    peterson b c e f hbc hcd hde dbc bc de
  let k2 := sign q (C.comp hab hcd) + -sign p k1
  let k3 := sign (q+r) (C.comp hbc hde) + -sign q k4
  have dk2 : C.isDeg (p+q+r+s-2) k2 := by
    apply C.isDeg_add
    · apply sign_deg
      rw [show p+q+r+s-2 = (p+q-1)+(r+s-1) by omega]
      exact C.comp_deg dab dcd
    · exact C.isDeg_neg (sign_deg p dk1)
  have dk3 : C.isDeg (q+r+s+u-2) k3 := by
    apply C.isDeg_add
    · apply sign_deg
      rw [show q+r+s+u-2 = (q+r-1)+(s+u-1) by omega]
      exact C.comp_deg dbc dde
    · exact C.isDeg_neg (sign_deg q dk4)
  have hk2 : C.d k2 = C.comp a m2 := by
    simp only [k2, d_sum, d_neg, d_sign, hk1]
    have h := paired (p+q) q _ _ _ ps1
    rwa [sign_congr (show (q+(p+q)) % 2 = p % 2 by omega)] at h
  have hk3 : C.d k3 = C.comp m2 f := by
    simp only [k3, d_sum, d_neg, d_sign, hk4]
    rw [add_comm] at ps2
    have h := paired r (q+r) _ _ _ ps2
    rwa [sign_congr (show (q+r+r) % 2 = q % 2 by omega)] at h
  have ht1 : InTodaBracket C (p+q+r-1) s u m1 e f
      (todaRep C (p+q+r-1) m1 k1 hde f) := by
    apply rep_mem hm1.1 hf _ hk1 dde de
    convert dk1 using 1; omega
  have ht2 : InTodaBracket C p (q+r+s-1) u a m2 f
      (todaRep C p a k2 k3 f) := by
    apply rep_mem ha hf _ hk2 _ hk3
    · convert dk2 using 1; omega
    · convert dk3 using 1; omega
  have ht3 : InTodaBracket C p q (r+s+u-1) a b m3
      (todaRep C p a hab k4 m3) := by
    apply rep_mem ha hm3.1 dab ab _ hk4
    convert dk4 using 1; omega
  let t1 := todaRep C (p+q+r-1) m1 k1 hde f
  let t2 := todaRep C p a k2 k3 f
  let t3 := todaRep C p a hab k4 m3
  have cancel : sign p t1 + t2 + sign q t3 = 0 := by
    simp only [t1, t2, t3, m1, m3, k2, k3, rep_eq, sum_comp, comp_sum, neg_comp, comp_neg,
      sign_comp, comp_sign, C.comp_assoc, sign_sum, sign_neg, sign_sign]
    simp only [sign_def]
    split_ifs <;> first | omega | abel
  refine ⟨⟨hm1, hm2, hm3⟩, ⟨ps1, ps2⟩, ⟨k2, k3, dk2, hk2, dk3, hk3, ht1, ht2, ht3, cancel⟩, ?_⟩
  intro k2' k3' dk2' hk2' dk3' hk3'
  refine ⟨k2' + -k2, k3' + -k3, subtract_cocycle dk2' dk2 (hk2'.trans hk2.symm),
    subtract_cocycle dk3' dk3 (hk3'.trans hk3.symm), ?_⟩
  change sign p t1 + todaRep C p a k2' k3' f + sign q t3 =
    sign p (C.comp a (k3' + -k3)) + -C.comp (k2' + -k2) f
  rw [← add_zero (sign p t1 + todaRep C p a k2' k3' f + sign q t3), ← neg_zero (G := C.Hom X1 X6),
    ← cancel]
  simp only [t2, rep_eq, comp_sum, sum_comp, comp_neg, neg_comp, sign_sum, sign_neg]
  abel


set_option maxHeartbeats 1500000 in
private lemma bianchi (C : DGCat) (X : Fin 6 → C.Obj) (M : UTMat6 C X)
    (hm : ∀ i j hij, C.isDeg 1 (M i j hij)) : BianchiIdentity C X M := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _) hij)
  all_goals
    norm_num [utCurv, utSum, utSum.go, DGCat.sub]
    simp only [add_eq, neg_eq, zero_eq, d_sum, d_zero, C.d_sq, diff_comp _ (hm _ _ _),
      zero_eq, zero_comp, comp_zero, sum_comp, comp_sum, C.comp_assoc,
      sign_odd (n := 1) (by decide)]
    abel

private lemma degree_zero (C : DGCat) : TodaJacobiDegreeZero C := by
  intro X1 X2 X3 X4 X5 X6 a b c e f hab hbc hcd hde k1 k4
    ha hb hc he hf dab ab dbc bc dcd cd dde de
  dsimp only
  intro dk1 hk1 dk4 hk4
  have h := general C X1 X2 X3 X4 X5 X6 0 0 0 0 0 a b c e f hab hbc hcd hde k1 k4
    ha hb hc he hf dab ab dbc bc dcd cd dde de dk1 hk1 dk4 hk4
  obtain ⟨k2, k3, _, _, _, _, ht1, ht2, ht3, hs⟩ := h.2.2.1
  exact ⟨_, _, _, ht1, ht2, ht3, hs⟩

private abbrev exampleCat : DGCat where
  Obj := Unit
  Hom _ _ := ZMod 9
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  isDeg := fun _ {_ _} _ => True
  isDeg_zero _ := trivial
  isDeg_add _ _ := trivial
  isDeg_neg _ := trivial
  d _ := 0
  d_add _ _ := by simp
  d_sq _ := rfl
  d_deg _ := trivial
  id _ := 1
  id_deg _ := trivial
  d_id _ := rfl
  comp := (· * ·)
  comp_assoc := mul_assoc
  comp_id_left := one_mul
  comp_id_right := mul_one
  comp_add_left := add_mul
  comp_add_right := mul_add
  comp_deg _ _ := trivial
  d_comp := by
    intro X Y Z p f g _
    change (0 : ZMod 9) = 0 * g + koszulSign Neg.neg p (f * 0)
    simp only [zero_mul, mul_zero, zero_add, koszulSign]
    split <;> simp

private lemma ex_coc (n : Int) (a : ZMod 9) : IsCocycle exampleCat n
    (X := ()) (Y := ()) a := ⟨trivial, rfl⟩

private lemma ex_not_bound (n : Int) (a : ZMod 9) (ha : a ≠ 0) :
    ¬ IsCoboundary exampleCat n (X := ()) (Y := ()) a := by
  rintro ⟨_, _, _, h⟩
  exact ha h.symm

private abbrev ex_rep (p : Int) (a h1 h2 c : ZMod 9) : ZMod 9 :=
  todaRep exampleCat p (W := ()) (X := ()) (Y := ()) (Z := ()) a h1 h2 c

private lemma ex_diff (a f g : ZMod 9) (h : 0 = f*g) :
    exampleCat.d (X := ()) (Y := ()) a = exampleCat.comp (X := ()) (Y := ()) (Z := ()) f g :=
  h

private lemma witness : NonDegenerateWitness := by
  let x : ZMod 9 := 3
  have h : IsCocycle exampleCat 0 (X := ()) (Y := ()) x := ex_coc 0 x

  have hn (n : Int) : ¬ IsCoboundary exampleCat n (X := ()) (Y := ()) x :=
    ex_not_bound n x (by decide)
  refine ⟨exampleCat, (), (), (), (), (), (), x, x, x, x, x,
    (0 : ZMod 9), (1 : ZMod 9), (2 : ZMod 9), (0 : ZMod 9),
    (2 : ZMod 9), (0 : ZMod 9), (1 : ZMod 9), (1 : ZMod 9),
    h, hn 0, h, hn 0, h, hn 0, h, hn 0, h, hn 0,
    trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, ?_⟩
  dsimp only
  have hm1 : ex_rep 0 x 0 1 x = x := by
    change x*1 + -(0*x) = x
    decide
  have hm2 : ex_rep 0 x 1 2 x = x := by
    change x*2 + -(1*x) = x
    decide
  have hm3 : ex_rep 0 x 2 0 x = x := by
    change x*0 + -(2*x) = x
    decide
  have hx : (0 : ZMod 9) = x*x := by decide
  have hx' := ex_diff 0 x x hx
  have hx₁ := ex_diff 1 x x hx
  have hx₂ := ex_diff 2 x x hx
  have ht1 : InTodaBracket exampleCat (-1) 0 0 (W := ()) (X := ()) (Y := ()) (Z := ())
      x x x (ex_rep (-1) x 2 0 x) :=
    rep_mem (ex_coc (-1) x) h trivial hx₂ trivial hx'
  have ht2 : InTodaBracket exampleCat 0 (-1) 0 (W := ()) (X := ()) (Y := ()) (Z := ())
      x x x (ex_rep 0 x 0 1 x) :=
    rep_mem h h trivial hx' trivial hx₁
  have ht3 : InTodaBracket exampleCat 0 0 (-1) (W := ()) (X := ()) (Y := ()) (Z := ())
      x x x (ex_rep 0 x 0 1 x) :=
    rep_mem h (ex_coc (-1) x) trivial hx' trivial hx₁
  have hv : ex_rep (-1) x 2 0 x = x := by
    change -(x*0) + -(2*x) = x
    decide
  unfold ex_rep at hm1 hm2 hm3 hv ht1 ht2 ht3
  rw [hm1] at ht2 ht3
  rw [hv] at ht1
  simp only [hm1, hm2, hm3, hv]
  refine ⟨hn (-1), hn (-1), hn (-1), trivial, hx₂, trivial, hx', trivial, hx₁, trivial, hx₁,
    ht1, hn (-2), ht2, hn (-2), ht3, hn (-2), ?_⟩
  change x+x+x = 0
  decide

end OMA.Checked

theorem OMA.solution : type_of% @OMA.S_mo_479362.main :=
  ⟨OMA.Checked.bianchi, OMA.Checked.general, OMA.Checked.degree_zero, OMA.Checked.witness⟩
