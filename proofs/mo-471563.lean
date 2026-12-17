import OMAStatements.S_mo_471563
import Mathlib

namespace OMA.Mo471563Helper
open OMA.S_mo_471563

variable {R : CRing} {G : Grp}

instance zI (M : GModule R G) : Zero M.carrier := ⟨M.zero⟩
instance aI (M : GModule R G) : Add M.carrier := ⟨M.add⟩
instance nI (M : GModule R G) : Neg M.carrier := ⟨M.neg⟩

instance acg (M : GModule R G) : AddCommGroup M.carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun a => by
    show M.add a M.zero = a
    rw [M.add_comm, M.zero_add]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := M.add_left_neg
  add_comm := M.add_comm

theorem eadd (M : GModule R G) (x y : M.carrier) : M.add x y = x + y := rfl
theorem esub (M : GModule R G) (x y : M.carrier) : M.sub x y = x - y :=
  (sub_eq_add_neg x y).symm
theorem ezero (M : GModule R G) : M.zero = (0 : M.carrier) := rfl

def gH (M : GModule R G) (g : G.carrier) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (M.smulG g) (M.smulG_add g)
def rH (M : GModule R G) (r : R.carrier) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (M.smulR r) (M.smulR_add r)

theorem gadd (M : GModule R G) (g) (x y : M.carrier) :
    M.smulG g (x + y) = M.smulG g x + M.smulG g y := (gH M g).map_add x y
theorem gsub (M : GModule R G) (g) (x y : M.carrier) :
    M.smulG g (x - y) = M.smulG g x - M.smulG g y := (gH M g).map_sub x y
theorem gneg (M : GModule R G) (g) (x : M.carrier) :
    M.smulG g (-x) = -M.smulG g x := (gH M g).map_neg x
theorem gzero (M : GModule R G) (g) : M.smulG g M.zero = M.zero := (gH M g).map_zero
theorem radd (M : GModule R G) (r) (x y : M.carrier) :
    M.smulR r (x + y) = M.smulR r x + M.smulR r y := (rH M r).map_add x y
theorem rsub (M : GModule R G) (r) (x y : M.carrier) :
    M.smulR r (x - y) = M.smulR r x - M.smulR r y := (rH M r).map_sub x y

theorem sR0 (M : GModule R G) (x : M.carrier) : M.smulR R.zero x = 0 := by
  have h := M.add_smulR R.zero R.zero x
  rw [R.zero_add, eadd] at h
  calc M.smulR R.zero x = (M.smulR R.zero x + M.smulR R.zero x) - M.smulR R.zero x := by abel
    _ = 0 := by rw [← h, sub_self]

theorem d1_add (T : GModule R G) (h k : G.carrier → T.carrier) (g1 g2) :
    d1 T (fun g => h g + k g) g1 g2 = d1 T h g1 g2 + d1 T k g1 g2 := by
  simp only [d1, esub, eadd, gadd]; abel
theorem d1_sub (T : GModule R G) (h k : G.carrier → T.carrier) (g1 g2) :
    d1 T (fun g => h g - k g) g1 g2 = d1 T h g1 g2 - d1 T k g1 g2 := by
  simp only [d1, esub, eadd, gsub]; abel
theorem d1_smul (T : GModule R G) (r) (h : G.carrier → T.carrier) (g1 g2) :
    d1 T (fun g => T.smulR r (h g)) g1 g2 = T.smulR r (d1 T h g1 g2) := by
  simp only [d1, esub, eadd, radd, rsub, T.smulG_smulR]
theorem d1_zero (T : GModule R G) (g1 g2) : d1 T (fun _ => 0) g1 g2 = 0 := by
  simp only [d1, esub, eadd]
  rw [← ezero, gzero, ezero]; abel

def IsB (T : GModule R G) (f : Z2 T) : Prop :=
  ∃ h : G.carrier → T.carrier, ∀ g1 g2, f.val g1 g2 = d1 T h g1 g2

def isZ (T : GModule R G) : H2 T → Prop :=
  Quot.lift (IsB T) (fun a b hab => by
    obtain ⟨h, hh⟩ := hab
    simp only [esub] at hh
    apply propext
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨fun g => k g - h g, fun g1 g2 => ?_⟩
      rw [d1_sub, ← hk, ← hh]; abel
    · rintro ⟨k, hk⟩
      refine ⟨fun g => k g + h g, fun g1 g2 => ?_⟩
      rw [d1_add, ← hk, ← hh]; abel)

theorem isZ_eq (T : GModule R G) (c : H2 T) (hc : isZ T c) : c = zeroH2 T := by
  revert hc
  rcases c with ⟨f⟩
  intro hf
  obtain ⟨k, hk⟩ := (hf : IsB T f)
  exact Quot.sound ⟨k, fun g1 g2 => by
    show T.sub (f.val g1 g2) T.zero = _
    rw [esub]
    exact (sub_zero _).trans (hk g1 g2)⟩

theorem allCl (d : Nat) (X : GModule R G) (S : H2 (powMod d X) → Prop)
    (h0 : S (zeroH2 _))
    (hadd : ∀ f g : Z2 (powMod d X), S (Quot.mk _ f) → S (Quot.mk _ g) →
      S (Quot.mk _ (addZ2 _ f g)))
    (hgen : ∀ (i : Fin d) (β : Z2 X)
      (hf : ∀ g1 g2 g3, d2 (powMod d X)
        (fun a b j => X.smulR (if j = i then R.one else R.zero) (β.val a b)) g1 g2 g3
          = (powMod d X).zero), S (Quot.mk _ ⟨_, hf⟩)) :
    ∀ c, S c := by
  have comp : ∀ (F : G.carrier → G.carrier → Fin d → X.carrier) g1 g2 g3 j,
      d2 (powMod d X) F g1 g2 g3 j = d2 X (fun a b => F a b j) g1 g2 g3 :=
    fun _ _ _ _ _ => rfl
  have cocyc : ∀ F : G.carrier → G.carrier → Fin d → X.carrier,
      (∀ j g1 g2 g3, d2 X (fun a b => F a b j) g1 g2 g3 = X.zero) →
      ∀ g1 g2 g3, d2 (powMod d X) F g1 g2 g3 = (powMod d X).zero :=
    fun F hF g1 g2 g3 => funext fun j => (comp F g1 g2 g3 j).trans (hF j g1 g2 g3)
  have key : ∀ k (f : Z2 (powMod d X)),
      (∀ g1 g2 (j : Fin d), k ≤ j.val → f.val g1 g2 j = X.zero) → S (Quot.mk _ f) := by
    intro k
    induction k with
    | zero =>
      intro f hf
      have : f = zeroZ2 _ := Subtype.ext (funext fun g1 => funext fun g2 => funext fun j =>
        hf g1 g2 j (Nat.zero_le _))
      rw [this]; exact h0
    | succ k ih =>
      intro f hf
      by_cases hk : k < d
      · obtain ⟨i, hi⟩ : ∃ i : Fin d, i.val = k := ⟨⟨k, hk⟩, rfl⟩
        let β : Z2 X := ⟨fun a b => f.val a b i, fun g1 g2 g3 =>
          (comp f.val g1 g2 g3 i).symm.trans (congrFun (f.property g1 g2 g3) i)⟩
        let f' : Z2 (powMod d X) := ⟨fun a b j => if j = i then X.zero else f.val a b j,
          cocyc _ (fun j => by
            by_cases hj : j = i
            · have e : (fun a b => if j = i then X.zero else f.val a b j) = fun _ _ => X.zero := by
                funext a b; exact if_pos hj
              simp only [e]
              exact (zeroZ2 X).property
            · have e : (fun a b => if j = i then X.zero else f.val a b j) = fun a b => f.val a b j := by
                funext a b; exact if_neg hj
              simp only [e]
              exact fun g1 g2 g3 => (comp f.val g1 g2 g3 j).symm.trans
                (congrFun (f.property g1 g2 g3) j))⟩
        have hf' : ∀ g1 g2 (j : Fin d), k ≤ j.val → f'.val g1 g2 j = X.zero := by
          intro g1 g2 j hj
          show (if j = i then X.zero else f.val g1 g2 j) = X.zero
          by_cases hji : j = i
          · exact if_pos hji
          · rw [if_neg hji]
            apply hf
            have : j.val ≠ k := fun h => hji (Fin.ext (h.trans hi.symm))
            omega
        have e : f = addZ2 _ f' ⟨_, cocyc _ (fun j g1 g2 g3 =>
            (smulZ2 X (if j = i then R.one else R.zero) β).property g1 g2 g3)⟩ := by
          apply Subtype.ext
          funext a b j
          show f.val a b j = X.add (if j = i then X.zero else f.val a b j)
            (X.smulR (if j = i then R.one else R.zero) (f.val a b i))
          by_cases hj : j = i
          · subst hj
            rw [if_pos rfl, if_pos rfl, X.smulR_one, X.zero_add]
          · rw [if_neg hj, if_neg hj, sR0, eadd, add_zero]
        rw [e]
        exact hadd _ _ (ih f' hf') (hgen i β _)
      · exact ih f (fun g1 g2 j hj => absurd j.isLt (by omega))
  intro c
  rcases c with ⟨f⟩
  exact key d f (fun g1 g2 j hj => absurd j.isLt (by omega))

theorem triv_z0 (d : Nat) (x : (trivFreeMod R G d).carrier) (g) :
    d0 (trivFreeMod R G d) x g = (trivFreeMod R G d).zero := by
  show (trivFreeMod R G d).sub x x = _
  rw [esub, sub_self]; rfl

section
variable {V W T : GModule R G}

def pL (P : GBiPairing V W T) (w : W.carrier) : V.carrier →+ T.carrier :=
  AddMonoidHom.mk' (fun v => P.pair v w) (fun a b => P.pair_add_left a b w)
def pR (P : GBiPairing V W T) (v : V.carrier) : W.carrier →+ T.carrier :=
  AddMonoidHom.mk' (fun w => P.pair v w) (fun a b => P.pair_add_right v a b)

theorem paddl (P : GBiPairing V W T) (a b : V.carrier) (w) :
    P.pair (a + b) w = P.pair a w + P.pair b w := (pL P w).map_add a b
theorem psubl (P : GBiPairing V W T) (a b : V.carrier) (w) :
    P.pair (a - b) w = P.pair a w - P.pair b w := (pL P w).map_sub a b
theorem paddr (P : GBiPairing V W T) (v) (a b : W.carrier) :
    P.pair v (a + b) = P.pair v a + P.pair v b := (pR P v).map_add a b
theorem psubr (P : GBiPairing V W T) (v) (a b : W.carrier) :
    P.pair v (a - b) = P.pair v a - P.pair v b := (pR P v).map_sub a b

theorem p1a (M : GModule R G) (m) (g1 g2) : d1 M (d0 M m) g1 g2 = M.zero := by
  simp only [d1, d0, esub, eadd, ezero, gsub, M.smulG_mul]; abel

theorem p1b (M : GModule R G) (f) (g1 g2 g3) : d2 M (d1 M f) g1 g2 g3 = M.zero := by
  simp only [d2, d1, esub, eadd, ezero, gsub, gadd, M.smulG_mul, G.mul_assoc]; abel

theorem z0inv (v : Z0 V) (g) : V.smulG g v.val = v.val := by
  have := v.property g
  simp only [d0, esub, ezero] at this
  exact sub_eq_zero.mp this

theorem coc1 (α : Z1 V) (g1 g2) : α.val (G.mul g1 g2) = V.smulG g1 (α.val g2) + α.val g1 := by
  have h := α.property g1 g2
  simp only [d1, esub, eadd, ezero] at h
  rw [← sub_eq_zero]
  have e : α.val (G.mul g1 g2) - (V.smulG g1 (α.val g2) + α.val g1)
      = -(V.smulG g1 (α.val g2) - α.val (G.mul g1 g2) + α.val g1) := by abel
  rw [e, h, neg_zero]

theorem cup0_coc (P : GBiPairing V W T) (v : Z0 V) (β : Z2 W) (g1 g2 g3) :
    d2 T (cup0Cochain P v.val β.val) g1 g2 g3 = T.zero := by
  have : d2 T (cup0Cochain P v.val β.val) g1 g2 g3 = P.pair v.val (d2 W β.val g1 g2 g3) := by
    simp only [d2, cup0Cochain, esub, eadd, psubr, paddr, P.pair_smulG, z0inv v]
  rw [this, β.property]
  exact (pR P _).map_zero

theorem cup0_wd (P : GBiPairing V W T) (v : Z0 V) (β1 β2 : Z2 W) (h : Cohom2 W β1 β2) :
    Cohom2 T ⟨_, cup0_coc P v β1⟩ ⟨_, cup0_coc P v β2⟩ := by
  obtain ⟨k, hk⟩ := h
  refine ⟨fun g => P.pair v.val (k g), fun g1 g2 => ?_⟩
  simp only [esub] at hk
  show T.sub (P.pair v.val (β1.val g1 g2)) (P.pair v.val (β2.val g1 g2)) = _
  rw [esub, ← psubr, hk]
  simp only [d1, esub, eadd, psubr, paddr, P.pair_smulG, z0inv v]

theorem cup1_coc (P : GBiPairing V W T) (α : Z1 V) (β : Z1 W) (g1 g2 g3) :
    d2 T (cup1Cochain P α.val β.val) g1 g2 g3 = T.zero := by
  simp only [d2, cup1Cochain, coc1 α, coc1 β, W.smulG_mul, esub, eadd, ezero, gadd, paddl,
    paddr, P.pair_smulG]
  abel

theorem cup1_lcob (P : GBiPairing V W T) (a : G.carrier → V.carrier) (m : V.carrier)
    (ha : ∀ g, a g = d0 V m g) (β : Z1 W) (g1 g2) :
    cup1Cochain P a β.val g1 g2 = d1 T (fun g => P.pair m (β.val g)) g1 g2 := by
  simp only [cup1Cochain, d1, ha, d0, coc1 β, esub, eadd, psubl, paddr, P.pair_smulG]
  abel

theorem cup1_rcob (P : GBiPairing V W T) (α : Z1 V) (b : G.carrier → W.carrier) (w : W.carrier)
    (hb : ∀ g, b g = d0 W w g) (g1 g2) :
    cup1Cochain P α.val b g1 g2 = d1 T (fun g => -P.pair (α.val g) (W.smulG g w)) g1 g2 := by
  simp only [cup1Cochain, d1, hb, d0, coc1 α, esub, eadd, gsub, gneg, psubr, paddl,
    P.pair_smulG, W.smulG_mul]
  abel

theorem cup1_wdl (P : GBiPairing V W T) (α1 α2 : Z1 V) (β : Z1 W) (h : Cohom1 V α1 α2) :
    Cohom2 T ⟨_, cup1_coc P α1 β⟩ ⟨_, cup1_coc P α2 β⟩ := by
  obtain ⟨m, hm⟩ := h
  refine ⟨fun g => P.pair m (β.val g), fun g1 g2 => ?_⟩
  show T.sub (P.pair (α1.val g1) (W.smulG g1 (β.val g2)))
    (P.pair (α2.val g1) (W.smulG g1 (β.val g2))) = _
  rw [esub, ← psubl]
  exact cup1_lcob P (fun g => α1.val g - α2.val g) m (fun g => (esub V _ _).symm.trans (hm g)) β g1 g2

theorem cup1_wdr (P : GBiPairing V W T) (α : Z1 V) (β1 β2 : Z1 W) (h : Cohom1 W β1 β2) :
    Cohom2 T ⟨_, cup1_coc P α β1⟩ ⟨_, cup1_coc P α β2⟩ := by
  obtain ⟨w, hw⟩ := h
  refine ⟨fun g => -P.pair (α.val g) (W.smulG g w), fun g1 g2 => ?_⟩
  show T.sub (P.pair (α.val g1) (W.smulG g1 (β1.val g2)))
    (P.pair (α.val g1) (W.smulG g1 (β2.val g2))) = _
  rw [esub, ← psubr, ← gsub]
  exact cup1_rcob P α (fun g => β1.val g - β2.val g) w (fun g => (esub W _ _).symm.trans (hw g)) g1 g2

theorem cup2_coc (P : GBiPairing V W T) (α : Z2 V) (w : Z0 W) (g1 g2 g3) :
    d2 T (cup2Cochain P α.val w.val) g1 g2 g3 = T.zero := by
  have : d2 T (cup2Cochain P α.val w.val) g1 g2 g3 = P.pair (d2 V α.val g1 g2 g3) w.val := by
    simp only [d2, cup2Cochain, esub, eadd, psubl, paddl, P.pair_smulG, z0inv w]
  rw [this, α.property]
  exact (pL P _).map_zero

theorem cup2_wd (P : GBiPairing V W T) (α1 α2 : Z2 V) (w : Z0 W) (h : Cohom2 V α1 α2) :
    Cohom2 T ⟨_, cup2_coc P α1 w⟩ ⟨_, cup2_coc P α2 w⟩ := by
  obtain ⟨k, hk⟩ := h
  refine ⟨fun g => P.pair (k g) w.val, fun g1 g2 => ?_⟩
  simp only [esub] at hk
  show T.sub (P.pair (α1.val g1 g2) (W.smulG (G.mul g1 g2) w.val))
    (P.pair (α2.val g1 g2) (W.smulG (G.mul g1 g2) w.val)) = _
  rw [z0inv w, esub, ← psubl, hk]
  simp only [d1, esub, eadd, psubl, paddl, P.pair_smulG, z0inv w]

def cup0H (P : GBiPairing V W T) (v : Z0 V) : H2 W → H2 T :=
  Quot.lift (fun β => (Quot.mk _ ⟨_, cup0_coc P v β⟩ : H2 T))
    (fun a b h => Quot.sound (cup0_wd P v a b h))

def cup2H (P : GBiPairing V W T) (q : H2 V) (w : Z0 W) : H2 T :=
  Quot.lift (fun α => (Quot.mk _ ⟨_, cup2_coc P α w⟩ : H2 T))
    (fun a b h => Quot.sound (cup2_wd P a b w h)) q

def cup1H (P : GBiPairing V W T) : H1 V → H1 W → H2 T :=
  Quot.lift (fun α => Quot.lift (fun β => (Quot.mk _ ⟨_, cup1_coc P α β⟩ : H2 T))
      (fun b1 b2 h => Quot.sound (cup1_wdr P α b1 b2 h)))
    (fun a1 a2 h => funext fun q => by
      rcases q with ⟨β⟩
      exact Quot.sound (cup1_wdl P a1 a2 β h))

theorem part5 (P : GBiPairing V W T)
    (hV : ∀ v : Z0 V, v.val = V.zero) (hW : ∀ w : Z0 W, w.val = W.zero)
    (hVW : (∀ α : Z1 V, ∃ v : V.carrier, ∀ g, α.val g = d0 V v g) ∨
       (∀ β : Z1 W, ∃ w : W.carrier, ∀ g, β.val g = d0 W w g))
    (c : H2 T) (hc : InCupSpan P c) : isZ T c := by
  induction hc with
  | zero =>
    show IsB T (zeroZ2 T)
    exact ⟨fun _ => 0, fun g1 g2 => (d1_zero T g1 g2).symm⟩
  | of_cup0 v β h =>
    show IsB T _
    refine ⟨fun _ => 0, fun g1 g2 => ?_⟩
    show P.pair v.val (β.val g1 g2) = _
    rw [d1_zero, hV v]
    exact (pL P _).map_zero
  | of_cup1 α β h =>
    show IsB T _
    rcases hVW with hA | hB
    · obtain ⟨m, hm⟩ := hA α
      exact ⟨_, fun g1 g2 => cup1_lcob P α.val m hm β g1 g2⟩
    · obtain ⟨w, hw⟩ := hB β
      exact ⟨_, fun g1 g2 => cup1_rcob P α β.val w hw g1 g2⟩
  | of_cup2 α w h =>
    show IsB T _
    refine ⟨fun _ => 0, fun g1 g2 => ?_⟩
    show P.pair (α.val g1 g2) (W.smulG (G.mul g1 g2) w.val) = _
    rw [d1_zero, hW w, gzero]
    exact (pR P _).map_zero
  | @add f g _ _ ihf ihg =>
    obtain ⟨a, ha⟩ := (ihf : IsB T f)
    obtain ⟨b, hb⟩ := (ihg : IsB T g)
    show IsB T _
    refine ⟨fun x => a x + b x, fun g1 g2 => ?_⟩
    show T.add (f.val g1 g2) (g.val g1 g2) = _
    rw [d1_add, ← ha, ← hb]; rfl
  | @smul r f _ ih =>
    obtain ⟨a, ha⟩ := (ih : IsB T f)
    show IsB T _
    refine ⟨fun x => T.smulR r (a x), fun g1 g2 => ?_⟩
    show T.smulR r (f.val g1 g2) = _
    rw [d1_smul, ← ha]

end

end OMA.Mo471563Helper

open OMA.S_mo_471563 OMA.Mo471563Helper in
theorem OMA.solution : type_of% @OMA.S_mo_471563.main := by
  refine ⟨fun R G M => ⟨p1a M, p1b M⟩, fun R G V W T P =>
    ⟨⟨cup0H P, fun v β => ⟨cup0_coc P v β, rfl⟩⟩, ⟨cup1H P, fun α β => ⟨cup1_coc P α β, rfl⟩⟩,
     ⟨cup2H P, fun α w => ⟨cup2_coc P α w, rfl⟩⟩⟩, ?_, ?_,
    fun R G V W T P hV hW hVW c hc => isZ_eq T c (part5 P hV hW hVW c hc)⟩
  · intro R G d W c
    refine allCl d W (InCupSpan (leftFreePairing R G d W)) InCupSpan.zero
      (fun f g hf hg => InCupSpan.add hf hg) (fun i β hf => ?_) c
    exact InCupSpan.of_cup0 (P := leftFreePairing R G d W)
      ⟨fun j => if j = i then R.one else R.zero, triv_z0 d _⟩ β hf
  · intro R G d V c
    refine allCl d V (InCupSpan (rightFreePairing R G d V)) InCupSpan.zero
      (fun f g hf hg => InCupSpan.add hf hg) (fun i β hf => ?_) c
    exact InCupSpan.of_cup2 (P := rightFreePairing R G d V) β
      ⟨fun j => if j = i then R.one else R.zero, triv_z0 d _⟩ hf
