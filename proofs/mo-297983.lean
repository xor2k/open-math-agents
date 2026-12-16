import OMAStatements.S_mo_297983
import Mathlib

open OMA.S_mo_297983

namespace HandleProof

local instance (A : AbGroupData) : Zero A.carrier := ⟨A.zero⟩
local instance (A : AbGroupData) : Add A.carrier := ⟨A.add⟩
local instance (A : AbGroupData) : Neg A.carrier := ⟨A.neg⟩

local instance ag (A : AbGroupData) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

variable (A : AbGroupData) {X Y : Type}

lemma ns (n : Nat) (a : A.carrier) : natSmul A n a = n • a := by
  induction n with
  | zero => rw [natSmul, zero_smul]; rfl
  | succ n ih => rw [natSmul, ih, succ_nsmul']; rfl

lemma zs (m : Int) (a : A.carrier) : intSmul A m a = m • a := by
  cases m with
  | ofNat n => rw [intSmul, ns]; rfl
  | negSucc n => rw [intSmul, ns, negSucc_zsmul]; rfl

variable (u : X → A.carrier)

lemma ec (m : Int) (x : X) (c : Chain X) :
    evalChain A u ((m,x) :: c) = m • u x + evalChain A u c := by
  rw [evalChain, zs]
  rfl

lemma en : evalChain A u [] = 0 := rfl

lemma ea (c d : Chain X) :
    evalChain A u (chainAdd c d) = evalChain A u c + evalChain A u d := by
  unfold chainAdd
  induction c with
  | nil => simp only [List.nil_append, en, zero_add]
  | cons p c ih =>
    obtain ⟨m,x⟩ := p
    rw [List.cons_append, ec, ec, ih, add_assoc]

lemma scale (m : Int) (c : Chain X) :
    evalChain A u (c.map fun p => (m * p.1, p.2)) = m • evalChain A u c := by
  induction c with
  | nil => simp [en]
  | cons p c ih =>
    obtain ⟨n,x⟩ := p
    simp only [List.map_cons, ec, ih, smul_add, mul_smul]

lemma subeval (c d : Chain X) :
    evalChain A u (chainSub c d) = A.add (evalChain A u c) (A.neg (evalChain A u d)) := by
  have h := scale A u (-1) d
  simp only [neg_one_mul, neg_one_smul] at h
  unfold chainSub chainNeg
  rw [ea, h]
  rfl

lemma eb (f : Y → Chain X) (c : Chain Y) :
    evalChain A u (chainBind f c) = evalChain A (fun y => evalChain A u (f y)) c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨m,x⟩ := p
    rw [chainBind, ea, scale, ih, ec]

lemma ez (h : ∀ x, u x = A.zero) (c : Chain X) : evalChain A u c = 0 := by
  change ∀ x, u x = 0 at h
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨m,x⟩ := p
    rw [ec, h, ih, smul_zero, zero_add]

variable (G : GroupData) (η : BarTuple G 1 → A.carrier)

lemma face (a b : G.carrier) :
    barCoboundary G A 1 η (pair2 a b) =
      η (single1 a) + (-(η (single1 (G.mul a b))) + η (single1 b)) := by
  have h₀ : barFace G (k := 1) 0 (pair2 a b) = single1 b := by
    funext j
    fin_cases j
    rfl
  have h₁ : barFace G (k := 1) 1 (pair2 a b) = single1 (G.mul a b) := by
    funext j
    fin_cases j
    rfl
  have h₂ : barFace G (k := 1) 2 (pair2 a b) = single1 a := by
    funext j
    fin_cases j
    rfl
  change evalChain A η [(1, barFace G 2 (pair2 a b)), (-1, barFace G 1 (pair2 a b)),
    (1, barFace G 0 (pair2 a b))] = _
  rw [h₀, h₁, h₂]
  simp only [ec, en, one_smul, neg_one_smul, add_zero]

lemma telescope (φ : X → G.carrier) (w : List (Bool × X)) (a : G.carrier) :
    evalChain A (barCoboundary G A 1 η) (fill2Aux G φ a w) =
      η (single1 a) - η (single1 (G.mul a (wordHolonomy G φ w))) +
      evalChain A (fun e => η (single1 (φ e))) (wordToChain w) := by
  induction w generalizing a with
  | nil => simp only [en, fill2Aux, wordHolonomy, wordToChain, G.mul_one, sub_self, zero_add]
  | cons p w ih =>
    obtain ⟨s,e⟩ := p
    cases s <;>
      simp only [fill2Aux, wordHolonomy, wordToChain, ec, ih, face, one_smul,
        neg_one_smul, G.mul_assoc, G.mul_left_inv, G.mul_one] <;> abel

lemma filled (φ : X → G.carrier) (w : List (Bool × X)) (hw : wordHolonomy G φ w = G.one) :
    pullback2Handle G A φ (barCoboundary G A 1 η) w =
      evalChain A (fun e => η (single1 (φ e))) (wordToChain w) := by
  unfold pullback2Handle fill2
  rw [telescope, hw, G.mul_one, sub_self, zero_add]

lemma boundary (φ : X → G.carrier) (w : List (Bool × X)) (hw : wordHolonomy G φ w = G.one) :
    ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
      (chainBind (fun e => [(1, single1 (φ e))]) (wordToChain w)) := by
  intro B v
  rw [eb, eb]
  simp only [ec, en, one_smul, add_zero]
  exact filled B G v φ w hw

def liftT : BarChainMap torusHandleComplex v4Group where
  map
    | 0, _ => []
    | 1, e => [(1, single1 (torusPhi e))]
    | 2, _ => fill2 v4Group torusPhi torusWord
    | _ + 3, c => Empty.elim c
  comm := by
    intro k c
    match k with
    | 0 =>
      intro B v
      change evalChain B v [(-1, barFace v4Group 1 (single1 (torusPhi c))),
        (1, barFace v4Group 0 (single1 (torusPhi c)))] = evalChain B v []
      have he : barFace v4Group (k := 0) 1 (single1 (torusPhi c)) =
          barFace v4Group (k := 0) 0 (single1 (torusPhi c)) := Subsingleton.elim _ _
      rw [he]
      simp only [ec, en, one_smul, neg_one_smul, add_zero, neg_add_cancel]
    | 1 => exact boundary v4Group torusPhi torusWord rfl
    | _ + 2 => exact Empty.elim c

lemma cup : IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle := by
  intro t
  unfold barCoboundary barBoundary
  simp only [barBoundaryAux, ec, en, show altSign 3 = -1 from rfl,
    show altSign 2 = 1 from rfl, show altSign 1 = -1 from rfl, show altSign 0 = 1 from rfl,
    one_smul, neg_one_smul]
  change xor ((t 0).1 && (t 1).2)
    (xor ((t 0).1 && xor (t 1).2 (t 2).2)
      (xor (xor (t 0).1 (t 1).1 && (t 2).2)
        (xor ((t 1).1 && (t 2).2) false))) = false
  cases (t 0).1 <;> cases (t 1).1 <;> cases (t 1).2 <;> cases (t 2).2 <;> rfl

lemma nontriv : ¬ IsMorseCoboundary torusHandleComplex z2AbGroup 1
    (pullbackCochain z2AbGroup liftT 2 v4CupCocycle) := by
  rintro ⟨v,h⟩
  have e := h ()
  have hn : ∀ a b : Bool, true ≠ xor (xor a false) (xor (xor b false)
      (xor (xor a false) (xor (xor b false) false))) := by decide
  exact hn (v false) (v true) e

lemma part1 :
    ∀ (M : HandleComplex) (G : GroupData) (A : AbGroupData)
      (f : BarChainMap M G) (k : Nat),
      (∀ ω : BarTuple G k → A.carrier,
        IsGroupCocycle G A k ω →
        IsMorseCocycle M A k (pullbackCochain A f k ω)) ∧
      (∀ ω : BarTuple G (k + 1) → A.carrier,
        IsGroupCoboundary G A k ω →
        IsMorseCoboundary M A k (pullbackCochain A f (k + 1) ω)) := by
  intro M G A f k
  constructor
  · intro ω h c
    have e := f.comm k c A ω
    rw [eb, eb] at e
    exact e.symm.trans (ez A (barCoboundary G A k ω) h _)
  · rintro ω ⟨η,h⟩
    refine ⟨pullbackCochain A f k η, ?_⟩
    intro c
    rw [funext h]
    have e := f.comm k c A η
    rw [eb, eb] at e
    exact e

lemma part2 :
    ∀ (M : HandleComplex) (G : GroupData) (A : AbGroupData)
      (f f' : BarChainMap M G) (_s : BarChainHomotopy f f')
      (k : Nat) (ω : BarTuple G (k + 1) → A.carrier),
      IsGroupCocycle G A (k + 1) ω →
      IsMorseCoboundary M A k
        (fun c => A.add (pullbackCochain A f' (k + 1) ω c)
                        (A.neg (pullbackCochain A f (k + 1) ω c))) := by
  intro M G A f g s k ω h
  refine ⟨fun x => evalChain A ω (s.hom k x), ?_⟩
  intro c
  have e := s.cond_succ k c A ω
  rw [subeval, ea, eb, eb] at e
  have z := ez A (barCoboundary G A (k + 1) ω) h (s.hom (k + 1) c)
  unfold barCoboundary at z
  rw [z, zero_add] at e
  exact e

lemma part3 :
    ∀ (G : GroupData) (H₁ : Type) (φ : H₁ → G.carrier) (w : List (Bool × H₁)),
      wordHolonomy G φ w = G.one →
      ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
              (chainBind (fun e => [(1, single1 (φ e))]) (wordToChain w)) ∧
      (∀ (A : AbGroupData) (η : BarTuple G 1 → A.carrier),
        pullback2Handle G A φ (barCoboundary G A 1 η) w =
          evalChain A (fun e => η (single1 (φ e))) (wordToChain w)) := by
  intro G X φ w hw
  exact ⟨boundary G φ w hw, fun A η => filled A G η φ w hw⟩

end HandleProof

theorem OMA.solution : type_of% @OMA.S_mo_297983.main :=
  ⟨HandleProof.part1, HandleProof.part2, HandleProof.part3, rfl,
   HandleProof.cup, HandleProof.liftT, fun _ => rfl, rfl, HandleProof.nontriv⟩
