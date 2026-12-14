import OMAStatements.S_mo_480928
import Mathlib

open OMA.S_mo_480928

namespace BalmerProof

variable {K L : TTCat}

lemma idealEq {I J : ThickTensorIdeal K} (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  have e : I.mem = J.mem := funext fun a => propext (h a)
  cases I
  cases J
  cases e
  rfl

lemma pointEq {P Q : PrimeIdeal K} (h : ∀ a, P.ideal.mem a ↔ Q.ideal.mem a) :
    P = Q := by
  have e : P.ideal = Q.ideal := idealEq h
  cases P
  cases Q
  cases e
  rfl

def canonical (K : TTCat) : SupportData K (PrimeIdeal K) where
  vanish a P := P.ideal.mem a
  vanish_zero P := P.ideal.mem_zero
  vanish_one P := P.proper
  vanish_shift a P := by
    refine ⟨fun h => ?_, P.ideal.mem_shift a⟩
    simpa only [K.unshift_shift] using P.ideal.mem_unshift _ h
  vanish_biproduct a b P :=
    ⟨fun h => ⟨P.ideal.mem_summand_left a b h, P.ideal.mem_summand_right a b h⟩,
      fun h => P.ideal.mem_biproduct a b h.1 h.2⟩
  vanish_tensor a b P := by
    refine ⟨P.prime a b, Or.rec (P.ideal.mem_tensor a b) ?_⟩
    rw [K.tensor_comm]
    exact P.ideal.mem_tensor b a
  vanish_cone a b c P := P.ideal.mem_cone a b c

def point {X : Type} (s : SupportData K X) (x : X) : PrimeIdeal K where
  ideal := {
    mem := fun a => s.vanish a x
    mem_zero := s.vanish_zero x
    mem_shift := fun a => (s.vanish_shift a x).mpr
    mem_unshift := fun a h => by
      apply (s.vanish_shift _ x).mp
      rwa [K.shift_unshift]
    mem_cone := fun a b c => s.vanish_cone a b c x
    mem_summand_left := fun a b h => ((s.vanish_biproduct a b x).mp h).1
    mem_summand_right := fun a b h => ((s.vanish_biproduct a b x).mp h).2
    mem_biproduct := fun a b ha hb => (s.vanish_biproduct a b x).mpr ⟨ha, hb⟩
    mem_tensor := fun a b h => (s.vanish_tensor a b x).mpr (.inl h) }
  proper := s.vanish_one x
  prime a b := (s.vanish_tensor a b x).mp

def pull (F : TTFunctor K L) : SupportData K (PrimeIdeal L) where
  vanish a P := P.ideal.mem (F.map a)
  vanish_zero P := by rw [F.map_zero]; exact P.ideal.mem_zero
  vanish_one P := by rw [F.map_one]; exact P.proper
  vanish_shift a P := by rw [F.map_shift]; exact (canonical L).vanish_shift _ P
  vanish_biproduct a b P := by
    rw [F.map_biproduct]
    exact (canonical L).vanish_biproduct _ _ P
  vanish_tensor a b P := by
    rw [F.map_tensor]
    exact (canonical L).vanish_tensor _ _ P
  vanish_cone a b c P h := P.ideal.mem_cone _ _ _ (F.map_cone a b c h)

lemma full (u : PicardElem K) (P : PrimeIdeal K) : balmerSupp K u.obj P := by
  intro h
  apply P.proper
  rw [← u.mul_inv]
  exact P.ideal.mem_tensor _ _ h

lemma step (K : TTCat) (n : Int) :
    shiftInt K (n + 1) K.one = K.shift (shiftInt K n K.one) := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact (K.shift_unshift K.one).symm
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      exact (K.shift_unshift (unshiftNat K (n+1) K.one)).symm

lemma combine (K : TTCat) (m n : Int) :
    shiftInt K (m+n) K.one = K.tensor (shiftInt K m K.one) (shiftInt K n K.one) := by
  induction m using Int.induction_on with
  | zero =>
    rw [zero_add]
    exact (K.tensor_one_left _).symm
  | succ i ih =>
    rw [show (i : Int) + 1 + n = (i + n) + 1 by omega, step, ih, step, K.tensor_shift_left]
  | pred i ih =>
    apply Function.LeftInverse.injective (show Function.LeftInverse K.unshift K.shift from
      K.unshift_shift)
    rw [← K.tensor_shift_left, ← step, ← step,
      show -(i : Int) - 1 + n + 1 = -i + n by omega,
      show -(i : Int) - 1 + 1 = -i by omega]
    exact ih

def suspension (K : TTCat) (n : Int) : PicardElem K where
  obj := shiftInt K n K.one
  inv := shiftInt K (-n) K.one
  mul_inv := by rw [← combine, add_neg_cancel]; rfl

abbrev Objects := (Bool → Bool) × (Int × Int)

def model : TTCat where
  Obj := Objects
  zero := (fun _ => false, 0)
  one := (fun _ => true, 0)
  shift := id
  unshift := id
  shift_unshift _ := rfl
  unshift_shift _ := rfl
  biproduct a b := (fun i => a.1 i || b.1 i, 0)
  tensor a b := (fun i => a.1 i && b.1 i, a.2 + b.2)
  tensor_assoc a b c := by simp only [Bool.and_assoc, add_assoc]
  tensor_comm a b := by simp only [Bool.and_comm, add_comm]
  tensor_one_left a := by simp
  tensor_shift_left _ _ := rfl
  cone a _ c := ∀ i, c.1 i = true → a.1 i = true

def atBit (i : Bool) : PrimeIdeal model where
  ideal := {
    mem := fun (a : Objects) => a.1 i = false
    mem_zero := rfl
    mem_shift := fun _ h => h
    mem_unshift := fun _ h => h
    mem_cone := by
      intro a b c h ha _
      cases hc : c.1 i with
      | false => rfl
      | true => exact (h i hc).symm.trans ha
    mem_summand_left := by simp [model]; grind
    mem_summand_right := by simp [model]
    mem_biproduct := by simp [model]; grind
    mem_tensor := by simp [model]; grind }
  proper := by change true ≠ false; decide
  prime := by simp [model] <;> grind

def axis (i : Bool) : Objects := (fun j => j != i, 0)

lemma classify (P : PrimeIdeal model) (i : Bool) (h : P.ideal.mem (axis i)) :
    P = atBit i := by
  apply pointEq
  intro a
  change P.ideal.mem a ↔ a.1 i = false
  constructor
  · intro ha
    cases hi : a.1 i with
    | false => rfl
    | true =>
      apply False.elim
      apply P.proper
      apply P.ideal.mem_cone _ _ _ _ (P.ideal.mem_biproduct _ _ ha h) P.ideal.mem_zero
      intro j _
      change (a.1 j || (j != i)) = true
      by_cases e : j = i
      · simp [e, hi]
      · simp [e]
  · intro ha
    apply P.ideal.mem_cone _ _ _ _ h P.ideal.mem_zero
    intro j hj
    change (j != i) = true
    by_cases e : j = i
    · simp [e, ha] at hj
    · simp [e]

lemma exhaustive (P : PrimeIdeal model) : P = atBit false ∨ P = atBit true := by
  have h : P.ideal.mem (model.tensor (axis false) (axis true)) := by
    apply P.ideal.mem_cone _ _ _ _ P.ideal.mem_zero P.ideal.mem_zero
    intro j
    cases j <;> decide
  exact (P.prime _ _ h).imp (classify P false) (classify P true)

def unitPair (p : Int × Int) : PicardElem model where
  obj := (fun _ => true, p)
  inv := (fun _ => true, -p)
  mul_inv := by simp [model]

lemma covers (u : PicardElem model) : ∃ p, (unitPair p).obj = u.obj := by
  refine ⟨u.obj.2, Prod.ext (funext fun i => ?_) rfl⟩
  have h := congrArg (fun a : Objects => a.1 i) u.mul_inv
  change (u.obj.1 i && u.inv.1 i) = true at h
  exact ((Bool.and_eq_true _ _).mp h).1.symm

end BalmerProof

open BalmerProof

theorem OMA.solution : type_of% @OMA.S_mo_480928.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K
    refine ⟨⟨canonical K, fun _ _ => Iff.rfl⟩, ?_⟩
    intro X s
    refine ⟨point s, fun _ _ => Iff.rfl, ?_⟩
    intro g hg
    funext x
    exact pointEq fun a => (hg a x).symm
  · intro K
    refine ⟨?_, ?_, ?_⟩
    · intro C a h P hp
      exact (P.prime a a (h P hp)).elim id id
    · intro I C
      exact ⟨fun h a ha P hp => h P hp a ha, fun h P hp a ha => h a ha P hp⟩
    · intro I h
      exact idealEq fun a => ⟨h a, fun ha P hp => hp a ha⟩
  · intro K L F
    exact ⟨point (pull F), fun _ _ => Iff.rfl⟩
  · intro K
    refine ⟨?_, full, ?_, suspension K, fun _ => rfl, combine K⟩
    · intro u v w
      exact ⟨K.tensor_assoc _ _ _, K.tensor_comm _ _, K.tensor_one_left _, u.mul_inv⟩
    · intro u a P
      constructor
      · intro h ha
        apply h
        rw [K.tensor_comm]
        exact P.ideal.mem_tensor _ _ ha
      · intro h ha
        exact (P.prime _ _ ha).elim (full u P) h
  · refine ⟨model, atBit false, atBit true, ?_, exhaustive, unitPair,
      fun _ _ => rfl, ?_, covers⟩
    · intro e
      have h : (atBit false).ideal.mem (axis false) := rfl
      rw [e] at h
      exact Bool.false_ne_true h.symm
    · intro p q h
      exact congrArg (fun a : Objects => a.2) h
