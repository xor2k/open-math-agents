import OMAStatements.S_mo_438198

open OMA.S_mo_438198

namespace Filtration

variable {R A : Type} (D : CommRingData A)

lemma az (a : A) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

lemma cancel (a b : A) : D.add (D.add a (D.neg b)) b = a := by
  rw [D.add_assoc, D.add_comm (D.neg b), D.add_neg, az]

lemma shuffle (a b c d : A) :
    D.add (D.add a b) (D.add c d) = D.add (D.add a c) (D.add b d) := by
  rw [D.add_assoc, ← D.add_assoc b, D.add_comm b c, D.add_assoc c, D.add_assoc]

lemma mz (a : A) : D.mul a D.zero = D.zero := by
  have h := D.left_distrib a D.zero D.zero
  rw [D.zero_add] at h
  have e := congrArg (fun x => D.add x (D.neg (D.mul a D.zero))) h
  rw [D.add_neg, D.add_assoc, D.add_neg, az] at e
  exact e.symm

lemma rd (a b c : A) :
    D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.left_distrib, D.mul_comm c a, D.mul_comm c b]

lemma smOne (x : A) : rNsmul D 1 x = x := D.zero_add x

lemma smAdd (m : Nat) (x y : A) :
    rNsmul D m (D.add x y) = D.add (rNsmul D m x) (rNsmul D m y) := by
  induction m with
  | zero => exact (D.zero_add _).symm
  | succ m ih => rw [rNsmul, ih, shuffle, rNsmul, rNsmul]

lemma smSum (m n : Nat) (x : A) :
    rNsmul D (m+n) x = D.add (rNsmul D m x) (rNsmul D n x) := by
  induction n with
  | zero => exact (az D _).symm
  | succ n ih => rw [Nat.add_succ, rNsmul, ih, D.add_assoc, rNsmul]

lemma smComp (m n : Nat) (x : A) :
    rNsmul D (m*n) x = rNsmul D m (rNsmul D n x) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, smSum, ih, rNsmul]

lemma smRight (m : Nat) (x y : A) :
    rNsmul D m (D.mul x y) = D.mul x (rNsmul D m y) := by
  induction m with
  | zero => exact (mz D x).symm
  | succ m ih => rw [rNsmul, ih, rNsmul, D.left_distrib]

lemma smProd (m n : Nat) (x y : A) :
    rNsmul D (m*n) (D.mul x y) = D.mul (rNsmul D m x) (rNsmul D n y) := by
  rw [smComp, smRight, D.mul_comm x, smRight, D.mul_comm]

lemma torsion {p : Nat} (h : PTorsionFree D p) (k : Nat) (a : A)
    (e : rNsmul D (p^k) a = D.zero) : a = D.zero := by
  induction k with
  | zero => rwa [Nat.pow_zero, smOne] at e
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, smComp] at e
    exact ih (h _ e)

variable {D} {I : A → Prop} {k l : Nat} {x y : A}

lemma scale (h : IdealPow D I k x) (a : A) : IdealPow D I k (D.mul x a) := by
  induction h with
  | zero_pow => exact .zero_pow _
  | zero_mem => rw [D.mul_comm, mz]; exact .zero_mem _
  | add_mem _ _ u v => rw [rd]; exact .add_mem u v
  | mul_step ha _ ih => rw [D.mul_assoc]; exact .mul_step ha ih

lemma times (h : IdealPow D I k x) (g : IdealPow D I l y) :
    IdealPow D I (l+k) (D.mul x y) := by
  induction h with
  | zero_pow => rw [D.mul_comm]; exact scale g _
  | zero_mem => rw [D.mul_comm, mz]; exact .zero_mem _
  | add_mem _ _ u v => rw [rd]; exact .add_mem u v
  | mul_step ha _ ih => rw [D.mul_assoc]; exact .mul_step ha ih

variable {B : CommRingData R} {s : RingHomData B D} {n : Nat} {X : Fin n → A}

lemma baseMul (h : HomogGen B D s X k x) (a : R) :
    HomogGen B D s X k (D.mul x (s.toFun a)) := by
  induction h with
  | deg_zero b => rw [← s.map_mul]; exact .deg_zero _
  | zero_mem => rw [D.mul_comm, mz]; exact .zero_mem _
  | add_mem _ _ u v => rw [rd]; exact .add_mem u v
  | mul_var j _ ih => rw [D.mul_assoc]; exact .mul_var j ih

lemma product (h : HomogGen B D s X k x) (g : HomogGen B D s X l y) :
    HomogGen B D s X (l+k) (D.mul x y) := by
  induction h with
  | deg_zero a => rw [D.mul_comm]; exact baseMul g _
  | zero_mem => rw [D.mul_comm, mz]; exact .zero_mem _
  | add_mem _ _ u v => rw [rd]; exact .add_mem u v
  | mul_var j _ ih => rw [D.mul_assoc]; exact .mul_var j ih

lemma inside (hx : ∀ j, I (X j)) (h : HomogGen B D s X k x) :
    IdealPow D I k x := by
  induction h with
  | deg_zero => exact .zero_pow _
  | zero_mem => exact .zero_mem _
  | add_mem _ _ u v => exact .add_mem u v
  | mul_var j _ ih => exact .mul_step (hx j) ih

lemma sub (h : HomogGen B D s X k x) : SubalgGen B D s X x := by
  induction h with
  | deg_zero => exact .of_base _
  | zero_mem => rw [← s.map_zero]; exact .of_base _
  | add_mem _ _ u v => exact .add_mem u v
  | mul_var j _ ih => exact .mul_mem (.of_var j) ih

lemma subSm (h : SubalgGen B D s X x) (m : Nat) :
    SubalgGen B D s X (rNsmul D m x) := by
  induction m with
  | zero => exact sub (HomogGen.zero_mem 0)
  | succ m ih => exact .add_mem ih h

lemma idealSm (h : IdealPow D I k x) (m : Nat) : IdealPow D I k (rNsmul D m x) := by
  induction m with
  | zero => exact .zero_mem _
  | succ m ih => exact .add_mem ih h

lemma tri (r : Nat) :
    (r+1) * (r+1-1) / 2 = r * (r-1) / 2 + r := by
  cases r with
  | zero => rfl
  | succ t =>
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_comm (t+1+1),
      Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc, ← Nat.mul_two,
      Nat.add_mul_div_right _ _ (by decide)]

lemma filtration (B : CommRingData R) (D : CommRingData A)
    (θ : RingHomData D B) (s : RingHomData B D)
    {n : Nat} (X : Fin n → A) (p c : Nat)
    (hs : ∀ a, θ.toFun (s.toFun a) = a)
    (hx : ∀ j, θ.toFun (X j) = B.zero)
    (first : ∀ x, θ.toFun x = B.zero →
      ∃ m y, HomogGen B D s X 1 m ∧
        IdealPow D (fun a => θ.toFun a = B.zero) 2 y ∧
        rNsmul D (p^c) x = D.add m y) :
    (∀ k x, IdealPow D (fun a => θ.toFun a = B.zero) k x →
      ∃ m y, HomogGen B D s X k m ∧
        IdealPow D (fun a => θ.toFun a = B.zero) (k+1) y ∧
        rNsmul D (p^(k*c)) x = D.add m y) ∧
    (∀ (r : Nat) (z : A), 1 ≤ r →
      ∃ w y, SubalgGen B D s X w ∧
        IdealPow D (fun a => θ.toFun a = B.zero) r y ∧
        rNsmul D (p^(c*(r*(r-1)/2))) z = D.add w y) := by
  let J := fun a => θ.toFun a = B.zero
  have graded : ∀ k x, IdealPow D J k x →
      ∃ m y, HomogGen B D s X k m ∧ IdealPow D J (k+1) y ∧
        rNsmul D (p^(k*c)) x = D.add m y := by
    intro k x h
    induction h with
    | zero_pow x =>
      let a := s.toFun (θ.toFun x)
      have e : J (D.add x (D.neg a)) := by
        unfold J
        rw [θ.map_add, ← hs (θ.toFun x), ← θ.map_add, D.add_neg, θ.map_zero]
      have g := IdealPow.mul_step e (IdealPow.zero_pow (R := D) D.one)
      rw [D.mul_comm, D.one_mul] at g
      refine ⟨a, _, .deg_zero _, g, ?_⟩
      rw [Nat.zero_mul, Nat.pow_zero, smOne, D.add_comm, cancel]
    | zero_mem k =>
      refine ⟨_, _, .zero_mem _, .zero_mem _, ?_⟩
      rw [D.zero_add]
      generalize p^(k*c) = t
      induction t with
      | zero => rfl
      | succ t ih => rw [rNsmul, ih, D.zero_add]
    | add_mem _ _ u v =>
      obtain ⟨a,b,ha,hb,e⟩ := u
      obtain ⟨d,f,hd,hf,g⟩ := v
      exact ⟨_, _, .add_mem ha hd, .add_mem hb hf, by rw [smAdd, e, g, shuffle]⟩
    | @mul_step k a b ha hb ih =>
      obtain ⟨u,v,hu,hv,e⟩ := first a ha
      obtain ⟨w,t,hw,ht,g⟩ := ih
      have hU : IdealPow D J 1 u := inside (I := J) hx hu
      have err := times hv (idealSm hb (p^(k*c)))
      refine ⟨_, _, product hu hw,
        .add_mem (times hU ht) err, ?_⟩
      rw [Nat.succ_mul, Nat.add_comm, Nat.pow_add, smProd, e, rd,
        g, D.left_distrib, D.add_assoc]
  refine ⟨graded, ?_⟩
  intro r z
  suffices ∃ w y, SubalgGen B D s X w ∧ IdealPow D J r y ∧
      rNsmul D (p^(c*(r*(r-1)/2))) z = D.add w y from fun _ => this
  induction r with
  | zero =>
    exact ⟨_, _, sub (HomogGen.zero_mem 0), .zero_pow _, (D.zero_add _).symm⟩
  | succ r ih =>
    obtain ⟨w,y,hw,hy,e⟩ := ih
    obtain ⟨m,t,hm,ht,g⟩ := graded r y hy
    refine ⟨_, _, .add_mem (subSm hw (p^(r*c))) (sub hm), ht, ?_⟩
    rw [tri, Nat.mul_add, Nat.mul_comm c r, Nat.add_comm, Nat.pow_add,
      smComp, e, smAdd, g, D.add_assoc]

lemma injective (B : CommRingData R) (D : CommRingData A)
    (p n r : Nat) (I : A → Prop) (φ : TruncPoly R n r → A)
    (hf : PTorsionFree B p)
    (ha : ∀ P Q, φ (polyAdd B P Q) = D.add (φ P) (φ Q))
    (hn : ∀ P, φ (polyNeg B P) = D.neg (φ P))
    (hi : ∀ P, (∃ k, IdealPow D I r (rNsmul D (p^k) (φ P))) →
      ∃ k, polyNsmul B (p^k) P = polyZero B n r)
    (P Q : TruncPoly R n r)
    (h : IdealPow D I r (D.add (φ P) (D.neg (φ Q)))) : P = Q := by
  obtain ⟨k,e⟩ := hi (polyAdd B P (polyNeg B Q))
    ⟨0, by rw [Nat.pow_zero, smOne, ha, hn]; exact h⟩
  funext i
  have g : B.add (P i) (B.neg (Q i)) = B.zero :=
    torsion B hf k _ (congrFun e i)
  rw [← cancel B (P i) (Q i), g, B.zero_add]

end Filtration

theorem OMA.solution : type_of% @OMA.S_mo_438198.main := by
  refine ⟨@Filtration.injective, @Filtration.filtration, ?_, ?_⟩
  · intro R A B D θ s n r X p c φ hr hf hs hx first ha hn hi
    exact ⟨Filtration.injective B D p n r _ φ hf ha hn hi,
      fun z => (Filtration.filtration B D θ s X p c hs hx first).2 r z hr⟩
  · refine ⟨fun h => Bool.noConfusion (h true rfl), ?_, false, true, rfl, by decide⟩
    intro x
    exact ⟨1, by cases x <;> rfl⟩
