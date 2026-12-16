import OMAStatements.S_mo_387233
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_387233

namespace LinearProof

variable {R A B : Type} {r : CRing R} {n m : Nat}
variable (M : RMod r A) (N : RMod r B)

lemma mapZ (f : A → B) (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) :
    f M.zero = N.zero := by
  have e := h M.zero M.zero
  rw [M.zero_add] at e
  have t := congrArg (N.add (N.neg (f M.zero))) e
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at t
  exact t.symm

lemma mapN (f : A → B) (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) (x : A) :
    f (M.neg x) = N.neg (f x) := by
  have e := h (M.neg x) x
  rw [M.add_left_neg, mapZ M N f h] at e
  rw [← N.zero_add (N.neg _), e, N.add_assoc, N.add_comm (f x), N.add_left_neg, N.add_zero]

lemma mapS (f : A → B) (h : ∀ a b, f (M.add a b) = N.add (f a) (f b))
    (v : Fin n → A) : f (finSum M v) = finSum N (fun i => f (v i)) := by
  induction n with
  | zero => exact mapZ M N f h
  | succ n ih => rw [finSum, finSum, h, ih]

lemma shuffle (a b c d : A) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc, M.add_assoc]

lemma sumAdd (u v : Fin n → A) :
    finSum M (fun i => M.add (u i) (v i)) = M.add (finSum M u) (finSum M v) := by
  induction n with
  | zero => exact (M.zero_add _).symm
  | succ n ih => rw [finSum, finSum, finSum, ih, shuffle]

lemma sumZ : finSum M (fun _ : Fin n => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih, M.zero_add]

lemma swap (f : Fin m → Fin n → A) :
    finSum M (fun i => finSum M (f i)) =
    finSum M (fun j => finSum M (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, sumZ]
  | succ m ih => simp only [finSum, sumAdd, ih]

lemma negneg (a : A) : M.neg (M.neg a) = a := by
  rw [← M.add_zero (M.neg _), ← M.add_left_neg a, ← M.add_assoc, M.add_left_neg, M.zero_add]

lemma negAdd (a b : A) : M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have e : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    rw [M.add_comm, shuffle, M.add_left_neg, M.add_left_neg, M.zero_add]
  rw [← M.add_zero (M.neg _), ← e, ← M.add_assoc, M.add_left_neg, M.zero_add]

lemma signAdd (b : Bool) (x y : A) :
    signBool M b (M.add x y) = M.add (signBool M b x) (signBool M b y) := by
  cases b
  · rfl
  · exact negAdd M x y

variable (D : DGAlg r A) {σ : Fin n → Bool}

lemma mulS (a : A) (v : Fin n → A) :
    D.mul a (finSum D.mod v) = finSum D.mod (fun i => D.mul a (v i)) :=
  mapS _ _ _ (D.left_distrib a) v

lemma Smul (v : Fin n → A) (a : A) :
    D.mul (finSum D.mod v) a = finSum D.mod (fun i => D.mul (v i) a) :=
  mapS _ _ (fun x => D.mul x a) (fun x y => D.right_distrib x y a) v

lemma mulZ (a : A) : D.mul a D.mod.zero = D.mod.zero :=
  mapZ _ _ _ (D.left_distrib a)

lemma Zmul (a : A) : D.mul D.mod.zero a = D.mod.zero :=
  mapZ _ _ (fun x => D.mul x a) (fun x y => D.right_distrib x y a)

lemma mulN (a b : A) : D.mul a (D.mod.neg b) = D.mod.neg (D.mul a b) :=
  mapN _ _ _ (D.left_distrib a) b

lemma Nmul (a b : A) : D.mul (D.mod.neg a) b = D.mod.neg (D.mul a b) :=
  mapN _ _ (fun x => D.mul x b) (fun x y => D.right_distrib x y b) a

lemma mapSign (f : A → A) (h : ∀ a b, f (M.add a b) = M.add (f a) (f b))
    (b : Bool) (x : A) : f (signBool M b x) = signBool M b (f x) := by
  cases b
  · rfl
  · exact mapN M M f h x

lemma single (v : Fin n → A) (j : Fin n) :
    finSum M (fun i => if i.val = j.val then v i else M.zero) = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [finSum, sumZ, M.add_zero]
    · rw [finSum]
      simpa [M.zero_add] using ih (fun i => v i.succ) k

lemma exchange (v : Fin n → A) (g : Fin n → Fin n → A) (w : Fin n → A) :
    finSum D.mod (fun k => D.mul (finSum D.mod (fun j => D.mul (v j) (g j k))) (w k)) =
    finSum D.mod (fun j => D.mul (v j) (finSum D.mod (fun k => D.mul (g j k) (w k)))) := by
  simp only [Smul, mulS, D.mul_assoc]
  exact swap D.mod (fun k j => D.mul (v j) (D.mul (g j k) (w k)))

variable (Ω : SuperConn D n σ)

lemma leib (a : A) (v : Fin n → A) :
    nabla D Ω (fun i => D.mul a (v i)) =
      (freeVecMod D n).add (fun i => D.mul (D.d a) (v i))
        (fun i => D.mul (D.parity a) (nabla D Ω v i)) := by
  funext i
  simp only [nabla, freeVecMod, D.d_mul, D.parity_mul, D.left_distrib, mulS,
    D.mul_assoc, D.mod.add_assoc]

lemma oddTerm (i j : Fin n) (x : A) :
    signBool D.mod (σ i) (D.mul x (D.parity (Ω.entry i j))) =
    D.mod.neg (D.mul (signBool D.mod (σ j) x) (Ω.entry i j)) := by
  rw [Ω.odd_entry]
  cases σ i <;> cases σ j <;> simp [signBool, mulN, Nmul, negneg]

lemma oddDiff (v : Fin n → A) :
    freeParity D σ (nabla D Ω v) = (freeVecMod D n).neg (nabla D Ω (freeParity D σ v)) := by
  funext i
  simp only [freeParity, nabla, freeVecMod, D.parity_add, mapS _ _ _ D.parity_add,
    D.parity_mul, D.parity_invol, D.d_parity, signAdd, mapS _ _ _ (signAdd D.mod (σ i)),
    oddTerm, mapSign _ _ D.d_add, mapSign _ _ D.parity_add, negAdd,
    mapS _ _ _ (negAdd D.mod)]
  cases σ i <;> rfl

lemma square (v : Fin n → A) (i : Fin n) :
    nabla D Ω (nabla D Ω v) i =
    finSum D.mod (fun j => D.mul (v j) (mcCurv D Ω i j)) := by
  simp only [nabla, D.d_add, D.d_sq, D.mod.zero_add, mapS _ _ _ D.d_add,
    D.d_mul, D.parity_invol, D.parity_add, D.d_parity, mapS _ _ _ D.parity_add,
    D.parity_mul, D.right_distrib, Nmul, sumAdd, mcCurv, D.left_distrib]
  rw [shuffle, ← sumAdd]
  simp only [D.mod.add_comm (D.mul _ _) (D.mod.neg _), D.mod.add_left_neg,
    sumZ, D.mod.zero_add]
  rw [exchange D v (fun j k => D.parity (Ω.entry k j)) (Ω.entry i)]

lemma deltaLeft (p : Prop) [Decidable p] (x : A) :
    D.mul (if p then D.one else D.mod.zero) x = if p then x else D.mod.zero := by
  split <;> simp only [D.one_mul, Zmul]

lemma flatIff :
    (∀ v, nabla D Ω (nabla D Ω v) = (freeVecMod D n).zero) ↔ IsFlat D Ω := by
  constructor
  · intro h i j
    have e := congrFun (h (fun k => if k.val = j.val then D.one else D.mod.zero)) i
    rw [square] at e
    simpa only [deltaLeft, single D.mod (fun k => mcCurv D Ω i k),
      freeVecMod] using e
  · intro h v
    unfold IsFlat at h
    funext i
    rw [square]
    simp only [h, mulZ, sumZ, freeVecMod]

def moduleOfFlat (h : IsFlat D Ω) : DGMod D (Fin n → A) where
  mod := freeVecMod D n
  act a v i := D.mul a (v i)
  act_one v := funext fun i => D.one_mul (v i)
  act_mul a b v := funext fun i => D.mul_assoc a b (v i)
  act_add_left a b v := funext fun i => D.right_distrib a b (v i)
  act_add_right a v w := funext fun i => D.left_distrib a (v i) (w i)
  act_smul_left s a v := funext fun i => D.smul_mul s a (v i)
  act_smul_right s a v := funext fun i => D.mul_smul s a (v i)
  parity := freeParity D σ
  parity_add v w := by
    funext i
    simp only [freeParity, freeVecMod, D.parity_add, signAdd]
  parity_smul s v := by
    funext i
    simp only [freeParity, freeVecMod, D.parity_smul, mapSign _ _ (D.mod.smul_add s)]
  parity_invol v := by
    funext i
    simp only [freeParity, mapSign _ _ D.parity_add, D.parity_invol]
    cases σ i <;> simp [signBool, negneg]
  parity_act a v := by
    funext i
    simp only [freeParity, D.parity_mul, mapSign _ _ (D.left_distrib (D.parity a))]
  diff := nabla D Ω
  diff_add v w := by
    funext i
    simp only [freeVecMod, nabla, D.d_add, D.parity_add, D.right_distrib, sumAdd]
    exact shuffle _ _ _ _ _
  diff_smul s v := by
    funext i
    simp only [freeVecMod, nabla, D.d_smul, D.parity_smul, D.smul_mul,
      D.mod.smul_add, mapS _ _ _ (D.mod.smul_add s)]
  diff_parity := oddDiff D Ω
  diff_act := leib D Ω
  diff_sq := (flatIff D Ω).mpr h

lemma deltaRight (p : Prop) [Decidable p] (x : A) :
    D.mul x (if p then D.one else D.mod.zero) = if p then x else D.mod.zero := by
  split <;> simp only [D.mul_one, mulZ]

lemma matInv (g f : Fin n → Fin n → A)
    (h : ∀ i j, finSum D.mod (fun k => D.mul (g i k) (f k j)) = kronDelta D i j)
    (v : Fin n → A) : vecMatMul D (vecMatMul D v g) f = v := by
  funext i
  unfold vecMatMul
  rw [exchange D v g (fun k => f k i)]
  simp only [h, kronDelta, deltaRight, single]

variable (g : GaugeMat D n σ)

lemma evenTerm (j i : Fin n) (x : A) :
    D.mul (signBool D.mod (σ j) x) (g.mat j i) =
      signBool D.mod (σ i) (D.mul x (D.parity (g.mat j i))) := by
  rw [g.even_mat]
  cases σ i <;> cases σ j <;> simp [signBool, mulN, Nmul, negneg]

lemma intertwine (W : SuperConn D n σ) (h : IsGaugeEquiv D g Ω W) (v : Fin n → A) :
    vecMatMul D (nabla D Ω v) g.mat = nabla D W (vecMatMul D v g.mat) := by
  funext i
  simp only [vecMatMul, nabla, D.right_distrib, sumAdd, mapS _ _ _ D.d_add,
    D.d_mul, mapS _ _ _ D.parity_add, D.parity_mul]
  rw [exchange D (fun j => D.parity (v j)) (fun j k => Ω.entry k j) (fun k => g.mat k i),
    exchange D (fun j => D.parity (v j)) (fun j k => D.parity (g.mat j k)) (W.entry i),
    D.mod.add_assoc]
  unfold IsGaugeEquiv at h
  simp only [← h, D.left_distrib, sumAdd]

def gaugeHom (W : SuperConn D n σ) (X Y : DGMod D (Fin n → A))
    (mx : X.mod = freeVecMod D n) (ax : ∀ a v i, X.act a v i = D.mul a (v i))
    (px : X.parity = freeParity D σ) (dx : X.diff = nabla D Ω)
    (my : Y.mod = freeVecMod D n) (ay : ∀ a v i, Y.act a v i = D.mul a (v i))
    (py : Y.parity = freeParity D σ) (dy : Y.diff = nabla D W)
    (h : IsGaugeEquiv D g Ω W) : DGModHom X Y where
  toFun v := vecMatMul D v g.mat
  map_add v w := by
    funext i
    simp only [mx, my, freeVecMod, vecMatMul, D.right_distrib, sumAdd]
  map_smul s v := by
    funext i
    simp only [mx, my, freeVecMod, vecMatMul, D.smul_mul, mapS _ _ _ (D.mod.smul_add s)]
  map_act a v := by
    funext i
    simp only [ay, vecMatMul, ax, D.mul_assoc, mulS]
  map_parity v := by
    funext i
    simp only [px, py, freeParity, vecMatMul, mapS _ _ _ D.parity_add, D.parity_mul,
      mapS _ _ _ (signAdd D.mod (σ i)), evenTerm]
  map_diff v := by
    rw [dx, dy]
    exact intertwine D Ω g W h v

def inverseHom {X Y : DGMod D B} (f : DGModHom X Y) (u : B → B)
    (l : ∀ v, u (f.toFun v) = v) (q : ∀ v, f.toFun (u v) = v) : DGModHom Y X := by
  have inj : ∀ {a b}, f.toFun a = f.toFun b → a = b := by
    intro a b e
    simpa only [l] using congrArg u e
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    apply inj
    simp only [q, f.map_add, f.map_smul, f.map_act, f.map_parity, f.map_diff]

lemma zeroDiff (v : Fin 2 → Int × Int) :
    nabla s2DGAlg s2ZeroConn v = (freeVecMod s2DGAlg 2).zero := by
  funext i
  have z : ∀ i j, s2ZeroConn.entry i j = s2DGAlg.mod.zero := fun _ _ => rfl
  simp only [nabla, z, mulZ, sumZ, s2DGAlg.mod.add_zero]
  rfl

lemma higherFlat : IsFlat s2DGAlg s2HigherConn := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end LinearProof

open LinearProof

theorem OMA.solution : type_of% @OMA.S_mo_387233.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R r Γ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · intro F x u
      rcases u with ⟨⟨y, v⟩, h⟩
      dsimp only [grothendieck1] at h
      subst x
      rfl
    · intros
      rfl
    · intro E u
      rcases u with ⟨x, ⟨e, h⟩⟩
      subst x
      rfl
    all_goals intros; rfl
  · intro R A r D n σ Ω
    exact ⟨leib D Ω, oddDiff D Ω, flatIff D Ω,
      fun h => ⟨moduleOfFlat D Ω h, rfl, fun _ _ _ => rfl, rfl, rfl⟩⟩
  · intro R A B r D E f n σ Ω
    have e : ∀ i j, mcCurv E (pushConn f Ω) i j = f.toFun (mcCurv D Ω i j) := by
      intro i j
      simp only [mcCurv, pushConn, f.map_add, f.map_d, mapS _ _ _ f.map_add,
        f.map_mul, f.map_parity]
    refine ⟨e, ?_, ?_⟩
    · intro h i j
      rw [e, h i j, mapZ _ _ _ f.map_add]
    · intro v i
      simp only [nabla, pushConn, f.map_add, f.map_d, mapS _ _ _ f.map_add,
        f.map_mul, f.map_parity]
  · intro R A r D n σ g Ω W X Y mx ax px dx my ay py dy h
    let f := gaugeHom D Ω g W X Y mx ax px dx my ay py dy h
    let u := fun v => vecMatMul D v g.invMat
    have l : ∀ v, u (f.toFun v) = v := matInv D _ _ g.mul_inv
    have q : ∀ v, f.toFun (u v) = v := matInv D _ _ g.inv_mul
    exact ⟨f, inverseHom D f u l q, fun _ => rfl, l, q⟩
  · refine ⟨rfl, ?_, ?_, ?_, higherFlat, ?_⟩
    · intro h
      have e := congrArg (fun p : (grothendieck1 unipotentLocalSys).Total => p.2.1) h
      exact (by decide : (1 : Int) ≠ 0) e
    · intro n Ω i j
      have e : Ω.entry i j = int2Mod.neg (Ω.entry i j) := Ω.odd_entry i j
      have a := congrArg Prod.fst e
      have b := congrArg Prod.snd e
      dsimp only [int2Mod] at a b
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro X Y mx dx my dy f h
      obtain ⟨v, hv⟩ := h
      have z := mapZ X.mod Y.mod f.toFun f.map_add
      rw [mx, my] at z
      have e := f.map_diff v
      rw [dx, dy, hv, zeroDiff, z] at e
      have t := congrArg (fun w : Fin 2 → Int × Int => (w 0).2) e
      exact (by decide : (0 : Int) ≠ 1) t
