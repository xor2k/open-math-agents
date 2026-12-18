import OMAStatements.S_mo_245559
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

open OMA.S_mo_245559

namespace ObstructionProof

variable {M : Type} [AddCommGroup M] {n : ℕ}

lemma fs (f : Fin n → M) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc f]

lemma cancelRows (a : Fin (n+1) → Fin n → M)
    (h : ∀ i j : Fin n, i.val ≤ j.val → a j.succ i = -a i.castSucc j) :
    ∑ i, ∑ j, a i j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := n) (fun j => a (Fin.succ _) j)]
    rw [Finset.sum_add_distrib, ih (fun i j => a i.succ j.succ)
      (fun i j hij => h i.succ j.succ (Nat.succ_le_succ hij)), add_zero]
    simp only [h 0 _ (Nat.zero_le _), Fin.castSucc_zero, Finset.sum_neg_distrib,
      add_neg_cancel]

variable {B B' : DeltaSet} {k : ℕ}

local instance groupOf (L : LocalSystem B) : AddCommGroup L.Fiber := L.instGroup

lemma trim (x : B.simplex (k+3)) (i : Fin (k+3)) :
    leadEdge B (B.face i.castSucc x) =
      leadEdge B (B.face i (B.face (Fin.last (k+3)) x)) := by
  rw [leadEdge, ← B.face_face i (Fin.last (k+2)) (by simp; omega)]
  rfl

lemma late (x : B.simplex (k+2)) (i : Fin (k+3)) (hi : 2 ≤ i.val) :
    leadEdge B (B.face i x) = leadEdge B x := by
  induction k with
  | zero =>
    have : i = Fin.last 2 := Fin.ext (by simp; omega)
    subst i
    rfl
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j hj => ?_) i hi
    · intro
      rfl
    · rw [trim, ih _ j hj]
      rfl

lemma early (L : LocalSystem B) (x : B.simplex (k+2)) (m : L.Fiber) :
    L.transport (leadEdge B x) (L.transport (leadEdge B (B.face 0 x)) m) =
      L.transport (leadEdge B (B.face (Fin.succ 0) x)) m := by
  induction k with
  | zero => exact L.transport_cocycle x m
  | succ k ih =>
    rw [← Fin.castSucc_zero (n := k+3), trim]
    have e : (0 : Fin (k+3)).succ = (0 : Fin (k+2)).succ.castSucc := rfl
    rw [e, trim]
    exact ih _

def signed (i : ℕ) : M →+ M :=
  AddMonoidHom.mk' (altSign i) (by
    intro x y
    unfold altSign
    split
    · rfl
    · exact neg_add _ _)

def tr (L : LocalSystem B) (x : B.simplex (k+1)) (i : Fin (k+2)) :
    L.Fiber →+ L.Fiber :=
  if i.val = 0 then AddMonoidHom.mk' _ (L.transport_add (leadEdge B x))
  else AddMonoidHom.id _

def term (L : LocalSystem B) (x : B.simplex (k+1)) (i : Fin (k+2)) :
    L.Fiber →+ L.Fiber := (signed i.val).comp (tr L x i)

lemma expansion (L : LocalSystem B) (x : B.simplex (k+1)) (m : Fin (k+2) → L.Fiber) :
    faceBoundarySum L x m = ∑ i, term L x i (m i) := by
  rw [Fin.sum_univ_succ]
  unfold faceBoundarySum
  rw [fs]
  rfl

lemma swapTr (L : LocalSystem B) (x : B.simplex (k+2)) (i j : Fin (k+2))
    (h : i.val ≤ j.val) (m : L.Fiber) :
    tr L x j.succ (tr L (B.face j.succ x) i m) =
      tr L x i.castSucc (tr L (B.face i.castSucc x) j m) := by
  by_cases hi : i.val = 0
  · have ei : i = 0 := Fin.ext hi
    subst i
    by_cases hj : j.val = 0
    · have ej : j = 0 := Fin.ext hj
      subst j
      exact (early L x m).symm
    · simp [tr, hj, late x j.succ (by simp; omega)]
  · have hj : j.val ≠ 0 := by omega
    simp [tr, hi, hj]

lemma switchSign (i j : ℕ) (m : M) :
    altSign (j+1) (altSign i m) = -altSign i (altSign j m) := by
  unfold altSign
  split_ifs <;> first | omega | simp

lemma square (B : DeltaSet) (L : LocalSystem B) (k : ℕ)
    (c : B.simplex k → L.Fiber) (x : B.simplex (k+2)) :
    coboundary L (coboundary L c) x = 0 := by
  simp only [coboundary, expansion, map_sum]
  apply cancelRows
  intro i j h
  simp only [term, AddMonoidHom.comp_apply, B.face_face i j h]
  have comm (f : L.Fiber →+ L.Fiber) (u : ℕ) (m : L.Fiber) :
      f (signed u m) = signed u (f m) := by
    change f (altSign u m) = altSign u (f m)
    unfold altSign
    split
    · rfl
    · exact map_neg f m
  rw [comm, comm (tr L x i.castSucc), swapTr L x i j h]
  exact switchSign i.val j.val _

lemma diff (L : LocalSystem B) (x : B.simplex (k+1)) (a b : Fin (k+2) → L.Fiber) :
    faceBoundarySum L x (fun i => a i - b i) =
      faceBoundarySum L x a - faceBoundarySum L x b := by
  simp only [expansion, map_sub, Finset.sum_sub_distrib]

lemma independent {L : LocalSystem B} (E : TwistedFibration B L k) (s : SectionQ E) :
    Quotient.mk (cohomSetoid L k) (obstructionCocycle E s (square B L k)) =
      primaryObstruction E := by
  symm
  apply Quotient.sound
  refine ⟨s.sec, fun x => ?_⟩
  exact sub_sub_cancel _ _

lemma extension {L : LocalSystem B} (E : TwistedFibration B L k) :
    Nonempty (SectionQ1 E) ↔ primaryObstruction E = zeroCohomology L k := by
  constructor
  · rintro ⟨s⟩
    apply Quotient.sound
    refine ⟨s.sec, fun x => ?_⟩
    change E.twist.val x - 0 = coboundary L s.sec x
    rw [sub_zero, ← (s.lift x).filling, show (s.lift x).faces = _ from funext (s.lift_face x)]
    rfl
  · intro h
    obtain ⟨d,hd⟩ := Quotient.exact h
    refine ⟨⟨d, fun x => ⟨fun i => d (B.face i x), ?_⟩, fun _ _ => rfl⟩⟩
    have e : E.twist.val x - 0 = coboundary L d x := hd x
    rw [sub_zero] at e
    exact e.symm

lemma fill {L : LocalSystem B} (E : TwistedFibration B L k) (x : B.simplex (k+1)) :
    Nonempty (TotalSimplexQ1 E x) := by
  refine ⟨⟨fun i => if i.val = 1 then -E.twist.val x else 0, ?_⟩⟩
  rw [expansion, Finset.sum_eq_single (Fin.succ 0)]
  · change -(-E.twist.val x) = _
    exact neg_neg _
  · intro i _ hi
    have e : i.val ≠ 1 := fun h => hi (Fin.ext h)
    rw [if_neg e, map_zero]
  · simp

lemma pullSum (g : DeltaMap B' B) (L : LocalSystem B) (x : B'.simplex (k+1))
    (m : Fin (k+2) → L.Fiber) :
    faceBoundarySum (pullbackLocalSystem g L) x m = faceBoundarySum L (g.map x) m := by
  have edge : ∀ {n : ℕ} (y : B'.simplex (n+1)),
      g.map (leadEdge B' y) = leadEdge B (g.map y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      simp only [leadEdge, ih, g.map_face]
  simp only [faceBoundarySum, pullbackLocalSystem, edge]
  rfl

lemma pushSum {P Q : LocalSystem B} (f : LocalSystemHom P Q)
    (x : B.simplex (k+1)) (m : Fin (k+2) → P.Fiber) :
    faceBoundarySum Q x (fun i => f.toFun (m i)) = f.toFun (faceBoundarySum P x m) := by
  let F : P.Fiber →+ Q.Fiber := AddMonoidHom.mk' f.toFun f.map_add
  change faceBoundarySum Q x (fun i => F (m i)) = F (faceBoundarySum P x m)
  have he (e : B.simplex 1) (u : P.Fiber) :
      F (P.transport e u) = Q.transport e (F u) := f.equivariant e u
  have hs (i : ℕ) (u : P.Fiber) : F (altSign i u) = altSign i (F u) := by
    unfold altSign
    split
    · rfl
    · exact map_neg F _
  simp only [faceBoundarySum, fs, map_add, he, map_sum, hs]

variable {L' : LocalSystem B'} {L : LocalSystem B} {g : DeltaMap B' B}
    {E' : TwistedFibration B' L' k} {E : TwistedFibration B L k}

lemma natural (f : FiberPreservingMap E' E g) :
    pullbackCohom g L (primaryObstruction E) =
      pushforwardCohom f.fiberHom (primaryObstruction E') := by
  apply Quotient.sound
  refine ⟨fun a => f.mapQ a 0, fun x => ?_⟩
  obtain ⟨y⟩ := fill E' x
  have a := (pullSum g L x (f.mapQ1 x y).faces).trans (f.mapQ1 x y).filling
  have b := (pushSum f.fiberHom x y.faces).trans (congrArg f.fiberHom.toFun y.filling)
  have d := diff (pullbackLocalSystem g L) x (f.mapQ1 x y).faces
    (fun i => f.fiberHom.toFun (y.faces i))
  rw [a, b] at d
  refine d.symm.trans (congrArg (faceBoundarySum (pullbackLocalSystem g L) x) ?_)
  funext i
  change (f.mapQ1 x y).faces i - (show L.Fiber from f.fiberHom.toFun (y.faces i)) =
    f.mapQ (B'.face i x) 0
  rw [f.face_comm]
  have e : f.mapQ (B'.face i x) (y.faces i) - f.mapQ (B'.face i x) 0 =
      f.fiberHom.toFun (y.faces i) := f.fiber_equivariant _ _
  rw [← e, sub_sub_cancel]

lemma kills (f : FiberPreservingMap E' E g) (h : Nonempty (SectionQ1 E')) :
    pullbackCohom g L (primaryObstruction E) = zeroCohomology (pullbackLocalSystem g L) k := by
  rw [natural f, (extension E').mp h]
  let F : L'.Fiber →+ (pullbackLocalSystem g L).Fiber :=
    AddMonoidHom.mk' f.fiberHom.toFun f.fiberHom.map_add
  apply congrArg (Quotient.mk (cohomSetoid (pullbackLocalSystem g L) k))
  have ext (u v : LocalCocycle (pullbackLocalSystem g L) (k+1)) (h : u.val = v.val) : u = v := by
    cases u; cases v; congr
  apply ext
  funext i
  exact map_zero F

end ObstructionProof

open ObstructionProof

theorem OMA.solution : type_of% @OMA.S_mo_245559.main := by
  refine ⟨square, ?_, fun _ _ _ E => extension E,
    fun _ _ _ _ _ _ _ _ f => natural f, fun _ _ _ _ _ _ f => natural f,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ f => kills f, ?_⟩
  · intro B L q E hsq s₀ s₁
    refine ⟨?_, independent E s₀, independent E (zeroSection E)⟩
    intro x
    letI := L.instGroup
    change (E.twist.val x - coboundary L s₁.sec x) -
      (E.twist.val x - coboundary L s₀.sec x) = _
    rw [show (E.twist.val x - coboundary L s₁.sec x) -
      (E.twist.val x - coboundary L s₀.sec x) =
      coboundary L s₀.sec x - coboundary L s₁.sec x by abel]
    exact (diff L x (fun i => s₀.sec (B.face i x)) (fun i => s₁.sec (B.face i x))).symm
  · intro B L' L q E' E f h
    exact (extension E).mpr (kills f h)
