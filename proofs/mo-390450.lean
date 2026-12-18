import OMAStatements.S_mo_390450

open OMA.S_mo_390450

namespace EH

variable {X : Grpd}

private lemma chain {a b c d e f : X.Obj}
    {u : X.Hom a d} {v : X.Hom b e} {w : X.Hom c f}
    {p : X.Hom a b} {q : X.Hom d e} {r : X.Hom b c} {s : X.Hom e f}
    (h : X.comp v p = X.comp q u) (k : X.comp w r = X.comp s v) :
    X.comp w (X.comp r p) = X.comp (X.comp s q) u := by
  rw [← X.comp_assoc, k, X.comp_assoc, h, ← X.comp_assoc]

private lemma reverseSq {a b c d : X.Obj}
    {u : X.Hom a c} {v : X.Hom b d} {p : X.Hom a b} {q : X.Hom c d}
    (h : X.comp v p = X.comp q u) :
    X.comp u (X.inv p) = X.comp (X.inv q) v := by
  have k := congrArg (fun t => X.comp (X.inv q) (X.comp t (X.inv p))) h
  simp only [X.comp_assoc, X.comp_inv, X.comp_id] at k
  rw [← X.comp_assoc, X.inv_comp, X.id_comp] at k
  exact k.symm

private lemma pair (A : A2GrpdAlg X) {a b c d e f g i : X.Obj}
    {u : X.Hom a c} {v : X.Hom b d} {p : X.Hom a b} {q : X.Hom c d}
    {w : X.Hom e g} {t : X.Hom f i} {r : X.Hom e f} {s : X.Hom g i}
    (h : X.comp v p = X.comp q u) (k : X.comp t r = X.comp s w) :
    X.comp (A.onHom v t) (A.onHom p r) = X.comp (A.onHom q s) (A.onHom u w) := by
  rw [← A.map_comp, ← A.map_comp, h, k]

private def bridge {a b : X.Obj} (h : a = b) : X.Hom a b :=
  h ▸ X.id a

private lemma transport {a b c d : X.Obj} (p : a = b) (q : c = d)
    {u : X.Hom a c} {v : X.Hom b d}
    (h : (q ▸ (p ▸ u) : X.Hom b d) = v) :
    X.comp v (bridge p) = X.comp (bridge q) u := by
  cases p
  cases q
  change u = v at h
  subst v
  exact (X.comp_id u).trans (X.id_comp u).symm

private def left (A : A2GrpdAlg X) {e : X.Obj} (h : e = A.e) (x : X.Obj) :
    X.Hom (A.onObj e x) x := by
  cases h
  exact A.lUnit x

private def right (A : A2GrpdAlg X) {e : X.Obj} (h : e = A.e) (x : X.Obj) :
    X.Hom (A.onObj x e) x := by
  cases h
  exact A.rUnit x

private lemma leftNat (A : A2GrpdAlg X) {e : X.Obj} (h : e = A.e)
    {x y : X.Obj} (f : X.Hom x y) :
    X.comp f (left A h x) = X.comp (left A h y) (A.onHom (X.id e) f) := by
  cases h
  exact A.lUnit_nat f

private lemma rightNat (A : A2GrpdAlg X) {e : X.Obj} (h : e = A.e)
    {x y : X.Obj} (f : X.Hom x y) :
    X.comp f (right A h x) = X.comp (right A h y) (A.onHom f (X.id e)) := by
  cases h
  exact A.rUnit_nat f

variable (T : A2TensorA2Alg X)

private lemma swap {a a' b b' c c' d d' : X.Obj}
    (u : X.Hom a a') (v : X.Hom b b') (w : X.Hom c c') (t : X.Hom d d') :
    X.comp (T.alg2.onHom (T.alg1.onHom u w) (T.alg1.onHom v t))
      (bridge (T.interchange_obj a b c d)) =
    X.comp (bridge (T.interchange_obj a' b' c' d'))
      (T.alg1.onHom (T.alg2.onHom u v) (T.alg2.onHom w t)) :=
  transport (T.interchange_obj a b c d) (T.interchange_obj a' b' c' d')
    (T.interchange_hom u v w t)

private def phi (x y : X.Obj) : X.Hom (T.alg1.onObj x y) (T.alg2.onObj x y) :=
  X.comp (T.alg2.onHom (right T.alg1 T.unit_eq.symm x) (left T.alg1 T.unit_eq.symm y))
    (X.comp (bridge (T.interchange_obj x T.alg2.e T.alg2.e y))
      (T.alg1.onHom (X.inv (T.alg2.rUnit x)) (X.inv (T.alg2.lUnit y))))

private lemma phiNat {x x' y y' : X.Obj} (u : X.Hom x x') (v : X.Hom y y') :
    X.comp (T.alg2.onHom u v) (phi T x y) = X.comp (phi T x' y') (T.alg1.onHom u v) :=
  chain (chain (pair T.alg1 (reverseSq (T.alg2.rUnit_nat u)) (reverseSq (T.alg2.lUnit_nat v)))
    (swap T u (X.id T.alg2.e) (X.id T.alg2.e) v))
    (pair T.alg2 (rightNat T.alg1 T.unit_eq.symm u) (leftNat T.alg1 T.unit_eq.symm v))

private def psi (x y : X.Obj) : X.Hom (T.alg1.onObj x y) (T.alg2.onObj y x) :=
  X.comp (T.alg2.onHom (left T.alg1 T.unit_eq.symm y) (right T.alg1 T.unit_eq.symm x))
    (X.comp (bridge (T.interchange_obj T.alg2.e x y T.alg2.e))
      (T.alg1.onHom (X.inv (T.alg2.lUnit x)) (X.inv (T.alg2.rUnit y))))

private lemma psiNat {x x' y y' : X.Obj} (u : X.Hom x x') (v : X.Hom y y') :
    X.comp (T.alg2.onHom v u) (psi T x y) = X.comp (psi T x' y') (T.alg1.onHom u v) :=
  chain (chain (pair T.alg1 (reverseSq (T.alg2.lUnit_nat u)) (reverseSq (T.alg2.rUnit_nat v)))
    (swap T (X.id T.alg2.e) u v (X.id T.alg2.e)))
    (pair T.alg2 (leftNat T.alg1 T.unit_eq.symm v) (rightNat T.alg1 T.unit_eq.symm u))

private def assoc (x y z : X.Obj) :
    X.Hom (T.alg1.onObj (T.alg1.onObj x y) z) (T.alg1.onObj x (T.alg1.onObj y z)) :=
  X.comp (X.inv (phi T x (T.alg1.onObj y z)))
    (X.comp (T.alg2.onHom (right T.alg1 T.unit_eq.symm x) (X.id (T.alg1.onObj y z)))
      (X.comp (bridge (T.interchange_obj x y T.alg2.e z))
        (T.alg1.onHom (phi T x y) (X.inv (T.alg2.lUnit z)))))

private def lift : OGrpdAlg X where
  toA2GrpdAlg := T.alg1
  assoc := assoc T
  assoc_nat := fun u v w =>
    chain (chain (chain (pair T.alg1 (phiNat T u v) (reverseSq (T.alg2.lUnit_nat w)))
      (swap T u v (X.id T.alg2.e) w))
      (pair T.alg2 (rightNat T.alg1 T.unit_eq.symm u)
        ((X.comp_id (T.alg1.onHom v w)).trans (X.id_comp _).symm)))
      (reverseSq (phiNat T u (T.alg1.onHom v w)))
  comm := fun x y => X.comp (X.inv (phi T y x)) (psi T x y)
  comm_nat := fun u v => chain (psiNat T u v) (reverseSq (phiNat T v u))

variable (G : GroupData)

private lemma cancel {x a b : G.Carrier} (h : G.mul x a = G.mul x b) : a = b := by
  have k := congrArg (G.mul (G.inv x)) h
  simp only [← G.mul_assoc, G.inv_mul, G.one_mul] at k
  exact k

private lemma hit (f : G.Carrier → G.Carrier) (r : G.Carrier)
    (h : ∀ a, G.mul a r = G.mul r (f a)) (x : G.Carrier) :
    ∃ a, f a = x := by
  refine ⟨G.mul (G.mul r x) (G.inv r), cancel G (x := r) ?_⟩
  rw [← h, G.mul_assoc (G.mul r x), G.inv_mul, G.mul_one]

variable (A : A2GrpdAlg (deloopGrpd G))

private def op (a b : G.Carrier) : G.Carrier := @A.onHom () () () () a b

private lemma splitOp (a b : G.Carrier) :
    op G A a b = G.mul (op G A a G.one) (op G A G.one b) := by
  have h := @A.map_comp () () () () () () a G.one G.one b
  change op G A (G.mul a G.one) (G.mul G.one b) = _ at h
  rw [G.mul_one, G.one_mul] at h
  exact h

include A in
private lemma abelian (x y : G.Carrier) : G.mul x y = G.mul y x := by
  obtain ⟨a, ha⟩ := hit G (fun a => op G A a G.one) (A.rUnit ()) (@A.rUnit_nat () ()) x
  obtain ⟨b, hb⟩ := hit G (op G A G.one) (A.lUnit ()) (@A.lUnit_nat () ()) y
  have h := @A.map_comp () () () () () () G.one a b G.one
  change op G A (G.mul G.one a) (G.mul b G.one) =
    G.mul (op G A G.one b) (op G A a G.one) at h
  change op G A a G.one = x at ha
  rw [G.one_mul, G.mul_one, splitOp, ha, hb] at h
  exact h

private lemma op_eq (a b : G.Carrier) : op G A a b = G.mul a b := by
  have hr : op G A a G.one = a :=
    cancel G ((@A.rUnit_nat () () a).symm.trans (abelian G A a (A.rUnit ())))
  have hl : op G A G.one b = b :=
    cancel G ((@A.lUnit_nat () () b).symm.trans (abelian G A b (A.lUnit ())))
  rw [splitOp, hr, hl]

private lemma trivialUnit (x : G.Carrier) (h : x = op G A x x) : x = G.one := by
  rw [op_eq] at h
  exact cancel G (x := x) (h.symm.trans (G.mul_one x).symm)

variable (B : A2TensorA2Alg (deloopGrpd G))

private lemma units :
    B.alg1.lUnit () = G.one ∧ B.alg1.rUnit () = G.one ∧
    B.alg2.lUnit () = G.one ∧ B.alg2.rUnit () = G.one :=
  ⟨trivialUnit G B.alg2 _ (B.lUnit1_interchange () ()),
   trivialUnit G B.alg2 _ (B.rUnit1_interchange () ()),
   trivialUnit G B.alg1 _ (B.lUnit2_interchange () ()),
   trivialUnit G B.alg1 _ (B.rUnit2_interchange () ())⟩

private lemma coherence :
    (lift B).assoc () () () = G.one ∧ (lift B).comm () () = G.one := by
  obtain ⟨l₁, r₁, l₂, r₂⟩ := units G B
  have inv : G.inv G.one = G.one :=
    (G.mul_one (G.inv G.one)).symm.trans (G.inv_mul G.one)
  have p : phi B () () = G.one := by
    change G.mul (op G B.alg2 (B.alg1.rUnit ()) (B.alg1.lUnit ()))
      (G.mul G.one (op G B.alg1 (G.inv (B.alg2.rUnit ())) (G.inv (B.alg2.lUnit ())))) = _
    simp only [l₁, r₁, l₂, r₂, inv, op_eq, G.one_mul]
  have q : psi B () () = G.one := by
    change G.mul (op G B.alg2 (B.alg1.lUnit ()) (B.alg1.rUnit ()))
      (G.mul G.one (op G B.alg1 (G.inv (B.alg2.lUnit ())) (G.inv (B.alg2.rUnit ())))) = _
    simp only [l₁, r₁, l₂, r₂, inv, op_eq, G.one_mul]
  constructor
  · change G.mul (G.inv (phi B () ()))
      (G.mul (op G B.alg2 (B.alg1.rUnit ()) G.one)
        (G.mul G.one (op G B.alg1 (phi B () ()) (G.inv (B.alg2.lUnit ()))))) = _
    simp only [p, r₁, l₂, inv, op_eq, G.one_mul]
  · change G.mul (G.inv (phi B () ())) (psi B () ()) = _
    rw [p, q, G.inv_mul]

private lemma rigid : pentagonHolds (lift B) ∧ symmInvolutionHolds (lift B) := by
  obtain ⟨ha, hc⟩ := coherence G B
  constructor
  · intro w x y z
    let a : G.Carrier := (lift B).assoc () () ()
    change G.mul a a = G.mul (op G B.alg1 G.one a) (G.mul a (op G B.alg1 a G.one))
    change a = G.one at ha
    simp only [ha, op_eq, G.one_mul]
  · intro x y
    change G.mul ((lift B).comm () ()) ((lift B).comm () ()) = G.one
    rw [hc, G.one_mul]

private def exampleAlg : OGrpdAlg (deloopGrpd intAddGroup) where
  e := ()
  onObj := fun _ _ => ()
  onHom := fun f g => Int.add f g
  map_id := fun _ _ => rfl
  map_comp := fun a b c d => by
    change Int at a b c d
    change (a + b) + (c + d) = (a + c) + (b + d)
    omega
  lUnit := fun _ => (0 : Int)
  lUnit_nat := fun f => by
    change Int at f
    change f + 0 = 0 + (0 + f)
    omega
  rUnit := fun _ => (0 : Int)
  rUnit_nat := fun f => by
    change Int at f
    change f + 0 = 0 + (f + 0)
    omega
  assoc := fun _ _ _ => (1 : Int)
  assoc_nat := fun f g h => by
    change Int at f g h
    change (f + (g + h)) + 1 = 1 + ((f + g) + h)
    omega
  comm := fun _ _ => (1 : Int)
  comm_nat := fun f g => by
    change Int at f g
    change (g + f) + 1 = 1 + (f + g)
    omega

private lemma failsPentagon : ¬ pentagonHolds exampleAlg :=
  fun h => (by decide : (2 : Int) ≠ 3) (h () () () ())

private lemma failsSymmetry : ¬ symmInvolutionHolds exampleAlg :=
  fun h => (by decide : (2 : Int) ≠ 0) (h () ())

private lemma noIso (D : A2TensorA2Alg (deloopGrpd intAddGroup)) :
    ¬ Nonempty (OAlgIso (lift D) exampleAlg) := by
  intro ⟨i⟩
  let z : Int := i.mulCoh () ()
  have h := i.comm_compat () ()
  change Int.add (@i.onHom () () ((lift D).comm () ())) z = z + 1 at h
  have hid : @i.onHom () () intAddGroup.one = (0 : Int) := i.map_id ()
  rw [(coherence intAddGroup D).2, hid] at h
  change (0 : Int) + z = z + 1 at h
  omega

end EH

theorem OMA.solution : type_of% @OMA.S_mo_390450.main := by
  refine ⟨@EH.lift, ?_, ?_, ?_, ?_, ?_⟩
  · intro X T
    rfl
  · intro X T
    exact ⟨EH.phi T, EH.phiNat T⟩
  · intro G A g h
    exact EH.abelian G A.toA2GrpdAlg g h
  · exact EH.rigid
  · exact ⟨EH.exampleAlg, EH.failsPentagon, EH.failsSymmetry, EH.noIso⟩
