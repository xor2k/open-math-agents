import OMAStatements.S_mo_481078

namespace OMA.S_mo_481078.Proof

variable (G : MultGrp)

private theorem unitR (a : G.carrier) : G.mul a G.one = a :=
  (G.mul_comm _ _).trans (G.one_mul _)

private theorem restore (a b : G.carrier) :
    G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.mul_comm (G.inv b), G.mul_inv, unitR]

private theorem equal {a b : G.carrier} (h : G.mul a (G.inv b) = G.one) : a = b := by
  rw [← restore G a b, h, G.one_mul]

private theorem swap (a b c d : G.carrier) :
    G.mul (G.mul a b) (G.mul c d) = G.mul (G.mul a c) (G.mul b d) := by
  rw [G.mul_assoc, ← G.mul_assoc b c d, G.mul_comm b c, G.mul_assoc c b d,
    G.mul_assoc]

private theorem inv_unique {a b : G.carrier} (h : G.mul a b = G.one) : G.inv a = b := by
  calc
    G.inv a = G.mul G.one (G.inv a) := (G.one_mul _).symm
    _ = b := by rw [← h, G.mul_comm a b, G.mul_assoc, G.mul_inv, unitR]

private theorem ratio_mul (a b c d : G.carrier) :
    G.mul (G.mul a b) (G.inv (G.mul c d)) =
      G.mul (G.mul a (G.inv c)) (G.mul b (G.inv d)) := by
  have h : G.inv (G.mul c d) = G.mul (G.inv c) (G.inv d) := by
    apply inv_unique
    rw [swap, G.mul_inv, G.mul_inv, G.one_mul]
  rw [h, swap]

private theorem cancel (a b c : G.carrier) :
    G.mul (G.mul a c) (G.inv (G.mul b c)) = G.mul a (G.inv b) := by
  rw [ratio_mul, G.mul_inv, unitR]

private theorem pow_mul (a b : G.carrier) (n : Nat) :
    G.mpow (G.mul a b) n = G.mul (G.mpow a n) (G.mpow b n) := by
  induction n with
  | zero => exact (G.one_mul G.one).symm
  | succ k ih =>
    rw [MultGrp.mpow, ih]
    exact swap G _ _ _ _

private theorem pow_ratio (a b : G.carrier) (n : Nat) :
    G.mpow (G.mul a (G.inv b)) n = G.mul (G.mpow a n) (G.inv (G.mpow b n)) := by
  induction n with
  | zero => exact (G.mul_inv G.one).symm
  | succ k ih =>
    rw [MultGrp.mpow, ih, ← ratio_mul]
    rfl

private theorem pow_add (a : G.carrier) (m n : Nat) :
    G.mpow a (m + n) = G.mul (G.mpow a m) (G.mpow a n) := by
  induction n with
  | zero => exact (unitR G _).symm
  | succ k ih =>
    change G.mul (G.mpow a (m + k)) a = G.mul (G.mpow a m) (G.mul (G.mpow a k) a)
    rw [ih, G.mul_assoc]

private theorem pow_iter (a : G.carrier) (m n : Nat) :
    G.mpow (G.mpow a m) n = G.mpow a (m * n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, pow_add G a (m * k) m, MultGrp.mpow, ih]

variable {G : MultGrp} {A : AbGrp}

private theorem map_scale (f : AbHom A G) (n : Nat) (x : A.carrier) :
    f.toFun (A.nsmul n x) = G.mpow (f.toFun x) n := by
  induction n with
  | zero => exact f.map_zero
  | succ k ih => rw [AbGrp.nsmul, f.map_add, ih, MultGrp.mpow]

private def power (f : AbHom A G) (e : Nat) : AbHom A G where
  toFun x := G.mpow (f.toFun x) e
  map_zero := by
    rw [f.map_zero]
    induction e with
    | zero => rfl
    | succ k ih => rw [MultGrp.mpow, ih, G.one_mul]
  map_add x y := by rw [f.map_add, pow_mul]

variable {D : UniformizationDatum} {n : Nat}

private theorem shift (r r' : TorsionRep D n) (c : D.L.carrier)
    (h : ∀ m, r'.t.toFun m = D.G.mul (r.t.toFun m) (D.q m c)) :
    r'.lam = D.L.add r.lam (D.L.nsmul n c) := by
  apply D.iota_inj
  intro m
  let f : AbHom D.L D.G := ⟨D.q m, D.q_zero_right m, D.q_add_right m⟩
  have hc : D.q m (D.L.nsmul n c) = D.G.mpow (D.q m c) n := map_scale f n c
  rw [← r'.pow_eq, h, pow_mul, r.pow_eq, D.q_add_right, hc]

private theorem congruent (r r' : TorsionRep D n) (h : TorsionEq D n r r') :
    ModNEq D.L n r.lam r'.lam := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, shift r r' c hc⟩

private theorem kernel (r : TorsionRep D n) :
    ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r := by
  constructor
  · rintro ⟨c, hc⟩
    rw [D.L.zero_add] at hc
    let f : AbHom D.M D.G := {
      toFun := fun m => D.G.mul (r.t.toFun m) (D.G.inv (D.q m c))
      map_zero := by rw [r.t.map_zero, D.q_zero_left, D.G.mul_inv]
      map_add := fun x y => by rw [r.t.map_add, D.q_add_left, ratio_mul] }
    refine ⟨⟨f, ?_⟩, c, fun m => (restore D.G (r.t.toFun m) (D.q m c)).symm⟩
    intro m
    let g : AbHom D.L D.G := ⟨D.q m, D.q_zero_right m, D.q_add_right m⟩
    change D.G.mpow (D.G.mul (r.t.toFun m) (D.G.inv (D.q m c))) n = D.G.one
    rw [pow_ratio, r.pow_eq, hc, show D.q m (D.L.nsmul n c) = D.G.mpow (D.q m c) n
      from map_scale g n c, D.G.mul_inv]
  · rintro ⟨t, ht⟩
    exact congruent (inclT D n t) r ht

private theorem weil_invariant (u v : DualTorsionRep D n) (r t : TorsionRep D n)
    (hu : DualTorsionEq D n u v) (hr : TorsionEq D n r t) :
    weilRep D n u r = weilRep D n v t := by
  obtain ⟨b, hb⟩ := hu
  obtain ⟨c, hc⟩ := hr
  have hv : v.ch = D.M.add u.ch (D.M.nsmul n b) := by
    apply D.iotaDual_inj
    intro l
    let f : AbHom D.M D.G :=
      ⟨fun m => D.q m l, D.q_zero_left l, fun x y => D.q_add_left x y l⟩
    have h : D.q (D.M.nsmul n b) l = D.G.mpow (D.q b l) n := map_scale f n b
    rw [← v.pow_eq, hb, pow_mul, u.pow_eq, D.q_add_left, h]
  apply Eq.trans (b := weilRep D n v r)
  · unfold weilRep
    rw [hb, hv, r.t.map_add, map_scale, r.pow_eq, cancel]
  · unfold weilRep
    rw [shift r t c hc, v.s.map_add, map_scale, v.pow_eq, hc, cancel]

private theorem toric_eval (s : TDualTors D n) (r : TorsionRep D n) :
    weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam := by
  change D.G.mul (s.s.toFun r.lam) (D.G.inv (r.t.toFun D.M.zero)) = s.s.toFun r.lam
  rw [r.t.map_zero, inv_unique D.G (D.G.one_mul D.G.one), unitR]

private theorem toric_pair (s : TDualTors D n) (t : TTors D n) :
    weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one :=
  (toric_eval s _).trans s.s.map_zero

private theorem left_radical (roots : HasNRoots D n) (sep : TorsionSeparates D n)
    (u : DualTorsionRep D n) (h : ∀ r, weilRep D n u r = D.G.one) :
    ∃ b, ∀ l, u.s.toFun l = D.q b l := by
  have hm := sep.1 u.ch (fun t =>
    (equal D.G (a := u.s.toFun D.L.zero) (b := t.t.toFun u.ch)
      (h (inclT D n t))).symm.trans u.s.map_zero)
  obtain ⟨b, hb⟩ := hm
  rw [D.M.zero_add] at hb
  refine ⟨b, fun l => ?_⟩
  obtain ⟨r, rfl⟩ := roots.1 l
  have e : u.s.toFun r.lam = r.t.toFun u.ch := equal D.G (h r)
  rw [e, hb, map_scale, r.pow_eq]

private theorem right_radical (roots : HasNRoots D n) (sep : TorsionSeparates D n)
    (r : TorsionRep D n) (h : ∀ u, weilRep D n u r = D.G.one) :
    ∃ c, ∀ m, r.t.toFun m = D.q m c := by
  have hl := sep.2 r.lam (fun s => (toric_eval s r).symm.trans (h (inclTDual D n s)))
  obtain ⟨c, hc⟩ := hl
  rw [D.L.zero_add] at hc
  refine ⟨c, fun m => ?_⟩
  obtain ⟨u, rfl⟩ := roots.2 m
  have e : u.s.toFun r.lam = r.t.toFun u.ch := equal D.G (h u)
  rw [← e, hc, map_scale, u.pow_eq]

variable {ell : Nat}

private def down (a : TateSeq D ell) (k : Nat) : TorsionRep D (ell ^ k) where
  t := power (a.level (k + 1)).t ell
  lam := (a.level (k + 1)).lam
  pow_eq m := by
    change D.G.mpow (D.G.mpow ((a.level (k + 1)).t.toFun m) ell) (ell ^ k) = _
    rw [pow_iter, Nat.mul_comm, ← Nat.pow_succ, (a.level (k + 1)).pow_eq]

private def dualDown (u : DualTateSeq D ell) (k : Nat) : DualTorsionRep D (ell ^ k) where
  s := power (u.level (k + 1)).s ell
  ch := (u.level (k + 1)).ch
  pow_eq l := by
    change D.G.mpow (D.G.mpow ((u.level (k + 1)).s.toFun l) ell) (ell ^ k) = _
    rw [pow_iter, Nat.mul_comm, ← Nat.pow_succ, (u.level (k + 1)).pow_eq]

end OMA.S_mo_481078.Proof

open OMA.S_mo_481078 OMA.S_mo_481078.Proof

theorem OMA.solution : type_of% @OMA.S_mo_481078.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D n
    refine ⟨⟨congruent, kernel⟩, ⟨?_, weil_invariant, ?_, ?_⟩,
      ⟨toric_eval, ?_, toric_pair, ?_⟩, fun roots sep =>
        ⟨left_radical roots sep, right_radical roots sep⟩⟩
    · intro u r
      unfold weilRep
      rw [pow_ratio, u.pow_eq, r.pow_eq, D.G.mul_inv]
    · rintro u v w r ⟨hs, hc⟩
      unfold weilRep
      rw [hs, hc, r.t.map_add, ratio_mul]
    · rintro u r t w ⟨ht, hl⟩
      unfold weilRep
      rw [hl, u.s.map_add, ht, ratio_mul]
    · rintro s x y ⟨c, hc⟩
      unfold evalPairing
      rw [hc, s.s.map_add, map_scale, s.is_tors, unitR]
    · intro u t
      change D.G.mul (u.s.toFun D.L.zero) (D.G.inv (t.t.toFun u.ch)) = _
      rw [u.s.map_zero, D.G.one_mul]
  · intro D ell
    refine ⟨?_, ?_, ?_⟩
    · intro u a k
      refine Eq.trans ?_ (weil_invariant (u.level k) (dualDown u k) (a.level k) (down a k)
        (u.compat k) (a.compat k)).symm
      exact pow_ratio D.G _ _ ell
    · intro s a k
      exact ⟨toric_eval (s.level k) (a.level k), congruent (a.level k) (down a k) (a.compat k)⟩
    · intro s t k
      exact toric_pair (s.level k) (t.level k)
  · intro D hML n _ r u hs hc
    unfold weilRep
    rw [← hc, hs u.ch, D.G.mul_inv]
