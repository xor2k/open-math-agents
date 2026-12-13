import OMAStatements.S_mo_391421

open OMA.S_mo_391421

namespace AssociatedForm

universe u

variable (A : LieGroupData.{u})

lemma invInv (g : A.Carrier) : A.inv (A.inv g) = g := by
  calc
    _ = A.mul (A.inv (A.inv g)) (A.mul (A.inv g) g) := by
      rw [A.mul_left_inv, A.mul_one]
    _ = g := by rw [← A.mul_assoc, A.mul_left_inv, A.one_mul]

lemma shuffle (a b c d : A.Alg) :
    A.algAdd (A.algAdd a b) (A.algAdd c d) =
      A.algAdd (A.algAdd a c) (A.algAdd b d) := by
  rw [A.algAdd_assoc, ← A.algAdd_assoc b, A.algAdd_comm b c,
    A.algAdd_assoc c, ← A.algAdd_assoc]

lemma negSum (a b : A.Alg) :
    A.algAdd (A.algNeg a) (A.algNeg b) = A.algNeg (A.algAdd a b) := by
  have uniq (x y : A.Alg) (h : A.algAdd x y = A.algZero) : y = A.algNeg x := by
    calc
      y = A.algAdd (A.algAdd x (A.algNeg x)) y := by
        rw [A.algAdd_right_neg, A.algZero_add]
      _ = A.algNeg x := by
        rw [A.algAdd_comm x, A.algAdd_assoc, h, A.algAdd_zero]
  apply uniq
  rw [shuffle, A.algAdd_right_neg, A.algAdd_right_neg, A.algAdd_zero]

variable {G H : LieGroupData.{u}} {P : PrincipalBundle G}
  {E : EquivariantPrincipalBundle G H}

def raw (w : PrincipalConnection P) (z : PrincipalConnection E.Q)
    (r : RawAssocTan P E) : H.Alg :=
  H.algAdd (z.form r.q r.vq) (z.form r.q (E.fundG r.q (w.form r.p r.vp)))

lemma descends (w : PrincipalConnection P) (z : PrincipalConnection E.Q)
    (hz : IsGInvariantConnection E z) (r s : RawAssocTan P E)
    (h : AssocTanRel P E r s) : raw w z r = raw w z s := by
  cases h with
  | diag g =>
    dsimp only [raw]
    rw [hz, w.form_equiv, invInv, ← E.dActG_fundG, hz]
  | orbit x =>
    dsimp only [raw]
    rw [w.form_add, w.form_neg, w.form_fund, G.algAdd_comm _ (G.algNeg x),
      E.fundG_add, E.fundG_neg, z.form_add, z.form_add, z.form_neg,
      H.algAdd_assoc, ← H.algAdd_assoc (z.form r.q (E.fundG r.q x)),
      H.algAdd_right_neg, H.algZero_add]

lemma formExt (a b : AssocPrincipalConnection P E) (h : a.form = b.form) :
    a = b := by
  cases a
  cases b
  dsimp only at h
  cases h
  rfl

end AssociatedForm

open AssociatedForm

theorem OMA.solution : type_of% @OMA.S_mo_391421.main := by
  intro G H P E w z hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨p, q⟩
    exact congrArg (fun t => Quot.mk (AssocTotalRel P E) (p, t)) (E.Q.act_one q)
  · intro x a b
    refine Quot.inductionOn x ?_
    rintro ⟨p, q⟩
    exact congrArg (fun t => Quot.mk (AssocTotalRel P E) (p, t)) (E.Q.act_mul q a b)
  · intro x a
    refine Quot.inductionOn x ?_
    rintro ⟨p, q⟩
    exact congrArg (fun t => Quot.mk (AssocBaseRel P E) (p, t)) (E.proj_actH q a)
  let f : AssocTan P E → H.Alg := Quot.lift (raw w z) (descends w z hz)
  have hor : ∀ p q vp vq, w.form p vp = G.algZero →
      f (assocTanMk P E p q vp vq) = z.form q vq := by
    intro p q vp vq h
    dsimp only [f, assocTanMk, raw]
    rw [h, E.fundG_zero, z.form_zero, H.algAdd_zero]
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_⟩, hor, ?_⟩
  · intro p q
    exact (hor p q _ _ (w.form_zero p)).trans (z.form_zero q)
  · intro p q a b c d
    dsimp only [f, assocTanMk, raw]
    rw [w.form_add, E.fundG_add, z.form_add, z.form_add, shuffle]
  · intro p q a b
    dsimp only [f, assocTanMk, raw]
    rw [w.form_neg, E.fundG_neg, z.form_neg, z.form_neg, negSum]
  · intro t h
    refine Quot.inductionOn t ?_
    intro r
    dsimp only [f, assocDActH, assocTanMk, raw]
    rw [← E.dActH_fundG, z.form_equiv, z.form_equiv, H.ad_add]
  · intro x a
    refine Quot.inductionOn x ?_
    rintro ⟨p, q⟩
    exact (hor p q _ (E.Q.fund q a) (w.form_zero p)).trans (z.form_fund q a)
  · intro c hc
    have eq : c.form = f := by
      funext t
      refine Quot.inductionOn t ?_
      intro r
      rw [Quot.sound (AssocTanRel.orbit r (w.form r.p r.vp))]
      have h : w.form r.p
          (P.space.tAdd r.vp (P.space.tNeg (P.fund r.p (w.form r.p r.vp)))) =
          G.algZero := by
        rw [w.form_add, w.form_neg, w.form_fund, G.algAdd_right_neg]
      exact (hc r.p r.q _ _ h).trans (hor r.p r.q _ _ h).symm
    exact formExt _ _ eq
