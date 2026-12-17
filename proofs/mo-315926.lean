import OMAStatements.S_mo_315926

namespace OMA.S_mo_315926.Helper

variable (R : CRingData)

private lemma cancel {a b c : R.Carrier} (h : R.add a c = R.add b c) : a = b := by
  have e := congrArg (fun z => R.add z (R.neg c)) h
  change R.add (R.add a c) (R.neg c) = R.add (R.add b c) (R.neg c) at e
  rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_zero, R.add_zero] at e
  exact e

private lemma mul_zero (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply cancel R (c := R.mul a R.zero)
  rw [← R.mul_add, R.add_zero, R.zero_add]

private lemma zero_mul (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private lemma add_mul (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

private lemma neg_unique {a b : R.Carrier} (h : R.add a b = R.zero) : b = R.neg a := by
  apply cancel R (c := a)
  rw [R.add_comm b a, R.add_comm (R.neg a) a, h, R.add_neg]

private lemma neg_neg (a : R.Carrier) : R.neg (R.neg a) = a := by
  symm
  apply neg_unique R
  rw [R.add_comm, R.add_neg]

private lemma mul_neg (a b : R.Carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply neg_unique R
  rw [← R.mul_add, R.add_neg, mul_zero]

private lemma neg_mul (a b : R.Carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private def flipMu (p : UnimodPair R) : UnimodPair R where
  lam := p.lam
  mu := R.neg p.mu
  cofR := p.cofR
  cofS := R.neg p.cofS
  unimod := by
    rw [neg_mul, mul_neg, neg_neg]
    exact p.unimod

private lemma flip_twice (p : UnimodPair R) : ProjEq R (flipMu R (flipMu R p)) p := by
  refine ⟨R.one, R.one, R.one_mul _, (R.one_mul p.lam).symm, ?_⟩
  change p.mu = R.mul R.one (R.neg (R.neg p.mu))
  rw [neg_neg, R.one_mul]

private lemma flip_equiv (p q : UnimodPair R) :
    ProjEq R p q ↔ ProjEq R (flipMu R p) (flipMu R q) := by
  constructor
  · rintro ⟨c, d, h, hl, hm⟩
    refine ⟨c, d, h, hl, ?_⟩
    change R.neg q.mu = R.mul c (R.neg p.mu)
    rw [mul_neg, hm]
  · rintro ⟨c, d, h, hl, hm⟩
    refine ⟨c, d, h, hl, ?_⟩
    change R.neg q.mu = R.mul c (R.neg p.mu) at hm
    rw [mul_neg] at hm
    have e := congrArg R.neg hm
    rw [neg_neg, neg_neg] at e
    exact e

private def toBl {a u x : R.Carrier} (p : HeckePoint R a u x) : BlPoint R a u x where
  pair := flipMu R p.pair
  rel := by
    change R.mul p.pair.lam (R.sub x a) = R.mul (R.neg p.pair.mu) u
    rw [neg_mul]
    have h := p.rel
    rw [R.add_comm] at h
    exact neg_unique R h

private def ofBl {a u x : R.Carrier} (q : BlPoint R a u x) : HeckePoint R a u x where
  pair := flipMu R q.pair
  rel := by
    change R.add (R.mul q.pair.lam (R.sub x a)) (R.mul (R.neg q.pair.mu) u) = R.zero
    rw [q.rel, neg_mul, R.add_neg]

private lemma mul_left_comm (a b c : R.Carrier) :
    R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

private lemma proj_of_cross (p q : UnimodPair R)
    (h : R.mul q.lam p.mu = R.mul q.mu p.lam) : ProjEq R p q := by
  let c := R.add (R.mul p.cofR q.lam) (R.mul p.cofS q.mu)
  have hl : q.lam = R.mul c p.lam := by
    unfold c
    rw [add_mul, R.mul_assoc, R.mul_assoc, ← h, mul_left_comm R p.cofR q.lam,
      mul_left_comm R p.cofS q.lam, ← R.mul_add, p.unimod, R.mul_one]
  have hm : q.mu = R.mul c p.mu := by
    unfold c
    rw [add_mul, R.mul_assoc, R.mul_assoc, h, mul_left_comm R p.cofR q.mu,
      mul_left_comm R p.cofS q.mu, ← R.mul_add, p.unimod, R.mul_one]
  refine ⟨c, R.add (R.mul q.cofR p.lam) (R.mul q.cofS p.mu), ?_, hl, hm⟩
  rw [R.mul_add, mul_left_comm R c q.cofR, mul_left_comm R c q.cofS, ← hl, ← hm]
  exact q.unimod

private lemma lift_unique (a u x : R.Carrier) (w : InvertibleIdealWitness R a u x) :
    ∃ p : HeckePoint R a u x, ∀ q : HeckePoint R a u x, ProjEq R p.pair q.pair := by
  rcases w with ⟨d, hd, b, hu, hx⟩
  have hb : R.mul b.lam (R.sub x a) = R.mul b.mu u := by
    rw [hx, hu, mul_left_comm]
  refine ⟨ofBl R ⟨b, hb⟩, ?_⟩
  intro q
  apply proj_of_cross R (flipMu R b) q.pair
  change R.mul q.pair.lam (R.neg b.mu) = R.mul q.pair.mu b.lam
  rw [mul_neg]
  symm
  apply neg_unique R
  apply hd
  rw [add_mul, R.mul_assoc, R.mul_assoc, ← hx, ← hu]
  exact q.rel

private lemma field_lift (K : FieldData) (a u x : K.Carrier)
    (h : u ≠ K.zero ∨ x ≠ a) :
    ∃ p : HeckePoint K.toCRingData a u x,
      ∀ q : HeckePoint K.toCRingData a u x, ProjEq K.toCRingData p.pair q.pair := by
  have hc : ∃ r s : K.Carrier, K.add (K.mul r u) (K.mul s (K.sub x a)) = K.one := by
    rcases h with hu | hx
    · refine ⟨K.inv u, K.zero, ?_⟩
      rw [zero_mul, K.add_zero, K.mul_comm, K.mul_inv u hu]
    · have hxa : K.sub x a ≠ K.zero := by
        intro he
        exact hx (cancel K.toCRingData (c := K.neg a) (he.trans (K.add_neg a).symm))
      refine ⟨K.zero, K.inv (K.sub x a), ?_⟩
      rw [zero_mul, K.zero_add, K.mul_comm, K.mul_inv _ hxa]
  obtain ⟨r, s, hrs⟩ := hc
  apply lift_unique K.toCRingData a u x
  refine ⟨K.one, ?_, ⟨u, K.sub x a, r, s, hrs⟩, (K.mul_one u).symm,
    (K.mul_one (K.sub x a)).symm⟩
  intro z hz
  exact (K.mul_one z).symm.trans hz

end OMA.S_mo_315926.Helper

open OMA.S_mo_315926.Helper

theorem OMA.solution : type_of% @OMA.S_mo_315926.main := by
  refine ⟨?_, field_lift, ?_, lift_unique⟩
  · intro R a u x
    exact ⟨toBl R, ofBl R, fun p => flip_twice R p.pair,
      fun q => flip_twice R q.pair, fun p q => flip_equiv R p.pair q.pair⟩
  · intro R a u x hc p
    rcases hc with ⟨hu, hx⟩
    subst u
    subst x
    refine ⟨⟨p, ?_⟩, rfl⟩
    change R.add (R.mul p.lam (R.add a (R.neg a))) (R.mul p.mu R.zero) = R.zero
    rw [R.add_neg, mul_zero, mul_zero, R.add_zero]
