import OMAStatements.S_mo_89915

open OMA.S_mo_89915

def OMA.cA {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (j k : Fin N) : R :=
  if j < k then 2 * z j - z k else if k < j then z k else 0

def OMA.cB {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (j k : Fin N) : R :=
  if j < k then -z j else if k < j then z j - 2 * z k else 0

def OMA.br {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (f g : R) : R :=
  ∑ i, ∑ j, c i j * (D i f * D j g)

def OMA.Pt {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (f g h : R) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, c i l * D l (c j k) * (D i f * D j g * D k h)

def OMA.At {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (f g h : R) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, c i l * c j k * (D i f * D l (D j g) * D k h)

def OMA.Bt {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (f g h : R) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, c i l * c j k * (D i f * D j g * D l (D k h))

theorem OMA.coef_anti {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (i j : Fin N) :
    coef z i j = -coef z j i := by
  unfold coef
  split_ifs <;> first
    | ring1
    | (exfalso; order)
    | ((obtain rfl : i = j := by order); ring1)

theorem OMA.Dcoef {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (z : Fin N → R) (hz : ∀ i j, D i (z j) = if i = j then 1 else 0) (l j k : Fin N) :
    D l (coef z j k) =
      (if l = j then OMA.cA z j k else 0) + (if l = k then OMA.cB z j k else 0) := by
  unfold coef OMA.cA OMA.cB
  by_cases h1 : j < k
  · simp only [if_pos h1, Derivation.leibniz, map_sub, hz, smul_eq_mul]
    split_ifs <;> ring1
  · by_cases h2 : k < j
    · simp only [if_neg h1, if_pos h2, Derivation.leibniz, map_sub, hz, smul_eq_mul]
      split_ifs <;> ring1
    · simp only [if_neg h1, if_neg h2, map_zero]
      simp

theorem OMA.Tzero {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (i j k : Fin N) :
    coef z i j * OMA.cA z j k + coef z i k * OMA.cB z j k +
    (coef z j k * OMA.cA z k i + coef z j i * OMA.cB z k i) +
    (coef z k i * OMA.cA z i j + coef z k j * OMA.cB z i j) = 0 := by
  unfold coef OMA.cA OMA.cB
  split_ifs <;> first
    | ring1
    | (exfalso; order)
    | ((obtain rfl : i = j := by order); ring1)
    | ((obtain rfl : j = k := by order); ring1)
    | ((obtain rfl : i = k := by order); ring1)

theorem OMA.sumDcoef {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (z : Fin N → R) (hz : ∀ i j, D i (z j) = if i = j then 1 else 0)
    (w : Fin N → R) (i j : Fin N) :
    ∑ l, w l * D l (coef z i j) = w i * OMA.cA z i j + w j * OMA.cB z i j := by
  simp only [OMA.Dcoef D z hz, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem OMA.hT {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (z : Fin N → R) (hz : ∀ i j, D i (z j) = if i = j then 1 else 0) (i j k : Fin N) :
    ∑ l, (coef z i l * D l (coef z j k) + coef z j l * D l (coef z k i) +
      coef z k l * D l (coef z i j)) = 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    OMA.sumDcoef D z hz (fun l => coef z i l) j k,
    OMA.sumDcoef D z hz (fun l => coef z j l) k i,
    OMA.sumDcoef D z hz (fun l => coef z k l) i j]
  have h := OMA.Tzero z i j k
  linear_combination h

theorem OMA.coefE {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (i j : Fin N) :
    OMA.cA z i j + OMA.cB z i j = z i - z j := by
  unfold OMA.cA OMA.cB
  split_ifs <;> first
    | ring1
    | (exfalso; order)
    | ((obtain rfl : i = j := by order); ring1)

theorem OMA.coefH {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (i j : Fin N) :
    z i * OMA.cA z i j + z j * OMA.cB z i j - 2 * coef z i j = 0 := by
  unfold OMA.cA OMA.cB coef
  split_ifs <;> first
    | ring1
    | (exfalso; order)
    | ((obtain rfl : i = j := by order); ring1)

theorem OMA.coefQ {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (i j : Fin N) :
    z i ^ 2 * OMA.cA z i j + z j ^ 2 * OMA.cB z i j - (2 * z i + 2 * z j) * coef z i j =
      z i * z j * (z j - z i) := by
  unfold OMA.cA OMA.cB coef
  split_ifs <;> first
    | ring1
    | (exfalso; order)
    | ((obtain rfl : i = j := by order); ring1)

theorem OMA.coefD {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (i j : Fin N) :
    2 * coef z i j = (z i ^ 2 - z j ^ 2) +
      (if i < j then (z i - z j) ^ 2 else if j < i then -(z i - z j) ^ 2 else 0) := by
  unfold coef
  split_ifs <;> first
    | ring1
    | (exfalso; order)
    | ((obtain rfl : i = j := by order); ring1)

theorem OMA.expand {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (f g h : R) :
    OMA.br D c f (OMA.br D c g h) =
      OMA.Pt D c f g h + OMA.At D c f g h + OMA.Bt D c f g h := by
  unfold OMA.br OMA.Pt OMA.At OMA.Bt
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

theorem OMA.cancel {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (hcomm : ∀ i j f, D i (D j f) = D j (D i f))
    (hanti : ∀ i j, c i j = -c j i) (f g h : R) :
    OMA.At D c g h f = -OMA.Bt D c f g h := by
  have hB : OMA.Bt D c f g h =
      ∑ i, ∑ j, ∑ k, ∑ l, c k j * c i l * (D k f * D i g * D j (D l h)) := by
    unfold OMA.Bt
    symm
    calc (∑ i, ∑ j, ∑ k, ∑ l, c k j * c i l * (D k f * D i g * D j (D l h)))
        = ∑ i, ∑ k, ∑ j, ∑ l, c k j * c i l * (D k f * D i g * D j (D l h)) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k, ∑ i, ∑ j, ∑ l, c k j * c i l * (D k f * D i g * D j (D l h)) :=
          Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, c k j * c i l * (D k f * D i g * D j (D l h)) :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
  rw [hB]
  unfold OMA.At
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
  rw [hanti j k, hcomm l j]
  ring

theorem OMA.Psum {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R)
    (hT : ∀ i j k, ∑ l, (c i l * D l (c j k) + c j l * D l (c k i) + c k l * D l (c i j)) = 0)
    (f g h : R) :
    OMA.Pt D c f g h + OMA.Pt D c g h f + OMA.Pt D c h f g = 0 := by
  have h2 : OMA.Pt D c g h f =
      ∑ i, ∑ j, ∑ k, ∑ l, c j l * D l (c k i) * (D i f * D j g * D k h) := by
    unfold OMA.Pt
    calc (∑ j, ∑ k, ∑ i, ∑ l, c j l * D l (c k i) * (D j g * D k h * D i f))
        = ∑ j, ∑ i, ∑ k, ∑ l, c j l * D l (c k i) * (D j g * D k h * D i f) :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ i, ∑ j, ∑ k, ∑ l, c j l * D l (c k i) * (D j g * D k h * D i f) :=
          Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, c j l * D l (c k i) * (D i f * D j g * D k h) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))))
  have h3 : OMA.Pt D c h f g =
      ∑ i, ∑ j, ∑ k, ∑ l, c k l * D l (c i j) * (D i f * D j g * D k h) := by
    unfold OMA.Pt
    calc (∑ k, ∑ i, ∑ j, ∑ l, c k l * D l (c i j) * (D k h * D i f * D j g))
        = ∑ i, ∑ k, ∑ j, ∑ l, c k l * D l (c i j) * (D k h * D i f * D j g) :=
          Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, c k l * D l (c i j) * (D k h * D i f * D j g) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i, ∑ j, ∑ k, ∑ l, c k l * D l (c i j) * (D i f * D j g * D k h) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))))
  rw [h2, h3]
  unfold OMA.Pt
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ =>
    Finset.sum_eq_zero (fun k _ => ?_)))
  refine Eq.trans ?_ (by rw [hT i j k, zero_mul] :
    (∑ l, (c i l * D l (c j k) + c j l * D l (c k i) + c k l * D l (c i j))) *
      (D i f * D j g * D k h) = 0)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

theorem OMA.jacobi {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (hcomm : ∀ i j f, D i (D j f) = D j (D i f))
    (hanti : ∀ i j, c i j = -c j i)
    (hT : ∀ i j k, ∑ l, (c i l * D l (c j k) + c j l * D l (c k i) + c k l * D l (c i j)) = 0)
    (f g h : R) :
    OMA.br D c f (OMA.br D c g h) + OMA.br D c g (OMA.br D c h f) +
      OMA.br D c h (OMA.br D c f g) = 0 := by
  rw [OMA.expand D c f g h, OMA.expand D c g h f, OMA.expand D c h f g]
  have c1 := OMA.cancel D c hcomm hanti f g h
  have c2 := OMA.cancel D c hcomm hanti g h f
  have c3 := OMA.cancel D c hcomm hanti h f g
  have p := OMA.Psum D c hT f g h
  linear_combination p + c1 + c2 + c3

theorem OMA.br_anti {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (hanti : ∀ i j, c i j = -c j i) (f g : R) :
    OMA.br D c f g = -OMA.br D c g f := by
  unfold OMA.br
  calc (∑ i, ∑ j, c i j * (D i f * D j g))
      = ∑ i, ∑ j, -(c j i * (D j g * D i f)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
          rw [hanti i j]; ring))
    _ = ∑ j, ∑ i, -(c j i * (D j g * D i f)) := Finset.sum_comm
    _ = -∑ i, ∑ j, c i j * (D i g * D j f) := by simp only [Finset.sum_neg_distrib]

theorem OMA.cov {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R)
    (c : Fin N → Fin N → R) (hcomm : ∀ i j f, D i (D j f) = D j (D i f))
    (w w' : Fin N → R) (hw : ∀ i l, D i (w l) = if i = l then w' l else 0) (f g : R) :
    (∑ l, w l * D l (OMA.br D c f g)) - OMA.br D c (∑ l, w l * D l f) g -
      OMA.br D c f (∑ l, w l * D l g) =
    ∑ i, ∑ j, ((∑ l, w l * D l (c i j)) - (w' i + w' j) * c i j) * (D i f * D j g) := by
  have hX : ∀ (i : Fin N) (u : R),
      D i (∑ l, w l * D l u) = (∑ l, w l * D l (D i u)) + w' i * D i u := by
    intro i u
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, hw, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e : (∑ l, w l * D i (D l u)) = ∑ l, w l * D l (D i u) :=
      Finset.sum_congr rfl (fun l _ => by rw [hcomm i l])
    rw [e]
    ring
  have h1 : (∑ l, w l * D l (OMA.br D c f g)) = ∑ i, ∑ j, ∑ l, w l *
      (D l (c i j) * (D i f * D j g) +
        c i j * (D l (D i f) * D j g + D i f * D l (D j g))) := by
    unfold OMA.br
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  rw [h1]
  unfold OMA.br
  simp only [hX, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have e : (∑ l, w l * (D l (c i j) * (D i f * D j g) +
      c i j * (D l (D i f) * D j g + D i f * D l (D j g)))) =
      (∑ l, w l * D l (c i j)) * (D i f * D j g) +
        c i j * ((∑ l, w l * D l (D i f)) * D j g) +
        c i j * (D i f * ∑ l, w l * D l (D j g)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [e]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_89915.main := by
  intro R _ N D z hcomm hz
  have covE : ∀ f g : R, vE D (bracket D z f g) - bracket D z (vE D f) g -
      bracket D z f (vE D g) = vH D z f * vE D g - vE D f * vH D z g := by
    intro f g
    have hE := OMA.cov D (coef z) hcomm (fun _ => 1) (fun _ => 0) (by intro i l; simp) f g
    simp only [one_mul] at hE
    show (∑ l, D l (OMA.br D (coef z) f g)) - OMA.br D (coef z) (∑ l, D l f) g -
      OMA.br D (coef z) f (∑ l, D l g) =
      (∑ i, z i * D i f) * (∑ j, D j g) - (∑ i, D i f) * (∑ j, z j * D j g)
    rw [hE, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have s := OMA.sumDcoef D z hz (fun _ => (1 : R)) i j
    simp only [one_mul] at s
    rw [s]
    have t := OMA.coefE z i j
    linear_combination (D i f * D j g) * t
  have covH : ∀ f g : R, vH D z (bracket D z f g) - bracket D z (vH D z f) g -
      bracket D z f (vH D z g) = 0 := by
    intro f g
    have hH := OMA.cov D (coef z) hcomm z (fun _ => 1) (fun i l => hz i l) f g
    show (∑ l, z l * D l (OMA.br D (coef z) f g)) - OMA.br D (coef z) (∑ l, z l * D l f) g -
      OMA.br D (coef z) f (∑ l, z l * D l g) = 0
    rw [hH]
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    rw [OMA.sumDcoef D z hz z i j]
    have t := OMA.coefH z i j
    linear_combination (D i f * D j g) * t
  have covQ : ∀ f g : R, vQ D z (bracket D z f g) - bracket D z (vQ D z f) g -
      bracket D z f (vQ D z g) = vH D z f * vQ D z g - vQ D z f * vH D z g := by
    intro f g
    have hw : ∀ i l, D i (z l ^ 2) = if i = l then 2 * z l else 0 := by
      intro i l
      rw [sq, Derivation.leibniz, hz]
      simp only [smul_eq_mul]
      split_ifs <;> ring
    have hQ := OMA.cov D (coef z) hcomm (fun l => z l ^ 2) (fun l => 2 * z l) hw f g
    show (∑ l, z l ^ 2 * D l (OMA.br D (coef z) f g)) -
      OMA.br D (coef z) (∑ l, z l ^ 2 * D l f) g -
      OMA.br D (coef z) f (∑ l, z l ^ 2 * D l g) =
      (∑ i, z i * D i f) * (∑ j, z j ^ 2 * D j g) - (∑ i, z i ^ 2 * D i f) * (∑ j, z j * D j g)
    rw [hQ, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [OMA.sumDcoef D z hz (fun l => z l ^ 2) i j]
    have t := OMA.coefQ z i j
    linear_combination (D i f * D j g) * t
  have dec : ∀ f g : R, 2 * bracket D z f g =
      vQ D z f * vE D g - vE D f * vQ D z g + invBracket D z f g := by
    intro f g
    show 2 * ∑ i, ∑ j, coef z i j * (D i f * D j g) =
      (∑ i, z i ^ 2 * D i f) * (∑ j, D j g) - (∑ i, D i f) * (∑ j, z j ^ 2 * D j g) +
      ∑ i, ∑ j, (if i < j then (z i - z j) ^ 2 else if j < i then -(z i - z j) ^ 2 else 0) *
        (D i f * D j g)
    rw [Finset.mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have t := OMA.coefD z i j
    linear_combination (D i f * D j g) * t
  have b0l : ∀ u : R, bracket D z 0 u = 0 := by
    intro u; simp [bracket]
  have b0r : ∀ u : R, bracket D z u 0 = 0 := by
    intro u; simp [bracket]
  refine ⟨?_, ?_, ?_, ?_, covE, covH, covQ, dec, ?_⟩
  · intro i j hij
    have key : ∀ a b : Fin N, coef z a b *
        ((if a = i then (1 : R) else 0) * (if b = j then (1 : R) else 0)) =
        if b = j then (if a = i then coef z a b else 0) else 0 := by
      intro a b
      split_ifs <;> ring
    have e : bracket D z (z i) (z j) = coef z i j := by
      simp only [bracket, hz, key, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    simp [coef, hij]
  · intro f g
    exact OMA.br_anti D (coef z) (OMA.coef_anti z) f g
  · intro f g h
    simp only [bracket, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  · intro f g h
    exact OMA.jacobi D (coef z) hcomm (OMA.coef_anti z) (OMA.hT D z hz) f g h
  · intro f g hEf hHf hQf hEg hHg hQg
    have e1 := covE f g
    have e2 := covH f g
    have e3 := covQ f g
    have e4 := dec f g
    rw [hEf, hEg, b0l, b0r] at e1
    rw [hHf, hHg, b0l, b0r] at e2
    rw [hQf, hQg, hHf, hHg, b0l, b0r] at e3
    rw [hEf, hEg, hQf, hQg] at e4
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using e1
    · simpa using e2
    · simpa using e3
    · simpa using e4
