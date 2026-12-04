import OMAStatements.S_mo_451884

open OMA.S_mo_451884

namespace OMA.Mo451884

variable {N : Type} [CommMonoid N]

def cls (p : N × N) : Quot (diagRel N) :=
  Quot.mk (diagRel N) p

lemma cls_mul_left (p p' q : N × N) (h : diagRel N p p') :
    cls (p * q) = cls (p' * q) := by
  obtain ⟨n, rfl⟩ := h
  apply Quot.sound
  refine ⟨n, Prod.ext ?_ ?_⟩
  · change (p.1 * n) * q.1 = (p.1 * q.1) * n
    ac_rfl
  · change (p.2 * n) * q.2 = (p.2 * q.2) * n
    ac_rfl

lemma cls_mul_right (p q q' : N × N) (h : diagRel N q q') :
    cls (p * q) = cls (p * q') := by
  rw [mul_comm p q, mul_comm p q']
  exact cls_mul_left q q' p h

def qmul (x y : Quot (diagRel N)) : Quot (diagRel N) :=
  Quot.lift
    (fun p => Quot.lift (fun q => cls (p * q)) (cls_mul_right p) y)
    (fun p p' h => Quot.inductionOn y (fun q => cls_mul_left p p' q h))
    x

def qinv (x : Quot (diagRel N)) : Quot (diagRel N) :=
  Quot.lift (fun p : N × N => cls (p.2, p.1))
    (by
      intro p q h
      obtain ⟨n, rfl⟩ := h
      exact Quot.sound ⟨n, rfl⟩)
    x

instance quotientGroup : CommGroup (Quot (diagRel N)) where
  mul := qmul
  one := cls (1, 1)
  inv := qinv
  mul_assoc x y z := by
    refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q =>
      Quot.inductionOn z (fun r => ?_)))
    change cls ((p * q) * r) = cls (p * (q * r))
    rw [mul_assoc]
  one_mul x := by
    refine Quot.inductionOn x (fun p => ?_)
    change cls (1 * p) = cls p
    rw [one_mul]
  mul_one x := by
    refine Quot.inductionOn x (fun p => ?_)
    change cls (p * 1) = cls p
    rw [mul_one]
  inv_mul_cancel x := by
    refine Quot.inductionOn x (fun p => ?_)
    change cls (p.2 * p.1, p.1 * p.2) = cls (1, 1)
    symm
    apply Quot.sound
    exact ⟨p.1 * p.2, by simp [mul_comm p.2 p.1]⟩
  mul_comm x y := by
    refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => ?_))
    change cls (p * q) = cls (q * p)
    rw [mul_comm]

def ofMonoid (n : N) : Quot (diagRel N) := cls (1, n)

lemma cls_eq (p : N × N) : cls p = (ofMonoid p.1)⁻¹ * ofMonoid p.2 := by
  change cls p = cls ((p.1, 1) * (1, p.2))
  rcases p with ⟨a, b⟩
  change cls (a, b) = cls (a * 1, 1 * b)
  rw [mul_one, one_mul]

variable {G : Type} [CommGroup G]

def toGroupFun (f : N →* G) : Quot (diagRel N) → G :=
  Quot.lift (fun p : N × N => (f p.1)⁻¹ * f p.2) (by
    intro p q h
    obtain ⟨n, rfl⟩ := h
    change (f p.1)⁻¹ * f p.2 = (f (p.1 * n))⁻¹ * f (p.2 * n)
    symm
    calc
      (f (p.1 * n))⁻¹ * f (p.2 * n) =
          ((f p.1)⁻¹ * f p.2) * ((f n)⁻¹ * f n) := by
        simp only [map_mul, mul_inv_rev]
        ac_rfl
      _ = _ := by simp)

def toGroup (f : N →* G) : Quot (diagRel N) →* G where
  toFun := toGroupFun f
  map_one' := by
    change (f 1)⁻¹ * f 1 = 1
    simp
  map_mul' x y := by
    refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => ?_))
    change (f (p.1 * q.1))⁻¹ * f (p.2 * q.2) =
      ((f p.1)⁻¹ * f p.2) * ((f q.1)⁻¹ * f q.2)
    simp only [map_mul, mul_inv_rev]
    ac_rfl

lemma toGroup_ofMonoid (f : N →* G) (n : N) : toGroup f (ofMonoid n) = f n := by
  change (f 1)⁻¹ * f n = f n
  simp

end OMA.Mo451884

open OMA.Mo451884

theorem OMA.solution : type_of% @OMA.S_mo_451884.main := by
  intro N _inst
  refine ⟨quotientGroup, ?_, ?_⟩
  · intro p q
    rfl
  · intro G _instG f
    refine ⟨toGroup f, toGroup_ofMonoid f, ?_⟩
    intro g hg
    apply MonoidHom.ext
    intro x
    refine Quot.inductionOn x (fun p => ?_)
    change g (cls p) = toGroup f (cls p)
    rw [cls_eq, map_mul, map_inv, map_mul, map_inv]
    have h (n : N) : g (ofMonoid n) = f n := hg n
    simp only [h, toGroup_ofMonoid]
