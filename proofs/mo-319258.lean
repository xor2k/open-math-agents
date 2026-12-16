import OMAStatements.S_mo_319258

open OMA.S_mo_319258
noncomputable section
namespace SmallBV

abbrev V := ℂ × ℂ × ℂ × ℂ × ℂ × ℂ

def m : V →ₗ[ℂ] V →ₗ[ℂ] V :=
  LinearMap.mk₂ ℂ (fun x y =>
    (x.1 * y.1,
     x.1 * y.2.1 + x.2.1 * y.1,
     x.1 * y.2.2.1 + x.2.2.1 * y.1,
     x.1 * y.2.2.2.1 + x.2.2.2.1 * y.1,
     x.1 * y.2.2.2.2.1 + x.2.2.2.2.1 * y.1,
     x.1 * y.2.2.2.2.2 + x.2.2.2.2.2 * y.1 +
       x.2.2.2.1 * y.2.2.2.2.1 + x.2.2.2.2.1 * y.2.2.2.1))
    (by intros; simp [Prod.mk_add_mk, add_mul]; repeat' first | constructor | ring1)
    (by intros; simp [Prod.smul_mk, mul_add]; repeat' first | constructor | ring1)
    (by intros; simp [Prod.mk_add_mk, mul_add]; repeat' first | constructor | ring1)
    (by intros; simp [Prod.smul_mk, mul_add]; repeat' first | constructor | ring1)

def D : V →ₗ[ℂ] V where
  toFun x := (0, 0, 0, x.2.1, x.2.2.1, 0)
  map_add' := by intros; simp [Prod.mk_add_mk]
  map_smul' := by intros; simp [Prod.smul_mk]

def g (p : ℤ) : V →ₗ[ℂ] V where
  toFun x := (if p = 0 then x.1 else 0, if p = 1 then x.2.1 else 0,
    if p = 0 then x.2.2.1 else 0, if p = 0 then x.2.2.2.1 else 0,
    if p = -1 then x.2.2.2.2.1 else 0, if p = -1 then x.2.2.2.2.2 else 0)
  map_add' := by intros; simp [Prod.mk_add_mk, ite_add_ite]
  map_smul' := by intros; simp [Prod.smul_mk, mul_ite]

lemma parts (p : ℤ) (x : V) (h : g p x = x) (h0 : x ≠ 0) :
    p = 0 ∨ p = 1 ∨ p = -1 := by
  by_contra! hn
  apply h0
  rw [← h]
  simp [g, hn.1, hn.2.1, hn.2.2, Prod.mk_zero_zero]

lemma assocM (x y z : V) : m (m x y) z = m x (m y z) := by
  simp [m]
  all_goals repeat' first | constructor | ring1

set_option maxHeartbeats 2000000 in
lemma bv (p q : ℤ) (x y z : V) (hx : g p x = x) (hy : g q y = y) :
    bvBracket m D p x (m y z) =
      m (bvBracket m D p x y) z +
        sign ((p - 1) * q) • m y (bvBracket m D p x z) := by
  have a : p = 0 ∨ x.1 = 0 := by
    by_cases h : p = 0
    · exact Or.inl h
    · right; rw [← hx]; simp [g, h]
  have b : q = 0 ∨ y.1 = 0 := by
    by_cases h : q = 0
    · exact Or.inl h
    · right; rw [← hy]; simp [g, h]
  have hs : sign 0 = 1 := by simp [sign]
  rcases a with a | a <;> rcases b with b | b <;>
    simp [bvBracket, m, D, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.smul_mk, a, b, hs]
  all_goals repeat' first | constructor | ring1

set_option maxHeartbeats 2000000 in
lemma mulProps (p q : ℤ) (x y : V) (hx : g p x = x) (hy : g q y = y) :
    g (p + q) (m x y) = m x y ∧ m x y = sign (p * q) • m y x := by
  by_cases a : x = 0
  · simp [a]
  by_cases b : y = 0
  · simp [b]
  rw [← hx, ← hy]
  rcases parts p x hx a with rfl | rfl | rfl <;>
    rcases parts q y hy b with rfl | rfl | rfl <;>
    norm_num [g, m, sign, Prod.smul_mk, Prod.neg_mk]
  all_goals repeat' first | constructor | ring1

def A : DGBV V where
  grade := g
  grade_self := by
    intro p x
    simp [g]
    grind
  grade_other := by
    intro p q h x
    simp [g, Prod.ext_iff]
    grind
  grade_sum := by
    intro x
    refine ⟨{0, 1, -1}, ?_⟩
    norm_num [g, Prod.ext_iff]
  mul := m
  unit := (1, 0, 0, 0, 0, 0)
  unit_deg := by simp [g]
  unit_left := by intro x; simp [m]
  unit_right := by intro x; simp [m]
  assoc := assocM
  mul_deg := fun p q x y hx hy => (mulProps p q x y hx hy).1
  graded_comm := fun p q x y hx hy => (mulProps p q x y hx hy).2
  d := 0
  delta := D
  d_deg := by simp
  delta_deg := by
    intro p x hx
    by_cases h : x = 0
    · simp [h]
    rw [← hx]
    rcases parts p x hx h with rfl | rfl | rfl <;> norm_num [g, D]
  d_sq := by simp
  delta_sq := by intro x; simp [D, Prod.ext_iff]
  mixed := by simp
  d_leibniz := by simp
  bv_leibniz := bv

abbrev E := EquivComplex V

lemma diff (w : E) (i : ℕ) : equivDiff A w i = D (w (i+1)) := by
  simp [equivDiff, A, Finsupp.mapRange.linearMap_apply, Finsupp.lcomapDomain_apply,
    Finsupp.comapDomain_apply]

lemma cycle (v : V) : equivDiff A (Finsupp.single 0 v) = 0 := by
  apply Finsupp.ext
  intro i
  simp [diff]

def X : E := Finsupp.single 0 (0, 1, 0, 0, 0, 0)
def Y : E := Finsupp.single 0 (0, 0, 1, 0, 0, 0)

lemma homX : Homogeneous A 1 X := by
  intro i
  cases i <;> simp [X, A, g, Prod.ext_iff]

lemma homY : Homogeneous A 0 Y := by
  intro i
  cases i <;> simp [Y, A, g, Prod.ext_iff]

def coeff (w : E) : ℂ := (w 0).2.2.2.2.2

lemma agree {l : Operations V} (h : IsLift A l) {p q : ℤ} {x y : E}
    (hx : Homogeneous A p x) (hy : Homogeneous A q y)
    (cx : equivDiff A x = 0) (cy : equivDiff A y = 0) :
    coeff (l 1 ![x, y]) = coeff (displayedBracket A x y) := by
  obtain ⟨w, hw⟩ := (h.agrees p q x y hx hy cx cy).2
  have he := congrArg coeff hw
  apply sub_eq_zero.mp
  simpa [coeff, diff, D] using he

end SmallBV
open SmallBV

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319258.main) := by
  rintro ⟨l, hl, _⟩
  have h := hl V A
  have cx : equivDiff A X = 0 := cycle _
  have cy : equivDiff A Y = 0 := cycle _
  have xy : coeff (l V A 1 ![X, Y]) = 1 := by
    rw [agree h homX homY cx cy]
    simp [coeff, displayedBracket, X, Y, A, m, D]
  have yx : coeff (l V A 1 ![Y, X]) = 1 := by
    rw [agree h homY homX cy cx]
    simp [coeff, displayedBracket, X, Y, A, m, D]
  have sk := h.adjacent_skew 1 ![1, 0] ![X, Y] (by
    intro i
    fin_cases i
    · exact homX
    · exact homY) 0 1 rfl
  have sw : ![X, Y] ∘ Equiv.swap (0 : Fin 2) 1 = ![Y, X] := by
    funext i
    fin_cases i <;> simp
  rw [sw] at sk
  have neg : ∀ w : E, coeff (-w) = -coeff w := by intro w; simp [coeff]
  rw [sk] at yx
  norm_num [sign, neg, xy] at yx
