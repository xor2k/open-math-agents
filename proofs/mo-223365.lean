import OMAStatements.S_mo_223365

open OMA.S_mo_223365

namespace OMA.Mo223365

private def adj (i j : Fin 6) : Prop := i + 1 = j ∨ j + 1 = i

private instance (i j : Fin 6) : Decidable (adj i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def hex : CoxeterMatrix (Fin 6) where
  M := fun i j => if i = j then 1 else if adj i j then 2 else 0
  isSymm := by
    apply Matrix.IsSymm.ext
    decide
  diagonal i := by simp
  off_diagonal := by decide

private abbrev W := hex.Group
private abbrev cs := hex.toCoxeterSystem
private abbrev s := hex.simple
private abbrev wp := cs.wordProd

@[simp] private theorem wp_nil : wp [] = 1 := cs.wordProd_nil

private theorem wp_cons (i : Fin 6) (w : List (Fin 6)) : wp (i :: w) = s i * wp w :=
  cs.wordProd_cons i w

@[simp] private theorem ss (i : Fin 6) : s i * s i = 1 :=
  cs.simple_mul_simple_self i

@[simp] private theorem si (i : Fin 6) : (s i)⁻¹ = s i := cs.inv_simple i

private theorem comm {i j : Fin 6} (h : adj i j) : s i * s j = s j * s i := by
  have hn : i ≠ j := by
    revert h
    revert j i
    decide
  have hm : hex i j = 2 := by simp [hex, hn, h]
  have hp := cs.simple_mul_simple_pow i j
  change (s i * s j) ^ hex i j = 1 at hp
  rw [hm, pow_two] at hp
  calc
    s i * s j = s i * ((s i * s j) * (s i * s j)) * s j := by rw [hp, mul_one]
    _ = s j * s i := by
      calc
        _ = (s i * s i) * (s j * s i) * (s j * s j) := by group
        _ = _ := by rw [ss, ss, one_mul, mul_one]

/-- The six side normals of a right-angled hexagon for the form
`x² + 3y² - 2t²` have squared length two. -/
private abbrev V := ℤ × ℤ × ℤ

private def nx (i : Fin 6) : ℤ := ![(2 : ℤ), 1, -1, -2, -1, 1] i
private def ny (i : Fin 6) : ℤ := ![(0 : ℤ), 1, 1, 0, -1, -1] i

private def dot (i : Fin 6) (v : V) : ℤ := nx i * v.1 + 3 * ny i * v.2.1 - 2 * v.2.2

private def refl (i : Fin 6) (v : V) : V :=
  (v.1 - dot i v * nx i, v.2.1 - dot i v * ny i, v.2.2 - dot i v)

private theorem norm_normal (i : Fin 6) : nx i ^ 2 + 3 * ny i ^ 2 = 4 := by
  fin_cases i <;> decide

private theorem dot_refl (i j : Fin 6) (v : V) :
    dot i (refl j v) = dot i v - dot j v * (nx i * nx j + 3 * ny i * ny j - 2) := by
  unfold refl dot
  dsimp
  ring

private theorem dot_self (i : Fin 6) (v : V) : dot i (refl i v) = -dot i v := by
  rw [dot_refl]
  have h := norm_normal i
  rw [pow_two, pow_two] at h
  have h' : nx i * nx i + 3 * ny i * ny i - 2 = 2 := by linarith
  rw [h']
  ring

private theorem dot_adj {i j : Fin 6} (h : adj i j) :
    nx i * nx j + 3 * ny i * ny j - 2 = 0 := by
  revert i j
  decide

private theorem refl_sq (i : Fin 6) (v : V) : refl i (refl i v) = v := by
  change
    ((refl i v).1 - dot i (refl i v) * nx i,
      (refl i v).2.1 - dot i (refl i v) * ny i, (refl i v).2.2 - dot i (refl i v)) = v
  rw [dot_self]
  apply Prod.ext
  · dsimp [refl]
    ring
  · apply Prod.ext <;> dsimp [refl] <;> ring

private theorem refl_comm {i j : Fin 6} (h : adj i j) (v : V) :
    refl i (refl j v) = refl j (refl i v) := by
  have h' : adj j i := h.symm
  have di : dot i (refl j v) = dot i v := by rw [dot_refl, dot_adj h, mul_zero, sub_zero]
  have dj : dot j (refl i v) = dot j v := by rw [dot_refl, dot_adj h', mul_zero, sub_zero]
  change
    ((refl j v).1 - dot i (refl j v) * nx i,
      (refl j v).2.1 - dot i (refl j v) * ny i, (refl j v).2.2 - dot i (refl j v)) =
    ((refl i v).1 - dot j (refl i v) * nx j,
      (refl i v).2.1 - dot j (refl i v) * ny j, (refl i v).2.2 - dot j (refl i v))
  rw [di, dj]
  apply Prod.ext
  · dsimp [refl]
    ring
  · apply Prod.ext <;> dsimp [refl] <;> ring

private def rp (i : Fin 6) : Equiv.Perm V :=
  ⟨refl i, refl i, refl_sq i, refl_sq i⟩

private theorem liftable {G : Type*} [Group G] (f : Fin 6 → G)
    (hs : ∀ i, f i * f i = 1) (hc : ∀ i j, adj i j → f i * f j = f j * f i) :
    hex.IsLiftable f := by
  intro i j
  by_cases h : i = j
  · subst j
    simpa [hex] using hs i
  by_cases ha : adj i j
  · have hm : hex i j = 2 := by simp [hex, h, ha]
    rw [hm, pow_two]
    rw [mul_assoc, ← mul_assoc (f j) (f i), hc j i ha.symm, mul_assoc, hs j, mul_one, hs i]
  · simp [hex, h, ha]

private def action : W →* Equiv.Perm V :=
  cs.lift ⟨rp, liftable rp
    (fun i => Equiv.ext (refl_sq i))
    (fun _ _ h => Equiv.ext (refl_comm h))⟩

@[simp] private theorem action_s (i : Fin 6) (v : V) : action (s i) v = refl i v := by
  change action (cs.simple i) v = _
  rw [action, cs.lift_apply_simple]
  rfl

private def future (v : V) : Prop :=
  0 < v.2.2 ∧ v.1 ^ 2 + 3 * v.2.1 ^ 2 < 2 * v.2.2 ^ 2

private theorem cauchy (a b x y : ℤ) :
    (a * x + 3 * b * y)^2 ≤ (a^2 + 3 * b^2) * (x^2 + 3 * y^2) := by
  nlinarith [sq_nonneg (a*y-b*x)]

private theorem refl_future {v : V} (hv : future v) (i : Fin 6) : future (refl i v) := by
  rcases v with ⟨x, y, t⟩
  rcases hv with ⟨ht, hv⟩
  change 0 < t at ht
  change x^2 + 3*y^2 < 2*t^2 at hv
  have hc := cauchy (nx i) (ny i) x y
  rw [norm_normal] at hc
  change 0 < t - (nx i * x + 3 * ny i * y - 2 * t) ∧ _
  constructor
  · by_contra! hh
    have hh' : 3*t ≤ nx i*x + 3*ny i*y := by linarith
    have := pow_le_pow_left₀ (show 0 ≤ 3*t by positivity) hh' 2
    nlinarith
  · suffices he :
        (x - (nx i*x + 3*ny i*y - 2*t)*nx i)^2 +
          3*(y - (nx i*x + 3*ny i*y - 2*t)*ny i)^2 -
          2*(t - (nx i*x + 3*ny i*y - 2*t))^2 = x^2 + 3*y^2 - 2*t^2 by
      change (x - (nx i*x + 3*ny i*y - 2*t)*nx i)^2 +
          3*(y - (nx i*x + 3*ny i*y - 2*t)*ny i)^2 <
          2*(t - (nx i*x + 3*ny i*y - 2*t))^2
      linarith
    generalize hd : (nx i*x + 3*ny i*y - 2*t) = d
    calc
      _ = x^2 + 3*y^2 - 2*t^2
          + d^2 * (nx i^2 + 3*ny i^2 - 2)
          - 2*d*(nx i*x + 3*ny i*y - 2*t) := by ring
      _ = _ := by rw [norm_normal, hd]; ring

private theorem nonadj_normal {i j : Fin 6} (hne : i ≠ j) (h : ¬ adj i j) :
    (nx i + nx j)^2 + 3*(ny i + ny j)^2 ≤ 4 := by
  revert i j
  decide

private theorem opposite_neg {v : V} (hv : future v) {i j : Fin 6} (hne : i ≠ j)
    (h : ¬ adj i j) (hj : 0 < dot j v) : dot i v < 0 := by
  rcases v with ⟨x, y, t⟩
  rcases hv with ⟨ht, hv⟩
  change 0 < t at ht
  change x^2 + 3*y^2 < 2*t^2 at hv
  have hc := cauchy (nx i + nx j) (ny i + ny j) x y
  have hbound := mul_le_mul_of_nonneg_right (nonadj_normal hne h)
    (show 0 ≤ x^2 + 3*y^2 by positivity)
  have hsum : (nx i + nx j)*x + 3*(ny i + ny j)*y < 4*t := by
    by_contra! hh
    have := pow_le_pow_left₀ (show 0 ≤ 4*t by positivity) hh 2
    nlinarith
  change 0 < nx j*x + 3*ny j*y - 2*t at hj
  change nx i*x + 3*ny i*y - 2*t < 0
  linarith

private def base : V := (0, 0, 1)

private theorem word_future (w : List (Fin 6)) : future (action (wp w) base) := by
  induction w with
  | nil => simp only [wp_nil, map_one, Equiv.Perm.one_apply]; norm_num [future, base]
  | cons i w ih =>
    rw [wp_cons, map_mul, Equiv.Perm.mul_apply, action_s]
    exact refl_future ih i

private def shortest (w : List (Fin 6)) : Prop :=
  ∀ v, wp v = wp w → w.length ≤ v.length

private theorem shortest_tail {i : Fin 6} {w : List (Fin 6)} (h : shortest (i :: w)) :
    shortest w := by
  intro v hv
  have hh := h (i :: v) (by simp only [wp_cons, hv])
  simpa using hh

/-- In a shortest word, a reflection sends the endpoint of the remaining word
across its side. Commuting reflections preserve that side. -/
private theorem before_side (w : List (Fin 6)) (i : Fin 6) (h : shortest (i :: w)) :
    dot i (action (wp w) base) < 0 := by
  induction w generalizing i with
  | nil =>
    simp [dot, base]
  | cons j w ih =>
    have hne : i ≠ j := by
      intro he
      subst j
      have hh := h w (by simp only [wp_cons, ← mul_assoc, ss, one_mul])
      simp only [List.length_cons] at hh
      omega
    rw [wp_cons, map_mul, Equiv.Perm.mul_apply, action_s]
    by_cases ha : adj i j
    · have hswap : shortest (j :: i :: w) := by
        intro v hv
        apply h v
        rwa [wp_cons, wp_cons, ← mul_assoc,
          ← comm ha, mul_assoc, ← wp_cons, ← wp_cons] at hv
      rw [dot_refl, dot_adj ha, mul_zero, sub_zero]
      exact ih i (shortest_tail hswap)
    · apply opposite_neg (refl_future (word_future w) j) hne ha
      rw [dot_self]
      exact neg_pos.mpr (ih j (shortest_tail h))

private theorem action_base {g : W} (h : action g base = base) : g = 1 := by
  obtain ⟨w, hw⟩ := cs.wordProd_surjective g
  let P := fun n => ∃ v : List (Fin 6), v.length = n ∧ wp v = g
  have hp : ∃ n, P n := ⟨w.length, w, rfl, hw⟩
  classical
  obtain ⟨v, hv, hvg⟩ := Nat.find_spec hp
  have hs : shortest v := by
    intro u hu
    rw [hv]
    exact Nat.find_min' hp ⟨u, rfl, hu.trans hvg⟩
  cases v with
  | nil => simpa using hvg.symm
  | cons i v =>
    have hn := before_side v i hs
    have hi : 0 < dot i (action g base) := by
      rw [← hvg, wp_cons, map_mul, Equiv.Perm.mul_apply, action_s, dot_self]
      exact neg_pos.mpr hn
    rw [h] at hi
    simp [dot, base] at hi


private def rel {G : Type*} [Group G] (a b c d : G) : G :=
  a * b * a⁻¹ * b⁻¹ * (c * d * c⁻¹ * d⁻¹)

private theorem loop_rel {G : Type*} [Group G] (a b e d : G) :
    rel (a * e⁻¹) (d * b⁻¹) d a = 1 ↔ e * (a⁻¹ * b * a) = b * (d⁻¹ * e * d) := by
  let L := e * (a⁻¹ * b * a)
  let R := b * (d⁻¹ * e * d)
  have he : rel (a * e⁻¹) (d * b⁻¹) d a = (a*d) * (R⁻¹ * L) * (a*d)⁻¹ := by
    dsimp [rel, L, R]
    group
  rw [he, mul_inv_eq_one]
  constructor
  · intro h
    have hh : R⁻¹ * L = 1 := mul_left_cancel (h.trans (mul_one _).symm)
    exact (inv_mul_eq_one.mp hh).symm
  · intro h
    change L = R at h
    rw [h, inv_mul_cancel, mul_one]

private def surfaceHom {G : Type*} [Group G] (f : Fin 4 → G)
    (h : rel (f 0) (f 1) (f 2) (f 3) = 1) : Pi1Sigma2 →* G :=
  PresentedGroup.toGroup (f := f) fun r hr => by
    have hr' : r = genus2Relator := hr
    subst r
    simpa only [genus2Relator, map_mul, map_inv, FreeGroup.lift_apply_of, rel] using h

@[simp] private theorem surfaceHom_of {G : Type*} [Group G] (f : Fin 4 → G)
    (h : rel (f 0) (f 1) (f 2) (f 3) = 1) (i : Fin 4) :
    surfaceHom f h (PresentedGroup.of i) = f i :=
  PresentedGroup.toGroup.of _

private def g (i : Fin 4) : Pi1Sigma2 := PresentedGroup.of i

private theorem g_rel : rel (g 0) (g 1) (g 2) (g 3) = 1 := by
  change PresentedGroup.mk _ genus2Relator = 1
  apply PresentedGroup.one_of_mem
  simp

private def aW : W := s 2 * s 0
private def bW : W := s 3 * s 1
private def eW : W := s 4 * s 0
private def dW : W := s 5 * s 1

private theorem loop_comm (i j k : Fin 6) (hij : adj i j) (hik : adj i k) :
    Commute (s i) (s j * s k) :=
  (show Commute (s i) (s j) from comm hij).mul_right (comm hik)

private theorem loop_conj (i j : Fin 6) (v : W) (h : Commute (s i) v) :
    s j * v * s j = (s i * s j)⁻¹ * v * (s i * s j) := by
  calc
    _ = s j * (s i * s i) * v * s j := by rw [ss, mul_one]
    _ = s j * s i * (s i * v) * s j := by group
    _ = _ := by rw [h.eq, mul_inv_rev, si, si]; group

private theorem loopsW : eW * (aW⁻¹ * bW * aW) = bW * (dW⁻¹ * eW * dW) := by
  have hb : s 0 * bW * s 0 = aW⁻¹ * bW * aW :=
    loop_conj 2 0 bW (loop_comm 2 3 1 (by decide) (by decide))
  have he : s 1 * eW * s 1 = dW⁻¹ * eW * dW :=
    loop_conj 5 1 eW (loop_comm 5 4 0 (by decide) (by decide))
  rw [← hb, ← he]
  calc
    _ = s 4 * (s 0 * s 0) * bW * s 0 := by unfold eW; group
    _ = s 4 * s 3 * (s 1 * s 0) := by rw [ss, mul_one]; unfold bW; group
    _ = s 3 * s 4 * (s 0 * s 1) := by
      rw [comm (show adj 4 3 by decide), comm (show adj 1 0 by decide)]
    _ = s 3 * (s 1 * s 1) * eW * s 1 := by rw [ss, mul_one]; unfold eW; group
    _ = _ := by unfold bW; group

private def sides (i : Fin 4) : Fin 6 × Fin 6 :=
  match i.val with
  | 0 => (2, 4)
  | 1 => (5, 3)
  | 2 => (5, 1)
  | _ => (2, 0)

private def genW (i : Fin 4) : W := s (sides i).1 * s (sides i).2

private theorem genW_rel : rel (genW 0) (genW 1) (genW 2) (genW 3) = 1 := by
  have hh (i j k : Fin 6) : (s i * s k) * (s j * s k)⁻¹ = s i * s j := by
    rw [mul_inv_rev, si, si]
    calc
      _ = s i * (s k * s k) * s j := by group
      _ = _ := by rw [ss, mul_one]
  have ha : aW * eW⁻¹ = genW 0 := hh 2 4 0
  have hb : dW * bW⁻¹ = genW 1 := hh 5 3 1
  rw [← ha, ← hb]
  exact (loop_rel _ _ _ _).mpr loopsW

private def toW : Pi1Sigma2 →* W :=
  surfaceHom genW genW_rel

private abbrev S := Pi1Sigma2
private def aS : S := g 3
private def dS : S := g 2
private def bS : S := (g 1)⁻¹ * dS
private def eS : S := (g 0)⁻¹ * aS
private def cS : S := aS⁻¹ * bS * aS
private def fS : S := dS⁻¹ * eS * dS

private theorem loopsS : eS * cS = bS * fS := by
  apply (loop_rel _ _ _ _).mp
  have ha : aS * eS⁻¹ = g 0 := by unfold eS; group
  have hb : dS * bS⁻¹ = g 1 := by unfold bS; group
  rw [ha, hb]
  exact g_rel

/-- The two colors of the sides give four states. The edge labels multiply along
paths, and the commuting squares are compatible with the surface relation. -/
private abbrev State := Bool × Bool × S

private def signed (a : S) (b : Bool) : S := if b then a⁻¹ else a

@[simp] private theorem signed_inv (a : S) (b : Bool) :
    signed a (!b) = (signed a b)⁻¹ := by
  cases b <;> simp [signed]

private def hor (l : Bool → S) : Equiv.Perm State where
  toFun q := (!q.1, q.2.1, q.2.2 * signed (l q.2.1) q.1)
  invFun q := (!q.1, q.2.1, q.2.2 * signed (l q.2.1) q.1)
  left_inv q := by simp [mul_assoc]
  right_inv q := by simp [mul_assoc]

private def ver (m : Bool → S) : Equiv.Perm State where
  toFun q := (q.1, !q.2.1, q.2.2 * signed (m q.1) q.2.1)
  invFun q := (q.1, !q.2.1, q.2.2 * signed (m q.1) q.2.1)
  left_inv q := by simp [mul_assoc]
  right_inv q := by simp [mul_assoc]

private theorem hor_sq (l : Bool → S) : hor l * hor l = 1 :=
  Equiv.ext (hor l).left_inv

private theorem ver_sq (m : Bool → S) : ver m * ver m = 1 :=
  Equiv.ext (ver m).left_inv

private theorem path_square (l m : Bool → S) (h : l false * m true = m false * l true) :
    ver m * hor l = hor l * ver m := by
  have h10 : (l false)⁻¹ * m false = m true * (l true)⁻¹ := by
    calc
      _ = (l false)⁻¹ * (m false * l true) * (l true)⁻¹ := by group
      _ = _ := by rw [← h]; group
  have h01 : l true * (m true)⁻¹ = (m false)⁻¹ * l false := by
    calc
      _ = (m false)⁻¹ * (m false * l true) * (m true)⁻¹ := by group
      _ = _ := by rw [← h]; group
  have h11 : (l true)⁻¹ * (m false)⁻¹ = (m true)⁻¹ * (l false)⁻¹ := by
    simpa only [mul_inv_rev] using (congrArg Inv.inv h).symm
  apply Equiv.ext
  rintro ⟨x, y, z⟩
  cases x <;> cases y <;>
    simp [Equiv.Perm.mul_apply, hor, ver, signed, mul_assoc, h, h10, h01, h11]

private def pathGen (i : Fin 6) : Equiv.Perm State :=
  match i.val with
  | 0 => hor (fun _ => 1)
  | 1 => ver (fun _ => 1)
  | 2 => hor (fun _ => aS)
  | 3 => ver (fun x => if x then cS else bS)
  | 4 => hor (fun y => if y then fS else eS)
  | _ => ver (fun _ => dS)

private theorem pathGen_comm (i j : Fin 6) (h : adj i j) :
    pathGen i * pathGen j = pathGen j * pathGen i := by
  have hp : ∀ i j : Fin 6, adj i j →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 4 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
      (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := by decide
  rcases hp i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    norm_num [pathGen, Fin.val_ofNat]
    first | apply path_square | (symm; apply path_square)
    first | exact loopsS | simp [cS, fS, mul_assoc]

private def paths : W →* (Equiv.Perm State)ᵐᵒᵖ :=
  cs.lift ⟨fun i => MulOpposite.op (pathGen i), liftable _
    (by intro i; apply MulOpposite.unop_injective
        change pathGen i * pathGen i = 1
        fin_cases i <;> simp [pathGen, hor_sq, ver_sq])
    (by intro i j h; apply MulOpposite.unop_injective; exact pathGen_comm j i h.symm)⟩

@[simp] private theorem paths_s (i : Fin 6) :
    (paths (s i)).unop = pathGen i := by
  change (paths (cs.simple i)).unop = _
  rw [paths, cs.lift_apply_simple]
  rfl

private theorem gen_paths (i : Fin 4) (z : S) :
    (paths (genW i)).unop (false, false, z) = (false, false, z * g i) := by
  fin_cases i <;>
    norm_num [genW, sides, Equiv.Perm.mul_apply, Fin.val_ofNat,
      pathGen, hor, ver, signed, bS, eS, aS, dS, mul_assoc] <;> rfl

private theorem path_eval (u : S) :
    ∀ z : S, (paths (toW u)).unop (false, false, z) = (false, false, z * u) := by
  let H : Subgroup S :=
    { carrier := {u | ∀ z : S, (paths (toW u)).unop (false, false, z) = (false, false, z * u)}
      one_mem' := by intro z; simp
      mul_mem' := by
        intro a b ha hb z
        change ∀ z : S, _ at ha hb
        rw [map_mul, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, ha, hb, mul_assoc]
      inv_mem' := by
        intro a ha z
        change ∀ z : S, _ at ha
        rw [map_inv, map_inv, MulOpposite.unop_inv]
        apply (paths (toW a)).unop.injective
        change _ = (paths (toW a)).unop (false, false, z * a⁻¹)
        rw [ha]
        simp }
  exact PresentedGroup.generated_by _ H (fun i => by
    change ∀ z : S, (paths (surfaceHom genW _ (PresentedGroup.of i))).unop _ = _
    rw [surfaceHom_of]
    exact gen_paths i) u

private theorem toW_inj : Function.Injective toW := by
  intro u v h
  have hh := (path_eval u 1).symm.trans ((congrArg (fun w : W =>
    (paths w).unop (false, false, (1 : S))) h).trans (path_eval v 1))
  simpa using congrArg (fun st : State => st.2.2) hh


private abbrev Mat := Matrix (Fin 2) (Fin 2) GaussianInt
private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) GaussianInt
private abbrev PSL := Matrix.ProjectiveSpecialLinearGroup (Fin 2) GaussianInt

/-- The matrices are products of the Gaussian half-turns at the hexagon's vertices. -/
private def genMat (i : Fin 4) : Mat :=
  match i.val with
  | 0 => !![⟨1, -8⟩, ⟨-13, -7⟩; ⟨-5, -1⟩, ⟨-5, 8⟩]
  | 1 => !![⟨-4, 9⟩, ⟨14, 10⟩; ⟨5, -1⟩, ⟨0, -9⟩]
  | 2 => !![⟨-3, 0⟩, ⟨1, -1⟩; ⟨1, 1⟩, ⟨-1, 0⟩]
  | _ => !![⟨-2, -1⟩, ⟨-2, -2⟩; ⟨-1, 1⟩, ⟨-2, 1⟩]

private def genSL (i : Fin 4) : SL :=
  ⟨genMat i, by fin_cases i <;> decide⟩

private abbrev mat : SL →* Mat := Matrix.SpecialLinearGroup.coeMonoidHom

private theorem genSL_rel : rel (genSL 0) (genSL 1) (genSL 2) (genSL 3) = 1 := by
  apply Matrix.SpecialLinearGroup.coeMonoidHom_injective
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private def toSL : S →* SL := surfaceHom genSL genSL_rel

/-- Coordinates for the Lorentz form are realized in the traceless Gaussian matrices.
The four generator matrices act by conjugation as the corresponding reflection words. -/
private def encode : V → Mat
  | (x, y, t) =>
    !![⟨2*x-2*t, -4*x-6*y+8*t⟩, ⟨-7*x-9*y+12*t, -3*x-9*y+8*t⟩;
       ⟨-3*x-3*y+4*t, -x+3*y⟩, ⟨-2*x+2*t, 4*x+6*y-8*t⟩]

private theorem encode_inj : Function.Injective encode := by
  rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ h
  have h₁ := congrArg (fun M : Mat => (M 0 0).re) h
  have h₂ := congrArg (fun M : Mat => (M 0 0).im) h
  have h₃ := congrArg (fun M : Mat => (M 1 0).im) h
  change 2*x-2*t = 2*x'-2*t' at h₁
  change -4*x-6*y+8*t = -4*x'-6*y'+8*t' at h₂
  change -x+3*y = -x'+3*y' at h₃
  have hx : x = x' := by omega
  have hy : y = y' := by omega
  have ht : t = t' := by omega
  subst x' y' t'
  rfl

set_option maxHeartbeats 1000000 in
private theorem gen_intertwine (i : Fin 4) (v : V) :
    genMat i * encode v = encode (action (genW i) v) * genMat i := by
  have h : action (genW i) v = refl (sides i).1 (refl (sides i).2 v) := by
    rw [genW, map_mul, Equiv.Perm.mul_apply, action_s, action_s]
  rw [h]
  have nx5 : (![2, 1, -1, -2, -1, 1] : Fin 6 → ℤ) 5 = 1 := rfl
  have ny5 : (![0, 1, 1, 0, -1, -1] : Fin 6 → ℤ) 5 = -1 := rfl
  obtain ⟨x, y, t⟩ := v
  apply Matrix.ext
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    apply Zsqrtd.ext <;>
    norm_num [sides, genMat, encode, refl, dot, nx, ny, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.vecHead, Matrix.vecTail, Fin.val_ofNat, nx5, ny5] <;> ring

private theorem mat_inv (a : SL) : mat a * mat a⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

private def conjugate (a : SL) (M : Mat) : Mat := mat a * M * mat a⁻¹

private theorem conjugate_one (M : Mat) : conjugate 1 M = M := by
  simp [conjugate]

private theorem conjugate_mul (a b : SL) (M : Mat) :
    conjugate (a * b) M = conjugate a (conjugate b M) := by
  simp only [conjugate, map_mul, mul_inv_rev, mul_assoc]

private theorem intertwine (u : S) :
    ∀ v, conjugate (toSL u) (encode v) = encode (action (toW u) v) := by
  let H : Subgroup S :=
    { carrier := {u | ∀ v, conjugate (toSL u) (encode v) = encode (action (toW u) v)}
      one_mem' := by intro v; simp [conjugate_one]
      mul_mem' := by
        intro a b ha hb v
        change ∀ v : V, _ at ha hb
        rw [map_mul, map_mul, map_mul, conjugate_mul, Equiv.Perm.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha v
        change ∀ v : V, _ at ha
        simp only [map_inv]
        have h := congrArg (conjugate (toSL a)⁻¹) (ha ((action (toW a))⁻¹ v))
        have hfix : action (toW a) ((action (toW a))⁻¹ v) = v :=
          (action (toW a)).apply_symm_apply v
        rw [hfix] at h
        simpa only [← conjugate_mul, inv_mul_cancel, conjugate_one] using h.symm }
  exact PresentedGroup.generated_by _ H (fun i => by
    change ∀ v, conjugate (surfaceHom genSL genSL_rel (PresentedGroup.of i)) (encode v) =
      encode (action (surfaceHom genW genW_rel (PresentedGroup.of i)) v)
    rw [surfaceHom_of, surfaceHom_of]
    intro v
    unfold conjugate
    change genMat i * encode v * mat (genSL i)⁻¹ = _
    rw [gen_intertwine, mul_assoc]
    change _ * (mat (genSL i) * mat (genSL i)⁻¹) = _
    rw [mat_inv, mul_one]) u

private def rho : S →* PSL :=
  (QuotientGroup.mk' (Subgroup.center SL)).comp toSL

private theorem rho_inj : Function.Injective rho := by
  apply (injective_iff_map_eq_one rho).mpr
  intro u hu
  have hc : toSL u ∈ Subgroup.center SL := (QuotientGroup.eq_one_iff _).mp hu
  obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hm : mat (toSL u) = Matrix.scalar (Fin 2) r := hr.symm
  have hcomm : mat (toSL u) * encode base = encode base * mat (toSL u) := by
    rw [hm]
    exact (Matrix.scalar_commute r (Commute.all r) _).eq
  have h := intertwine u base
  rw [conjugate, hcomm, mul_assoc, mat_inv, mul_one] at h
  have hW := action_base (encode_inj h.symm)
  apply toW_inj
  simpa only [map_one] using hW

end OMA.Mo223365

theorem OMA.solution : type_of% @OMA.S_mo_223365.main := by
  exact ⟨Mo223365.rho, Mo223365.rho_inj⟩
