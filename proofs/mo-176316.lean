import OMAStatements.S_mo_176316
open OMA.S_mo_176316 Matrix

namespace OMA.H176316

abbrev V := Fin 3 → ZMod 3

def sw (a b x : V) : V := if x = a then b else if x = b then a else x
def qv (a b : V) : V := if a + b ≠ 0 then normalizeVec (a + b) else a
def rv (a b : V) : V := if a - b ≠ 0 then normalizeVec (a - b) else b
def cmv (a b x : V) : V := if a = b then x else sw a b (sw (qv a b) (rv a b) x)

def Qp (p₀ p : PG23Point) : PG23Point :=
  if hq : p₀.vec + p.vec ≠ 0 then mkPoint (p₀.vec + p.vec) hq else p₀
def Rp (p₀ p : PG23Point) : PG23Point :=
  if hr : p₀.vec - p.vec ≠ 0 then mkPoint (p₀.vec - p.vec) hr else p

theorem pt_ext {p q : PG23Point} : p = q ↔ p.vec = q.vec := by
  cases p; cases q; simp

theorem swap_vec (a b x : PG23Point) : (Equiv.swap a b x).vec = sw a.vec b.vec x.vec := by
  rw [Equiv.swap_apply_def, sw]
  by_cases h1 : x = a
  · subst h1; simp
  · have h1' : x.vec ≠ a.vec := fun h => h1 (pt_ext.2 h)
    by_cases h2 : x = b
    · subst h2; simp [h1, h1']
    · have h2' : x.vec ≠ b.vec := fun h => h2 (pt_ext.2 h)
      simp [h1, h1', h2, h2']

theorem Qp_vec (p₀ p : PG23Point) : (Qp p₀ p).vec = qv p₀.vec p.vec := by
  unfold Qp qv; split_ifs <;> rfl

theorem Rp_vec (p₀ p : PG23Point) : (Rp p₀ p).vec = rv p₀.vec p.vec := by
  unfold Rp rv; split_ifs <;> rfl

theorem cm_self (p : PG23Point) : conwayMove p p = 1 := by
  unfold conwayMove; rw [dif_neg (not_not.2 rfl)]

theorem cm_eq {p₀ p : PG23Point} (h : p₀ ≠ p) :
    conwayMove p₀ p = Equiv.swap p₀ p * Equiv.swap (Qp p₀ p) (Rp p₀ p) := by
  unfold conwayMove; rw [dif_pos h]; rfl

theorem cm_vec (p₀ p x : PG23Point) : (conwayMove p₀ p x).vec = cmv p₀.vec p.vec x.vec := by
  by_cases h : p₀ = p
  · subst h
    rw [cm_self, cmv, if_pos rfl]; rfl
  · have h' : p₀.vec ≠ p.vec := fun e => h (pt_ext.2 e)
    rw [cm_eq h, cmv, if_neg h']
    simp only [Equiv.Perm.mul_apply, swap_vec, Qp_vec, Rp_vec]

theorem d6 : ∀ p₀ p x : PG23Point, cmv p₀.vec p.vec (cmv p₀.vec p.vec x.vec) = x.vec ∧
   cmv p₀.vec p.vec x.vec = cmv p.vec p₀.vec x.vec ∧
   cmv p₀.vec p.vec p₀.vec = p.vec ∧ cmv p₀.vec p.vec p.vec = p₀.vec := by decide +kernel

theorem d6b : ∀ p₀ p x : PG23Point, p₀.vec ≠ p.vec →
   (incident x (lineThrough p₀ p) → cmv p₀.vec p.vec x.vec ≠ x.vec) ∧
   (¬ incident x (lineThrough p₀ p) → cmv p₀.vec p.vec x.vec = x.vec) := by decide +kernel

theorem d7 : ∀ p₀ p q : PG23Point, p₀.vec ≠ p.vec → p₀.vec ≠ q.vec → p.vec ≠ q.vec →
   incident q (lineThrough p₀ p) → ∀ x : PG23Point,
   cmv p.vec q.vec (cmv p₀.vec p.vec x.vec) = cmv p₀.vec q.vec x.vec := by decide +kernel

theorem d4 : ∀ p q : PG23Point, p.vec ≠ q.vec →
      incident p (lineThrough p q) ∧ incident q (lineThrough p q) ∧
      ∀ l : PG23Point, incident p l → incident q l → l.vec = (lineThrough p q).vec := by
  decide +kernel

theorem N_cases : ∀ u : V, normalizeVec u = u ∨ normalizeVec u = -u := by decide +kernel
theorem N_neg : ∀ u : V, normalizeVec (-u) = normalizeVec u := by decide +kernel
theorem N_eq : ∀ v w : V, v ≠ 0 → w ≠ 0 → normalizeVec v = normalizeVec w → v = w ∨ v = -w := by
  decide +kernel
theorem N_F5 : ∀ v w : V,
    (normalizeVec (normalizeVec v + normalizeVec w) = normalizeVec (v+w) ∧
      normalizeVec (normalizeVec v - normalizeVec w) = normalizeVec (v-w)) ∨
    (normalizeVec (normalizeVec v + normalizeVec w) = normalizeVec (v-w) ∧
      normalizeVec (normalizeVec v - normalizeVec w) = normalizeVec (v+w)) := by decide +kernel
theorem pt_ne0 : ∀ p : PG23Point, p.vec ≠ 0 := by decide +kernel
theorem pt_neg : ∀ p q : PG23Point, p.vec ≠ -q.vec := by decide +kernel
theorem sum_ne : ∀ p q : PG23Point, p.vec ≠ q.vec →
    p.vec + q.vec ≠ 0 ∧ p.vec - q.vec ≠ 0 ∧ qv p.vec q.vec ≠ rv p.vec q.vec := by decide +kernel

theorem incident_comm (p l : PG23Point) : incident p l ↔ incident l p := by
  unfold incident; simp [mul_comm]

theorem cm_apply_self (a c : PG23Point) : conwayMove a c a = c :=
  pt_ext.2 (by rw [cm_vec]; exact (d6 a c a).2.2.1)

theorem cm_sign (a c : PG23Point) : Equiv.Perm.sign (conwayMove a c) = 1 := by
  by_cases h : a = c
  · subst h; rw [cm_self]; simp
  · have hv : a.vec ≠ c.vec := fun e => h (pt_ext.2 e)
    have hqr : Qp a c ≠ Rp a c := by
      intro e
      apply (sum_ne a c hv).2.2
      rw [← Qp_vec, ← Rp_vec, e]
    rw [cm_eq h, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h, Equiv.Perm.sign_swap hqr]
    rfl

theorem walk_fix : ∀ (w : List PG23Point) (a b : PG23Point), w.getLast? = some b →
    walkPerm a w a = b := by
  intro w
  induction w with
  | nil => intro a b h; simp at h
  | cons c rest ih =>
    intro a b h
    show walkPerm c rest (conwayMove a c a) = b
    rw [cm_apply_self]
    cases rest with
    | nil => simp at h; subst h; rfl
    | cons d rest' =>
      rw [List.getLast?_cons_cons] at h
      exact ih c b h

theorem walk_sign : ∀ (w : List PG23Point) (a : PG23Point), Equiv.Perm.sign (walkPerm a w) = 1 := by
  intro w
  induction w with
  | nil => intro a; simp [walkPerm]
  | cons c rest ih =>
    intro a
    simp only [walkPerm, Equiv.Perm.sign_mul, ih, cm_sign, mul_one]

theorem N_M_N (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (u : V) :
    normalizeVec (M *ᵥ normalizeVec u) = normalizeVec (M *ᵥ u) := by
  rcases N_cases u with e | e
  · rw [e]
  · rw [e, Matrix.mulVec_neg, N_neg]

section
variable (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hM : IsUnit M.det)
include hM

theorem mv_inj {v w : V} (h : M *ᵥ v = M *ᵥ w) : v = w := by
  have := congrArg (fun u => M⁻¹ *ᵥ u) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM] using this

theorem mv_ne (p : PG23Point) : M *ᵥ p.vec ≠ 0 := by
  intro h
  apply pt_ne0 p
  apply mv_inj M hM
  rw [h, Matrix.mulVec_zero]

theorem proj_vec (p : PG23Point) : (projActFun M p).vec = normalizeVec (M *ᵥ p.vec) := by
  unfold projActFun; rw [dif_pos (mv_ne M hM p)]; rfl

theorem proj_inj : Function.Injective (projActFun M) := by
  intro p q h
  have h' := congrArg PG23Point.vec h
  rw [proj_vec M hM, proj_vec M hM] at h'
  rcases N_eq _ _ (mv_ne M hM p) (mv_ne M hM q) h' with e | e
  · exact pt_ext.2 (mv_inj M hM e)
  · rw [← Matrix.mulVec_neg] at e
    exact absurd (mv_inj M hM e) (pt_neg p q)

theorem equivar (p₀ p x : PG23Point) : projActFun M (conwayMove p₀ p x) =
    conwayMove (projActFun M p₀) (projActFun M p) (projActFun M x) := by
  have hinj := proj_inj M hM
  by_cases h : p₀ = p
  · subst h; rw [cm_self, cm_self]; rfl
  · have h' : projActFun M p₀ ≠ projActFun M p := fun e => h (hinj e)
    rw [cm_eq h, cm_eq h']
    simp only [Equiv.Perm.mul_apply]
    rw [← hinj.swap_apply, ← hinj.swap_apply]
    have hv : p₀.vec ≠ p.vec := fun e => h (pt_ext.2 e)
    have hv' : (projActFun M p₀).vec ≠ (projActFun M p).vec := fun e => h' (pt_ext.2 e)
    obtain ⟨s1, s2, -⟩ := sum_ne _ _ hv
    obtain ⟨t1, t2, -⟩ := sum_ne _ _ hv'
    have eQ : (projActFun M (Qp p₀ p)).vec = normalizeVec (M *ᵥ p₀.vec + M *ᵥ p.vec) := by
      rw [proj_vec M hM, Qp_vec, qv, if_pos s1, N_M_N M, Matrix.mulVec_add]
    have eR : (projActFun M (Rp p₀ p)).vec = normalizeVec (M *ᵥ p₀.vec - M *ᵥ p.vec) := by
      rw [proj_vec M hM, Rp_vec, rv, if_pos s2, N_M_N M, Matrix.mulVec_sub]
    have eQ' : (Qp (projActFun M p₀) (projActFun M p)).vec =
        normalizeVec (normalizeVec (M *ᵥ p₀.vec) + normalizeVec (M *ᵥ p.vec)) := by
      rw [Qp_vec, qv, if_pos t1, proj_vec M hM, proj_vec M hM]
    have eR' : (Rp (projActFun M p₀) (projActFun M p)).vec =
        normalizeVec (normalizeVec (M *ᵥ p₀.vec) - normalizeVec (M *ᵥ p.vec)) := by
      rw [Rp_vec, rv, if_pos t2, proj_vec M hM, proj_vec M hM]
    rcases N_F5 (M *ᵥ p₀.vec) (M *ᵥ p.vec) with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · rw [pt_ext.2 (eQ.trans (eQ'.trans f1).symm), pt_ext.2 (eR.trans (eR'.trans f2).symm)]
    · rw [pt_ext.2 (eQ.trans (eR'.trans f2).symm), pt_ext.2 (eR.trans (eQ'.trans f1).symm),
        Equiv.swap_comm (Rp (projActFun M p₀) (projActFun M p))]

end

end OMA.H176316

open OMA.H176316 in
theorem OMA.solution : type_of% @OMA.S_mo_176316.main := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro p q hpq
    obtain ⟨h1, h2, h3⟩ := d4 p q (fun e => hpq (pt_ext.2 e))
    exact ⟨h1, h2, fun l a b => pt_ext.2 (h3 l a b)⟩
  · intro l₁ l₂ hl
    obtain ⟨h1, h2, h3⟩ := d4 l₁ l₂ (fun e => hl (pt_ext.2 e))
    refine ⟨lineThrough l₁ l₂, ⟨(incident_comm _ _).2 h1, (incident_comm _ _).2 h2⟩, ?_⟩
    rintro y ⟨a, b⟩
    exact pt_ext.2 (h3 y ((incident_comm _ _).1 a) ((incident_comm _ _).1 b))
  · intro p₀ p hp
    have hv : p₀.vec ≠ p.vec := fun e => hp (pt_ext.2 e)
    refine ⟨?_, ?_, cm_apply_self _ _, ?_, cm_sign _ _, ?_, ?_⟩
    · ext x : 1
      rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, pt_ext, cm_vec, cm_vec]
      exact (d6 p₀ p x).1
    · ext x : 1
      rw [pt_ext, cm_vec, cm_vec]
      exact (d6 p₀ p x).2.1
    · rw [pt_ext, cm_vec]; exact (d6 p₀ p p).2.2.2
    · intro x hx e
      exact (d6b p₀ p x hv).1 hx (by rw [← cm_vec, e])
    · intro x hx
      rw [pt_ext, cm_vec]; exact (d6b p₀ p x hv).2 hx
  · intro l p₀ p q h1 h2 h3 i1 i2 i3
    have hl := (d4 p₀ p (fun e => h1 (pt_ext.2 e))).2.2 l i1 i2
    have hq : incident q (lineThrough p₀ p) := by
      rw [← pt_ext.2 hl]; exact i3
    ext x : 1
    rw [Equiv.Perm.mul_apply, pt_ext, cm_vec, cm_vec, cm_vec]
    exact d7 p₀ p q (fun e => h1 (pt_ext.2 e)) (fun e => h2 (pt_ext.2 e))
      (fun e => h3 (pt_ext.2 e)) hq x
  · intro p₀ w _ hw
    exact ⟨walk_fix w p₀ p₀ hw, walk_sign w p₀⟩
  · intro M hM
    exact ⟨(Finite.injective_iff_bijective).1 (proj_inj M hM), equivar M hM⟩
