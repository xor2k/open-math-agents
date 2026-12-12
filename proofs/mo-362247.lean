import OMAStatements.S_mo_362247
import Mathlib

open OMA.S_mo_362247

namespace WreathProof

variable {n k : ℕ} {h : 0 < n}

def pureShift (h : 0 < n) (t : Lattice k) : RestrictedWreath n k h :=
  ⟨Quot.mk _ [], t⟩

def bulb (h : 0 < n) (a : Fin n) : RestrictedWreath n k h :=
  ⟨Quot.mk _ [(0, a)], 0⟩

def light (g : RestrictedWreath n k h) (x : Lattice k) : Fin n :=
  Quot.lift (fun L => evalList h L x) (fun _ _ e => e x) g.lamp

lemma extR (a b : RestrictedWreath n k h) (s : a.shift = b.shift)
    (e : ∀ x, light a x = light b x) : a = b := by
  obtain ⟨a,u⟩ := a
  obtain ⟨b,v⟩ := b
  change u = v at s
  subst v
  induction a using Quot.ind with | _ A =>
  induction b using Quot.ind with | _ B =>
  exact congrArg (fun q => RestrictedWreath.mk q u) (Quot.sound e)

lemma shiftMul (a b : RestrictedWreath n k h) :
    (a*b).shift = a.shift + b.shift := rfl

lemma shiftInv (a : RestrictedWreath n k h) : a⁻¹.shift = -a.shift := rfl

lemma pureMul (t u : Lattice k) :
    pureShift h (t + u) = pureShift h t * pureShift h u := rfl

variable [NeZero n]

lemma evAppend (A B : List (Lattice k × Fin n)) (x : Lattice k) :
    evalList h (A ++ B) x = evalList h A x + evalList h B x := by
  induction A with
  | nil => exact (zero_add _).symm
  | cons p A ih =>
    obtain ⟨y,a⟩ := p
    simp only [List.cons_append, evalList, ih]
    split
    · exact (add_assoc a _ _).symm
    · rfl

omit [NeZero n] in
lemma evShift (A : List (Lattice k × Fin n)) (x t : Lattice k) :
    evalList h (A.map fun p => (p.1 + t, p.2)) x = evalList h A (x - t) := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨y,a⟩ := p
    simp only [List.map_cons, evalList, ih, Pi.add_apply, Pi.sub_apply, eq_sub_iff_add_eq]

lemma lightMul (a b : RestrictedWreath n k h) (x : Lattice k) :
    light (a*b) x = light a x + light b (x - a.shift) := by
  obtain ⟨a,u⟩ := a
  obtain ⟨b,v⟩ := b
  induction a using Quot.ind with | _ A =>
  induction b using Quot.ind with | _ B =>
  change evalList h (A ++ B.map fun p => (p.1 + u, p.2)) x =
    evalList h A x + evalList h B (x - u)
  rw [evAppend, evShift]

lemma lightBulb (a : Fin n) (x : Lattice k) :
    light (bulb h a) x = if x = 0 then a else 0 := by
  change evalList h [(0,a)] x = _
  rw [evalList]
  split
  next e =>
    rw [if_pos (funext e).symm]
    exact add_zero a
  next e =>
    rw [if_neg (fun eq => e (congrFun eq.symm))]
    rfl

lemma bound (j : Fin k) (A : List (Lattice k × Fin n)) :
    ∃ b : ℤ, ∀ x : Lattice k, b < x j → evalList h A x = 0 := by
  induction A with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons p A ih =>
    obtain ⟨y,a⟩ := p
    obtain ⟨b,hb⟩ := ih
    refine ⟨max b (y j), fun x hx => ?_⟩
    rw [evalList, if_neg (fun e => by have := e j; omega)]
    exact hb x (by omega)

lemma centerR (hn : 2 ≤ n) (j : Fin k) (z : RestrictedWreath n k h)
    (hz : ∀ g, z*g = g*z) : z = 1 := by
  obtain ⟨b,hb⟩ : ∃ b : ℤ, ∀ x : Lattice k, b < x j → light z x = 0 := by
    obtain ⟨q,t⟩ := z
    induction q using Quot.ind with | _ A => exact bound j A
  have off (x : Lattice k) : light z x = 0 := by
    let y : Lattice k := fun _ => b + 1
    have e := congrArg (fun g => light g x) (hz (pureShift h (x-y)))
    rw [lightMul, lightMul] at e
    change light z x + 0 = 0 + light z (x - (x-y)) at e
    rw [add_zero, zero_add, sub_sub_cancel] at e
    exact e.trans (hb y (by simp [y]))
  apply extR
  · let r : Fin n := ⟨1,hn⟩
    have e := congrArg (fun g => light g z.shift) (hz (bulb h r))
    rw [lightMul, lightMul, off, off, zero_add, add_zero, sub_self,
      lightBulb, lightBulb, if_pos rfl] at e
    change z.shift = 0
    by_contra ne
    rw [if_neg ne] at e
    exact absurd (congrArg Fin.val e) (by change (1 : ℕ) ≠ 0; decide)
  · exact off

lemma torsionR (hn : 2 ≤ n) :
    ∃ a : RestrictedWreath n k h,
      a ^ n = 1 ∧ ∀ m : ℕ, 0 < m → m < n → a ^ m ≠ 1 := by
  let a : RestrictedWreath n k h := bulb h ⟨1,hn⟩
  have pw (m : ℕ) : a^m = (bulb h ⟨m%n, Nat.mod_lt _ h⟩ : RestrictedWreath n k h) := by
    induction m with
    | zero =>
      rw [pow_zero]
      apply extR
      · rfl
      intro x
      rw [lightBulb]
      split <;> rfl
    | succ m ih =>
      rw [pow_succ, ih]
      apply extR
      · rw [shiftMul]
        exact zero_add (0 : Lattice k)
      intro x
      rw [lightMul]
      change light (bulb h _) x + light (bulb h ⟨1,hn⟩) (x - 0) = _
      rw [sub_zero, lightBulb, lightBulb, lightBulb]
      split
      · apply Fin.ext
        exact Nat.mod_add_mod m n 1
      · exact zero_add _
  refine ⟨a, ?_, ?_⟩
  · rw [pw]
    apply extR
    · rfl
    intro x
    rw [lightBulb]
    split
    · exact Fin.ext (Nat.mod_self n)
    · rfl
  · intro m hm lt he
    rw [pw] at he
    have e := congrArg (fun g => light g 0) he
    rw [lightBulb, if_pos rfl] at e
    have v : m % n = 0 := congrArg Fin.val e
    rw [Nat.mod_eq_of_lt lt] at v
    omega

omit [NeZero n] in
lemma centerU (hn : 2 ≤ n) :
    ∃ z : UnrestrictedWreath n k h, z ≠ 1 ∧ ∀ g, z*g = g*z := by
  let r : Fin n := ⟨1,hn⟩
  refine ⟨⟨fun _ => r, 0⟩, ?_, ?_⟩
  · intro e
    have v : (1 : ℕ) = 0 := congrArg (fun g => (g.lamp 0).val) e
    omega
  · intro g
    change UnrestrictedWreath.mk (fun x => r + g.lamp (x - 0)) (0 + g.shift) =
      UnrestrictedWreath.mk (fun x => g.lamp x + r) (g.shift + 0)
    simp [add_comm]

end WreathProof

open WreathProof

theorem OMA.solution : type_of% @OMA.S_mo_362247.main := by
  intro n k hn hk h
  let _ : NeZero n := ⟨by omega⟩
  let j : Fin k := ⟨0,hk⟩
  have cen := centerR (h := h) hn j
  obtain ⟨a,ha,hm⟩ := torsionR (k := k) (h := h) hn
  obtain ⟨z,hz,hc⟩ := centerU (k := k) (h := h) hn
  refine ⟨cen, ⟨?_, a, ha, hm⟩, ?_, ?_, ⟨⟨z,hz,hc⟩, ?_⟩⟩
  · rintro ⟨c,H⟩
    induction c with
    | zero => exact hm 1 (by decide) hn (by simpa using H a (.base a))
    | succ c ih =>
      apply ih
      intro x hx
      apply cen x
      intro y
      have e := H _ (.comm hx y)
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)
  · refine ⟨fun i => pureShift h (fun _ => i), ?_⟩
    rintro u v ⟨g,e⟩
    have s := congrArg RestrictedWreath.shift e
    rw [shiftMul, shiftMul, shiftInv] at s
    have t : v = g.shift j + u + -g.shift j := congrFun s j
    omega
  · let f : ℤ → RestrictedWreath n k h :=
      fun q => pureShift h (fun _ => (1 - (n : ℤ)) * q)
    let φ : RestrictedWreath n k h →* RestrictedWreath n k h :=
      { toFun := fun g => f (g.shift j)
        map_one' := by
          change pureShift h (fun _ : Fin k => (1 - (n : ℤ)) * 0) = 1
          rw [mul_zero]
          rfl
        map_mul' := by
          intro x y
          change pureShift h (fun _ : Fin k => (1 - (n : ℤ)) * (x.shift j + y.shift j)) =
            pureShift h _ * pureShift h _
          rw [← pureMul, mul_add]
          rfl }
    have pos : (0 : ℤ) < n := by omega
    let cls : RestrictedWreath n k h → Fin n := fun x =>
      ⟨(x.shift j % (n : ℤ)).toNat, by
        have := Int.emod_lt_of_pos (x.shift j) pos
        omega⟩
    have val (x : RestrictedWreath n k h) : ((cls x).val : ℤ) = x.shift j % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
    refine ⟨φ, cls, fun r => pureShift h (fun _ => r.val), ?_, ?_⟩
    · intro x y
      have eq : cls x = cls y ↔ (n : ℤ) ∣ y.shift j - x.shift j := by
        rw [← Int.modEq_iff_dvd]
        change _ ↔ x.shift j % (n : ℤ) = y.shift j % (n : ℤ)
        rw [← val, ← val]
        simp [Fin.ext_iff]
      rw [eq]
      constructor
      · rintro ⟨g,e⟩
        subst y
        rw [shiftMul, shiftMul, shiftInv]
        refine ⟨g.shift j, ?_⟩
        change g.shift j + x.shift j + -((1 - (n : ℤ)) * g.shift j) - x.shift j = _
        ring
      · rintro ⟨q,hq⟩
        let g := y * f q * x⁻¹
        have eg : g.shift j = q := by
          unfold g
          rw [shiftMul, shiftMul, shiftInv]
          change y.shift j + (1 - (n : ℤ)) * q + -x.shift j = q
          linear_combination hq
        have ep : φ g = f q := congrArg f eg
        refine ⟨g, ?_⟩
        rw [ep]
        unfold g
        group
    · intro r
      apply Fin.ext
      apply Nat.cast_injective (R := ℤ)
      rw [val]
      change (r.val : ℤ) % (n : ℤ) = _
      exact Int.emod_eq_of_lt (by omega) (by omega)
  · rintro ⟨e,inj,sur⟩
    obtain ⟨x,ex⟩ := sur z
    have hx : x = 1 := cen x fun g => inj (by rw [map_mul, map_mul, ex, hc])
    exact hz (by rw [← ex, hx, map_one])
