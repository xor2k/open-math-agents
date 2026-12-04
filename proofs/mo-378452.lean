import OMAStatements.S_mo_378452
import Mathlib.NumberTheory.SumTwoSquares

open OMA.S_mo_378452

theorem oma_add_descend (Q : QModel) (n : ℕ) (x y : Q.M)
    (h : Q.add x y = num Q n) :
    ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a + b = n := by
  induction n generalizing y with
  | zero =>
    rcases Q.pred y with hy | ⟨z, hy⟩
    · have hx : x = num Q 0 := by rwa [hy, Q.az] at h
      exact ⟨0, 0, hx, hy, rfl⟩
    · rw [hy, Q.asu] at h
      exact (Q.nz _ h).elim
  | succ n ih =>
    rcases Q.pred y with hy | ⟨z, hy⟩
    · rw [hy, Q.az] at h
      exact ⟨n + 1, 0, h, hy, rfl⟩
    · rw [hy, Q.asu, num] at h
      obtain ⟨a, b, ha, hb, hab⟩ := ih z (Q.inj h)
      exact ⟨a, b + 1, ha, hy.trans (congrArg Q.succ hb), congrArg Nat.succ hab⟩

theorem oma_square_descend (Q : QModel) (n : ℕ) (x : Q.M)
    (h : Q.mul x x = num Q n) : ∃ a : ℕ, x = num Q a := by
  rcases Q.pred x with hx | ⟨z, hz⟩
  · exact ⟨0, hx⟩
  · have hh : Q.add (Q.mul x z) x = num Q n := by
      calc
        Q.add (Q.mul x z) x = Q.mul x (Q.succ z) := (Q.msu x z).symm
        _ = Q.mul x x := congrArg (Q.mul x) hz.symm
        _ = num Q n := h
    obtain ⟨_, a, _, ha, _⟩ := oma_add_descend Q n _ _ hh
    exact ⟨a, ha⟩

theorem oma_num_inj (Q : QModel) : Function.Injective (num Q) := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact (Q.nz _ h.symm).elim
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact (Q.nz _ h).elim
    | succ b => exact congrArg Nat.succ (ih (Q.inj h))

theorem oma_num_add (Q : QModel) (a b : ℕ) :
    Q.add (num Q a) (num Q b) = num Q (a + b) := by
  induction b with
  | zero => exact Q.az _
  | succ b ih =>
    rw [num, Q.asu, ih]
    rfl

theorem oma_num_mul (Q : QModel) (a b : ℕ) :
    Q.mul (num Q a) (num Q b) = num Q (a * b) := by
  induction b with
  | zero => exact Q.mz _
  | succ b ih =>
    rw [num, Q.msu, ih, oma_num_add, Nat.mul_succ]

theorem oma_two_squares (n : ℕ) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = n) ↔
      ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n) := by
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b, hab.symm⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b, hab.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_378452.main := by
  intro Q n
  have descend : ∀ x y, represents Q n x y →
      ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a ^ 2 + b ^ 2 = n := by
    intro x y h
    obtain ⟨c, d, hc, hd, _⟩ := oma_add_descend Q n _ _ h
    obtain ⟨a, ha⟩ := oma_square_descend Q c x hc
    obtain ⟨b, hb⟩ := oma_square_descend Q d y hd
    refine ⟨a, b, ha, hb, oma_num_inj Q ?_⟩
    simpa only [represents, ha, hb, oma_num_mul, oma_num_add, pow_two] using h
  refine ⟨descend, ?_⟩
  rw [← oma_two_squares]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a, b, _, _, hab⟩ := descend x y h
    exact ⟨a, b, hab⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨num Q a, num Q b, ?_⟩
    simpa only [represents, oma_num_mul, oma_num_add, pow_two] using congrArg (num Q) hab
