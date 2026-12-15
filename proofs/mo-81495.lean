import OMAStatements.S_mo_81495
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_mo_81495

namespace CartanProof

private def u (t : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => t * u t (n + 1) - u t n

private theorem powers (a b : Int) (n : Nat) :
    mat2PowInt (cartanCoxInt a b) n =
      let f := u (a * b - 2)
      ⟨f (n + 1) + f n, a * f n, -b * f n, f (n + 1) - (a * b - 1) * f n⟩ := by
  induction n with
  | zero => simp [u, mat2PowInt, mat2OneInt]
  | succ n ih =>
    rw [mat2PowInt, ih]
    change mat2MulInt _ _ = ⟨u _ (n + 2) + _, _, _, _⟩
    rw [show u (a * b - 2) (n + 2) =
      (a * b - 2) * u (a * b - 2) (n + 1) - u (a * b - 2) n from rfl]
    simp only [cartanCoxInt, cartanS1Int, cartanS2Int, mat2MulInt, Mat2.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

private theorem period_iff {a b : Int} (h : a ≠ 0 ∨ b ≠ 0) (n : Nat) :
    mat2PowInt (cartanCoxInt a b) n = mat2OneInt ↔
      u (a * b - 2) n = 0 ∧ u (a * b - 2) (n + 1) = 1 := by
  rw [powers]
  simp only [mat2OneInt, Mat2.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂, h₃, _⟩
    have hz : u (a * b - 2) n = 0 := by
      rcases h with ha | hb
      · exact (mul_eq_zero.mp h₂).resolve_left ha
      · exact (mul_eq_zero.mp h₃).resolve_left (neg_ne_zero.mpr hb)
    exact ⟨hz, by simpa [hz] using h₁⟩
  · rintro ⟨h₀, h₁⟩
    simp [h₀, h₁]

private theorem growth (t : Int) (ht : 2 ≤ t.natAbs) (n : Nat) :
    (u t n).natAbs < (u t (n + 1)).natAbs := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    have h := Nat.mul_le_mul_right (u t (n + 1)).natAbs ht
    rw [← Int.natAbs_mul] at h
    change (u t (n + 1)).natAbs < (t * u t (n + 1) - u t n).natAbs
    omega

private theorem no_period {a b : Int} (h : a ≠ 0 ∨ b ≠ 0)
    (ht : 2 ≤ (a * b - 2).natAbs) (n : Nat) (hn : 1 ≤ n) :
    mat2PowInt (cartanCoxInt a b) n ≠ mat2OneInt := by
  intro he
  have hz := ((period_iff h n).mp he).1
  cases n with
  | zero => omega
  | succ k =>
    have hg := growth _ ht k
    rw [hz] at hg
    omega

private theorem nonzero {a b : Int} (h : a * b ≠ 0) : a ≠ 0 ∨ b ≠ 0 :=
  Or.inl fun ha => h (by rw [ha, zero_mul])

private theorem minimal (a b : Int) (m : Nat) (hm : 1 ≤ m)
    (hne : cartanCoxInt a b ≠ mat2OneInt)
    (hp : mat2PowInt (cartanCoxInt a b) m = mat2OneInt)
    (hmin : ∀ k : Nat, 1 ≤ k → k < m → mat2PowInt (cartanCoxInt a b) k ≠ mat2OneInt) :
    m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  have hm1 : m ≠ 1 := by
    rintro rfl
    have hOne (X : Mat2 Int) : mat2PowInt X 1 = X := by
      cases X
      simp [mat2PowInt, mat2MulInt, mat2OneInt]
    exact hne ((hOne _).symm.trans hp)
  have bound (k : Nat) (hk : 1 ≤ k)
      (he : mat2PowInt (cartanCoxInt a b) k = mat2OneInt) : m ≤ k :=
    le_of_not_gt fun h => hmin k hk h he
  by_cases hz : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have := bound 2 (by decide) (by decide)
    omega
  have h : a ≠ 0 ∨ b ≠ 0 := by omega
  have ht : (a * b - 2).natAbs < 2 :=
    lt_of_not_ge fun ht => no_period h ht m hm hp
  have hs : a * b = 1 ∨ a * b = 2 ∨ a * b = 3 := by omega
  rcases hs with h₁ | h₂ | h₃
  · have := bound 3 (by decide) (by rw [period_iff h, h₁]; decide)
    omega
  · have := bound 4 (by decide) (by rw [period_iff h, h₂]; decide)
    omega
  · have := bound 6 (by decide) (by rw [period_iff h, h₃]; decide)
    have hm5 : m ≠ 5 := by
      intro he
      rw [period_iff h, h₃, he] at hp
      exact (by decide : ¬ (u (3 - 2) 5 = 0 ∧ u (3 - 2) (5 + 1) = 1)) hp
    omega

private theorem descent (y : Nat) : ∀ x : Nat, 0 < y → x * x ≠ 5 * (y * y) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hy he
    have h5 : Nat.Prime 5 := by decide
    have hd : 5 ∣ x * x := ⟨_, he⟩
    obtain ⟨z, rfl⟩ := (h5.dvd_or_dvd hd).elim id id
    have he' : y * y = 5 * (z * z) := by nlinarith
    have hz : 0 < z := by
      by_contra! h
      have : z = 0 := by omega
      subst z
      nlinarith
    have hlt : z < y := by nlinarith
    exact ih z hlt y hz he'

private theorem quadratic (p q : Int) (hq : q ≠ 0) :
    p * p - 3 * p * q + q * q ≠ 0 := by
  intro h
  have he : (2 * p - 3 * q) * (2 * p - 3 * q) = 5 * (q * q) := by linarith
  have ha := congrArg Int.natAbs he
  simp only [Int.natAbs_mul] at ha
  exact descent q.natAbs (2 * p - 3 * q).natAbs (Int.natAbs_pos.mpr hq) ha

private theorem allD5 (P : D5 → Prop)
    (h : ∀ k : Fin 5, ∀ b : Bool, P ⟨k, b⟩) : ∀ x, P x :=
  fun x => h x.rot x.refl

private theorem pairsD5 (P : D5 → D5 → Prop)
    (h : ∀ i : Fin 5, ∀ b : Bool, ∀ j : Fin 5, ∀ c : Bool, P ⟨i, b⟩ ⟨j, c⟩) :
    ∀ x y, P x y :=
  fun x y => h x.rot x.refl y.rot y.refl

end CartanProof

open CartanProof

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_81495.main := by
  refine ⟨⟨?_, ?_, ?_, minimal, quadratic⟩, ?_, ?_, ?_⟩
  · intro a b
    simp only [mat2PowInt, mat2TrInt, mat2DetInt, cartanCoxInt, cartanS1Int,
      cartanS2Int, mat2OneInt, mat2MulInt, Mat2.mk.injEq]
    repeat' first | constructor | ring
  · intro a b he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have ha := (mul_eq_zero.mp h).elim id he.mpr
      have hb := he.mp ha
      subst a
      subst b
      decide
    all_goals
      intro h
      have hn : a ≠ 0 ∨ b ≠ 0 := nonzero (by omega)
      simp only [ne_eq, period_iff hn, h]
      decide
  · intro a b h₀ h₁ h₂ h₃
    exact no_period (nonzero h₀) (by omega)
  · decide +kernel
  · refine ⟨by decide, ?_, by decide, by decide, by decide, ?_, by decide +kernel, ?_⟩
    · apply allD5
      decide +kernel
    · apply pairsD5
      decide +kernel
    · apply allD5
      decide +kernel
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
    · intro x y
      refine ⟨rfl, rfl, ?_⟩
      simp only [fibMul, FibRing.mk.injEq]
      constructor <;> ring
    · intro x y z
      simp only [fibMul, FibRing.mk.injEq]
      constructor <;> ring
