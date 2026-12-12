import OMAStatements.S_mo_323943
import Mathlib

namespace OMA.Aux323943

def lv (N : ℕ) (x : ℕ) (y : ℕ) : ℕ :=
  if hx : x < N then
    Nat.rec (motive := fun _ => ℕ) (x + 1)
      (fun _ acc => if h : x < acc ∧ acc ≤ N then lv N acc (x + 1) else 0) (y - 1)
  else y
termination_by N - x
decreasing_by omega

theorem lv_ge {N x : ℕ} (h : N ≤ x) (y : ℕ) : lv N x y = y := by
  rw [lv]; simp [show ¬ x < N by omega]

theorem lv_one {N x : ℕ} (h : x < N) : lv N x 1 = x + 1 := by
  rw [lv]; simp [h]

theorem lv_succ {N x y : ℕ} (h : x < N) (hy : 1 ≤ y) :
    lv N x (y + 1) = if x < lv N x y ∧ lv N x y ≤ N then lv N (lv N x y) (x + 1) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  conv_lhs => rw [lv]
  conv_rhs => rw [lv]
  simp [h]

theorem lv_range (N : ℕ) : ∀ x, x < N → ∀ y, 1 ≤ y → x < lv N x y ∧ lv N x y ≤ N := by
  intro x
  induction' hk : N - x using Nat.strong_induction_on with k ih generalizing x
  intro hx y hy
  induction y with
  | zero => omega
  | succ y ihy =>
    rcases Nat.eq_zero_or_pos y with rfl | hy'
    · rw [lv_one hx]; omega
    · rw [lv_succ hx hy']
      obtain ⟨h1, h2⟩ := ihy hy'
      rw [if_pos ⟨h1, h2⟩]
      rcases lt_or_eq_of_le h2 with h3 | h3
      · have := ih (N - lv N x y) (by omega) (lv N x y) rfl h3 (x + 1) (by omega)
        omega
      · rw [h3, lv_ge le_rfl]; omega

theorem lv_rec {N x y : ℕ} (h : x < N) (hy : 1 ≤ y) :
    lv N x (y + 1) = lv N (lv N x y) (x + 1) := by
  rw [lv_succ h hy, if_pos (lv_range N x h y hy)]

theorem lv_periodic {N x p : ℕ} (h : x < N) (hp : 1 ≤ p) (hN : lv N x p = N) :
    ∀ y, 1 ≤ y → lv N x (y + p) = lv N x y := by
  intro y hy
  induction y with
  | zero => omega
  | succ y ihy =>
    rcases Nat.eq_zero_or_pos y with rfl | hy'
    · rw [show 0 + 1 + p = p + 1 by omega, lv_rec h hp, hN, lv_ge le_rfl, lv_one h]
    · rw [show y + 1 + p = (y + p) + 1 by omega, lv_rec h (by omega), ihy hy', lv_rec h hy']

def pr (N z : ℕ) : ℕ := (z - 1) % N + 1

def HP (N : ℕ) : Prop := ∀ x, 1 ≤ x → x ≤ N → lv N x N = N

theorem pr_le {N z : ℕ} (hN : 0 < N) : 1 ≤ pr N z ∧ pr N z ≤ N := by
  unfold pr; have := Nat.mod_lt (z - 1) hN; omega

theorem pr_eq_self {N z : ℕ} (h1 : 1 ≤ z) (h2 : z ≤ N) : pr N z = z := by
  unfold pr; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem pr_add {N z : ℕ} (h1 : 1 ≤ z) : pr N (z + N) = pr N z := by
  unfold pr; rw [show z + N - 1 = z - 1 + N by omega, Nat.add_mod_right]

theorem pr_succ {N z : ℕ} (hN : 0 < N) (h1 : 1 ≤ z) :
    pr N (z + 1) = if pr N z < N then pr N z + 1 else 1 := by
  unfold pr
  have := Nat.mod_lt (z - 1) hN
  rw [show z + 1 - 1 = (z - 1) + 1 by omega]
  split_ifs with h
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have h' : (z - 1) % N = N - 1 := by omega
    rw [Nat.add_mod, h']
    rcases Nat.lt_or_ge 1 N with h2 | h2
    · rw [Nat.mod_eq_of_lt (a := 1) h2, show N - 1 + 1 = N by omega, Nat.mod_self]
    · have : N = 1 := by omega
      subst this; simp

theorem lv_hom {N : ℕ} (hN : 0 < N) (hH : HP N) :
    ∀ x, 1 ≤ x → x ≤ 2 * N → ∀ y, 1 ≤ y →
      pr N (lv (2 * N) x y) = lv N (pr N x) (pr N y) := by
  intro x
  induction' hk : 2 * N - x using Nat.strong_induction_on with k ih generalizing x
  intro hx1 hx2 y hy
  rcases eq_or_lt_of_le hx2 with rfl | hx
  · rw [lv_ge le_rfl, show pr N (2 * N) = N by unfold pr; rw [show 2 * N - 1 = (N - 1) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega, lv_ge le_rfl]
  have hu := pr_le (N := N) (z := x) hN
  induction y with
  | zero => omega
  | succ y ihy =>
    rcases Nat.eq_zero_or_pos y with rfl | hy'
    · rw [lv_one hx, pr_succ hN hx1, show pr N (0 + 1) = 1 by unfold pr; simp]
      split_ifs with h
      · rw [lv_one h]
      · rw [show pr N x = N by omega, lv_ge le_rfl]
    · rw [lv_rec hx hy']
      have hr := lv_range (2 * N) x hx y hy'
      rw [ih (2 * N - lv (2 * N) x y) (by omega) _ rfl (by omega) hr.2 (x + 1) (by omega),
        ihy hy', pr_succ hN hx1, pr_succ hN hy']
      have hw := pr_le (N := N) (z := y) hN
      split_ifs with h1 h2 h2
      · rw [lv_rec h1 hw.1]
      · rw [show pr N y = N by omega, hH _ hu.1 hu.2, lv_ge le_rfl, lv_one h1]
      · rw [show pr N x = N by omega, lv_ge le_rfl, lv_one h2, lv_ge le_rfl]
      · rw [show pr N x = N by omega, lv_ge le_rfl, show pr N y = N by omega, lv_ge le_rfl]

theorem lv_mul_top {M x p : ℕ} (h : x < M) (hp : 1 ≤ p) (hM : lv M x p = M) :
    ∀ k, 1 ≤ k → lv M x (k * p) = M := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ihk =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hM
    · rw [Nat.succ_mul, lv_periodic h hp hM _ (by nlinarith), ihk hk']

theorem lv_dvd {M x p : ℕ} (h : x < M) (hp : 1 ≤ p) (hM : lv M x p = M)
    (hmin : ∀ y, 1 ≤ y → y < p → lv M x y ≠ M) : ∀ y, 1 ≤ y → lv M x y = M → p ∣ y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro hy hyM
  rcases lt_trichotomy y p with h1 | rfl | h1
  · exact absurd hyM (hmin y hy h1)
  · exact dvd_rfl
  · have e := lv_periodic h hp hM (y - p) (by omega)
    rw [show y - p + p = y by omega] at e
    have := ih (y - p) (by omega) (by omega) (by rw [← e, hyM])
    have := (Nat.dvd_add_right this).2 (dvd_refl p)
    rwa [show y - p + p = y by omega] at this

theorem lv_upper {N : ℕ} (hN : 0 < N) (hH : HP N) {b : ℕ} (hb1 : 1 ≤ b) (hb : b < N)
    {z : ℕ} (hz : 1 ≤ z) : lv (2 * N) (N + b) z = N + lv N b (pr N z) := by
  have e := lv_hom hN hH (N + b) (by omega) (by omega) z hz
  have r := lv_range (2 * N) (N + b) (by omega) z hz
  have : pr N (N + b) = b := by
    rw [add_comm, pr_add hb1, pr_eq_self hb1 hb.le]
  rw [this] at e
  rw [← e]
  unfold pr
  rw [show lv (2 * N) (N + b) z - 1 = (lv (2 * N) (N + b) z - 1 - N) + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem HP_double {N : ℕ} (hN : 0 < N) (hH : HP N) : HP (2 * N) := by
  intro x hx1 hx2
  rcases eq_or_lt_of_le hx2 with rfl | hx
  · exact lv_ge le_rfl _
  have hu := pr_le (N := N) (z := x) hN
  set u := pr N x with hu_def
  have hex : ∃ p, 1 ≤ p ∧ lv N u p = N := ⟨N, hN, hH u hu.1 hu.2⟩
  classical
  let p := Nat.find hex
  have hp : 1 ≤ p ∧ lv N u p = N := Nat.find_spec hex
  have hmin : ∀ y, 1 ≤ y → y < p → lv N u y ≠ N := fun y hy hyp h =>
    Nat.find_min hex hyp ⟨hy, h⟩
  have hpN : p ∣ N := by
    rcases eq_or_lt_of_le hu.2 with h | h
    · have : p = N := by
        rw [h, lv_ge le_rfl] at hp
        exact hp.2
      rw [this]
    · exact lv_dvd h hp.1 hp.2 hmin N hN (hH u hu.1 hu.2)
  obtain ⟨k, hk⟩ := hpN
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have e := lv_hom hN hH x hx1 hx2 p hp.1
  rw [pr_eq_self hp.1 (by rw [hk]; nlinarith), hp.2] at e
  have r := lv_range (2 * N) x hx p hp.1
  have hc : lv (2 * N) x p = N ∨ lv (2 * N) x p = 2 * N := by
    unfold pr at e
    have := Nat.mod_lt (lv (2 * N) x p - 1) hN
    rcases lt_or_ge (lv (2 * N) x p) (N + 1) with h | h
    · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
    · rw [show lv (2 * N) x p - 1 = (lv (2 * N) x p - 1 - N) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e
      omega
  rcases hc with hc | hc
  · have hxN : x < N := by omega
    have hux : u = x := by rw [hu_def, pr_eq_self hx1 hxN.le]
    rw [hux] at hp hmin
    have key : ∀ j, 1 ≤ j → j ≤ p → lv (2 * N) x (p + j) = N + lv N x j := by
      intro j hj1 hj2
      induction j with
      | zero => omega
      | succ j ihj =>
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · rw [show p + (0 + 1) = p + 1 by omega, lv_rec hx hp.1, hc, lv_one hxN]
          have e2 := lv_hom hN hH N hN (by omega) (x + 1) (by omega)
          have r2 := lv_range (2 * N) N (by omega) (x + 1) (by omega)
          rw [pr_eq_self (z := N) hN le_rfl, lv_ge le_rfl, pr_eq_self (z := x + 1) (by omega) (by omega)] at e2
          unfold pr at e2
          rw [show lv (2 * N) N (x + 1) - 1 = (lv (2 * N) N (x + 1) - 1 - N) + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e2
          omega
        · rw [show p + (j + 1) = (p + j) + 1 by omega, lv_rec hx (by omega), ihj hj' (by omega)]
          have rb := lv_range N x hxN j hj'
          have hb : lv N x j < N := lt_of_le_of_ne rb.2 (hmin j hj' (by omega))
          rw [lv_upper hN hH (by omega) hb (by omega), pr_eq_self (by omega) (by omega),
            lv_rec hxN hj']
    have h2p' : lv (2 * N) x (2 * p) = 2 * N := by
      rw [two_mul p, key p hp.1 le_rfl, hp.2]; ring
    have e3 : k * (2 * p) = 2 * N := by rw [hk]; ring
    have := lv_mul_top hx (by omega) h2p' k hk1
    rwa [e3] at this
  · have := lv_mul_top hx hp.1 hc (2 * k) (by omega)
    rwa [show 2 * k * p = 2 * N by rw [hk]; ring] at this

theorem HP_pow (n : ℕ) : HP (2 ^ n) := by
  induction n with
  | zero => intro x h1 h2; rw [lv_ge (by simpa using h1)]
  | succ n ih => rw [pow_succ, mul_comm]; exact HP_double (by positivity) ih

theorem lv_ld {N : ℕ} (hH : HP N) : ∀ x, 1 ≤ x → x ≤ N → ∀ y, 1 ≤ y → y ≤ N → ∀ z, 1 ≤ z → z ≤ N →
    lv N x (lv N y z) = lv N (lv N x y) (lv N x z) := by
  intro x
  induction' hk : N - x using Nat.strong_induction_on with k ih generalizing x
  intro hx1 hx2
  rcases eq_or_lt_of_le hx2 with rfl | hx
  · intro y _ _ z _ _; rw [lv_ge le_rfl, lv_ge le_rfl, lv_ge le_rfl]
  intro y
  induction' hk' : N - y using Nat.strong_induction_on with k' ihy generalizing y
  intro hy1 hy2
  rcases eq_or_lt_of_le hy2 with rfl | hy
  · intro z _ _; rw [lv_ge le_rfl, hH x hx1 hx2, lv_ge le_rfl]
  intro z hz1 hz2
  induction z with
  | zero => omega
  | succ z ihz =>
    rcases Nat.eq_zero_or_pos z with rfl | hz'
    · rw [lv_one hy, lv_rec hx hy1, lv_one hx]
    · have rz := lv_range N y hy z hz'
      have ra := lv_range N x hx y hy1
      have rb := lv_range N x hx z hz'
      rw [lv_rec hy hz', ihy (N - lv N y z) (by omega) _ rfl (by omega) rz.2 (y + 1) (by omega) (by omega),
        ihz hz' (by omega), lv_rec hx hy1, lv_rec hx hz']
      rw [← ih (N - lv N x y) (by omega) _ rfl (by omega) ra.2 _ (by omega) rb.2 (x + 1) (by omega) (by omega)]

theorem lv_bd {N x y : ℕ} (hx1 : 1 ≤ x) (hx : x ≤ N) (hy1 : 1 ≤ y) (hy : y ≤ N) :
    1 ≤ lv N x y ∧ lv N x y ≤ N := by
  rcases eq_or_lt_of_le hx with rfl | h
  · rw [lv_ge le_rfl]; exact ⟨hy1, hy⟩
  · have := lv_range N x h y hy1; omega

def lop (n : ℕ) (x y : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨lv (2 ^ n) (x.val + 1) (y.val + 1) - 1, by
    have := lv_bd (N := 2 ^ n) (x := x.val + 1) (y := y.val + 1) (by omega)
      (by have := x.isLt; omega) (by omega) (by have := y.isLt; omega)
    omega⟩

theorem lop_val (n : ℕ) (x y : Fin (2 ^ n)) :
    (lop n x y).val + 1 = lv (2 ^ n) (x.val + 1) (y.val + 1) := by
  have := lv_bd (N := 2 ^ n) (x := x.val + 1) (y := y.val + 1) (by omega)
    (by have := x.isLt; omega) (by omega) (by have := y.isLt; omega)
  unfold lop; dsimp only; omega

theorem lop_ld (n : ℕ) (x y z : Fin (2 ^ n)) :
    lop n x (lop n y z) = lop n (lop n x y) (lop n x z) := by
  apply Fin.ext
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  have h := lv_ld (HP_pow n) (x.val + 1) (by omega) (by omega) (y.val + 1) (by omega) (by omega)
    (z.val + 1) (by omega) (by omega)
  have e1 := lop_val n y z; have e2 := lop_val n x y; have e3 := lop_val n x z
  have e4 := lop_val n x (lop n y z); have e5 := lop_val n (lop n x y) (lop n x z)
  rw [e1] at e4; rw [e2, e3] at e5; omega

theorem lop_succ (n : ℕ) (x : Fin (2 ^ n)) (h : 0 < 2 ^ n) :
    (lop n x ⟨0, h⟩).val = (x.val + 1) % 2 ^ n := by
  have e := lop_val n x ⟨0, h⟩
  simp only [zero_add] at e
  rcases lt_or_ge (x.val + 1) (2 ^ n) with h1 | h1
  · rw [lv_one h1] at e; rw [Nat.mod_eq_of_lt h1]; omega
  · have hx : x.val + 1 = 2 ^ n := by have := x.isLt; omega
    rw [hx, lv_ge le_rfl] at e; rw [hx, Nat.mod_self]; omega

def A (n : ℕ) : OMA.S_mo_323943.LaverAlg where
  size := 2 ^ n
  size_pos := by positivity
  op := lop n
  one := ⟨0, by positivity⟩
  abs := ⟨2 ^ n - 1, by have : 0 < 2 ^ n := by positivity
                        omega⟩
  left_distrib := lop_ld n
  abs_left := by
    intro x
    have hp : 0 < 2 ^ n := by positivity
    apply Fin.ext
    have e := lop_val n ⟨2 ^ n - 1, by omega⟩ x
    simp only at e
    rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega, lv_ge le_rfl] at e
    omega
  abs_right := by
    intro x
    have hp : 0 < 2 ^ n := by positivity
    apply Fin.ext
    have e := lop_val n x ⟨2 ^ n - 1, by omega⟩
    simp only at e
    rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega,
      HP_pow n _ (by omega) (by have := x.isLt; omega)] at e
    show _ = 2 ^ n - 1
    omega

theorem uniq (N : ℕ) (hN : 0 < N) (op : Fin N → Fin N → Fin N)
    (hLD : ∀ x y z, op x (op y z) = op (op x y) (op x z))
    (hs : ∀ x, (op x ⟨0, hN⟩).val = (x.val + 1) % N) :
    ∀ k, ∀ x : Fin N, N - x.val = k → ∀ m (hm : m < N),
      (op x ⟨m, hm⟩).val + 1 = lv N (x.val + 1) (m + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hk m
  induction m with
  | zero =>
    intro hm
    rw [hs x]
    rcases lt_or_ge (x.val + 1) N with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, zero_add, lv_one h1]
    · have hx : x.val + 1 = N := by have := x.isLt; omega
      rw [hx, Nat.mod_self, zero_add, lv_ge le_rfl]
  | succ m ihm =>
    intro hm
    have hm' : m < N := by omega
    have hy : op ⟨m, hm'⟩ ⟨0, hN⟩ = ⟨m + 1, hm⟩ :=
      Fin.ext (by rw [hs]; exact Nat.mod_eq_of_lt hm)
    rw [← hy, hLD]
    have e1 := ihm hm'
    rcases lt_or_ge (x.val + 1) N with h1 | h1
    · have hz : op x ⟨0, hN⟩ = ⟨x.val + 1, h1⟩ := Fin.ext (by rw [hs]; exact Nat.mod_eq_of_lt h1)
      rw [hz]
      have r := lv_range N (x.val + 1) h1 (m + 1) (by omega)
      have := ih (N - (op x ⟨m, hm'⟩).val) (by omega) (op x ⟨m, hm'⟩) rfl (x.val + 1) h1
      rw [this, e1]
      exact (lv_rec h1 (show 1 ≤ m + 1 by omega)).symm
    · have hx : x.val + 1 = N := by have := x.isLt; omega
      have hz : op x ⟨0, hN⟩ = ⟨0, hN⟩ := Fin.ext (by rw [hs, hx, Nat.mod_self])
      rw [hz, hs, hx, lv_ge le_rfl]
      rw [hx, lv_ge le_rfl] at e1
      rw [Nat.mod_eq_of_lt (by omega)]; omega

def phi2 (X : OMA.S_mo_323943.LaverAlg) : Fin 2 := if X.size = 1 then 0 else 1

theorem phi2_le (X Y : OMA.S_mo_323943.LaverAlg) (h : Y.size = 1 → X.size = 1) :
    (phi2 X).val ≤ (phi2 Y).val := by
  unfold phi2; split_ifs with h1 h2 h2 <;> simp_all

open OMA.S_mo_323943 in
theorem final : type_of% @OMA.S_mo_323943.main := by
  have sub0 : ∀ a b : Fin (A 0).size, a = b := fun a b =>
    Fin.ext (by have h1 : a.val < 1 := a.isLt; have h2 : b.val < 1 := b.isLt; omega)
  have hquot : ∀ n, IsQuotient (A n) (A (n + 1)) := by
    intro n
    have hp : 0 < 2 ^ n := by positivity
    refine ⟨⟨fun i => ⟨i.val % 2 ^ n, Nat.mod_lt _ hp⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro a b
      apply Fin.ext
      show (lop (n + 1) a b).val % 2 ^ n =
        (lop n ⟨a.val % 2 ^ n, Nat.mod_lt _ hp⟩ ⟨b.val % 2 ^ n, Nat.mod_lt _ hp⟩).val
      have ha : a.val < 2 ^ (n + 1) := a.isLt
      have hb : b.val < 2 ^ (n + 1) := b.isLt
      have h1 := lop_val (n + 1) a b
      have h2 := lop_val n ⟨a.val % 2 ^ n, Nat.mod_lt _ hp⟩ ⟨b.val % 2 ^ n, Nat.mod_lt _ hp⟩
      simp only at h2
      have h3 := lv_hom (N := 2 ^ n) hp (HP_pow n) (a.val + 1) (by omega)
        (by rw [pow_succ] at ha; omega) (b.val + 1) (by omega)
      rw [show 2 * 2 ^ n = 2 ^ (n + 1) by ring] at h3
      unfold pr at h3
      simp only [Nat.add_sub_cancel] at h3
      rw [← h1, Nat.add_sub_cancel] at h3
      omega
    · apply Fin.ext; show 0 % 2 ^ n = 0; simp
    · apply Fin.ext
      show (2 ^ (n + 1) - 1) % 2 ^ n = 2 ^ n - 1
      rw [pow_succ, show 2 ^ n * 2 - 1 = (2 ^ n - 1) + 2 ^ n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · intro y
      have hy : y.val < 2 ^ n := y.isLt
      refine ⟨⟨y.val, by show y.val < 2 ^ (n + 1); rw [pow_succ]; omega⟩, Fin.ext ?_⟩
      show y.val % 2 ^ n = y.val
      exact Nat.mod_eq_of_lt hy
  have quotA0 : ∀ X, IsQuotient (A 0) X := by
    intro X
    exact ⟨⟨fun _ => (A 0).one, fun _ _ => sub0 _ _, rfl, sub0 _ _⟩,
      fun y => ⟨X.one, sub0 _ _⟩⟩
  have inA : ∀ m, InClassA A (A m) := fun m =>
    ⟨m, A m, ⟨⟨id, fun _ _ => rfl, rfl, rfl⟩, Function.injective_id⟩,
      ⟨⟨id, fun _ _ => rfl, rfl, rfl⟩, Function.surjective_id⟩⟩
  refine ⟨A, fun n => ⟨rfl, rfl, rfl, fun x => lop_succ n x _⟩, ?_, hquot, ?_,
    fun X _ => quotA0 X, ?_, ?_, ?_⟩
  · intro n op₁ op₂ h₁ h₂ s₁ s₂
    funext x y
    apply Fin.ext
    have hp : 0 < 2 ^ n := by positivity
    have u1 := uniq (2 ^ n) hp op₁ h₁ s₁ _ x rfl y.val y.isLt
    have u2 := uniq (2 ^ n) hp op₂ h₂ s₂ _ x rfl y.val y.isLt
    simp only [Fin.eta] at u1 u2
    omega
  · intro c ⟨x, y, hxy, _⟩
    exact absurd (sub0 x y) hxy
  · intro lam φ ⟨_, _, hq, _⟩
    exact ⟨fun X hX => hq _ _ (inA 0) hX (quotA0 X),
      fun n => hq _ _ (inA n) (inA (n + 1)) (hquot n)⟩
  · refine ⟨fun _ => 0, ⟨fun k => ⟨A 0, inA 0, Subsingleton.elim _ _⟩,
      fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩, ?_⟩
    exact ⟨1, 0, fun _ _ => 1, fun _ _ => false, fun _ _ => by simp, fun _ _ => le_rfl,
      fun _ _ => by simp⟩
  · refine ⟨phi2, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨A 0, inA 0, by simp [phi2, A]⟩
      · exact ⟨A 1, inA 1, by simp [phi2, A]⟩
    · rintro X Y - - ⟨f, hf⟩
      apply phi2_le
      intro hY
      have hcard := Fintype.card_le_of_injective _ hf
      simp only [Fintype.card_fin] at hcard
      have hpos := X.size_pos; omega
    · rintro X Y - - ⟨f, hf⟩
      apply phi2_le
      intro hY
      have hcard := Fintype.card_le_of_surjective _ hf
      simp only [Fintype.card_fin] at hcard
      have hpos := X.size_pos; omega
    · rintro X Y - - ⟨f, hf⟩
      apply phi2_le
      intro hY
      by_contra hX
      have hX2 : 2 ≤ X.size := by have := X.size_pos; omega
      have e0 := hf ⟨0, by omega⟩ (Fin.ext (by
        have h1 := (f.toFun ⟨0, by omega⟩).isLt; have h2 := Y.one.isLt; omega))
      have e1 := hf ⟨1, by omega⟩ (Fin.ext (by
        have h1 := (f.toFun ⟨1, by omega⟩).isLt; have h2 := Y.one.isLt; omega))
      have := congrArg Fin.val (e0.trans e1.symm)
      simp at this
    · exact ⟨1, 0, fun _ _ => 1, fun X Y => decide ((phi2 X).val < (phi2 Y).val),
        fun _ _ => by simp, fun _ _ => le_rfl, fun _ _ => by simp⟩

end OMA.Aux323943

theorem OMA.solution : type_of% @OMA.S_mo_323943.main := OMA.Aux323943.final
