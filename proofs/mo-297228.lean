import OMAStatements.S_mo_297228

open OMA.S_mo_297228

namespace OMA.P297228

/-- underlying scalar of a class -/
def vl {k n d : ℕ} (x : (P k n).M d) : ZMod 2 := Subtype.val (p := fun v => v ∈ H k n d) x

theorem vl_ext {k n d : ℕ} {x y : (P k n).M d} (h : vl x = vl y) : x = y :=
  Subtype.ext (p := fun v => v ∈ H k n d) h

theorem vl_zero {k n d : ℕ} : vl (0 : (P k n).M d) = 0 := rfl

theorem sq_val (k n i d e : ℕ) (x : (P k n).M d) (h : e = d + i) (h' : e ≤ n) :
    vl ((P k n).sq i d e x) = ((d.choose i : ℕ) : ZMod 2) * vl x := by
  have e1 : (P k n).sq i d e = LinearMap.codRestrict (H k n e)
      (((d.choose i : ℕ) : ZMod 2) • (H k n d).subtype) (fun v h'' => by
          have hv : (v : ZMod 2) = 0 := v.2 (by omega)
          simp [hv]) := dif_pos ⟨h, h'⟩
  rw [e1]
  rfl

theorem sq_zero (k n i d e : ℕ) (x : (P k n).M d) (h : ¬ (e = d + i ∧ e ≤ n)) :
    (P k n).sq i d e x = 0 := by
  have e1 : (P k n).sq i d e = 0 := dif_neg h
  rw [e1]
  rfl

theorem two_cases : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide

/-- the generator x^d -/
def gen (k n d : ℕ) (h1 : k ≤ d) (h2 : d ≤ n) : (P k n).M d :=
  (⟨1, fun h => by omega⟩ : H k n d)

theorem vl_gen (k n d : ℕ) (h1 : k ≤ d) (h2 : d ≤ n) : vl (gen k n d h1 h2) = 1 := rfl

theorem gen_ne (k n d : ℕ) (h1 : k ≤ d) (h2 : d ≤ n) : gen k n d h1 h2 ≠ 0 := by
  intro h
  have : vl (gen k n d h1 h2) = 0 := by rw [h]; rfl
  rw [vl_gen] at this
  exact one_ne_zero this

theorem val_ne {k n d : ℕ} {x : (P k n).M d} (h : x ≠ 0) : vl x = 1 := by
  rcases two_cases (vl x) with h0 | h0
  · exact absurd (vl_ext h0) h
  · exact h0

theorem vl_out {k n d : ℕ} (x : (P k n).M d) (h : d < k ∨ n < d) : vl x = 0 :=
  Subtype.property (p := fun v => v ∈ H k n d) x h

theorem out_zero {k n d : ℕ} (x : (P k n).M d) (h : d < k ∨ n < d) : x = 0 :=
  vl_ext (vl_out x h)

/-- the tautological shift -/
theorem shift_eq (k n m d : ℕ) : H k n d = H (k + m) (n + m) (d + m) := by
  ext v
  change (d < k ∨ n < d → v = 0) ↔ (d + m < k + m ∨ n + m < d + m → v = 0)
  simp

def sh (k n m d : ℕ) : (P k n).M d ≃ₗ[ZMod 2] (P (k + m) (n + m)).M (d + m) :=
  LinearEquiv.ofEq (H k n d) (H (k + m) (n + m) (d + m)) (shift_eq k n m d)

theorem vl_sh (k n m d : ℕ) (x : (P k n).M d) : vl (sh k n m d x) = vl x := rfl

/-- congruence form of the isomorphism condition -/
theorem susp_iff (k n m : ℕ) : IsSusp m (P k n) (P (k + m) (n + m)) ↔
    ∀ d i, k ≤ d → d + i ≤ n → ((d.choose i : ℕ) : ZMod 2) = (((d + m).choose i : ℕ) : ZMod 2) := by
  constructor
  · rintro ⟨-, f, hf⟩ d i hd hi
    have hdn : d ≤ n := by omega
    have h1 := hf i d (d + i) (gen k n d hd hdn)
    have g1 : vl (f d (gen k n d hd hdn)) = 1 := by
      apply val_ne
      rw [Ne, LinearEquiv.map_eq_zero_iff]
      exact gen_ne _ _ _ _ _
    have h2 := sq_val (k + m) (n + m) i (d + m) (d + i + m) (f d (gen k n d hd hdn))
      (by omega) (by omega)
    rw [g1, mul_one, ← h1] at h2
    rw [← h2]
    have h3 := sq_val k n i d (d + i) (gen k n d hd hdn) rfl hi
    rw [vl_gen, mul_one] at h3
    rcases two_cases ((d.choose i : ℕ) : ZMod 2) with h0 | h0
    · rw [h0] at h3 ⊢
      have : (P k n).sq i d (d + i) (gen k n d hd hdn) = 0 := vl_ext h3
      rw [this, map_zero]
      rfl
    · rw [h0] at h3 ⊢
      symm
      apply val_ne
      rw [Ne, LinearEquiv.map_eq_zero_iff]
      intro h
      rw [h] at h3
      exact zero_ne_one h3
  · intro h
    refine ⟨fun d hd => ⟨fun a b => ?_⟩, sh k n m, ?_⟩
    · rw [out_zero a (by omega), out_zero b (by omega)]
    · intro i d e x
      by_cases he : e = d + i ∧ e ≤ n
      · apply vl_ext
        rw [vl_sh, sq_val k n i d e x he.1 he.2,
          sq_val (k + m) (n + m) i (d + m) (e + m) _ (by omega) (by omega), vl_sh]
        by_cases hd : k ≤ d
        · rw [h d i hd (by omega)]
        · rw [vl_out x (by omega), mul_zero, mul_zero]
      · rw [sq_zero k n i d e x he, map_zero, sq_zero _ _ _ _ _ _ (by omega)]

theorem even_choose {s m l : ℕ} (h : 2 ^ s ∣ m) (h0 : 0 < l) (h1 : l < 2 ^ s) : 2 ∣ m.choose l := by
  by_contra hc
  obtain ⟨l, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
  rcases m with _ | m
  · simp at hc
  have e := Nat.add_one_mul_choose_eq m l
  have h2 : 2 ^ s ∣ (m + 1).choose (l + 1) * (l + 1) := by
    rw [← e]; exact h.mul_right _
  have cop : Nat.Coprime (2 ^ s) ((m + 1).choose (l + 1)) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hc)
  have := Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_left h2)
  omega

theorem vander {s m : ℕ} (h : 2 ^ s ∣ m) (k i : ℕ) (hi : i < 2 ^ s) :
    (((k + m).choose i : ℕ) : ZMod 2) = ((k.choose i : ℕ) : ZMod 2) := by
  rw [Nat.add_choose_eq, Nat.cast_sum, Finset.sum_eq_single (i, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; exact absurd (by rw [← hab, add_zero]) hne
      · exact h0
    have := (ZMod.natCast_eq_zero_iff _ _).2 (even_choose h hb (by omega))
    push_cast
    simp only [this, mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by first | rfl | simp)) h

theorem vander' {s m : ℕ} (h : 2 ^ s ∣ m) (k : ℕ) :
    (((k + m).choose (2 ^ s) : ℕ) : ZMod 2) =
      ((k.choose (2 ^ s) : ℕ) : ZMod 2) + ((m.choose (2 ^ s) : ℕ) : ZMod 2) := by
  have hp : 0 < 2 ^ s := by positivity
  rw [Nat.add_choose_eq, Nat.cast_sum]
  rw [← Finset.sum_subset (s₁ := {(2 ^ s, 0), (0, 2 ^ s)})]
  · rw [Finset.sum_pair]
    · simp
    · intro h; simp at h
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by first | rfl | simp)
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = 2 ^ s := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hne
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · exact absurd h0 (hne.1 (by omega))
      · exact h0
    have hb' : b < 2 ^ s := by
      by_contra hc
      exact hne.2 (by omega) (by omega)
    have := (ZMod.natCast_eq_zero_iff _ _).2 (even_choose h hb hb')
    push_cast
    simp only [this, mul_zero]

theorem lucas (s u : ℕ) : (((2 ^ s * u).choose (2 ^ s) : ℕ) : ZMod 2) = (u : ZMod 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 ^ (s + 1) * u)
      (k := 2 ^ (s + 1)) (p := 2)
    have e1 : 2 ^ (s + 1) * u = 2 * (2 ^ s * u) := by ring
    have e2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h, e1, e2]
    simp

theorem num (k n m : ℕ) : (∀ d i, k ≤ d → d + i ≤ n →
      ((d.choose i : ℕ) : ZMod 2) = (((d + m).choose i : ℕ) : ZMod 2)) → k ≤ n →
    2 ^ Nat.clog 2 (n - k + 1) ∣ m := by
  intro h hk
  have key : ∀ j, j ≤ Nat.clog 2 (n - k + 1) → 2 ^ j ∣ m := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hd := ih (by omega)
      have hlt : 2 ^ j < n - k + 1 := (Nat.lt_clog_iff_pow_lt one_lt_two).1 (by omega)
      have e := h k (2 ^ j) le_rfl (by omega)
      rw [vander' hd] at e
      obtain ⟨u, rfl⟩ := hd
      rw [lucas] at e
      have hu : (u : ZMod 2) = 0 := by
        have := e.symm
        rwa [add_eq_left] at this
      obtain ⟨w, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hu
      exact ⟨w, by ring⟩
  exact key _ le_rfl

theorem period (k n m : ℕ) (hk : k ≤ n) :
    IsSusp m (P k n) (P (k + m) (n + m)) ↔ 2 ^ Nat.clog 2 (n - k + 1) ∣ m := by
  rw [susp_iff]
  refine ⟨fun h => num k n m h hk, fun h d i hd hi => ?_⟩
  have := Nat.le_pow_clog one_lt_two (n - k + 1)
  exact (vander h d i (by omega)).symm

theorem desusp (k n r : ℕ) (hk : k ≤ n) : (∃ A, Unstable A ∧ IsSusp r A (P k n)) ↔
      r ≤ k ∧ ∀ d i, k ≤ d → d + i ≤ n → Odd (d.choose i) → r + i ≤ d := by
  constructor
  · rintro ⟨A, hA, h1, f, hf⟩
    have hr : r ≤ k := by
      by_contra hc
      have := h1 k (by omega)
      exact gen_ne k n k le_rfl hk (Subsingleton.elim _ _)
    refine ⟨hr, fun d i hd hi ho => ?_⟩
    by_contra hc
    obtain ⟨t, rfl⟩ : ∃ t, d = t + r := ⟨d - r, by omega⟩
    have h2 := hf i t (t + i) ((f t).symm (gen k n (t + r) hd (by omega)))
    rw [hA i t (t + i) (by omega), LinearEquiv.apply_symm_apply] at h2
    have h3 := sq_val k n i (t + r) (t + i + r) (gen k n (t + r) hd (by omega)) (by omega) (by omega)
    rw [← h2] at h3
    rw [vl_gen, mul_one, LinearMap.zero_apply, map_zero, vl_zero] at h3
    have h4 := h3
    have := (ZMod.natCast_eq_zero_iff _ _).1 h4.symm
    rw [← Nat.not_even_iff_odd] at ho
    exact ho (even_iff_two_dvd.2 this)
  · rintro ⟨hr, h⟩
    refine ⟨{ M := fun d => (P k n).M (d + r), acg := fun d => (P k n).acg _,
              mod := fun d => (P k n).mod _, sq := fun i d e => (P k n).sq i (d + r) (e + r),
              sq_deg := fun i d e he => (P k n).sq_deg _ _ _ (by omega) }, ?_, ?_, ?_⟩
    · intro i d e hi
      apply LinearMap.ext
      intro x
      change (P k n).sq i (d + r) (e + r) x = 0
      by_cases he : e + r = d + r + i ∧ e + r ≤ n
      · by_cases hd : k ≤ d + r
        · have : ¬ Odd ((d + r).choose i) := fun ho => by
            have := h (d + r) i hd (by omega) ho
            omega
          rw [Nat.not_odd_iff_even] at this
          have h0 : (((d + r).choose i : ℕ) : ZMod 2) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).2 (even_iff_two_dvd.1 this)
          have h3 := sq_val k n i (d + r) (e + r) x he.1 he.2
          rw [h0, zero_mul] at h3
          exact vl_ext h3
        · rw [out_zero x (by omega), map_zero]
      · exact sq_zero _ _ _ _ _ _ he
    · intro d hd
      exact ⟨fun a b => by rw [out_zero a (by omega), out_zero b (by omega)]⟩
    · exact ⟨fun d => LinearEquiv.refl _ _, fun i d e x => rfl⟩

theorem total (d : ℕ) : (Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) ^ d =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C ((d.choose i : ℕ) : ZMod 2) * Polynomial.X ^ (d + i) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le this
  rw [← pow_mul, ← pow_add, Polynomial.C_eq_natCast, mul_comm]
  congr 2
  omega

end OMA.P297228

open OMA.P297228 in
theorem OMA.solution : type_of% @OMA.S_mo_297228.main := by
  refine ⟨total, period, ?_, desusp, ?_, ?_, ?_⟩
  · intro k n m hn h
    have h1 := (period k n m (by omega)).1 h
    have h2 : 2 ≤ Nat.clog 2 (n - k + 1) := by
      have : 1 < Nat.clog 2 (n - k + 1) := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
      exact this
    exact (pow_dvd_pow 2 h2).trans h1
  · intro r
    rw [desusp 3 5 r (by norm_num)]
    constructor
    · rintro ⟨-, h⟩
      have := h 3 2 le_rfl le_rfl (by decide)
      omega
    · intro hr
      refine ⟨by omega, fun d i h1 h2 ho => ?_⟩
      have hd : d ≤ 5 := by omega
      have hi : i ≤ 2 := by omega
      interval_cases d <;> interval_cases i <;> first | omega | exact absurd ho (by decide)
  · intro h
    have h1 := (susp_iff 2 4 1).1 h 2 1 le_rfl (by norm_num)
    exact absurd h1 (by decide)
  · intro r
    rw [desusp 3 4 r (by norm_num)]
    constructor
    · rintro ⟨-, h⟩
      have := h 3 1 le_rfl le_rfl (by decide)
      omega
    · intro hr
      refine ⟨by omega, fun d i h1 h2 ho => ?_⟩
      have hd : d ≤ 4 := by omega
      have hi : i ≤ 1 := by omega
      interval_cases d <;> interval_cases i <;> first | omega | exact absurd ho (by decide)
