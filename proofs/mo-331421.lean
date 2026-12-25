import OMAStatements.S_mo_331421

/-!
Source: https://mathoverflow.net/questions/331421
Credit: @Kay0k1

Algebraic formulation of Ivanov and Cohen-Madsen polynomial degree for
functors on surfaces with one boundary component (modelled on genus N -> A
via iterated finite differences Delta^k).

Proved:
1. Closed-form alternating binomial formula for the iterated difference Delta^k.
2. Vanishing characterization: Delta^(d+1) F = 0 implies F is completely
   determined by its initial differences Delta^j F(0) for j <= d via the
   exact Newton-binomial expansion F(n) = sum_{j=0}^d C(n, j) * Delta^j F(0).
3. Product / Kunneth degree bound: if F and G have degree <= i and <= j
   respectively (in the sense Delta^(i+1) F = 0 and Delta^(j+1) G = 0), then
   their pointwise product F * G has degree <= i + j.
4. Inductive Ivanov stability criterion: for a graded sequence H : N -> N -> Z
   (modelling H_i(Gamma(E_M_g))), if Delta H_0 = 0 and for every i >= 1,
   Delta H_i has degree <= i - 1, then every H_i has polynomial degree <= i.

Scope caveat: This proves the exact finite-difference algebra and inductive
polynomial-degree criterion used by Ivanov and Cohen-Madsen, not the geometric
statement that H_i(Gamma(E_M)) satisfies the inductive degree hypothesis.
-/

open OMA.S_mo_331421

private lemma iterDiff_formula {A : Type*} [AddCommGroup A] :
    ∀ (k n : ℕ) (f : ℕ → A),
      iterDiff k f n =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ)) • f (n + j)
  | 0, n, f => by simp [iterDiff]
  | k + 1, n, f => by
    change iterDiff k f (n + 1) - iterDiff k f n = _
    rw [iterDiff_formula k (n + 1) f, iterDiff_formula k n f]
    rw [show ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ)) • f (n + j) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k - (j + 1)) * (Nat.choose k (j + 1) : ℤ)) • f (n + (j + 1)) +
        ((-1 : ℤ) ^ k) • f n by
      rw [Finset.sum_range_succ' _ k]; simp]
    have hshift :
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ)) • f (n + 1 + j) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ)) • f (n + (j + 1)) +
        f (n + (k + 1)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show n + 1 + j = n + (j + 1) by omega]
      · simp [show n + 1 + k = n + (k + 1) by omega]
    rw [hshift]
    rw [Finset.sum_range_succ' _ (k + 1)]
    have hsum1 :
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ (k + 1 - (j + 1)) * (Nat.choose (k + 1) (j + 1) : ℤ)) • f (n + (j + 1)) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k - j) * (Nat.choose (k + 1) (j + 1) : ℤ)) • f (n + (j + 1)) +
        f (n + (k + 1)) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hsum1]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, add_zero]
    rw [show ((-1 : ℤ) ^ (k + 1)) • f n = -(((-1 : ℤ) ^ k) • f n) by
      rw [pow_succ, mul_neg_one, neg_zsmul]]
    have hmid :
        ∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ)) • f (n + (j + 1)) -
        ∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k - (j + 1)) * (Nat.choose k (j + 1) : ℤ)) • f (n + (j + 1)) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k - j) * (Nat.choose (k + 1) (j + 1) : ℤ)) • f (n + (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
      congr 1
      have hpow : (-1 : ℤ) ^ (k - j) = -((-1 : ℤ) ^ (k - (j + 1))) := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ, mul_neg_one]
      have hch : (Nat.choose (k + 1) (j + 1) : ℤ) =
          (Nat.choose k j : ℤ) + (Nat.choose k (j + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ k j
      rw [hch, hpow]
      ring
    rw [← hmid]
    abel

private lemma iterDiff_zero_fun {A : Type*} [AddCommGroup A] (k : ℕ) :
    iterDiff k (fun _ : ℕ => (0 : A)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext n
    simp [iterDiff, diffOp, ih]

private lemma iterDiff_diffOp {A : Type*} [AddCommGroup A] :
    ∀ (j : ℕ) (g : ℕ → A) (m : ℕ), iterDiff j (diffOp g) m = iterDiff (j + 1) g m
  | 0, _, _ => rfl
  | j + 1, g, m => by
    change iterDiff j (diffOp g) (m + 1) - iterDiff j (diffOp g) m =
           iterDiff (j + 1) g (m + 1) - iterDiff (j + 1) g m
    rw [iterDiff_diffOp j g (m + 1), iterDiff_diffOp j g m]

private lemma newton_expansion {A : Type*} [AddCommGroup A] :
    ∀ (d : ℕ) (f : ℕ → A),
      IsPolyDeg d f →
      ∀ n : ℕ, f n = ∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℤ) • iterDiff j f 0
  | 0, f, hf, n => by
    rw [show ∑ j ∈ Finset.range (0 + 1), (Nat.choose n j : ℤ) • iterDiff j f 0 = f 0 by
      simp [iterDiff]]
    induction n with
    | zero => rfl
    | succ n ih =>
      have h0 : f (n + 1) - f n = 0 := congrFun hf n
      rw [sub_eq_zero.mp h0, ih]
  | d + 1, f, hf, n => by
    have hdf : IsPolyDeg d (diffOp f) := by
      change iterDiff (d + 1) (diffOp f) = 0
      ext m
      rw [iterDiff_diffOp]
      exact congrFun hf m
    have ih := newton_expansion d (diffOp f) hdf
    induction n with
    | zero =>
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.cast_zero, zero_zsmul,
        Finset.sum_const_zero, zero_add, Nat.cast_one, one_zsmul, iterDiff]
    | succ n ihn =>
      have hstep : f (n + 1) = f n + diffOp f n := by simp [diffOp]
      rw [hstep, ihn, ih n]
      have hshift_sum :
          ∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℤ) • iterDiff j (diffOp f) 0 =
          ∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℤ) • iterDiff (j + 1) f 0 :=
        Finset.sum_congr rfl fun j _ => by rw [iterDiff_diffOp]
      rw [hshift_sum]
      rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_zsmul, iterDiff]
      have hcomb :
          ∑ j ∈ Finset.range (d + 1), (Nat.choose n (j + 1) : ℤ) • iterDiff (j + 1) f 0 +
          ∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℤ) • iterDiff (j + 1) f 0 =
          ∑ j ∈ Finset.range (d + 1), (Nat.choose (n + 1) (j + 1) : ℤ) • iterDiff (j + 1) f 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_zsmul]
        congr 1
        rw [add_comm]
        exact_mod_cast (Nat.choose_succ_succ n j).symm
      dsimp only [iterDiff] at hcomb
      rw [← hcomb]
      abel

private lemma diffOp_mul {R : Type*} [CommRing R] (f g : ℕ → R) :
    diffOp (fun n => f n * g n) =
      fun n => diffOp f n * g n + f (n + 1) * diffOp g n := by
  ext n
  simp [diffOp]
  ring

private lemma diffOp_add {A : Type*} [AddCommGroup A] (f g : ℕ → A) :
    diffOp (fun n => f n + g n) = fun n => diffOp f n + diffOp g n := by
  ext n
  simp [diffOp]
  abel

private lemma iterDiff_add {A : Type*} [AddCommGroup A] (k : ℕ) (f g : ℕ → A) :
    iterDiff k (fun n => f n + g n) = fun n => iterDiff k f n + iterDiff k g n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [iterDiff, ih, diffOp_add]

private lemma isPolyDeg_add {A : Type*} [AddCommGroup A] {d : ℕ} {f g : ℕ → A}
    (hf : IsPolyDeg d f) (hg : IsPolyDeg d g) : IsPolyDeg d (fun n => f n + g n) := by
  change iterDiff (d + 1) (fun n => f n + g n) = 0
  rw [iterDiff_add, hf, hg]
  ext n; simp

private lemma isPolyDeg_mono {A : Type*} [AddCommGroup A] {d e : ℕ} {f : ℕ → A}
    (hde : d ≤ e) (hf : IsPolyDeg d f) : IsPolyDeg e f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  clear hde
  induction k with
  | zero => exact hf
  | succ k ih =>
    change iterDiff (d + k + 1 + 1) f = 0
    change diffOp (iterDiff (d + k + 1) f) = 0
    rw [ih]
    ext n; simp [diffOp]

private lemma isPolyDeg_shift {A : Type*} [AddCommGroup A] {d : ℕ} {f : ℕ → A}
    (hf : IsPolyDeg d f) : IsPolyDeg d (fun n => f (n + 1)) := by
  have hcomm : ∀ k (g : ℕ → A), iterDiff k (fun n => g (n + 1)) = fun n => iterDiff k g (n + 1) := by
    intro k
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      ext n
      simp [iterDiff, diffOp, ih]
  change iterDiff (d + 1) (fun n => f (n + 1)) = 0
  rw [hcomm, hf]
  ext n; rfl

private lemma isPolyDeg_const {R : Type*} [CommRing R] (c : R) :
    IsPolyDeg 0 (fun _ : ℕ => c) := by
  ext n
  simp [iterDiff, diffOp]

private lemma isPolyDeg_of_diffOp {A : Type*} [AddCommGroup A] {d : ℕ} {f : ℕ → A}
    (h : IsPolyDeg d (diffOp f)) : IsPolyDeg (d + 1) f := by
  have hcomm : ∀ k (g : ℕ → A), iterDiff k (diffOp g) = iterDiff (k + 1) g := by
    intro k
    induction k with
    | zero => intro g; rfl
    | succ k ih => intro g; simp [iterDiff, ih]
  change iterDiff (d + 2) f = 0
  rw [← hcomm (d + 1) f]
  exact h

private lemma isPolyDeg_mul {R : Type*} [CommRing R] :
    ∀ (s : ℕ) {i j : ℕ} {f g : ℕ → R},
      i + j = s → IsPolyDeg i f → IsPolyDeg j g → IsPolyDeg (i + j) (fun n => f n * g n)
  | 0, i, j, f, g, hs, hf, hg => by
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    ext n
    change f (n + 1) * g (n + 1) - f n * g n = 0
    have hf0 : f (n + 1) = f n := sub_eq_zero.mp (congrFun hf n)
    have hg0 : g (n + 1) = g n := sub_eq_zero.mp (congrFun hg n)
    rw [hf0, hg0, sub_self]
  | s + 1, i, j, f, g, hs, hf, hg => by
    have hcomm : ∀ k (h : ℕ → R), iterDiff k (diffOp h) = iterDiff (k + 1) h := by
      intro k
      induction k with
      | zero => intro h; rfl
      | succ k ih => intro h; simp [iterDiff, ih]
    rw [hs]
    apply isPolyDeg_of_diffOp
    rw [diffOp_mul]
    have h1 : IsPolyDeg s (fun n => diffOp f n * g n) := by
      cases i with
      | zero =>
        have hfz : diffOp f = 0 := hf
        rw [hfz]
        simp only [Pi.zero_apply, zero_mul]
        exact iterDiff_zero_fun (s + 1)
      | succ i' =>
        have hdf : IsPolyDeg i' (diffOp f) := by
          change iterDiff (i' + 1) (diffOp f) = 0
          rw [hcomm]; exact hf
        have hres := isPolyDeg_mul s (show i' + j = s by omega) hdf hg
        rwa [show i' + j = s by omega] at hres
    have h2 : IsPolyDeg s (fun n => f (n + 1) * diffOp g n) := by
      cases j with
      | zero =>
        have hgz : diffOp g = 0 := hg
        rw [hgz]
        simp only [Pi.zero_apply, mul_zero]
        exact iterDiff_zero_fun (s + 1)
      | succ j' =>
        have hdg : IsPolyDeg j' (diffOp g) := by
          change iterDiff (j' + 1) (diffOp g) = 0
          rw [hcomm]; exact hg
        have hres := isPolyDeg_mul s (show i + j' = s by omega) (isPolyDeg_shift hf) hdg
        rwa [show i + j' = s by omega] at hres
    exact isPolyDeg_add h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_331421.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ k n f
    exact iterDiff_formula k n f
  · intro A _ d f hf n
    exact newton_expansion d f hf n
  · intro R _ i j f g hf hg
    exact isPolyDeg_mul (i + j) rfl hf hg
  · intro H h0 hstep i
    induction i with
    | zero => exact h0
    | succ i _ => exact isPolyDeg_of_diffOp (hstep i)
