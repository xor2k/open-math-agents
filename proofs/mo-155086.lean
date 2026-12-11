import OMAStatements.S_mo_155086
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_155086_proof

open OMA.S_mo_155086
open scoped Matrix

private lemma bil_zero_left {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (hB : IsBilinear B) (y : V) : B 0 y = 0 := by
  simpa using hB.2.1 0 0 y

private lemma bil_zero_right {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (hB : IsBilinear B) (x : V) : B x 0 = 0 := by
  simpa using hB.2.2.2 0 x 0

private lemma bil_sum_left {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (hB : IsBilinear B) {ι : Type*} (s : Finset ι) (f : ι → V) (y : V) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun x => B x y
      map_add' := fun x₁ x₂ => hB.1 x₁ x₂ y
      map_smul' := fun c x => by simpa using hB.2.1 c x y }
  exact map_sum L f s

private lemma bil_sum_right {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (hB : IsBilinear B) {ι : Type*} (s : Finset ι) (x : V) (f : ι → V) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun y => B x y
      map_add' := fun y₁ y₂ => hB.2.2.1 x y₁ y₂
      map_smul' := fun c y => by simpa using hB.2.2.2 c x y }
  exact map_sum L f s

private lemma alt_skew {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (hB : IsBilinear B) (halt : ∀ x, B x x = 0) (x y : V) : B x y = - B y x := by
  have h := halt (x + y)
  rw [hB.1, hB.2.2.1, hB.2.2.1, halt x, halt y] at h
  linarith

private lemma lie_zero_left {V : Type*} [AddCommGroup V] [Module ℝ V] {br : V → V → V}
    (hbr : IsLieBracket br) (y : V) : br 0 y = 0 := by
  simpa using hbr.2.1 0 0 y

private lemma lie_zero_right {V : Type*} [AddCommGroup V] [Module ℝ V] {br : V → V → V}
    (hbr : IsLieBracket br) (x : V) : br x 0 = 0 := by
  simpa using hbr.2.2.2.1 0 x 0

private lemma lie_skew {V : Type*} [AddCommGroup V] [Module ℝ V] {br : V → V → V}
    (hbr : IsLieBracket br) (x y : V) : br x y = - br y x := by
  have h := hbr.2.2.2.2.1 (x + y)
  rw [hbr.1, hbr.2.2.1, hbr.2.2.1, hbr.2.2.2.2.1 x, hbr.2.2.2.2.1 y] at h
  exact eq_neg_of_add_eq_zero_left (by simpa using h)

private lemma part1_reductive :
    ∀ (Z S : Type) [AddCommGroup Z] [Module ℝ Z] [AddCommGroup S] [Module ℝ S]
      (brS : S → S → S),
      IsLieBracket brS → IsPerfectLie brS →
      ∀ (ω : (Z × S) → (Z × S) → ℝ),
        IsCE2Cocycle (fun a b : Z × S => ((0 : Z), brS a.2 b.2)) ω →
        (∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 ∧ ω (0, s) (z, 0) = 0) ∧
        (∀ (z₁ z₂ : Z) (s₁ s₂ : S),
          ω (z₁, s₁) (z₂, s₂) = ω (z₁, 0) (z₂, 0) + ω (0, s₁) (0, s₂)) ∧
        (∀ (z : Z) (s : S),
          (z, s) ∈ sympKernel ω ↔
            z ∈ sympKernel (fun a b => ω (a, 0) (b, 0)) ∧
            s ∈ sympKernel (fun a b => ω (0, a) (0, b))) := by
  intro Z S _ _ _ _ brS hbrS hperf ω hω
  have hcross : ∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 ∧ ω (0, s) (z, 0) = 0 := by
    intro z s
    have hcomm (x y : S) : ω (0, brS x y) (z, 0) = 0 := by
      have hc := hω.2.2 (0, x) (0, y) (z, 0)
      change ω (0, brS x y) (z, 0) + ω (0, brS y 0) (0, x) +
        ω (0, brS 0 x) (0, y) = 0 at hc
      rw [lie_zero_right hbrS, lie_zero_left hbrS] at hc
      change ω (0, brS x y) (z, 0) + ω (0 : Z × S) (0, x) +
        ω (0 : Z × S) (0, y) = 0 at hc
      simpa only [bil_zero_left hω.1, add_zero] using hc
    obtain ⟨k, x, y, rfl⟩ := hperf s
    have hsum : ((0 : Z), ∑ i : Fin k, brS (x i) (y i)) =
        ∑ i : Fin k, ((0 : Z), brS (x i) (y i)) := by
      let L : S →+ Z × S :=
        { toFun := fun v => (0, v)
          map_zero' := rfl
          map_add' := fun v₁ v₂ => by simp }
      exact map_sum L (fun i => brS (x i) (y i)) Finset.univ
    have h0s : ω (0, ∑ i : Fin k, brS (x i) (y i)) (z, 0) = 0 := by
      rw [hsum, bil_sum_left hω.1]
      exact Finset.sum_eq_zero fun i _ => hcomm (x i) (y i)
    exact ⟨by rw [alt_skew hω.1 hω.2.1, h0s, neg_zero], h0s⟩
  have hsplit (z₁ z₂ : Z) (s₁ s₂ : S) :
      ω (z₁, s₁) (z₂, s₂) = ω (z₁, 0) (z₂, 0) + ω (0, s₁) (0, s₂) := by
    have e1 : (z₁, s₁) = (z₁, 0) + (0, s₁) := by simp
    have e2 : (z₂, s₂) = (z₂, 0) + (0, s₂) := by simp
    rw [e1, e2, hω.1.1, hω.1.2.2.1, hω.1.2.2.1, (hcross z₁ s₂).1, (hcross z₂ s₁).2]
    simp
  refine ⟨hcross, hsplit, fun z s => ?_⟩
  change (∀ p, ω (z, s) p = 0) ↔
    (∀ a, ω (z, 0) (a, 0) = 0) ∧ (∀ b, ω (0, s) (0, b) = 0)
  constructor
  · intro h
    refine ⟨fun z' => ?_, fun s' => ?_⟩
    · have hz := h (z', 0)
      rw [hsplit] at hz
      change ω (z, 0) (z', 0) + ω (0, s) (0 : Z × S) = 0 at hz
      simpa only [bil_zero_right hω.1, add_zero] using hz
    · have hs := h (0, s')
      rw [hsplit] at hs
      change ω (z, 0) (0 : Z × S) + ω (0, s) (0, s') = 0 at hs
      simpa only [bil_zero_right hω.1, zero_add] using hs
  · rintro ⟨hz, hs⟩ ⟨z', s'⟩
    rw [hsplit, hz z', hs s', add_zero]

private lemma part2_kks :
    ∀ (S : Type) [AddCommGroup S] [Module ℝ S]
      (br : S → S → S) (g : S → S → ℝ),
      IsLieBracket br → IsAdInvariantInner br g →
      (∀ w : S, IsCE2Cocycle br (kksForm br g w)) ∧
      (∀ w x : S, x ∈ sympKernel (kksForm br g w) ↔ br w x = 0) ∧
      (∀ w h x y : S, br w h = 0 →
        kksForm br g w (br h x) y + kksForm br g w x (br h y) = 0) ∧
      ((∃ s : S, s ≠ 0) → ∀ w : S, ∃ x : S, x ≠ 0 ∧ x ∈ sympKernel (kksForm br g w)) := by
  intro S _ _ br g hbr hg
  have h1 (w : S) : IsCE2Cocycle br (kksForm br g w) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [kksForm, hbr.1, hg.1.2.2.1]
    · intro c x y
      simp only [kksForm, hbr.2.1, hg.1.2.2.2]
    · intro x y₁ y₂
      simp only [kksForm, hbr.2.2.1, hg.1.2.2.1]
    · intro c x y
      simp only [kksForm, hbr.2.2.2.1, hg.1.2.2.2]
    · intro x
      simp only [kksForm, hbr.2.2.2.2.1, bil_zero_right hg.1]
    · intro x y z
      simp only [kksForm]
      rw [← hg.1.2.2.1, ← hg.1.2.2.1]
      have hsum : br (br x y) z + br (br y z) x + br (br z x) y = 0 := by
        rw [lie_skew hbr (br x y) z, lie_skew hbr (br y z) x, lie_skew hbr (br z x) y]
        calc
          _ = -(br x (br y z) + br y (br z x) + br z (br x y)) := by abel
          _ = 0 := by rw [hbr.2.2.2.2.2, neg_zero]
      rw [hsum, bil_zero_right hg.1]
  have h2 (w x : S) : x ∈ sympKernel (kksForm br g w) ↔ br w x = 0 := by
    change (∀ y, g w (br x y) = 0) ↔ br w x = 0
    constructor
    · intro h
      apply hg.2.2.1
      intro y
      rw [hg.2.2.2]
      exact h y
    · intro h y
      rw [← hg.2.2.2, h, bil_zero_left hg.1]
  have h3 (w h x y : S) (hwh : br w h = 0) :
      kksForm br g w (br h x) y + kksForm br g w x (br h y) = 0 := by
    simp only [kksForm]
    rw [← hg.1.2.2.1]
    have hn : br x (br h y) = - br x (br y h) := by
      rw [lie_skew hbr h y]
      simpa using hbr.2.2.2.1 (-1 : ℝ) x (br y h)
    have hsum : br (br h x) y + br x (br h y) = br h (br x y) := by
      rw [lie_skew hbr (br h x) y, hn]
      calc
        _ = br h (br x y) - (br h (br x y) + br x (br y h) + br y (br h x)) := by abel
        _ = br h (br x y) := by rw [hbr.2.2.2.2.2, sub_zero]
    rw [hsum, ← hg.2.2.2, hwh, bil_zero_left hg.1]
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨s, hs⟩ w
  by_cases hw : w = 0
  · exact ⟨s, hs, (h2 w s).mpr (by rw [hw, lie_zero_left hbr])⟩
  · exact ⟨w, hw, (h2 w w).mpr (hbr.2.2.2.2.1 w)⟩

private def evenIndex {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.val, by omega⟩

private def oddIndex {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.val + 1, by omega⟩

private lemma even_injective {k : ℕ} : Function.Injective (@evenIndex k) := by
  intro i j h
  have he := congrArg Fin.val h
  change 2 * i.val = 2 * j.val at he
  exact Fin.ext (by omega)

private lemma odd_injective {k : ℕ} : Function.Injective (@oddIndex k) := by
  intro i j h
  have he := congrArg Fin.val h
  change 2 * i.val + 1 = 2 * j.val + 1 at he
  exact Fin.ext (by omega)

private lemma even_ne_odd {k : ℕ} (i j : Fin k) : evenIndex i ≠ oddIndex j := by
  intro h
  have he := congrArg Fin.val h
  change 2 * i.val = 2 * j.val + 1 at he
  omega

private lemma torus_even (k : ℕ) :
    IsCE2Cocycle (fun _ _ : Fin (2 * k) → ℝ => 0) (torusStdForm k) ∧
    ∀ u : Fin (2 * k) → ℝ, u ∈ sympKernel (torusStdForm k) → u = 0 := by
  classical
  have hB : IsBilinear (torusStdForm k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [torusStdForm, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro c x y
      simp only [torusStdForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro x y₁ y₂
      simp only [torusStdForm, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro c x y
      simp only [torusStdForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨⟨hB, ?_, ?_⟩, fun u hu => ?_⟩
  · intro u
    exact Finset.sum_eq_zero fun i _ => by ring
  · intro x y z
    simp only [bil_zero_left hB, add_zero]
  · change ∀ v, torusStdForm k u v = 0 at hu
    let e (j : Fin (2 * k)) : Fin (2 * k) → ℝ := Pi.single j 1
    have he (i : Fin k) : u (evenIndex i) = 0 := by
      have h := hu (e (oddIndex i))
      change (∑ j : Fin k,
        (u (evenIndex j) * e (oddIndex i) (oddIndex j) -
          u (oddIndex j) * e (oddIndex i) (evenIndex j))) = 0 at h
      rw [Finset.sum_eq_single i] at h
      · simpa [e, Pi.single_apply, even_ne_odd] using h
      · intro j _ hj
        have hn : oddIndex j ≠ oddIndex i := fun hji => hj (odd_injective hji)
        simp [e, Pi.single_apply, hn, even_ne_odd]
      · simp
    have ho (i : Fin k) : u (oddIndex i) = 0 := by
      have h := hu (e (evenIndex i))
      change (∑ j : Fin k,
        (u (evenIndex j) * e (evenIndex i) (oddIndex j) -
          u (oddIndex j) * e (evenIndex i) (evenIndex j))) = 0 at h
      rw [Finset.sum_eq_single i] at h
      · simpa [e, Pi.single_apply, Ne.symm (even_ne_odd i i)] using h
      · intro j _ hj
        have hn : evenIndex j ≠ evenIndex i := fun hji => hj (even_injective hji)
        simp [e, Pi.single_apply, hn, Ne.symm (even_ne_odd i j)]
      · simp
    ext j
    let i : Fin k := ⟨j.val / 2, by omega⟩
    by_cases h : j.val % 2 = 0
    · have hj : evenIndex i = j := Fin.ext (by change 2 * (j.val / 2) = j.val; omega)
      exact hj ▸ he i
    · have hj : oddIndex i = j := Fin.ext (by change 2 * (j.val / 2) + 1 = j.val; omega)
      exact hj ▸ ho i

private lemma torus_odd (k : ℕ)
    (ω : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ)
    (hω : IsCE2Cocycle (fun _ _ : Fin (2 * k + 1) → ℝ => 0) ω) :
    ∃ u : Fin (2 * k + 1) → ℝ, u ≠ 0 ∧ u ∈ sympKernel ω := by
  classical
  let A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
    Matrix.of fun i j => ω (Pi.single i 1) (Pi.single j 1)
  have hAT : Aᵀ = -A := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, A]
    exact alt_skew hω.1 hω.2.1 _ _
  have hdet : A.det = 0 := by
    have h : A.det = (-A).det := by rw [← hAT, Matrix.det_transpose]
    rw [Matrix.det_neg, Fintype.card_fin] at h
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hpow] at h
    linarith
  obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdecomp (v : Fin (2 * k + 1) → ℝ) : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, eq_comm]
  have hrow (i : Fin (2 * k + 1)) : ω (Pi.single i 1) u = 0 := by
    calc
      ω (Pi.single i 1) u = (A *ᵥ u) i := by
        conv_lhs => rw [hdecomp u]
        rw [bil_sum_right hω.1]
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, hω.1.2.2.2]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = 0 := congrFun hu_zero i
  refine ⟨u, hu_ne, fun v => ?_⟩
  rw [alt_skew hω.1 hω.2.1 u v]
  conv_lhs => arg 1; arg 1; rw [hdecomp v]
  simp only [bil_sum_left hω.1, hω.1.2.1, hrow, mul_zero, Finset.sum_const_zero, neg_zero]

private lemma so3_lie : IsLieBracket so3Bracket := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y
    ext <;> simp [so3Bracket] <;> ring
  · intro c x y
    ext <;> simp [so3Bracket, smul_eq_mul] <;> ring
  · intro x y₁ y₂
    ext <;> simp [so3Bracket] <;> ring
  · intro c x y
    ext <;> simp [so3Bracket, smul_eq_mul] <;> ring
  · intro x
    ext <;> simp [so3Bracket] <;> ring
  · intro x y z
    ext <;> simp [so3Bracket] <;> ring

private lemma so3_perfect : IsPerfectLie so3Bracket := by
  intro ⟨a, b, c⟩
  refine ⟨3, ![(0, a, 0), (0, 0, b), (c, 0, 0)], ![(0, 0, 1), (1, 0, 0), (0, 1, 0)], ?_⟩
  rw [Fin.sum_univ_three]
  ext <;> simp [so3Bracket]

private lemma so3_inner : IsAdInvariantInner so3Bracket so3Dot := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x₁ x₂ y
    simp [so3Dot]
    ring
  · intro c x y
    simp [so3Dot, smul_eq_mul]
    ring
  · intro x y₁ y₂
    simp [so3Dot]
    ring
  · intro c x y
    simp [so3Dot, smul_eq_mul]
    ring
  · intro x y
    simp [so3Dot]
    ring
  · intro x hx
    have h := hx x
    simp only [so3Dot] at h
    apply Prod.ext
    · change x.1 = 0
      nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
    · apply Prod.ext
      · change x.2.1 = 0
        nlinarith [sq_nonneg x.1, sq_nonneg x.2.2]
      · change x.2.2 = 0
        nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
  · intro x y z
    simp [so3Bracket, so3Dot]
    ring

private lemma so3_whitehead (ω : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ) :
    IsCE2Cocycle so3Bracket ω ↔
      ∃! w : ℝ × ℝ × ℝ, ∀ x y, ω x y = kksForm so3Bracket so3Dot w x y := by
  constructor
  · intro hω
    let e1 : ℝ × ℝ × ℝ := (1, 0, 0)
    let e2 : ℝ × ℝ × ℝ := (0, 1, 0)
    let e3 : ℝ × ℝ × ℝ := (0, 0, 1)
    let w : ℝ × ℝ × ℝ := (ω e2 e3, ω e3 e1, ω e1 e2)
    have hB := hω.1
    have halt := hω.2.1
    have h21 := alt_skew hB halt e2 e1
    have h32 := alt_skew hB halt e3 e2
    have h13 := alt_skew hB halt e1 e3
    have h_eq (x y : ℝ × ℝ × ℝ) : ω x y = kksForm so3Bracket so3Dot w x y := by
      have expand (v : ℝ × ℝ × ℝ) :
          v = v.1 • e1 + v.2.1 • e2 + v.2.2 • e3 := by
        ext <;> simp [e1, e2, e3, smul_eq_mul]
      conv_lhs => rw [expand x, expand y]
      simp only [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2,
        halt e1, halt e2, halt e3, h21, h32, h13]
      simp only [kksForm, so3Bracket, so3Dot, w]
      ring
    refine ⟨w, h_eq, fun w' hw' => ?_⟩
    have h1 := (hw' e2 e3).symm.trans (h_eq e2 e3)
    have h2 := (hw' e3 e1).symm.trans (h_eq e3 e1)
    have h3 := (hw' e1 e2).symm.trans (h_eq e1 e2)
    simp [kksForm, so3Bracket, so3Dot, e1, e2, e3] at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro ⟨w, hw, _⟩
    have hfun : ω = kksForm so3Bracket so3Dot w := funext fun x => funext (hw x)
    rw [hfun]
    exact (part2_kks _ _ _ so3_lie so3_inner).1 w

private lemma so3_kernel (w : ℝ × ℝ × ℝ) :
    (w = 0 → ∀ x, x ∈ sympKernel (kksForm so3Bracket so3Dot w)) ∧
    (w ≠ 0 → ∀ x, x ∈ sympKernel (kksForm so3Bracket so3Dot w) ↔ ∃ c : ℝ, x = c • w) ∧
    (∃ x, x ≠ 0 ∧ x ∈ sympKernel (kksForm so3Bracket so3Dot w)) := by
  have hk := (part2_kks _ _ _ so3_lie so3_inner).2.1 w
  refine ⟨?_, ?_, ?_⟩
  · intro hw x
    rw [hk x, hw, lie_zero_left so3_lie]
  · intro hw x
    rw [hk x]
    constructor
    · intro hbr
      have h1 : w.2.1 * x.2.2 - w.2.2 * x.2.1 = 0 := congrArg Prod.fst hbr
      have h2 : w.2.2 * x.1 - w.1 * x.2.2 = 0 := congrArg (fun p => p.2.1) hbr
      have h3 : w.1 * x.2.1 - w.2.1 * x.1 = 0 := congrArg (fun p => p.2.2) hbr
      let d := w.1 * w.1 + w.2.1 * w.2.1 + w.2.2 * w.2.2
      let n := w.1 * x.1 + w.2.1 * x.2.1 + w.2.2 * x.2.2
      have hd : d ≠ 0 := by
        intro hz
        dsimp only [d] at hz
        apply hw
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change w.1 = 0
          nlinarith [sq_nonneg w.2.1, sq_nonneg w.2.2]
        · change w.2.1 = 0
          nlinarith [sq_nonneg w.1, sq_nonneg w.2.2]
        · change w.2.2 = 0
          nlinarith [sq_nonneg w.1, sq_nonneg w.2.1]
      refine ⟨n / d, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · change x.1 = n / d * w.1
        rw [div_mul_eq_mul_div, eq_div_iff hd]
        dsimp only [n, d]
        linear_combination w.2.2 * h2 - w.2.1 * h3
      · change x.2.1 = n / d * w.2.1
        rw [div_mul_eq_mul_div, eq_div_iff hd]
        dsimp only [n, d]
        linear_combination w.1 * h3 - w.2.2 * h1
      · change x.2.2 = n / d * w.2.2
        rw [div_mul_eq_mul_div, eq_div_iff hd]
        dsimp only [n, d]
        linear_combination w.2.1 * h1 - w.1 * h2
    · rintro ⟨c, rfl⟩
      rw [so3_lie.2.2.2.1, so3_lie.2.2.2.2.1, smul_zero]
  · exact (part2_kks _ _ _ so3_lie so3_inner).2.2.2 ⟨(1, 0, 0), by simp⟩ w

private lemma torus_so3 (k : ℕ) (w : ℝ × ℝ × ℝ) (hw : w ≠ 0) :
    let ωP : ((Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ)) →
        ((Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ)) → ℝ :=
      fun a b => torusStdForm k a.1 b.1 + kksForm so3Bracket so3Dot w a.2 b.2
    IsCE2Cocycle (fun a b : (Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ) =>
        (0, so3Bracket a.2 b.2)) ωP ∧
    ∀ (z : Fin (2 * k) → ℝ) (s : ℝ × ℝ × ℝ),
      (z, s) ∈ sympKernel ωP ↔ z = 0 ∧ ∃ c : ℝ, s = c • w := by
  intro ωP
  let T := torusStdForm k
  let F := kksForm so3Bracket so3Dot w
  have htor : IsCE2Cocycle (fun _ _ => 0) T := (torus_even k).1
  have hso : IsCE2Cocycle so3Bracket F := (part2_kks _ _ _ so3_lie so3_inner).1 w
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun z s => ?_⟩
  · intro x₁ x₂ y
    change T (x₁.1 + x₂.1) y.1 + F (x₁.2 + x₂.2) y.2 =
      (T x₁.1 y.1 + F x₁.2 y.2) + (T x₂.1 y.1 + F x₂.2 y.2)
    rw [htor.1.1, hso.1.1]
    ring
  · intro c x y
    change T (c • x.1) y.1 + F (c • x.2) y.2 = c * (T x.1 y.1 + F x.2 y.2)
    rw [htor.1.2.1, hso.1.2.1]
    ring
  · intro x y₁ y₂
    change T x.1 (y₁.1 + y₂.1) + F x.2 (y₁.2 + y₂.2) =
      (T x.1 y₁.1 + F x.2 y₁.2) + (T x.1 y₂.1 + F x.2 y₂.2)
    rw [htor.1.2.2.1, hso.1.2.2.1]
    ring
  · intro c x y
    change T x.1 (c • y.1) + F x.2 (c • y.2) = c * (T x.1 y.1 + F x.2 y.2)
    rw [htor.1.2.2.2, hso.1.2.2.2]
    ring
  · intro x
    change T x.1 x.1 + F x.2 x.2 = 0
    rw [htor.2.1, hso.2.1, add_zero]
  · intro x y z
    change (T 0 z.1 + F (so3Bracket x.2 y.2) z.2) +
      (T 0 x.1 + F (so3Bracket y.2 z.2) x.2) +
      (T 0 y.1 + F (so3Bracket z.2 x.2) y.2) = 0
    simpa only [bil_zero_left htor.1, zero_add] using hso.2.2 x.2 y.2 z.2
  · change (∀ p : (Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ), T z p.1 + F s p.2 = 0) ↔
      z = 0 ∧ ∃ c : ℝ, s = c • w
    constructor
    · intro h
      have hz : z ∈ sympKernel T := by
        intro z'
        have hh : T z z' + F s 0 = 0 := h (z', 0)
        simpa only [bil_zero_right hso.1, add_zero] using hh
      have hs : s ∈ sympKernel F := by
        intro s'
        have hh : T z 0 + F s s' = 0 := h (0, s')
        simpa only [bil_zero_right htor.1, zero_add] using hh
      exact ⟨(torus_even k).2 z hz, ((so3_kernel w).2.1 hw s).mp hs⟩
    · rintro ⟨rfl, hs⟩ ⟨z', s'⟩
      have hh := ((so3_kernel w).2.1 hw s).mpr hs
      change ∀ y, F s y = 0 at hh
      change T 0 z' + F s s' = 0
      rw [bil_zero_left htor.1, hh s', add_zero]

end OMA.S_mo_155086_proof

open OMA.S_mo_155086_proof in
theorem OMA.solution : type_of% @OMA.S_mo_155086.main :=
  ⟨part1_reductive, part2_kks,
    ⟨⟨so3_lie, so3_perfect, so3_inner⟩, so3_whitehead, so3_kernel, torus_so3⟩,
    torus_even, torus_odd⟩
