import OMAStatements.S_mo_436469
import Mathlib

open OMA.S_mo_436469
open Polynomial Finset Filter
open scoped BigOperators Topology
lemma mo_eval_real (a : ℝ) (p : ℤ[X]) :
    aeval (a : ℂ) p = ((aeval a p : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n z => simp [aeval_monomial]

lemma mo_int_nonzero {a : ℂ} (ha : Transcendental ℚ a) {p : ℤ[X]} (hp : p ≠ 0) :
    aeval a p ≠ 0 := by
  intro h
  have he : aeval a (p.map (algebraMap ℤ ℚ)) = 0 := by rw [Polynomial.aeval_map_algebraMap]; exact h
  exact hp ((Polynomial.map_eq_zero_iff (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)).mp
    (transcendental_iff.mp ha _ he))

lemma mo_pigeon (a D : ℝ) (hD : 1 ≤ D) (haD : |a| ≤ D) (k H : ℕ) (hH : 0 < H) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ k ∧
      |aeval a p| ≤ 3 * (k+1 : ℝ) * D^k / (H : ℝ)^k ∧
      ∀ l, |(p.coeff l : ℝ)| ≤ H := by
  classical
  let B : ℝ := (k+1 : ℝ) * H * D^k
  let M : ℕ := H^(k+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  let T (u : Fin (k+1) → Fin (H+1)) : ℝ := ∑ i, (u i : ℕ) * a^(i : ℕ)
  have hT (u) : |T u| ≤ B := by
    calc
      |T u| ≤ ∑ i : Fin (k+1), |(u i : ℕ) * a^(i : ℕ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (k+1), (H : ℝ) * D^k := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        have hiH : ((u i : ℕ) : ℝ) ≤ H := by exact_mod_cast (show (u i : ℕ) ≤ H by omega)
        exact mul_le_mul hiH
          ((pow_le_pow_left₀ (abs_nonneg _) haD _).trans
            (pow_le_pow_right₀ hD (by omega))) (by positivity) (by positivity)
      _ = B := by simp [B]; ring
  let S (u) := (T u + B) / (3*B) * M
  have hS (u) : 0 ≤ S u ∧ S u < M := by
    have hu := abs_le.mp (hT u)
    constructor
    · exact mul_nonneg (div_nonneg (by linarith) (by positivity)) hM.le
    · exact mul_lt_of_lt_one_left hM (by
        apply (div_lt_iff₀ (by positivity : 0 < 3*B)).2
        linarith)
  let f (u) : Fin M := ⟨⌊S u⌋₊, (Nat.floor_lt (hS u).1).2 (hS u).2⟩
  obtain ⟨u,v,huv,he⟩ : ∃ u v, u ≠ v ∧ f u = f v := by
    apply Fintype.exists_ne_map_eq_of_card_lt
    simp [M]
    exact pow_lt_pow_left₀ (by omega) (by omega) (by omega)
  have hef : ⌊S u⌋₊ = ⌊S v⌋₊ := congrArg Fin.val he
  have hdiff : |S u - S v| ≤ 1 := by
    have h1 := Nat.floor_le (hS u).1
    have h2 := Nat.floor_le (hS v).1
    have h3 := Nat.lt_floor_add_one (S u)
    have h4 := Nat.lt_floor_add_one (S v)
    rw [hef] at h1 h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let p : ℤ[X] := ∑ i : Fin (k+1), monomial (i : ℕ) ((u i : ℕ) - (v i : ℕ) : ℤ)
  have hc (i : Fin (k+1)) : p.coeff i = ((u i : ℕ) - (v i : ℕ) : ℤ) := by
    rw [show p = _ from rfl, finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [coeff_monomial, show (j : ℕ) ≠ (i : ℕ) from fun e => hji (Fin.ext e),
        show (i : ℕ) ≠ (j : ℕ) from fun e => hji (Fin.ext e.symm)]
    · simp
  have hd : p.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro l hl
    rw [show p = _ from rfl, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    simp [coeff_monomial, show (i : ℕ) ≠ l by omega, show l ≠ (i : ℕ) by omega]
  have hne : p ≠ 0 := by
    intro hz
    apply huv
    funext i
    apply Fin.ext
    have h := hc i
    rw [hz, coeff_zero] at h
    omega
  have heval : aeval a p = T u - T v := by
    simp [p, T, aeval_monomial, sub_mul, Finset.sum_sub_distrib]
  have hscale : S u - S v = (T u - T v) * (M / (3*B)) := by
    dsimp [S]
    ring
  refine ⟨p,hne,hd,?_,?_⟩
  · rw [hscale, abs_mul, abs_of_pos (div_pos hM (by positivity))] at hdiff
    have hh : |T u - T v| ≤ 3*B/M := by
      apply (le_div_iff₀ hM).2
      have heq : |T u - T v| * (M / (3*B)) = (|T u - T v| * M) / (3*B) := by ring
      rw [heq] at hdiff
      simpa using (div_le_iff₀ (show 0 < 3*B by positivity)).mp hdiff
    rw [heval]
    convert hh using 1
    dsimp [B, M]
    push_cast
    rw [pow_succ]
    have hn : (H : ℝ) ≠ 0 := by positivity
    field_simp
  · intro l
    by_cases hl : l ≤ k
    · rw [hc ⟨l, by omega⟩]
      push_cast
      have hu : ((u ⟨l, by omega⟩ : ℕ) : ℝ) ≤ H := by
        exact_mod_cast (show (u ⟨l, by omega⟩ : ℕ) ≤ H by omega)
      have hv : ((v ⟨l, by omega⟩ : ℕ) : ℝ) ≤ H := by
        exact_mod_cast (show (v ⟨l, by omega⟩ : ℕ) ≤ H by omega)
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (v ⟨l, by omega⟩ : ℕ)],
        by linarith [Nat.cast_nonneg (α := ℝ) (u ⟨l, by omega⟩ : ℕ)]⟩
    · simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < l by omega)]

lemma mo_exact (a D : ℝ) (hD : 1 ≤ D) (haD : |a| ≤ D)
    (ht : Transcendental ℚ (a : ℂ)) (k H : ℕ) (hk0 : 1 < k) (hH : 0 < H) :
    ∃ p : ℤ[X], p.natDegree = k ∧ 0 < ‖aeval (a : ℂ) p‖ ∧
      ‖aeval (a : ℂ) p‖ ≤ (4*D^2)^k / (H : ℝ)^k ∧
      ∀ l, |(p.coeff l : ℝ)| ≤ H := by
  obtain ⟨p,hp,hd,he,hc⟩ := mo_pigeon a D hD haD k H hH
  let j := k - p.natDegree
  let q : ℤ[X] := X^j * p
  have hq : q.natDegree = k := by
    dsimp [q, j]
    rw [natDegree_X_pow_mul _ hp]
    omega
  have hq0 : q ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hp
  have hDp : 0 ≤ D := by linarith
  have hnorm : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hbound : ‖aeval (a : ℂ) q‖ ≤ D^k * (3*(k+1 : ℝ)*D^k / (H:ℝ)^k) := by
    simp only [q, map_mul, map_pow, aeval_X, norm_mul, norm_pow, hnorm]
    rw [mo_eval_real, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) haD _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le ..))) he (abs_nonneg _) (by positivity)
  refine ⟨q,hq,norm_pos_iff.mpr (mo_int_nonzero ht hq0),?_,?_⟩
  · apply hbound.trans
    have hk : ∀ t : ℕ, (3:ℝ)*(t+2) ≤ 4^(t+1) * 2 := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih =>
        push_cast
        rw [pow_succ (4:ℝ) (t+1)]
        push_cast at ih
        linarith
    have hk' : (3:ℝ)*(k+1) ≤ 4^k := by
      have h := hk (k-2)
      have e : k-2+1 = k-1 := by omega
      rw [e] at h
      have e' : k-1+1 = k := by omega
      have hc' : ((k-2 : ℕ) : ℝ) + 2 = k := by
        exact_mod_cast (show k-2+2 = k by omega)
      have hp' : (0:ℝ) ≤ 4^(k-1) := by positivity
      calc
        (3:ℝ)*(k+1) ≤ 4^(k-1)*4 := by linarith
        _ = 4^k := by rw [← pow_succ, e']
    rw [mul_pow, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
    calc
      _ = (3*(k+1 : ℝ)) * (D^k * D^k) / (H:ℝ)^k := by ring
      _ ≤ _ := by rw [pow_two]; gcongr
  · intro l
    by_cases hj : j ≤ l
    · have hl : l - j + j = l := by omega
      rw [← hl, show q = X^j * p from rfl, coeff_X_pow_mul]
      exact hc _
    · have hz : q.coeff l = 0 := by
        dsimp [q]
        rw [coeff_X_pow_mul', if_neg hj]
      simp [hz]
lemma mo_small (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (C / (n:ℝ))^n < ε := by
  have hh : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C+1)
  filter_upwards [hh.eventually (gt_mem_nhds hε), eventually_ge_atTop N] with n hn hnN
  have hn' : 2*C+1 < (n:ℝ) := hN.trans_le (by exact_mod_cast hnN)
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (by linarith : 0 < (n:ℝ))).2 (by linarith)) _) hn

lemma mo_approx (a : ℂ) (ha : HasApproximants a) (k : ℕ) (hk : 1 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ → ℤ[X], ∀ n : ℕ, 0 < n →
      (p n).natDegree = k ∧ 0 < ‖aeval a (p n)‖ ∧
      ‖aeval a (p n)‖ ≤ (C / (n:ℝ)^k)^n ∧
      ∀ l, |((p n).coeff l : ℝ)| ≤ (C * n)^n := by
  classical
  obtain ⟨U,V,hU,hV,h⟩ := ha k hk
  let C := max 1 (max (U^k) ((V * ‖a‖)^k))
  have hC : 1 ≤ C := le_max_left ..
  let p (n : ℕ) : ℤ[X] := if hn : 0 < n then (h n hn).choose else 0
  refine ⟨C,hC,p,?_⟩
  intro n hn
  have hn' : 0 < (n:ℝ) := by positivity
  obtain ⟨hd,hp,he,hc⟩ := (h n hn).choose_spec
  simp only [p, dif_pos hn]
  refine ⟨hd,hp,he.trans ?_,fun l => (hc l).trans ?_⟩
  · rw [Nat.mul_comm n k, pow_mul, pow_mul, ← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  · rw [Nat.mul_comm n k, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hn'.le) _

lemma mo_eval_quad (a : ℂ) (p : ℤ[X]) (hp : p.natDegree = 2) :
    aeval a p = (p.coeff 0 : ℂ) + (p.coeff 1 : ℂ)*a + (p.coeff 2 : ℂ)*a^2 := by
  conv_lhs => rw [p.as_sum_range, hp]
  simp [Finset.sum_range_succ, aeval_monomial]
lemma mo_quad (a : ℂ) (p : ℤ[X]) (hd : p.natDegree = 2) :
    aeval a p = (p.coeff 0 : ℂ) + (p.coeff 1 : ℂ)*a + (p.coeff 2 : ℂ)*a^2 := by
  conv_lhs => rw [p.as_sum_range, hd]
  simp [Finset.sum_range_succ, aeval_monomial, C_mul_X_pow_eq_monomial]

lemma mo_residual (a : ℂ) (ha : a.im ≠ 0) (p : ℤ[X]) (hd : p.natDegree = 2) :
    |(p.coeff 1 : ℝ) + 2*a.re*(p.coeff 2 : ℝ)| ≤
        ((1+|a.re|+|a.im|)/|a.im|)*‖aeval a p‖ ∧
    |(p.coeff 0 : ℝ) - (a.re^2+a.im^2)*(p.coeff 2 : ℝ)| ≤
        ((1+|a.re|+|a.im|)/|a.im|)*‖aeval a p‖ := by
  let z := aeval a p
  have hre : z.re = (p.coeff 0 : ℝ) + (p.coeff 1 : ℝ)*a.re +
      (p.coeff 2 : ℝ)*(a.re^2-a.im^2) := by
    dsimp [z]
    rw [mo_quad a p hd, pow_two]
    simp [Complex.add_re, Complex.mul_re, Complex.mul_im, pow_two]
  have him : z.im = a.im*((p.coeff 1 : ℝ)+2*a.re*(p.coeff 2 : ℝ)) := by
    dsimp [z]
    rw [mo_quad a p hd, pow_two]
    simp [Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  have hr : a.im*((p.coeff 0 : ℝ)-(a.re^2+a.im^2)*(p.coeff 2 : ℝ)) =
      a.im*z.re-a.re*z.im := by rw [hre, him]; ring
  have hy : 0 < |a.im| := abs_pos.mpr ha
  have hs : ∀ t : ℝ, ((1+|a.re|+|a.im|)/|a.im|)*t =
      ((1+|a.re|+|a.im|)*t)/|a.im| := by intro t; ring
  change _ ≤ _ * ‖z‖ ∧ _ ≤ _ * ‖z‖
  simp only [hs]
  constructor
  · apply (le_div_iff₀ hy).2
    rw [mul_comm, ← abs_mul, ← him]
    exact (Complex.abs_im_le_norm z).trans (by
      nlinarith [abs_nonneg a.re, abs_nonneg a.im, norm_nonneg z,
        mul_nonneg (abs_nonneg a.re) (norm_nonneg z),
        mul_nonneg (abs_nonneg a.im) (norm_nonneg z)])
  · apply (le_div_iff₀ hy).2
    rw [mul_comm, ← abs_mul, hr]
    calc
      _ ≤ |a.im*z.re| + |a.re*z.im| := abs_sub _ _
      _ ≤ |a.im| *‖z‖ + |a.re| *‖z‖ := by
        rw [abs_mul, abs_mul]
        gcongr <;> first | exact Complex.abs_re_le_norm z | exact Complex.abs_im_le_norm z
      _ ≤ _ := by nlinarith [norm_nonneg z]

lemma mo_cross (u v c d : ℤ) (r E H : ℝ)
    (hu : |(u:ℝ) + r*c| ≤ E) (hv : |(v:ℝ) + r*d| ≤ E)
    (hc : |(c:ℝ)| ≤ H) (hd : |(d:ℝ)| ≤ H) (hh : 2*E*H < 1) :
    u*d - v*c = 0 := by
  have he : |((u*d-v*c : ℤ) : ℝ)| ≤ 2*E*H := by
    push_cast
    rw [show (u:ℝ)*d-v*c = ((u:ℝ)+r*c)*d-((v:ℝ)+r*d)*c by ring]
    calc
      _ ≤ |((u:ℝ)+r*c)*d| + |((v:ℝ)+r*d)*c| := abs_sub _ _
      _ ≤ E*H+E*H := by
        rw [abs_mul, abs_mul]
        have hE := (abs_nonneg _).trans hu
        gcongr
      _ = _ := by ring
  have hlt : |((u*d-v*c : ℤ) : ℝ)| < 1 := he.trans_lt hh
  have hi : |u*d-v*c| < (1:ℤ) := by exact_mod_cast hlt
  have hi' := abs_lt.mp hi
  omega

lemma mo_real (a : ℂ) (ha : HasApproximants a) : a.im = 0 := by
  by_contra hn
  obtain ⟨C,hC,p,hp⟩ := mo_approx a ha 2 (by omega)
  let L := (1+|a.re|+|a.im|)/|a.im|
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1
    (mo_small (4*C^3) (by positivity) (1/(2*L)) (by positivity))
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt C
  let N := max N₀ (max N₁ 1)
  have hnN : ∀ n : ℕ, N ≤ n → 0 < n ∧ C ≤ (n:ℝ) ∧ N₀ ≤ n := by
    intro n h
    have hh := max_le_iff.mp h
    have hh' := max_le_iff.mp hh.2
    exact ⟨by omega, hN₁.le.trans (by exact_mod_cast hh'.1), hh.1⟩
  let b (n : ℕ) := (p n).coeff 1
  let c (n : ℕ) := (p n).coeff 2
  let d (n : ℕ) := (p n).coeff 0
  have hc0 (n) (hn' : 0 < n) : c n ≠ 0 := by
    change (p n).coeff 2 ≠ 0
    rw [← (hp n hn').1]
    exact (show (p n).leadingCoeff ≠ 0 from leadingCoeff_ne_zero.mpr (by
      intro hz
      have hh := (hp n hn').1
      simp [hz] at hh))
  have hcross (n) (hN : N ≤ n) :
      b n*c (n+1)-b (n+1)*c n = 0 ∧ d n*c (n+1)-d (n+1)*c n = 0 := by
    obtain ⟨hn',hnC,hn₀⟩ := hnN n hN
    let E := (C/(n:ℝ)^2)^n
    let H := (4*C^2*n)^n
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have hC0 : 0 ≤ C := by linarith
    have hB (i : ℕ) (hi : n ≤ i) (hi' : i ≤ n+1) :
        ‖aeval a (p i)‖ ≤ E ∧ |(c i : ℝ)| ≤ H := by
      have hi0 : 0 < i := by omega
      have hiR : (n:ℝ) ≤ i := by exact_mod_cast hi
      have hbase : C/(n:ℝ)^2 ≤ 1 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
      refine ⟨(hp i hi0).2.2.1.trans ?_, ((hp i hi0).2.2.2 2).trans ?_⟩
      · exact ((pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hC0 (by positivity) (by gcongr)) i)).trans
            (pow_le_pow_of_le_one (by positivity) hbase hi)
      · have hb : (C:ℝ)*i ≤ 2*C*n := by
          have hi'' : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hi'
          nlinarith
        have hpow : (2*(C*(n:ℝ)))^(n+1) ≤ H := by
          have hCB : (2*C*(n:ℝ)) ≤ (2*C)^n := by
            have heq : ∀ m : ℕ, (m:ℝ)+1 ≤ (2:ℝ)^m := by
              intro m
              induction m with
              | zero => norm_num
              | succ m ih => push_cast; rw [pow_succ]; linarith
            have hCpow : C ≤ C^n := by
              simpa using (pow_le_pow_right₀ hC (show 1 ≤ n by omega))
            have hCB' : (2:ℝ)*n ≤ 2^n := by
              cases n with
              | zero => omega
              | succ m =>
                rw [pow_succ]
                push_cast
                linarith [heq m]
            rw [mul_pow]
            calc
              _ = (2*(n:ℝ))*C := by ring
              _ ≤ _ := by gcongr
          dsimp [H]
          rw [pow_succ, show 4*C^2*(n:ℝ) = (2*(C*n))*(2*C) by ring, mul_pow (2*(C*(n:ℝ))) (2*C)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa only [mul_assoc] using hCB
        exact ((pow_le_pow_left₀ (by positivity) (show C*(i:ℝ) ≤ 2*(C*n) by
          convert hb using 1 <;> ring) i).trans
          (pow_le_pow_right₀ (by nlinarith) hi')).trans hpow
    have hu := hB n le_rfl (by omega)
    have hv := hB (n+1) (by omega) le_rfl
    have hsmall : 2*(L*E)*H < 1 := by
      have heq : E*H = (4*C^3/(n:ℝ))^n := by
        dsimp [E,H]
        rw [← mul_pow]
        congr 1
        field_simp
        <;> ring
      rw [show 2*(L*E)*H = (2*L)*(E*H) by ring, heq]
      have h := hN₀ n hn₀
      exact (lt_div_iff₀' (by positivity : 0 < 2*L)).1 h
    have hru := mo_residual a hn (p n) (hp n hn').1
    have hrv := mo_residual a hn (p (n+1)) (hp (n+1) (by omega)).1
    exact ⟨mo_cross _ _ _ _ (2*a.re) _ _
      ((by simpa [b,c,L,mul_assoc] using hru.1 : |(b n : ℝ)+ (2*a.re)*(c n : ℝ)| ≤ L*‖aeval a (p n)‖).trans
        (mul_le_mul_of_nonneg_left hu.1 hL.le))
      ((by simpa [b,c,L,mul_assoc] using hrv.1 : |(b (n+1) : ℝ)+ (2*a.re)*(c (n+1) : ℝ)| ≤ L*‖aeval a (p (n+1))‖).trans
        (mul_le_mul_of_nonneg_left hv.1 hL.le)) hu.2 hv.2 hsmall,
      mo_cross _ _ _ _ (-(a.re^2+a.im^2)) _ _
      ((by simpa only [d,c,L,neg_mul, ← sub_eq_add_neg] using hru.2 : |(d n : ℝ)+ (-(a.re^2+a.im^2))*(c n : ℝ)| ≤ L*‖aeval a (p n)‖).trans
        (mul_le_mul_of_nonneg_left hu.1 hL.le))
      ((by simpa only [d,c,L,neg_mul, ← sub_eq_add_neg] using hrv.2 : |(d (n+1) : ℝ)+ (-(a.re^2+a.im^2))*(c (n+1) : ℝ)| ≤ L*‖aeval a (p (n+1))‖).trans
        (mul_le_mul_of_nonneg_left hv.1 hL.le)) hu.2 hv.2 hsmall⟩
  let z (n : ℕ) := aeval a (p n) / (c n : ℂ)
  have hz (n) (hN : N ≤ n) : z n = z (n+1) := by
    have hpos := (hnN n hN).1
    have hc₁ : (c n : ℂ) ≠ 0 := by exact_mod_cast hc0 n hpos
    have hc₂ : (c (n+1) : ℂ) ≠ 0 := by exact_mod_cast hc0 (n+1) (by omega)
    have h := hcross n hN
    have h₁ : (b n : ℂ)*(c (n+1) : ℂ) = (b (n+1) : ℂ)*(c n : ℂ) := by
      exact_mod_cast sub_eq_zero.mp h.1
    have h₂ : (d n : ℂ)*(c (n+1) : ℂ) = (d (n+1) : ℂ)*(c n : ℂ) := by
      exact_mod_cast sub_eq_zero.mp h.2
    dsimp only [z]
    apply (div_eq_div_iff hc₁ hc₂).2
    rw [mo_quad a (p n) (hp n hpos).1, mo_quad a (p (n+1)) (hp (n+1) (by omega)).1]
    change ((d n : ℂ)+(b n : ℂ)*a+(c n : ℂ)*a^2)*(c (n+1) : ℂ) =
      ((d (n+1) : ℂ)+(b (n+1) : ℂ)*a+(c (n+1) : ℂ)*a^2)*(c n : ℂ)
    linear_combination a*h₁ + h₂
  have hconst (j : ℕ) : z (N+j) = z N := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hz (N+j) (by omega)).symm.trans ih
  have hpos : 0 < ‖z N‖ := by
    dsimp [z]
    rw [norm_div]
    exact div_pos (hp N (hnN N le_rfl).1).2.1
      (norm_pos_iff.mpr (by exact_mod_cast hc0 N (hnN N le_rfl).1))
  obtain ⟨m,hm⟩ := eventually_atTop.1 (mo_small C (by positivity) ‖z N‖ hpos)
  let n := N+m
  have hn' := (hnN n (by dsimp [n]; omega)).1
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hcZ : (1:ℤ) ≤ |c n| := by
    have hh := abs_pos.mpr (hc0 n hn')
    omega
  have hcR : (1:ℝ) ≤ ‖(c n : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast hcZ
  have hle : ‖z n‖ ≤ (C/(n:ℝ))^n := by
    dsimp [z]
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hcR).trans ((hp n hn').2.2.1.trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by nlinarith)) _))
  exact (not_lt_of_ge hle) (by rw [hconst m]; exact hm n (by dsimp [n]; omega))
lemma mo_map_resultant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : R[X]) (a b : ℕ) :
    φ (f.resultant g a b) = (f.map φ).resultant (g.map φ) a b := by
  change φ (Matrix.det (f.sylvester g a b)) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change φ (f.sylvester g a b i j) = (f.map φ).sylvester (g.map φ) a b i j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
      coeff_map] <;> rw [apply_ite (φ : R → S)] <;> simp

lemma mo_norm_eval (p : ℤ[X]) (z : ℂ) (k : ℕ) (H : ℝ)
    (hd : p.natDegree = k) (hc : ∀ l, |(p.coeff l : ℝ)| ≤ H) :
    ‖(p.map (algebraMap ℤ ℂ)).eval z‖ ≤ H * ∑ i ∈ range (k+1), ‖z‖^i := by
  rw [eval_map, ← aeval_def]
  conv_lhs => rw [p.as_sum_range, hd]
  simp only [map_sum, aeval_monomial]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change ‖(p.coeff i : ℂ)‖ ≤ H
  simpa only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using hc i

lemma mo_prod (s : Multiset ℂ) (f : ℂ → ℂ) (W : ℂ → ℝ) (H : ℝ)
    (hH : 0 ≤ H) (hW : ∀ z, 0 ≤ W z) (hf : ∀ z, ‖f z‖ ≤ H*W z) :
    ‖(s.map f).prod‖ ≤ H^s.card * (s.map W).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
    calc
      _ ≤ (H*W z)*(H^s.card*(s.map W).prod) :=
        mul_le_mul (hf z) ih (norm_nonneg _) (mul_nonneg hH (hW z))
      _ = _ := by ring

lemma mo_trans (a : ℂ) (ha : HasApproximants a) : Transcendental ℚ a := by
  classical
  by_contra ht
  have haI : IsIntegral ℚ a := (show IsAlgebraic ℚ a from not_not.mp ht).isIntegral
  let m := minpoly ℚ a
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m
  obtain ⟨b,hb,hb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) m
  have hb0 : (b:ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have hfm : f.map (algebraMap ℤ ℚ) = C (b:ℚ)*m := by
    calc
      _ = b • m := hb'
      _ = (b:ℚ) • m := (Int.cast_smul_eq_zsmul ℚ b m).symm
      _ = _ := Polynomial.smul_eq_C_mul (b:ℚ)
  have hf0 : f ≠ 0 := by
    intro hz
    have hh := hfm
    rw [hz, Polynomial.map_zero] at hh
    exact (mul_ne_zero (C_ne_zero.mpr hb0) (minpoly.ne_zero haI)) hh.symm
  let F := f.map (algebraMap ℤ ℂ)
  have hF0 : F ≠ 0 := by
    exact fun h => hf0 ((Polynomial.map_eq_zero_iff Int.cast_injective).1 h)
  have hFa : F.eval a = 0 := by
    change (f.map (algebraMap ℤ ℂ)).eval a = 0
    rw [eval_map, ← aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, hfm, map_mul, minpoly.aeval]
    simp
  have hra : a ∈ F.roots := (mem_roots hF0).2 hFa
  let s := F.roots.erase a
  have hs : a ::ₘ s = F.roots := Multiset.cons_erase hra
  let k := s.card + 2
  obtain ⟨C,hC,p,hp⟩ := mo_approx a ha k (by omega)
  let W (z : ℂ) := ∑ i ∈ range (k+1), ‖z‖^i
  let A := max 1 (‖F.leadingCoeff‖^k * (s.map W).prod)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (mo_small (C^(s.card+1)) (by positivity) (1/A) (by positivity))
  let n := N+1
  have hn : 0 < n := by omega
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hd,hpe,he,hc⟩ := hp n hn
  let P := (p n).map (algebraMap ℤ ℂ)
  have hP : P.natDegree = k := (natDegree_map_eq_of_injective Int.cast_injective _).trans hd
  have hpQ : aeval a ((p n).map (algebraMap ℤ ℚ)) ≠ 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact norm_pos_iff.mp hpe
  have hcop : IsCoprime m ((p n).map (algebraMap ℤ ℚ)) :=
    ((minpoly.irreducible haI).isCoprime_or_dvd _).resolve_right
      (fun hh => hpQ (minpoly.dvd_iff.mp hh))
  have hcop' : IsCoprime (f.map (algebraMap ℤ ℚ)) ((p n).map (algebraMap ℤ ℚ)) := by
    rw [hfm]
    apply IsCoprime.mul_left _ hcop
    obtain ⟨u,hu⟩ := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0))
    exact ⟨↑u⁻¹, 0, by rw [← hu]; simp⟩
  let r := f.resultant (p n) f.natDegree k
  have hr0 : r ≠ 0 := by
    intro hz
    have hr := mo_map_resultant (algebraMap ℤ ℚ) f (p n) f.natDegree k
    change (algebraMap ℤ ℚ) r = _ at hr
    rw [hz, map_zero, ← natDegree_map_eq_of_injective
      (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective) f,
      ← hd, ← natDegree_map_eq_of_injective
      (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective) (p n)] at hr
    exact resultant_ne_zero _ _ hcop' hr.symm
  have hrC : (r:ℂ) = F.leadingCoeff^k * (P.eval a * (s.map P.eval).prod) := by
    change (algebraMap ℤ ℂ) r = _
    dsimp only [r]
    rw [mo_map_resultant]
    change F.resultant P f.natDegree k = _
    rw [← natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective) f,
      resultant_eq_prod_eval F P k hP.le (IsAlgClosed.splits F), ← hs]
    simp [F]
  let H := (C*(n:ℝ))^n
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hprod := mo_prod s P.eval W H hH (fun z => by dsimp [W]; positivity)
    (fun z => mo_norm_eval (p n) z k H hd hc)
  have hPa : ‖P.eval a‖ ≤ (C/(n:ℝ)^k)^n := by simpa [P, eval_map, aeval_def] using he
  have hrbound : ‖(r:ℂ)‖ ≤ A*((C/(n:ℝ)^k)^n * H^s.card) := by
    rw [hrC, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ ‖F.leadingCoeff‖^k * ((C/(n:ℝ)^k)^n * (H^s.card * (s.map W).prod)) := by
        gcongr
      _ = (‖F.leadingCoeff‖^k * (s.map W).prod)*((C/(n:ℝ)^k)^n * H^s.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have heq : (C/(n:ℝ)^k)^n * H^s.card ≤ (C^(s.card+1)/(n:ℝ))^n := by
    dsimp [H]
    rw [← pow_mul, Nat.mul_comm n s.card, pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow, pow_succ C]
    rw [show k = s.card+2 from rfl, pow_add]
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have hnp : (n:ℝ)^s.card ≠ 0 := pow_ne_zero _ hn0
    have heq' : C / ((n:ℝ)^s.card * (n:ℝ)^2) * (C^s.card * (n:ℝ)^s.card) =
        C^s.card*C/(n:ℝ)^2 := by field_simp
    rw [heq']
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hlt : ‖(r:ℂ)‖ < 1 := hrbound.trans_lt
    ((mul_le_mul_of_nonneg_left heq hA.le).trans_lt
      ((lt_div_iff₀' hA).mp (hN n (by dsimp [n]; omega))))
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hlt
  have hr' : |r| < (1:ℤ) := by exact_mod_cast hlt
  have hr'' := abs_lt.mp hr'
  omega
lemma mo_uncountable (a b : ℝ) (h : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro hc
  let f (x : ℝ) := a + (b-a)/(1+Real.exp x)
  have hi : Function.Injective f := by
    intro x y he
    apply Real.exp_injective
    dsimp [f] at he
    have hx := Real.exp_pos x
    have hy := Real.exp_pos y
    have he' : (b-a)/(1+Real.exp x) = (b-a)/(1+Real.exp y) := by linarith
    have hh := (div_eq_div_iff (by positivity) (by positivity)).mp he'
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne')
    linarith
  have hr : Set.range f ⊆ Set.Ioo a b := by
    rintro _ ⟨x,rfl⟩
    have hx := Real.exp_pos x
    refine ⟨?_,?_⟩
    · dsimp [f]
      linarith [div_pos (sub_pos.mpr h) (show 0 < 1+Real.exp x by positivity)]
    · dsimp [f]
      have h' : (b-a)/(1+Real.exp x) < b-a := 
        (div_lt_iff₀ (by positivity)).2 (by nlinarith)
      linarith
  have hh : (Set.univ : Set ℝ).Countable := by
    have hh := (hc.mono hr).preimage hi
    simpa using hh
  exact Set.not_countable_univ hh
lemma mo_dense (a b : ℝ) (h : a < b) :
    ∃ x ∈ Set.Ioo a b, Transcendental ℚ (x : ℂ) := by
  by_contra hn
  apply mo_uncountable a b h
  apply (Algebraic.countable ℚ ℝ).mono
  intro x hx
  have ha : IsAlgebraic ℚ (x : ℂ) := by
    by_contra hh
    exact hn ⟨x,hx,hh⟩
  obtain ⟨p,hp,he⟩ := ha
  refine ⟨p,hp,?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← he]
  conv_lhs => rw [p.as_sum_range]
  conv_rhs => rw [p.as_sum_range]
  simp [aeval_monomial]

lemma mo_common (a : ℝ) (ha : (1:ℝ)/2 < a) (hb : a < 1)
    (ht : Transcendental ℚ (a : ℂ)) : HasCommonApproximants (a : ℂ) := by
  intro k hk n hn
  have hpos : 0 ≤ a := by linarith
  obtain ⟨p,hd,hp,he,hc⟩ := mo_exact a 1 le_rfl (by rw [abs_of_nonneg hpos]; exact hb.le)
    ht k (n^n) hk (pow_pos hn _)
  push_cast at he hc
  refine ⟨p,hd,hp,he.trans ?_,hc⟩
  rw [one_pow, mul_one, ← pow_mul, Nat.mul_comm n k]
  have hnorm : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [hnorm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hbase : (4:ℝ) ≤ 8*a := by linarith
  have hnk : k ≤ k*n := by simpa using Nat.mul_le_mul_left k (show 1 ≤ n by omega)
  exact (pow_le_pow_left₀ (by norm_num) hbase _).trans (pow_le_pow_right₀ (by linarith) hnk)

theorem OMA.solution : type_of% @OMA.S_mo_436469.main := by
  constructor
  · intro a
    refine ⟨fun h => ⟨mo_real a h,mo_trans a h⟩,?_⟩
    rintro ⟨hi,ht⟩
    have ha : (a.re : ℂ) = a := by apply Complex.ext <;> simp [hi]
    rw [← ha] at ht ⊢
    let x := a.re
    change HasApproximants (x : ℂ)
    have hx : 0 < ‖(x : ℂ)‖ := by
      apply norm_pos_iff.mpr
      simpa using (mo_int_nonzero ht (show (X : ℤ[X]) ≠ 0 from X_ne_zero))
    let D := max 1 |x|
    have hD : 1 ≤ D := le_max_left ..
    have hB : 1 ≤ 4*D^2 := by nlinarith
    intro k hk
    refine ⟨1,4*D^2/‖(x:ℂ)‖,zero_lt_one,by positivity,?_⟩
    intro n hn
    obtain ⟨p,hd,hp,he,hc⟩ := mo_exact x D hD (le_max_right ..) ht k (n^n) hk (pow_pos hn _)
    push_cast at he hc
    refine ⟨p,hd,hp,he.trans ?_,by simpa using hc⟩
    rw [div_mul_cancel₀ _ hx.ne', ← pow_mul, Nat.mul_comm n k]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ hB (by simpa using Nat.mul_le_mul_left k (show 1 ≤ n by omega))
  · intro q hq h
    obtain ⟨c,hc,h⟩ := h
    have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : 0 < (q:ℝ) := by linarith
    let r : ℝ := ((q:ℝ)-1)/q
    let t := max r (1/2:ℝ)
    let u := min 1 (r+c/q)
    have hr : r < 1 := (div_lt_iff₀ hq0).2 (by linarith)
    have hr' : (1:ℝ)/2 ≤ r := (le_div_iff₀ hq0).2 (by linarith)
    have htr : t = r := max_eq_left hr'
    have htu : t < u := by
      rw [htr]
      exact lt_min hr (lt_add_of_pos_right _ (div_pos hc hq0))
    obtain ⟨x,hx,ht⟩ := mo_dense t u htu
    have h₁ : (1:ℝ)/2 < x := (le_max_right _ _).trans_lt hx.1
    have h₂ : x < 1 := hx.2.trans_le (min_le_left _ _)
    have hh := h x h₁ h₂ (mo_common x h₁ h₂ ht)
    have h₃ : r < x := (le_max_left _ _).trans_lt hx.1
    have h₄ : x < r+c/q := hx.2.trans_le (min_le_right _ _)
    have he : (q:ℝ)*r = (q:ℝ)-1 := by dsimp [r]; field_simp
    have h₅ : 0 ≤ (q:ℝ)*x-((q:ℝ)-1) := by nlinarith
    have h₆ : (q:ℝ)*x-((q:ℝ)-1) < c := by
      have hh' := (lt_div_iff₀ hq0).1 (show x-r < c/q by linarith)
      nlinarith
    have he' : aeval (x:ℂ) (testLinear q) =
      (((q:ℝ)*x-((q:ℝ)-1):ℝ):ℂ) := by simp [testLinear]
    rw [he', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₅] at hh
    exact (not_lt_of_ge hh) h₆
