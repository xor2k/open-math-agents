import OMAStatements.S_mo_233210
open OMA.S_mo_233210
open scoped BigOperators

namespace Walk233210

noncomputable def d (x : ℤ) : ℝ := if x = 0 then 0 else Real.exp (-(x.natAbs : ℝ))
noncomputable abbrev p := rightProb
noncomputable def q (x : ℤ) : ℝ := 1 - p x

lemma d_nonneg (x : ℤ) : 0 ≤ d x := by unfold d; split <;> positivity

lemma d_bound (x : ℤ) : d x ≤ (3/8 : ℝ)^x.natAbs := by
  have he : Real.exp (-1) ≤ (3/8 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have h : Real.exp (-(x.natAbs : ℝ)) = Real.exp (-1)^x.natAbs := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  unfold d
  split
  · positivity
  · rw [h]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _

lemma p_eq (x : ℤ) : p x = 1/2 + d x := rfl
lemma d_small (x : ℤ) : d x ≤ 3/8 := by
  by_cases hx : x = 0
  · norm_num [hx, d]
  · have hn : 1 ≤ x.natAbs := by omega
    exact (d_bound x).trans (by simpa using
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/8)
        (by norm_num : (3/8:ℝ) ≤ 1) hn))
lemma p_lower (x : ℤ) : 1/2 ≤ p x := by linarith [p_eq x, d_nonneg x]
lemma q_lower (x : ℤ) : 1/8 ≤ q x := by unfold q; linarith [p_eq x, d_small x]
lemma p_pos (x : ℤ) : 0 < p x := by linarith [p_lower x]
lemma q_pos (x : ℤ) : 0 < q x := by linarith [q_lower x]

noncomputable def b (x : ℤ) : ℝ := Real.log (p x / q x)

lemma b_bounds (x : ℤ) : 0 ≤ b x ∧ b x ≤ 16 * (3/8 : ℝ)^x.natAbs := by
  have hq := q_pos x
  have h : 0 < p x / q x := div_pos (p_pos x) hq
  have hh : p x - q x = 2 * d x := by unfold q; linarith [p_eq x]
  constructor
  · apply Real.log_nonneg
    apply (le_div_iff₀ hq).2
    linarith [d_nonneg x]
  · refine (Real.log_le_sub_one_of_pos h).trans ?_
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hq).2
    have hu := mul_le_mul_of_nonneg_left (q_lower x)
      (show 0 ≤ 16 * (3/8 : ℝ)^x.natAbs by positivity)
    linarith [d_bound x]

noncomputable def prim (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  if 0 ≤ x then ∑ i ∈ Finset.range x.natAbs, f (i + 1)
  else -∑ i ∈ Finset.range x.natAbs, f (-(i : ℤ))

lemma prim_step (f : ℤ → ℝ) (x : ℤ) : prim f (x+1) = prim f x + f (x+1) := by
  unfold prim
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ x+1 := by omega
    rw [if_pos hx, if_pos hy]
    have hn : (x+1).natAbs = x.natAbs + 1 := by omega
    rw [hn, Finset.sum_range_succ]
    congr 2
    omega
  · rw [if_neg hx]
    by_cases hy : 0 ≤ x+1
    · have h : x = -1 := by omega
      subst x
      simp
    · rw [if_neg hy]
      have hn : x.natAbs = (x+1).natAbs + 1 := by omega
      conv_rhs => rw [hn, Finset.sum_range_succ]
      have he : (-(↑(x+1).natAbs : ℤ)) = x+1 := by omega
      rw [he]
      ring

lemma geom (n : ℕ) : (∑ i ∈ Finset.range n, (3/8 : ℝ)^i) ≤ 2 := by
  have h : (∑ i ∈ Finset.range n, (3/8 : ℝ)^i) * (1 - 3/8) =
      1 - (3/8 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  nlinarith [show 0 ≤ (3/8 : ℝ)^n by positivity]

lemma prim_bound (x : ℤ) : -32 ≤ prim b x ∧ prim b x ≤ 32 := by
  have aux (n : ℕ) (g : ℕ → ℤ) (hg : ∀ i, i ≤ (g i).natAbs) :
      0 ≤ ∑ i ∈ Finset.range n, b (g i) ∧ ∑ i ∈ Finset.range n, b (g i) ≤ 32 := by
    refine ⟨Finset.sum_nonneg fun i _ => (b_bounds _).1, ?_⟩
    calc
      _ ≤ ∑ i ∈ Finset.range n, 16 * (3/8 : ℝ)^i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (b_bounds _).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hg i)) (by norm_num))
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith [geom n]
  unfold prim
  split
  · obtain ⟨h₁,h₂⟩ := aux x.natAbs (fun i => (i:ℤ)+1) (by intro i; omega)
    exact ⟨by linarith,h₂⟩
  · obtain ⟨h₁,h₂⟩ := aux x.natAbs (fun i => -(i:ℤ)) (by intro i; omega)
    exact ⟨by linarith, by linarith⟩

noncomputable def a (x : ℤ) := Real.exp (prim b x)
noncomputable def w (x : ℤ) := a x / p x
noncomputable def L : ℝ := Real.exp (-32)
noncomputable def U : ℝ := 2 * Real.exp 32

lemma L_pos : 0 < L := Real.exp_pos _
lemma U_pos : 0 < U := by unfold U; positivity
lemma a_lower (x : ℤ) : L ≤ a x := Real.exp_le_exp.mpr (prim_bound x).1
lemma a_pos (x : ℤ) : 0 < a x := L_pos.trans_le (a_lower x)
lemma w_bounds (x : ℤ) : L ≤ w x ∧ w x ≤ U := by
  have hp := p_pos x
  have ha := a_pos x
  have hp' : p x ≤ 1 := by have := q_pos x; unfold q at this; linarith
  constructor
  · exact (a_lower x).trans ((le_div_iff₀ hp).2 (by nlinarith))
  · have hh : a x ≤ Real.exp 32 := Real.exp_le_exp.mpr (prim_bound x).2
    apply (div_le_iff₀ hp).2
    unfold U
    nlinarith [mul_nonneg (Real.exp_pos 32).le (show 0 ≤ p x - 1/2 by linarith [p_lower x])]
lemma w_pos (x : ℤ) : 0 < w x := L_pos.trans_le (w_bounds x).1
lemma wp (x : ℤ) : w x * p x = a x := div_mul_cancel₀ _ (p_pos x).ne'
lemma wq (x : ℤ) : w x * q x = a (x-1) := by
  have hs := prim_step b (x-1)
  rw [show x-1+1=x by ring] at hs
  unfold w a
  rw [hs, Real.exp_add, b, Real.exp_log (div_pos (p_pos x) (q_pos x))]
  field_simp [(p_pos x).ne', (q_pos x).ne']


abbrev FS (f : ℤ → ℝ) := Function.HasFiniteSupport f

lemma fs_dom {f : ℤ → ℝ} (hf : FS f) (g : ℤ → ℝ)
    (h : ∀ x, f x = 0 → g x = 0) : FS g := by
  apply hf.subset
  intro x hx h'
  exact hx (h x h')

lemma fs_shift {f : ℤ → ℝ} (hf : FS f) (k : ℤ) : FS (fun x => f (x+k)) := by
  exact hf.preimage (Equiv.addRight k).injective.injOn

lemma sum_shift (f : ℤ → ℝ) (k : ℤ) : (∑ᶠ x, f (x+k)) = ∑ᶠ x, f x :=
  finsum_comp_equiv (Equiv.addRight k)

lemma summono {f g : ℤ → ℝ} (hf : FS f) (hg : FS g) (h : ∀ x, f x ≤ g x) :
    (∑ᶠ x, f x) ≤ ∑ᶠ x, g x := by
  classical
  let S := (hf.union hg).toFinset
  rw [finsum_eq_sum_of_support_subset f (s := S), finsum_eq_sum_of_support_subset g (s := S)]
  · exact Finset.sum_le_sum (fun x _ => h x)
  · intro x hx
    simpa [S] using (Or.inr hx : x ∈ Function.support f ∪ Function.support g)
  · intro x hx
    simpa [S] using (Or.inl hx : x ∈ Function.support f ∪ Function.support g)

noncomputable def P (f : ℤ → ℝ) (x : ℤ) := p x * f (x+1) + q x * f (x-1)
noncomputable def ip (f g : ℤ → ℝ) := ∑ᶠ x, w x * f x * g x

lemma fs_P {f : ℤ → ℝ} (hf : FS f) : FS (P f) := by
  have h₁ := fs_dom (fs_shift hf 1) (fun x => p x * f (x+1)) (by simp +contextual)
  have h₂ := fs_dom (fs_shift hf (-1)) (fun x => q x * f (x-1)) (by simp +contextual [sub_eq_add_neg])
  exact h₁.add h₂

lemma ip_mono {f g h : ℤ → ℝ} (hf : FS f) (hn : ∀ x, 0 ≤ f x)
    (hle : ∀ x, g x ≤ h x) : ip f g ≤ ip f h := by
  apply summono (fs_dom hf _ (by simp +contextual)) (fs_dom hf _ (by simp +contextual))
  exact fun x => mul_le_mul_of_nonneg_left (hle x) (mul_nonneg (w_pos x).le (hn x))

lemma ip_sym (f g : ℤ → ℝ) : ip f g = ip g f := by
  unfold ip
  congr 1
  funext x
  ring

lemma ip_P {f : ℤ → ℝ} (hf : FS f) (g : ℤ → ℝ) : ip (P f) g = ip f (P g) := by
  let A : ℤ → ℝ := fun x => a x * f (x+1) * g x
  let B : ℤ → ℝ := fun x => a (x-1) * f (x-1) * g x
  have hA : FS A := fs_dom (fs_shift hf 1) _ (by simp +contextual [A])
  have hB : FS B := fs_dom (fs_shift hf (-1)) _ (by simp +contextual [B, sub_eq_add_neg])
  have e₁ (x : ℤ) : w x * P f x * g x = A x + B x := by
    unfold A B P
    calc
      _ = (w x * p x) * f (x+1) * g x + (w x * q x) * f (x-1) * g x := by ring
      _ = _ := by rw [wp, wq]
  have e₂ (x : ℤ) : w x * f x * P g x = A (x + -1) + B (x + 1) := by
    unfold A B P
    simp only [show ∀ x : ℤ, x - 1 + 1 = x by intro; omega,
      show ∀ x : ℤ, x + 1 - 1 = x by intro; omega, ← sub_eq_add_neg]
    calc
      _ = (w x * q x) * f x * g (x-1) + (w x * p x) * f x * g (x+1) := by ring
      _ = _ := by rw [wp, wq]
  simp only [ip, e₁, e₂, finsum_add_distrib hA hB,
    finsum_add_distrib (fs_shift hA (-1)) (fs_shift hB 1), sum_shift]

noncomputable def F (z : ℤ) (n : ℕ) (x : ℤ) := kernel n x z

lemma F_step (z : ℤ) (n : ℕ) : F z (n+1) = P (F z n) := rfl
lemma F_zero (z x : ℤ) : F z 0 x = if x = z then 1 else 0 := rfl
lemma fs_F (z : ℤ) (n : ℕ) : FS (F z n) := by
  induction n with
  | zero =>
    apply (Set.finite_singleton z).subset
    intro x hx
    by_contra h
    exact hx (by simp [F_zero, show x ≠ z from h])
  | succ n ih => rw [F_step]; exact fs_P ih

lemma F_nonneg (z : ℤ) (n : ℕ) (x : ℤ) : 0 ≤ F z n x := by
  induction n generalizing x with
  | zero => rw [F_zero]; split <;> norm_num
  | succ n ih =>
    rw [F_step]
    exact add_nonneg (mul_nonneg (p_pos x).le (ih _)) (mul_nonneg (q_pos x).le (ih _))

lemma ip_zero (z : ℤ) (g : ℤ → ℝ) : ip (F z 0) g = w z * g z := by
  unfold ip
  rw [finsum_eq_single _ z (by intro x hx; simp [F_zero, hx])]
  simp [F_zero]

lemma ip_F (z : ℤ) (m n : ℕ) : ip (F z m) (F z n) = w z * F z (m+n) z := by
  induction m generalizing n with
  | zero => simpa using ip_zero z (F z n)
  | succ m ih =>
    rw [F_step z m, ip_P (fs_F z m), ← F_step, ih]
    congr 2
    omega

lemma P_one : P (fun _ => 1) = fun _ => 1 := by
  funext x
  simp [P, q]

lemma mass (z : ℤ) (n : ℕ) : ip (F z n) (fun _ => 1) = w z := by
  induction n with
  | zero => simp [ip_zero]
  | succ n ih => rw [F_step, ip_P (fs_F z n), P_one, ih]

lemma diag_mono (z : ℤ) (n : ℕ) : F z (2*(n+1)) z ≤ F z (2*n) z := by
  have hj (x : ℤ) : P (F z n) x * P (F z n) x ≤ P (fun y => F z n y * F z n y) x := by
    unfold P
    have hh := mul_nonneg (mul_nonneg (p_pos x).le (q_pos x).le)
      (sq_nonneg (F z n (x+1) - F z n (x-1)))
    unfold q at *
    nlinarith
  let f : ℤ → ℝ := fun x => F z n x * F z n x
  have hf : FS f := fs_dom (fs_F z n) _ (by simp +contextual [f])
  have hi : ip (F z (n+1)) (F z (n+1)) ≤ ip (F z n) (F z n) := by
    calc
      _ ≤ ip (P f) (fun _ => 1) := by
        unfold ip
        apply summono (fs_dom (fs_F z (n+1)) _ (by simp +contextual))
          (fs_dom (fs_P hf) _ (by simp +contextual))
        intro x
        rw [mul_one, mul_assoc, F_step]
        exact mul_le_mul_of_nonneg_left (hj x) (w_pos x).le
      _ = _ := by
        rw [ip_P hf, P_one]
        simp only [ip, mul_one, f, mul_assoc]
  rw [ip_F, ip_F] at hi
  rw [← Nat.two_mul, ← Nat.two_mul] at hi
  exact (mul_le_mul_iff_right₀ (w_pos z)).mp hi

noncomputable def G (z : ℤ) (N : ℕ) (x : ℤ) := ∑ i ∈ Finset.range N, F z i x

lemma G_succ (z : ℤ) (N : ℕ) (x : ℤ) : G z (N+1) x = G z N x + F z N x :=
  Finset.sum_range_succ _ _

lemma fs_G (z : ℤ) (N : ℕ) : FS (G z N) := by
  induction N with
  | zero =>
    rw [show G z 0 = 0 by funext x; simp [G]]
    exact Function.hasFiniteSupport_zero
  | succ N ih =>
    rw [show G z (N+1) = G z N + F z N from funext (G_succ z N)]
    exact ih.add (fs_F z N)

lemma G_nonneg (z : ℤ) (N : ℕ) (x : ℤ) : 0 ≤ G z N x :=
  Finset.sum_nonneg fun i _ => F_nonneg z i x

lemma G_mass (z : ℤ) (N : ℕ) : (∑ᶠ x, w x * G z N x) = N * w z := by
  induction N with
  | zero => simp [G]
  | succ N ih =>
    simp only [G_succ, mul_add, Nat.cast_succ]
    rw [finsum_add_distrib (fs_dom (fs_G z N) _ (by simp +contextual))
      (fs_dom (fs_F z N) _ (by simp +contextual)), ih]
    have h := mass z N
    simp only [ip, mul_one] at h
    rw [h]
    ring

lemma G_res (z : ℤ) (N : ℕ) (x : ℤ) :
    G z N x - P (G z N) x = F z 0 x - F z N x := by
  induction N with
  | zero => simp [G,P]
  | succ N ih =>
    have h : P (G z (N+1)) x = P (G z N) x + F z (N+1) x := by
      conv_rhs => rw [F_step]
      simp only [P, G_succ]
      ring
    rw [G_succ, h]
    linarith

noncomputable def flux (f : ℤ → ℝ) (x : ℤ) := a x * (f x - f (x+1))

lemma fs_flux {f : ℤ → ℝ} (hf : FS f) : FS (flux f) :=
  fs_dom (hf.sub (fs_shift hf 1)) _ (by intro x h; exact mul_eq_zero_of_right _ h)

lemma flux_diff (f : ℤ → ℝ) (x : ℤ) :
    flux f x - flux f (x-1) = w x * (f x - P f x) := by
  unfold flux P
  rw [show x-1+1=x by ring, ← wp x, ← wq x]
  unfold q
  ring

noncomputable def clip (k : ℤ) (f : ℤ → ℝ) (x : ℤ) := if x ≤ k then f x else 0

lemma fs_clip (k : ℤ) {f : ℤ → ℝ} (hf : FS f) : FS (clip k f) :=
  fs_dom hf _ (by intro x h; simp [clip,h])

lemma flux_sum {f : ℤ → ℝ} (hf : FS f) (k : ℤ) :
    (∑ᶠ x, clip k (fun y => f y - f (y-1)) x) = f k := by
  have e (x : ℤ) : clip k (fun y => f y - f (y-1)) x =
      (clip k f x - clip k f (x + -1)) + (if x = k+1 then f k else 0) := by
    unfold clip
    by_cases h : x ≤ k
    · have h' : x + -1 ≤ k := by omega
      have h'' : x ≠ k+1 := by omega
      simp [h,h',h'',sub_eq_add_neg]
    · by_cases h' : x = k+1
      · subst x
        simp [h, show k+1 + -1 = k by omega]
      · have hh : ¬ x + -1 ≤ k := by omega
        simp [h,h',hh]
  have hs : FS (fun x => if x = k+1 then f k else 0) := by
    apply (Set.finite_singleton (k+1)).subset
    intro x hx
    by_contra hn
    exact hx (if_neg hn)
  simp only [e]
  have hd : FS (fun x => clip k f x - clip k f (x + -1)) :=
    (fs_clip k hf).sub (fs_shift (fs_clip k hf) (-1))
  rw [finsum_add_distrib hd hs,
    finsum_sub_distrib (fs_clip k hf) (fs_shift (fs_clip k hf) (-1)), sum_shift,
    finsum_eq_single (fun x => if x = k+1 then f k else 0) (k+1) (by intro x hx; rw [if_neg hx])]
  simp

lemma flux_le (z : ℤ) (N : ℕ) (k : ℤ) : flux (G z N) k ≤ w z := by
  rw [← flux_sum (fs_flux (fs_G z N)) k]
  have he (x : ℤ) : flux (G z N) x - flux (G z N) (x-1) =
      w x * (F z 0 x - F z N x) := by rw [flux_diff,G_res]
  rw [show (fun x => flux (G z N) x - flux (G z N) (x-1)) = _ from funext he]
  refine (summono (fs_clip k (fs_dom ((fs_F z 0).sub (fs_F z N)) _ (by intro x hx; exact mul_eq_zero_of_right _ hx)))
      (fs_dom (fs_F z 0) (fun x => w x * F z 0 x) (by intro x hx; rw [hx,mul_zero])) ?_).trans_eq ?_
  · intro x
    unfold clip
    split
    · exact mul_le_mul_of_nonneg_left (sub_le_self _ (F_nonneg z N x)) (w_pos x).le
    · exact mul_nonneg (w_pos x).le (F_nonneg z 0 x)
  · simpa [ip] using mass z 0

lemma G_grad (z : ℤ) (N : ℕ) (x : ℤ) :
    G z N x - G z N (x+1) ≤ U/L := by
  have hu : 0 ≤ U/L := div_nonneg U_pos.le L_pos.le
  apply (le_of_mul_le_mul_left ?_ (a_pos x))
  calc
    a x * (G z N x - G z N (x+1)) ≤ w z := flux_le z N x
    _ ≤ U := (w_bounds z).2
    _ = L * (U/L) := by field_simp [L_pos.ne']
    _ ≤ a x * (U/L) := mul_le_mul_of_nonneg_right (a_lower x) hu

lemma G_right (z : ℤ) (N i : ℕ) : G z N z - G z N (z+i) ≤ i * (U/L) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := G_grad z N (z+i)
    push_cast
    rw [← add_assoc]
    linarith

lemma G_bound (z : ℤ) (N r : ℕ) :
    (r:ℝ) * (L * (G z N z - r * (U/L))) ≤ N * w z := by
  classical
  let S := (Finset.range r).map (show ℕ ↪ ℤ from ⟨fun i => z + (i:ℤ), by intro i j h; change z + (i:ℤ) = z + (j:ℤ) at h; omega⟩)
  have he (i : ℕ) (hi : i ∈ Finset.range r) :
      L * (G z N z - r * (U/L)) ≤ w (z+i) * G z N (z+i) := by
    have hc : (i:ℝ) ≤ r := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hg := G_right z N i
    have hh := mul_le_mul_of_nonneg_right hc (div_nonneg U_pos.le L_pos.le)
    exact (mul_le_mul_of_nonneg_left (by linarith) L_pos.le).trans
      (mul_le_mul_of_nonneg_right (w_bounds _).1 (G_nonneg _ _ _))
  have hs : (∑ i ∈ Finset.range r, w (z+i) * G z N (z+i)) ≤ N * w z := by
    rw [← G_mass]
    let f : ℤ → ℝ := fun x => if x ∈ S then w x * G z N x else 0
    have hf : Function.support f ⊆ ↑S := by
      intro x hx
      by_contra hn
      exact hx (if_neg hn)
    calc
      _ = ∑ᶠ x, f x := by
        rw [finsum_eq_sum_of_support_subset f hf, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i hi
        have hmem : z + (i:ℤ) ∈ S := by
          exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
        exact (if_pos hmem).symm
      _ ≤ _ := summono (S.finite_toSet.subset hf) (fs_dom (fs_G z N) _ (by simp +contextual))
        (by intro x; unfold f; split; exact le_rfl; exact mul_nonneg (w_pos x).le (G_nonneg z N x))
  simpa using (Finset.sum_le_sum he).trans hs

lemma G_diag (z : ℤ) (n : ℕ) : (n+1 : ℝ) * F z (2*n) z ≤ G z (2*n+1) z := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    have he : 2*(n+1)+1 = (2*n+1)+1+1 := by omega
    have hm := diag_mono z n
    rw [he,G_succ,G_succ, Nat.cast_succ]
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ) + 1 by positivity),
      F_nonneg z (2*n+1) z]

noncomputable def H (x : ℤ) := prim (fun y => L / a (y-1)) x
noncomputable def s : ℝ := L/U

lemma s_pos : 0 < s := div_pos L_pos U_pos

lemma H_step (x : ℤ) : H (x+1) = H x + L/a x := by
  simpa only [H, add_sub_cancel_right] using prim_step (fun y => L/a (y-1)) x

lemma a_upper (x : ℤ) : a x ≤ U := by
  unfold U
  have hh : a x ≤ Real.exp 32 := Real.exp_le_exp.mpr (prim_bound x).2
  linarith [Real.exp_pos 32]

lemma H_inc (x : ℤ) : s ≤ L/a x ∧ L/a x ≤ 1 :=
  ⟨div_le_div_of_nonneg_left L_pos.le (a_pos x) (a_upper x),
    (div_le_iff₀ (a_pos x)).2 (by simpa using a_lower x)⟩

lemma H_dist (x : ℤ) (i : ℕ) : (i:ℝ)*s ≤ H (x+i)-H x := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    rw [← add_assoc, H_step]
    linarith [(H_inc (x+i)).1]

lemma H_sq (z x : ℤ) :
    P (fun y => (H y - H z)^2) x ≤ (H x-H z)^2+1 := by
  have hr := H_step x
  have hl := H_step (x-1)
  rw [show x-1+1=x by omega] at hl
  have hbal : p x * (L/a x) = q x * (L/a (x-1)) := by
    rw [← wp x, ← wq x]
    field_simp [(w_pos x).ne', (p_pos x).ne', (q_pos x).ne']
  have hu (y : ℤ) : (L/a y)^2 ≤ 1 := by
    have hh := H_inc y
    have hp : 0 ≤ L/a y := (s_pos.le.trans hh.1)
    nlinarith [mul_nonneg (show 0 ≤ 1-L/a y by linarith) (show 0 ≤ 1+L/a y by linarith)]
  simp only [P]
  rw [hr, show H (x-1) = H x - L/a (x-1) by linarith]
  have hq : p x + q x = 1 := by simp [q]
  have h₁ := mul_le_mul_of_nonneg_left (hu x) (p_pos x).le
  have h₂ := mul_le_mul_of_nonneg_left (hu (x-1)) (q_pos x).le
  nlinarith [congrArg (fun v : ℝ => v * (H x-H z)) hbal,
    congrArg (fun v : ℝ => v * (H x-H z)^2) hq]

lemma moment (z : ℤ) (n : ℕ) : ip (F z n) (fun y => (H y-H z)^2) ≤ n * w z := by
  induction n with
  | zero => simp [ip_zero]
  | succ n ih =>
    rw [F_step, ip_P (fs_F z n)]
    refine (ip_mono (fs_F z n) (F_nonneg z n) (H_sq z)).trans ?_
    have he : ip (F z n) (fun x => (H x-H z)^2+1) =
        ip (F z n) (fun x => (H x-H z)^2) + ip (F z n) (fun _ => 1) := by
      unfold ip
      simp only [mul_add]
      exact finsum_add_distrib (fs_dom (fs_F z n) _ (by simp +contextual))
        (fs_dom (fs_F z n) _ (by simp +contextual))
    rw [he,mass,Nat.cast_succ,add_mul,one_mul]
    linarith

lemma sqrt_bounds (n : ℕ) :
    let r : ℕ := (n+1).sqrt
    0 < r ∧ (r:ℝ)^2 ≤ (n:ℝ)+1 ∧ (n:ℝ)+1 ≤ 4*(r:ℝ)^2 := by
  dsimp only
  let r := (n+1).sqrt
  have h : 1 ≤ r := Nat.le_sqrt.mpr (by omega)
  have h₁ := Nat.sqrt_le (n+1)
  have h₂ := Nat.lt_succ_sqrt (n+1)
  have h₃ : (1:ℝ) ≤ r := by exact_mod_cast h
  have h₄ : (r:ℝ)*(r:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast h₁
  have h₅ : (n:ℝ)+1 < ((r:ℝ)+1)*((r:ℝ)+1) := by exact_mod_cast h₂
  exact ⟨h,by nlinarith,by nlinarith⟩

lemma upper (z : ℤ) (n : ℕ) :
    ((n+1).sqrt : ℝ) * F z (2*n) z ≤ 9*U/L := by
  let r := (n+1).sqrt
  obtain ⟨hr, h₁, h₂⟩ := sqrt_bounds n
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hg := G_bound z (2*n+1) r
  push_cast at hg
  have hw := mul_le_mul_of_nonneg_left (w_bounds z).2 (show 0 ≤ 2*(n:ℝ)+1 by positivity)
  have hN := mul_le_mul_of_nonneg_right (show 2*(n:ℝ)+1 ≤ 8*(r:ℝ)^2 by linarith) U_pos.le
  have he : L*(U/L) = U := by field_simp [L_pos.ne']
  have hG : L * G z (2*n+1) z ≤ 9*(r:ℝ)*U := by
    apply le_of_mul_le_mul_left _ hr'
    linear_combination hg + hw + hN + (r:ℝ)^2 * he
  have hd := mul_le_mul_of_nonneg_left (G_diag z n) L_pos.le
  have hh := mul_le_mul_of_nonneg_right h₁ (mul_nonneg L_pos.le (F_nonneg z (2*n) z))
  apply (le_div_iff₀ L_pos).2
  apply le_of_mul_le_mul_left _ hr'
  linear_combination hh + hd + hG

lemma ip_add {f : ℤ → ℝ} (hf : FS f) (g h : ℤ → ℝ) :
    ip f (fun x => g x + h x) = ip f g + ip f h := by
  simp only [ip, mul_add]
  exact finsum_add_distrib
    (fs_dom hf (fun x => w x * f x * g x) (by simp +contextual))
    (fs_dom hf (fun x => w x * f x * h x) (by simp +contextual))

lemma ip_scale (f g : ℤ → ℝ) (c : ℝ) :
    ip f (fun x => c * g x) = c * ip f g := by
  unfold ip
  rw [mul_comm c, finsum_mul]
  congr 1
  funext x
  ring

noncomputable def ind (S : Finset ℤ) (x : ℤ) : ℝ := if x ∈ S then 1 else 0

lemma ind_support (S : Finset ℤ) : Function.support (ind S) ⊆ ↑S := by
  intro x hx
  by_contra hn
  exact hx (if_neg hn)

lemma ind_mass (S : Finset ℤ) : ip (ind S) (fun _ => 1) ≤ (S.card:ℝ)*U := by
  unfold ip
  simp only [mul_one]
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · calc
      _ ≤ ∑ x ∈ S, U := by
        apply Finset.sum_le_sum
        intro x hx
        simpa [ind,hx] using (w_bounds x).2
      _ = _ := by simp
  · intro x hx
    by_contra hn
    apply hx
    change w x * ind S x = 0
    rw [ind, if_neg (show x ∉ S from hn), mul_zero]

noncomputable def D (K : ℕ) : ℝ := L/(2*(U*(2*(K:ℝ)+1)))

lemma D_pos (K : ℕ) : 0 < D K := by
  unfold D
  exact div_pos L_pos (mul_pos (by norm_num) (mul_pos U_pos (by positivity)))

lemma lower (K : ℕ) (hK : 4 ≤ (K:ℝ)*s) (z : ℤ) (n : ℕ) :
    D K / 2 ≤ ((n+1).sqrt:ℝ)*F z (2*n) z := by
  let r := (n+1).sqrt
  obtain ⟨hr, h₁, h₂⟩ := sqrt_bounds n
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let R : ℕ := K*r
  let S := Finset.Icc (z-(R:ℤ)) (z+(R:ℤ))
  let I := ind S
  let f := F z n
  let d := D K
  have hd : 0 < d := D_pos K
  have hf : FS f := fs_F z n
  have hI : FS I := S.finite_toSet.subset (ind_support S)
  have hc : (S.card:ℝ) ≤ (2*(K:ℝ)+1)*r := by
    have hc' : S.card = 2*R+1 := by dsimp [S]; rw [Int.card_Icc]; omega
    rw [hc']
    push_cast
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    dsimp [R]
    push_cast
    nlinarith
  have hout (x : ℤ) (hx : x ∉ S) : 4*(r:ℝ) ≤ |H x-H z| := by
    have hR : (R:ℝ)*s ≥ 4*(r:ℝ) := by
      dsimp [R]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hK hr'.le]
    have hi : ¬ z-(R:ℤ) ≤ x ∨ ¬ x ≤ z+(R:ℤ) := by
      rw [show S = Finset.Icc (z-(R:ℤ)) (z+(R:ℤ)) from rfl, Finset.mem_Icc] at hx
      omega
    rcases hi with hi | hi
    · let i := (z-x).toNat
      have hh : x+(i:ℤ)=z := by dsimp [i]; omega
      have hri : (R:ℝ) ≤ i := by
        exact_mod_cast (show R ≤ i by dsimp [i]; omega)
      have hh' := H_dist x i
      rw [hh] at hh'
      exact hR.trans ((mul_le_mul_of_nonneg_right hri s_pos.le).trans (hh'.trans (by simpa only [neg_sub] using neg_le_abs (H x-H z))))
    · let i := (x-z).toNat
      have hh : z+(i:ℤ)=x := by dsimp [i]; omega
      have hri : (R:ℝ) ≤ i := by
        exact_mod_cast (show R ≤ i by dsimp [i]; omega)
      have hh' := H_dist z i
      rw [hh] at hh'
      exact hR.trans ((mul_le_mul_of_nonneg_right hri s_pos.le).trans (hh'.trans (le_abs_self _)))
  let B : ℝ := 16*(r:ℝ)^2
  have hB : 0 < B := by dsimp [B]; positivity
  have hcut (x : ℤ) : 1 ≤ I x + B⁻¹*(H x-H z)^2 := by
    by_cases hx : x ∈ S
    · simp only [I, ind, if_pos hx]
      have : 0 ≤ B⁻¹*(H x-H z)^2 := by positivity
      linarith
    · simp only [I, ind, if_neg hx, zero_add]
      rw [← div_eq_inv_mul, le_div_iff₀ hB, one_mul]
      have hh := pow_le_pow_left₀ (show 0 ≤ 4*(r:ℝ) by positivity) (hout x hx) 2
      rw [sq_abs] at hh
      dsimp [B]
      nlinarith
  have hm := ip_mono hf (F_nonneg z n) hcut
  rw [mass, ip_add hf, ip_scale] at hm
  have hmoment := mul_le_mul_of_nonneg_left (moment z n) (inv_nonneg.mpr hB.le)
  have hnB : B⁻¹*(n:ℝ) ≤ 1/2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hB]
    dsimp [B]
    linarith
  have hm' : w z / 2 ≤ ip f I := by
    nlinarith [mul_le_mul_of_nonneg_right hnB (w_pos z).le]
  have hsq :
      ip f (fun x => (2*d*r)*I x) ≤ ip f (fun x => (r:ℝ)^2*f x) + ip I (fun _ => d^2) := by
    unfold ip
    rw [← finsum_add_distrib
      (fs_dom hf (fun x => w x * f x * ((r:ℝ)^2*f x)) (by simp +contextual))
      (fs_dom hI (fun x => w x * I x * d^2) (by simp +contextual))]
    apply summono (fs_dom hf _ (by simp +contextual))
      ((fs_dom hf (fun x => w x * f x * ((r:ℝ)^2*f x)) (by simp +contextual)).add
        (fs_dom hI (fun x => w x * I x * d^2) (by simp +contextual)))
    intro x
    have hq : f x * ((2*d*r)*I x) ≤ f x*((r:ℝ)^2*f x) + I x*d^2 := by
      by_cases hx : x ∈ S
      · simp only [I, ind, if_pos hx, mul_one, one_mul]
        nlinarith [sq_nonneg ((r:ℝ)*f x-d)]
      · simp only [I, ind, if_neg hx, mul_zero, zero_mul, add_zero]
        exact mul_nonneg (F_nonneg z n x) (mul_nonneg (sq_nonneg _) (F_nonneg z n x))
    calc
      _ = w x * (f x * ((2*d*r)*I x)) := by ring
      _ ≤ w x * (f x*((r:ℝ)^2*f x) + I x*d^2) := mul_le_mul_of_nonneg_left hq (w_pos x).le
      _ = _ := by
        change _ = w x * f x * ((r:ℝ)^2*f x) + w x * I x * d^2
        ring
  have hscale : ip I (fun _ => d^2) = d^2 * ip I (fun _ => 1) := by
    simpa only [mul_one] using ip_scale I (fun _ => 1) (d^2)
  rw [ip_scale, ip_scale, hscale] at hsq
  have hff : ip f f = w z * F z (2*n) z := by
    dsimp [f]
    rw [ip_F, Nat.two_mul]
  rw [hff] at hsq
  have hcard := (ind_mass S).trans (mul_le_mul_of_nonneg_right hc U_pos.le)
  have he : d * ((2*(K:ℝ)+1)*U) = L/2 := by
    dsimp [d,D]
    have hu := U_pos.ne'
    have hk : (2*(K:ℝ)+1) ≠ 0 := by positivity
    field_simp [hu, hk]
  have hterm : d^2 * ip I (fun _ => 1) ≤ d*r*(w z/2) := by
    have h := mul_le_mul_of_nonneg_left hcard (sq_nonneg d)
    have h' := mul_le_mul_of_nonneg_left (w_bounds z).1
      (show 0 ≤ d*(r:ℝ)/2 by positivity)
    linear_combination h + h' + d*(r:ℝ)*he
  have hbig := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2*d*(r:ℝ) by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos (w_pos z) hr')
  linear_combination hbig + hsq + hterm

lemma odd_zero (z : ℤ) (n : ℕ) (x : ℤ) (h : (x-z+(n:ℤ)) % 2 = 1) :
    F z n x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [F_zero, if_neg]
    intro hx
    omega
  | succ n ih =>
    rw [F_step, P, ih (x+1) (by omega), ih (x-1) (by omega)]
    ring

end Walk233210

theorem OMA.solution : type_of% @OMA.S_mo_233210.main := by
  open Walk233210 in
  have result : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (z : ℤ) (t : ℕ),
      c * kernel t z z ≤ kernel t 0 0 ∧ kernel t 0 0 ≤ C * kernel t z z := by
    obtain ⟨K,hK⟩ := exists_nat_ge (4/s)
    have hk : 4 ≤ (K:ℝ)*s := (div_le_iff₀ s_pos).mp hK
    let l := D K / 2
    let u := 9*U/L
    have hl : 0 < l := div_pos (D_pos K) (by norm_num)
    have hu : 0 < u := div_pos (mul_pos (by norm_num) U_pos) L_pos
    refine ⟨l/u, u/l, div_pos hl hu, div_pos hu hl, ?_⟩
    intro z t
    by_cases ht : t % 2 = 0
    · let n := t/2
      have he : t = 2*n := by dsimp [n]; omega
      rw [he]
      change (l/u)*F z (2*n) z ≤ F 0 (2*n) 0 ∧ F 0 (2*n) 0 ≤ (u/l)*F z (2*n) z
      have hr : 0 < ((n+1).sqrt:ℝ) := by exact_mod_cast (sqrt_bounds n).1
      have hz := upper z n
      have h0 := upper 0 n
      have lz := lower K hk z n
      have l0 := lower K hk 0 n
      constructor
      · apply le_of_mul_le_mul_left _ hr
        calc
          _ = (l/u)*(((n+1).sqrt:ℝ)*F z (2*n) z) := by ring
          _ ≤ (l/u)*u := mul_le_mul_of_nonneg_left hz (div_nonneg hl.le hu.le)
          _ = l := div_mul_cancel₀ _ hu.ne'
          _ ≤ _ := l0
      · apply le_of_mul_le_mul_left _ hr
        calc
          _ ≤ u := h0
          _ = (u/l)*l := (div_mul_cancel₀ _ hl.ne').symm
          _ ≤ (u/l)*(((n+1).sqrt:ℝ)*F z (2*n) z) :=
            mul_le_mul_of_nonneg_left lz (div_nonneg hu.le hl.le)
          _ = _ := by ring
    · have h₁ := odd_zero z t z (by omega)
      have h₂ := odd_zero 0 t 0 (by omega)
      change (l/u)*F z t z ≤ F 0 t 0 ∧ F 0 t 0 ≤ (u/l)*F z t z
      simp [h₁,h₂]
  exact result
