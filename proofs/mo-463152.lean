import OMAStatements.S_mo_463152
open OMA.S_mo_463152
open Filter
open scoped Topology

namespace Radial463152

def q (x : E) : ℝ := ∑ j, (x j)^2

noncomputable def k (x : E) : ℝ := (Real.sqrt (q x))⁻¹

noncomputable def u (x : E) : E := fun a => x a * k x

def delta (a i : Fin 3) : ℝ := if a = i then 1 else 0

lemma q_pos {x : E} (hx : x ≠ 0) : 0 < q x := by
  by_contra! h
  apply hx
  funext a
  change x a = 0
  have ha : (x a)^2 ≤ q x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ a)
  by_contra hn
  exact (not_lt_of_ge (ha.trans h)) (sq_pos_of_ne_zero hn)

lemma q_zero : q (0 : E) = 0 := by
  simp [q]

lemma k_pos {x : E} (hx : x ≠ 0) : 0 < k x :=
  inv_pos.mpr (Real.sqrt_pos.2 (q_pos hx))

lemma q_mul_k_sq {x : E} (hx : x ≠ 0) : q x * k x ^ 2 = 1 := by
  have h := Real.sq_sqrt (q_pos hx).le
  have hn := (Real.sqrt_pos.2 (q_pos hx)).ne'
  unfold k
  calc
    q x * (Real.sqrt (q x))⁻¹ ^ 2 =
        Real.sqrt (q x) ^ 2 * (Real.sqrt (q x))⁻¹ ^ 2 :=
      congrArg (fun z : ℝ => z * (Real.sqrt (q x))⁻¹ ^ 2) h.symm
    _ = 1 := by field_simp

lemma smooth : ContDiffOn ℝ ⊤ u ({0}ᶜ : Set E) := by
  have hq : ContDiff ℝ ⊤ q := by
    unfold q
    simp only [Fin.sum_univ_three]
    fun_prop
  have hr : ContDiffOn ℝ ⊤ (fun x : E => Real.sqrt (q x)) ({0}ᶜ : Set E) :=
    hq.contDiffOn.sqrt (fun x hx => (q_pos (by simpa using hx)).ne')
  have hk : ContDiffOn ℝ ⊤ k ({0}ᶜ : Set E) :=
    hr.inv (fun x hx => (Real.sqrt_pos.2 (q_pos (by simpa using hx))).ne')
  apply contDiffOn_pi.mpr
  intro a
  have ha : ContDiff ℝ ⊤ (fun x : E => x a) := by fun_prop
  exact ha.contDiffOn.mul hk

lemma update_at (x : E) (i : Fin 3) : Function.update x i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

lemma q_update (x : E) (i : Fin 3) (t : ℝ) :
    q (Function.update x i t) = q x - (x i)^2 + t^2 := by
  classical
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin 3))
    (fun j => (Function.update x i t j)^2) (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add (Finset.univ : Finset (Fin 3))
    (fun j => (x j)^2) (Finset.mem_univ i)
  have he : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i,
      (Function.update x i t j)^2) =
      ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, (x j)^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [he, Function.update_self] at h₁
  dsimp only [q]
  linarith

lemma q_deriv (x : E) (i : Fin 3) :
    HasDerivAt (fun t => q (Function.update x i t)) (2 * x i) (x i) := by
  simp only [q_update]
  simpa using ((hasDerivAt_id (x i)).pow 2).const_add (q x - (x i)^2)

lemma coord_deriv (x : E) (a i : Fin 3) :
    HasDerivAt (fun t => Function.update x i t a) (delta a i) (x i) := by
  by_cases h : a = i
  · subst a
    have hfun : (fun t : ℝ => Function.update x i t i) = id := by
      funext t
      simp
    rw [hfun]
    simpa [delta] using hasDerivAt_id (x i)
  · simpa [delta, h, Function.update_of_ne] using hasDerivAt_const (x i) (x a)

lemma k_deriv (x : E) (i : Fin 3) (hx : x ≠ 0) :
    HasDerivAt (fun t => k (Function.update x i t)) (-(x i * k x ^ 3)) (x i) := by
  have hn : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.2 (q_pos hx)).ne'
  have h := (q_deriv x i).sqrt (by simpa only [update_at] using (q_pos hx).ne')
  have hh := h.inv (by simpa only [update_at] using hn)
  simp only [update_at] at hh
  unfold k
  convert hh using 1 <;> first | rfl | field_simp [hn]

lemma first (x : E) (a i : Fin 3) (hx : x ≠ 0) :
    partialD (fun y => u y a) i x = delta a i * k x - x a * x i * k x ^ 3 := by
  unfold partialD
  have h := ((coord_deriv x a i).mul (k_deriv x i hx)).deriv
  simp only [update_at] at h
  change deriv ((fun t => Function.update x i t a) * fun t => k (Function.update x i t)) (x i) = _
  rw [h]
  ring

lemma update_eventually (x : E) (i : Fin 3) (hx : x ≠ 0) :
    ∀ᶠ t in 𝓝 (x i), Function.update x i t ≠ 0 := by
  have hc : Continuous (fun t => q (Function.update x i t)) := by
    simp only [q_update]
    fun_prop
  have hpx : x i ∈ {t : ℝ | 0 < q (Function.update x i t)} := by
    change 0 < q (Function.update x i (x i))
    rw [update_at]
    exact q_pos hx
  have hp : ∀ᶠ t in 𝓝 (x i), 0 < q (Function.update x i t) :=
    (isOpen_lt continuous_const hc).mem_nhds hpx
  filter_upwards [hp] with t ht
  intro he
  rw [he, q_zero] at ht
  exact (lt_irrefl _ ht)

lemma second (x : E) (a i : Fin 3) (hx : x ≠ 0) :
    partialD (partialD (fun y => u y a) i) i x =
      -(2 * delta a i * x i * k x ^ 3) - x a * k x ^ 3 + 3 * x a * (x i)^2 * k x ^ 5 := by
  have he : (fun t => partialD (fun y => u y a) i (Function.update x i t)) =ᶠ[𝓝 (x i)]
      (fun t => delta a i * k (Function.update x i t) -
        Function.update x i t a * t * k (Function.update x i t) ^ 3) := by
    filter_upwards [update_eventually x i hx] with t ht
    rw [first _ _ _ ht]
    simp
  change deriv (fun t => partialD (fun y => u y a) i (Function.update x i t)) (x i) = _
  rw [he.deriv_eq]
  have hk := k_deriv x i hx
  have hh := ((hk.const_mul (delta a i)).sub
    (((coord_deriv x a i).mul (hasDerivAt_id (x i))).mul (hk.pow 3))).deriv
  simp only [Pi.mul_apply, Pi.pow_apply, update_at, id_eq] at hh
  change deriv (fun t => delta a i * k (Function.update x i t) -
    Function.update x i t a * t * k (Function.update x i t) ^ 3) (x i) = _ at hh
  rw [hh]
  ring

lemma sphere (x : E) (hx : x ≠ 0) : (∑ a, (u x a)^2) = 1 := by
  simp only [u, mul_pow, ← Finset.sum_mul]
  exact q_mul_k_sq hx

lemma energy_coord (x : E) (i : Fin 3) (hx : x ≠ 0) :
    (∑ b, (partialD (fun y => u y b) i x)^2) = k x ^ 2 - (x i)^2 * k x ^ 4 := by
  calc
    _ = ∑ b, ((if b = i then k x ^ 2 - 2 * (x i)^2 * k x ^ 4 else 0) +
        (x b)^2 * ((x i)^2 * k x ^ 6)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [first x b i hx]
      by_cases h : b = i
      · subst b
        simp [delta]
        ring
      · simp [delta, h]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change k x ^ 2 - 2 * (x i)^2 * k x ^ 4 + q x * ((x i)^2 * k x ^ 6) = _
      linear_combination ((x i)^2 * k x ^ 4) * q_mul_k_sq hx

lemma energy (x : E) (hx : x ≠ 0) :
    (∑ i, ∑ b, (partialD (fun y => u y b) i x)^2) = 2 * k x ^ 2 := by
  simp only [energy_coord x _ hx, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [show (∑ _ : Fin 3, k x ^ 2) = 3 * k x ^ 2 by simp]
  change 3 * k x ^ 2 - q x * k x ^ 4 = _
  linear_combination -(k x ^ 2) * q_mul_k_sq hx

lemma laplacian (x : E) (a : Fin 3) (hx : x ≠ 0) :
    (∑ i, partialD (partialD (fun y => u y a) i) i x) = -(2 * x a * k x ^ 3) := by
  calc
    _ = ∑ i, ((if i = a then -(2 * x a * k x ^ 3) else 0) -
        x a * k x ^ 3 + (x i)^2 * (3 * x a * k x ^ 5)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [second x a i hx]
      by_cases h : i = a
      · subst i
        simp [delta]
        ring
      · simp [delta, h, Ne.symm h]
        ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [show (∑ _ : Fin 3, x a) = 3 * x a by simp]
      change -(2 * x a * k x ^ 3) - (3 * x a) * k x ^ 3 +
        q x * (3 * x a * k x ^ 5) = _
      linear_combination (3 * x a * k x ^ 3) * q_mul_k_sq hx

lemma nonconstant : ∃ x : E, x ≠ 0 ∧ ∃ y : E, y ≠ 0 ∧ u x ≠ u y := by
  let x : E := fun _ => 1
  let y : E := fun _ => -1
  have hx : x ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 3)
    norm_num [x] at hh
  have hy : y ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 3)
    norm_num [y] at hh
  refine ⟨x, hx, y, hy, ?_⟩
  intro h
  have hh := congrFun h (0 : Fin 3)
  change (1 : ℝ) * k x = (-1 : ℝ) * k y at hh
  linarith [k_pos hx, k_pos hy]

end Radial463152

theorem OMA.solution : type_of% @OMA.S_mo_463152.main := by
  open Radial463152 in
  refine ⟨u, smooth, sphere, ?_, nonconstant⟩
  intro x hx a
  rw [laplacian x a hx, energy x hx]
  unfold u
  ring
