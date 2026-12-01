import OMAStatements.S_mo_64264

open scoped BigOperators Bundle ContDiff

namespace OMA.S_mo_64264

/-- The real derivative is complex linear precisely when its antilinear part vanishes. -/
private lemma differentiableAt_iff_antiDeriv_zero {n : ℕ} {f : Model n → ℂ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔ ∀ w, antiDeriv f x w = 0 := by
  constructor
  · intro h w
    rw [antiDeriv, h.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul, sub_self]
  · intro h
    let D := fderiv ℝ f x
    have hI (w : Model n) : D (Complex.I • w) = Complex.I • D w := sub_eq_zero.mp (h w)
    let Dc : Model n →L[ℂ] ℂ :=
      { toFun := D
        map_add' := D.map_add
        map_smul' := by
          intro z w
          change D (z • w) = z • D w
          rw [← Complex.re_add_im z]
          simp only [add_smul, mul_smul, Complex.coe_smul, D.map_add, D.map_smul, hI]
        cont := D.continuous }
    exact (differentiableAt_iff_restrictScalars ℝ hf).2 ⟨Dc, rfl⟩

private lemma antiDeriv_sum {n : ℕ} {ι : Type*} {f : ι → Model n → ℂ}
    {x w : Model n} (u : Finset ι) (hf : ∀ i ∈ u, DifferentiableAt ℝ (f i) x) :
    antiDeriv (fun y => ∑ i ∈ u, f i y) x w = ∑ i ∈ u, antiDeriv (f i) x w := by
  rw [antiDeriv, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, antiDeriv]

private lemma antiDeriv_mul {n : ℕ} {f g : Model n → ℂ} {x w : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    antiDeriv (fun y => f y * g y) x w = antiDeriv f x w * g x + f x * antiDeriv g x w := by
  rw [antiDeriv, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, antiDeriv]
  ring

private def frame {m r : ℕ} (i k : Fin r) : Model m → ℂ :=
  fun _ => if k = i then 1 else 0

private lemma pairing_frame {m r : ℕ} (g : Fin r → Fin r → Model m → ℂ) (i j : Fin r) :
    pairing g (frame i) (frame j) = g i j := by
  funext x
  simp [pairing, frame, mul_ite]

private lemma antiDeriv_frame {m r : ℕ} (i k : Fin r) (x w : Model m) :
    antiDeriv (frame i k) x w = 0 := by
  change antiDeriv (fun _ : Model m => if k = i then 1 else 0) x w = 0
  simp [antiDeriv]

private lemma antiDeriv_pairing {m r : ℕ} {g : Fin r → Fin r → Model m → ℂ}
    {s t : Fin r → Model m → ℂ} {x w : Model m}
    (hg : ∀ i j, DifferentiableAt ℂ (g i j) x)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x) :
    antiDeriv (pairing g s t) x w =
      pairing g (fun i _ => antiDeriv (s i) x w) t x +
        pairing g s (fun j _ => antiDeriv (t j) x w) x := by
  have hgReal (i j : Fin r) := (hg i j).restrictScalars ℝ
  have hdiff (i j : Fin r) := ((hgReal i j).fun_mul (hs i)).fun_mul (ht j)
  have hterm (i j : Fin r) :
      antiDeriv (fun y => g i j y * s i y * t j y) x w =
        g i j x * antiDeriv (s i) x w * t j x + g i j x * s i x * antiDeriv (t j) x w := by
    have hzero := (differentiableAt_iff_antiDeriv_zero (hgReal i j)).1 (hg i j) w
    rw [antiDeriv_mul ((hgReal i j).fun_mul (hs i)) (ht j), antiDeriv_mul (hgReal i j) (hs i),
      hzero, zero_mul, zero_add]
  have hrow (i : Fin r) := antiDeriv_sum (w := w) Finset.univ (fun j _ => hdiff i j)
  unfold pairing
  rw [antiDeriv_sum Finset.univ
    (fun i _ => DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hdiff i j)]
  simp only [hrow, hterm, Finset.sum_add_distrib]

/-- In a holomorphic frame, the two conditions both say that the coefficients are holomorphic. -/
private lemma pairing_iff {m r : ℕ} {U : Set (Model m)} (hU : IsOpen U)
    (g : Fin r → Fin r → Model m → ℂ) (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U) :
    (∀ s t : Fin r → Model m → ℂ,
        (∀ i, DifferentiableOn ℂ (s i) U) → (∀ j, DifferentiableOn ℂ (t j) U) →
        DifferentiableOn ℂ (pairing g s t) U) ↔
      (∀ s t : Fin r → Model m → ℂ,
        (∀ i, ContDiffOn ℝ ∞ (s i) U) → (∀ j, ContDiffOn ℝ ∞ (t j) U) →
        ∀ x ∈ U, ∀ w : Model m, antiDeriv (pairing g s t) x w =
          pairing g (fun i _ => antiDeriv (s i) x w) t x +
            pairing g s (fun j _ => antiDeriv (t j) x w) x) := by
  constructor
  · intro h s t hs ht x hx w
    have hcoeff (i j : Fin r) : DifferentiableOn ℂ (g i j) U := by
      simpa only [pairing_frame] using
        h (frame i) (frame j) (fun _ => differentiableOn_const _) (fun _ => differentiableOn_const _)
    have hU_nhds := hU.mem_nhds hx
    exact antiDeriv_pairing (fun i j => (hcoeff i j x hx).differentiableAt hU_nhds)
      (fun i => ((hs i).differentiableOn (by simp) x hx).differentiableAt hU_nhds)
      (fun j => ((ht j).differentiableOn (by simp) x hx).differentiableAt hU_nhds)
  · intro h s t hs ht
    have hcoeff (i j : Fin r) : DifferentiableOn ℂ (g i j) U := by
      intro x hx
      have hgReal := ((hg i j).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
      apply DifferentiableAt.differentiableWithinAt
      apply (differentiableAt_iff_antiDeriv_zero hgReal).2
      intro w
      have hpair := h (frame i) (frame j) (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
        x hx w
      rw [pairing_frame] at hpair
      simpa [pairing, antiDeriv_frame] using hpair
    unfold pairing
    exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      ((hcoeff i j).mul (hs i)).mul (ht j)

end OMA.S_mo_64264

open OMA.S_mo_64264

theorem OMA.solution : type_of% @OMA.S_mo_64264.main := by
  intro m r M _ _ _ V _ _ _ _ _ _ _ g _ _ hg
  refine forall_congr' fun a => pairing_iff ?_ (coefficients V g a) (hg a)
  -- adapted from `main_proof` in proofs/oeis-a395836.lean
  exact (chartAt (Model m) a).continuousOn_symm.isOpen_inter_preimage
    (chartAt (Model m) a).open_target (trivializationAt (Model r) V a).open_baseSet
