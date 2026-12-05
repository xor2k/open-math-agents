import OMAStatements.S_mo_402946

open OMA.S_mo_402946

namespace OMA.Mo402946

def idx {n : ℕ} (h : 4 ≤ n) (i : Fin 4) : Fin n :=
  Fin.castLE h i

lemma idx_injective {n : ℕ} (h : 4 ≤ n) : Function.Injective (idx h) := by
  intro i j hij
  exact Fin.ext (congrArg (fun k : Fin n => k.val) hij)

noncomputable def frame {n : ℕ} (h : 4 ≤ n) (i : Fin 4) : E n :=
  Pi.single (idx h i) 1

lemma frame_independent {n : ℕ} (h : 4 ≤ n) : LinearIndependent ℝ (frame h) := by
  classical
  unfold frame
  simpa [Function.comp_def] using
    ((Pi.basisFun ℝ (Fin n)).linearIndependent.comp (idx h) (idx_injective h))

noncomputable def jet {n : ℕ} (h : 4 ≤ n) : J n :=
  ContinuousLinearMap.pi fun k =>
    if k = idx h 1 then ContinuousLinearMap.proj (idx h 0)
    else if k = idx h 3 then ContinuousLinearMap.proj (idx h 2)
    else 0

lemma vort_frame {n : ℕ} (h : 4 ≤ n) (A : J n) (i j : Fin 4) :
    vort A (frame h) i j = A (frame h i) (idx h j) - A (frame h j) (idx h i) := by
  classical
  simp [vort, frame, Finset.sum_sub_distrib, Pi.single_apply, mul_ite]

lemma jet_frame {n : ℕ} (h : 4 ≤ n) (i j : Fin 4) :
    jet h (frame h i) (idx h j) =
      if j = 1 ∧ i = 0 ∨ j = 3 ∧ i = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [jet, frame, Pi.single_apply, Fin.ext_iff, idx]

lemma pf_jet {n : ℕ} (h : 4 ≤ n) : pf (jet h) (frame h) = 1 := by
  norm_num [pf, vort_frame, jet_frame, Fin.ext_iff]

lemma continuous_vort {n : ℕ} (v : Fin 4 → E n) (i j : Fin 4) :
    Continuous (fun A : J n => vort A v i j) := by
  unfold vort
  apply continuous_finsetSum
  intro k hk
  have ev (l : Fin 4) : Continuous (fun A : J n => A (v l) k) :=
    (continuous_apply k).comp (ContinuousLinearMap.apply ℝ (E n) (v l)).continuous
  exact ((ev i).mul continuous_const).sub ((ev j).mul continuous_const)

lemma continuous_pf {n : ℕ} (v : Fin 4 → E n) :
    Continuous (fun A : J n => pf A v) := by
  unfold pf
  exact (((continuous_vort v 0 1).mul (continuous_vort v 2 3)).sub
    ((continuous_vort v 0 2).mul (continuous_vort v 1 3))).add
    ((continuous_vort v 0 3).mul (continuous_vort v 1 2))

end OMA.Mo402946

open OMA.Mo402946

theorem OMA.solution : type_of% @OMA.S_mo_402946.main := by
  constructor
  · intro n hn F hF
    obtain ⟨x, v, hv, _⟩ := hF
    have hc := hv.fintype_card_le_finrank
    simp at hc
    omega
  · intro n hn
    let A : J n := jet hn
    let U : Set (J n) := { B | pf B (frame hn) ≠ 0 }
    refine ⟨A, U, A.contDiff, ?_, ?_, ?_⟩
    · exact isOpen_ne.preimage (continuous_pf (frame hn))
    · change pf (fderiv ℝ (⇑A) 0) (frame hn) ≠ 0
      rw [A.fderiv, show A = jet hn from rfl, pf_jet]
      norm_num
    · intro G hG hGU
      exact ⟨0, frame hn, frame_independent hn, hGU⟩
