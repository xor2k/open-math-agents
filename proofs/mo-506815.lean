import OMAStatements.S_mo_506815
open OMA.S_mo_506815 Matrix Topology
open scoped Matrix.Norms.Elementwise

namespace OMA_Helpers
variable {n : ℕ} {c : ℂ}

def F (p : Pairs n) : Mat n := vecMulVec p.1 p.2

lemma anF : AnalyticOnNhd ℂ (@F n) Set.univ := by
  intro p _
  change AnalyticAt ℂ (fun q : Pairs n => fun i j => q.1 i * q.2 j) p
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact (analyticAt_pi_iff.mp analyticAt_fst i).mul (analyticAt_pi_iff.mp analyticAt_snd j)

noncomputable def G (i : Fin (n+1)) (A : Mat n) : Pairs n :=
  (fun j => A j i, fun j => A i j / A i i)

lemma anG (i : Fin (n+1)) (A : Mat n) (h : A i i ≠ 0) : AnalyticAt ℂ (G i) A := by
  have ha (j k : Fin (n+1)) : AnalyticAt ℂ (fun B : Mat n => B j k) A :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := A)) j) k
  exact (analyticAt_pi_iff.mpr fun j => ha j i).prod
    (analyticAt_pi_iff.mpr fun j => (ha i j).div (ha i i) h)

lemma pivot {A : Mat n} (hc : c ≠ 0) (h : A.trace = c) : ∃ i, A i i ≠ 0 := by
  by_contra! h0
  exact hc (h.symm.trans (Finset.sum_eq_zero fun i _ => h0 i))

lemma liftG {A : Mat n} (h : A ∈ affineLocus n c) {i} (hi : A i i ≠ 0) :
    ∃ p : Level n c, p.val = G i A ∧ F p.val = A := by
  have he : F (G i A) = A := by
    ext j k
    change A j i * (A i k / A i i) = A j k
    rw [← mul_div_assoc, h.2 j i i k, mul_div_cancel_right₀ _ hi]
  refine ⟨⟨G i A, ?_⟩, rfl, he⟩
  change (F (G i A)).trace = c
  rw [he, h.1]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_506815.main := by
  intro n c hc
  have well : ∀ p q : Level n c, (scalarOrbits n c).r p q → F p.val = F q.val := by
    intro p q h
    obtain ⟨s, _, hz, hw⟩ := h
    ext i j
    change p.val.1 i * p.val.2 j = q.val.1 i * q.val.2 j
    rw [hz, hw]
    ring
  let e : Rotated n c → Mat n := Quotient.lift (fun p => F p.val) well
  have he (p : Level n c) : e (project p) = F p.val := rfl
  have hr : Set.range e = affineLocus n c := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn with
      | _ p =>
        refine ⟨p.property, ?_⟩
        intro i j k l
        change p.val.1 i * p.val.2 k * (p.val.1 j * p.val.2 l) =
          p.val.1 i * p.val.2 l * (p.val.1 j * p.val.2 k)
        ring
    · intro h
      obtain ⟨i, hi⟩ := pivot hc h.1
      obtain ⟨p, _, hp⟩ := liftG h hi
      exact ⟨project p, hp⟩
  have inj : Function.Injective e := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q h
    have eq (j k) : p.val.1 j * p.val.2 k = q.val.1 j * q.val.2 k :=
      congrArg (fun A : Mat n => A j k) h
    obtain ⟨i, hi⟩ := pivot (A := F p.val) hc p.property
    change p.val.1 i * p.val.2 i ≠ 0 at hi
    have hq := (eq i i) ▸ hi
    have hp := left_ne_zero_of_mul hi
    have hq' := left_ne_zero_of_mul hq
    apply Quotient.sound
    refine ⟨q.val.1 i / p.val.1 i, div_ne_zero hq' hp, ?_, ?_⟩
    · intro j
      apply mul_right_cancel₀ (right_ne_zero_of_mul hq)
      rw [← eq j i, mul_comm (_ / _) _, mul_assoc, div_mul_eq_mul_div, ← eq i i,
        mul_div_cancel_left₀ _ hp]
    · intro j
      rw [div_mul_eq_mul_div, ← eq i j, mul_div_cancel_left₀ _ hp]
  have cont : Continuous e :=
    continuous_quot_lift well ((continuousOn_univ.mp anF.continuousOn).comp continuous_subtype_val)
  have ind : IsInducing e := by
    apply isInducing_iff_nhds.mpr
    intro x
    refine le_antisymm (Filter.map_le_iff_le_comap.mp (cont.tendsto x)) ?_
    intro S hS
    have hx : e x ∈ affineLocus n c := hr ▸ Set.mem_range_self x
    obtain ⟨i, hi⟩ := pivot hc hx.1
    obtain ⟨p, hp, ep⟩ := liftG hx hi
    have hπ : Continuous (project : Level n c → Rotated n c) := continuous_quotient_mk'
    have hpre : project ⁻¹' S ∈ 𝓝 p := (hπ.tendsto p) (by rwa [show project p = x from inj ep])
    rw [nhds_subtype_eq_comap] at hpre
    obtain ⟨T, ht, hsub⟩ := hpre
    rw [hp] at ht
    have hu : IsOpen {B : Mat n | B i i ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    refine ⟨_, Filter.inter_mem (hu.mem_nhds hi) ((anG i (e x) hi).continuousAt ht), ?_⟩
    rintro y ⟨hy, hty⟩
    obtain ⟨q, hq, eq⟩ := liftG (show e y ∈ affineLocus n c by rw [← hr]; exact Set.mem_range_self y) hy
    have hm : project q ∈ S := hsub (show q.val ∈ T by rw [hq]; exact hty)
    rwa [show project q = y from inj eq] at hm
  refine ⟨e, ⟨⟨ind, inj⟩, ?_⟩, hr, ?_, ⟨F, anF, he⟩, ?_⟩
  · rw [hr]
    change IsClosed ({A : Mat n | A.trace = c} ∩
      {A : Mat n | ∀ i j k l, A i k * A j l = A i l * A j k})
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_iInter fun l => isClosed_eq (by fun_prop) (by fun_prop)
  · intro g p
    rw [he, he]
    unfold F
    rw [mul_vecMulVec, vecMulVec_mul]
    rfl
  · rw [hr]
    intro A h
    obtain ⟨i, hi⟩ := pivot hc h.1
    exact ⟨{B | B i i ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, hi,
      G i, fun B hb => anG i B hb, fun _ hb => liftG hb.2 hb.1⟩
