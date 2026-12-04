import OMAStatements.S_mo_243062

open OMA.S_mo_243062
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V mV mSingleton E P hP Q hMarkov hQ
  unfold Quenched at hQ
  have htransition (ω : Environment V E) (v : V) (B : Set V) (hB : MeasurableSet B) :
      transition ω v B =
        (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B} := by
    unfold transition
    exact Measure.map_apply measurable_subtype_coe hB
  have hcoord (n : ℕ) : Measurable (fun x : ℕ → V => x n) :=
    measurable_pi_apply n
  have hmarginal :
      Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω) :=
    Measure.snd_compProd P Q
  refine ⟨?_, hcoord, ?_, ?_, hmarginal, ?_⟩
  · intro ω v
    refine ⟨⟨?_⟩, htransition ω v⟩
    rw [htransition ω v Set.univ MeasurableSet.univ]
    change (ω v : Measure {k : V // E v k}) Set.univ = 1
    exact measure_univ
  · intro n
    exact (hcoord n).comp measurable_snd
  · intro ω n h k hne
    have hk : MeasurableSet ({k} : Set V) := measurableSet_singleton k
    have hstep := hQ ω n h {k} hk
    rw [htransition ω (h n) {k} hk] at hstep
    simp only [Set.mem_singleton_iff] at hstep
    rw [hstep, mul_comm (Q ω (history n h))]
    exact ENNReal.mul_div_cancel_right hne (measure_ne_top (Q ω) (history n h))
  · intro A hA
    rw [hmarginal]
    exact Measure.bind_apply hA Q.aemeasurable
