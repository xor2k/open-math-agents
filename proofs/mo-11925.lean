import OMAStatements.S_mo_11925

open Real OMA.S_mo_11925

/-- Adding the fundamental homogeneous mode preserves the forced membrane response. -/
theorem OMA.solution : type_of% @OMA.S_mo_11925.main := by
  intro T ρ a b x y t W u hT hρ _ _ hx hy _ hu
  obtain ⟨q, v, hderiv, hsum, hvertical, hhorizontal⟩ := hu
  let mode : Index := (0, 0)
  let ω := sqrt ((T / ρ) * eigen mode)
  let c := fun s : ℝ => cos (ω * (s - t))
  let d := fun s : ℝ => -sin (ω * (s - t)) * ω
  have hω : ω ^ 2 = (T / ρ) * eigen mode := by
    apply sq_sqrt
    unfold eigen
    positivity
  have hphase (s : ℝ) : HasDerivAt (fun r : ℝ => ω * (r - t)) ω s := by
    simpa using ((hasDerivAt_id s).sub_const t).const_mul ω
  have hc (s : ℝ) : HasDerivAt c (d s) s := (hphase s).cos
  have hd (s : ℝ) : HasDerivAt d (-(T / ρ) * eigen mode * c s) s := by
    have heq : -(T / ρ) * eigen mode * c s = -(cos (ω * (s - t)) * ω) * ω := by
      calc
        -(T / ρ) * eigen mode * c s = -(ω ^ 2) * c s := by rw [hω, neg_mul]
        _ = -(cos (ω * (s - t)) * ω) * ω := by dsimp [c]; ring
    rw [heq]
    exact (hphase s).sin.neg.mul_const ω
  let qh := fun (i : Index) (s : ℝ) => if i = mode then c s else 0
  let vh := fun (i : Index) (s : ℝ) => if i = mode then d s else 0
  have hmode (i : Index) (s : ℝ) :
      HasDerivAt (qh i) (vh i s) s ∧
        HasDerivAt (vh i) (-(T / ρ) * eigen i * qh i s) s := by
    by_cases hi : i = mode
    · subst i
      simpa [qh, vh] using And.intro (hc s) (hd s)
    · simpa [qh, vh, hi] using
        And.intro (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_const s (0 : ℝ))
  refine ⟨fun X Y s => u X Y s + c s * phi mode X Y, ?_, ?_⟩
  · refine ⟨fun i s => q i s + qh i s, fun i s => v i s + vh i s, ?_, ?_, ?_, ?_⟩
    · intro i s
      obtain ⟨hq, hv⟩ := hderiv i s
      obtain ⟨hqh, hvh⟩ := hmode i s
      refine ⟨hq.add hqh, ?_⟩
      simp only [add_sub_right_comm, mul_add]
      exact hv.add hvh
    · intro X hX Y hY s
      have hsingle :
          HasSum (fun i => qh i s * phi i X Y) (c s * phi mode X Y) := by
        convert hasSum_ite_eq mode (c s * phi mode X Y) using 1
        funext i
        by_cases hi : i = mode
        · subst i
          simp [qh]
        · simp [qh, hi]
      simpa only [add_mul] using (hsum X hX Y hY s).add hsingle
    · intro Y s
      obtain ⟨h0, hπ⟩ := hvertical Y s
      simp [mode, phi, h0, hπ]
    · intro X s
      obtain ⟨h0, hπ⟩ := hhorizontal X s
      simp [mode, phi, h0, hπ]
  · have hpos : 0 < c t * phi mode x y := by
      simpa [c, mode, phi] using
        mul_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2) (sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    exact ne_of_gt (lt_add_of_pos_right _ hpos)
