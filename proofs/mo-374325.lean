import OMAStatements.S_mo_374325

open OMA.S_mo_374325

namespace O259W374325

theorem cubic {R : Type} [CommRing R] (A B C : Matrix (Fin 2) (Fin 2) R) :
    A.trace * B.trace * C.trace - A.trace * (B * C).trace - B.trace * (A * C).trace
      - C.trace * (A * B).trace + (A * B * C).trace + (A * C * B).trace = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem two_det {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    2 * A.det = A.trace ^ 2 - (A * A).trace := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

end O259W374325

open O259W374325 in
theorem OMA.solution : type_of% @OMA.S_mo_374325.main := by
  intro G R _ _ _ _ _ _ ρ T h2 hT
  have hmul : ∀ n (g h : G), ((ρ n (g * h) : Matrix (Fin 2) (Fin 2) R)) =
      (ρ n g : Matrix (Fin 2) (Fin 2) R) * (ρ n h : Matrix (Fin 2) (Fin 2) R) := by
    intro n g h
    rw [map_mul, Units.val_mul]
  have T1 : T 1 = 2 := by
    apply tendsto_nhds_unique (hT 1)
    have : (fun n => ((ρ n 1 : Matrix (Fin 2) (Fin 2) R)).trace) = fun _ => (2 : R) := by
      funext n
      rw [map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin]
      norm_num
    rw [this]
    exact tendsto_const_nhds
  have Tcomm : ∀ g h : G, T (g * h) = T (h * g) := by
    intro g h
    apply tendsto_nhds_unique (hT (g * h))
    have : (fun n => ((ρ n (g * h) : Matrix (Fin 2) (Fin 2) R)).trace) =
        fun n => ((ρ n (h * g) : Matrix (Fin 2) (Fin 2) R)).trace := by
      funext n
      rw [hmul, hmul, Matrix.trace_mul_comm]
    rw [this]
    exact hT (h * g)
  have Tcub : ∀ g h k : G, T g * T h * T k - T g * T (h * k) - T h * T (g * k)
      - T k * T (g * h) + T (g * h * k) + T (g * k * h) = 0 := by
    intro g h k
    have lim := (((((((hT g).mul (hT h)).mul (hT k)).sub ((hT g).mul (hT (h * k)))).sub
      ((hT h).mul (hT (g * k)))).sub ((hT k).mul (hT (g * h)))).add (hT (g * h * k))).add
      (hT (g * k * h))
    have zero : ∀ n : ℕ, ((ρ n g : Matrix (Fin 2) (Fin 2) R)).trace *
        ((ρ n h : Matrix (Fin 2) (Fin 2) R)).trace * ((ρ n k : Matrix (Fin 2) (Fin 2) R)).trace
        - ((ρ n g : Matrix (Fin 2) (Fin 2) R)).trace *
          ((ρ n (h * k) : Matrix (Fin 2) (Fin 2) R)).trace
        - ((ρ n h : Matrix (Fin 2) (Fin 2) R)).trace *
          ((ρ n (g * k) : Matrix (Fin 2) (Fin 2) R)).trace
        - ((ρ n k : Matrix (Fin 2) (Fin 2) R)).trace *
          ((ρ n (g * h) : Matrix (Fin 2) (Fin 2) R)).trace
        + ((ρ n (g * h * k) : Matrix (Fin 2) (Fin 2) R)).trace
        + ((ρ n (g * k * h) : Matrix (Fin 2) (Fin 2) R)).trace = 0 := by
      intro n
      rw [hmul n h k, hmul n g k, hmul n g h, hmul n (g * h) k, hmul n g h, hmul n (g * k) h,
        hmul n g k]
      exact cubic _ _ _
    simp only [zero] at lim
    exact tendsto_nhds_unique lim tendsto_const_nhds
  have Tdet : ∀ g : G, Filter.Tendsto (fun n => ((ρ n g : Matrix (Fin 2) (Fin 2) R)).det)
      Filter.atTop (nhds (detOf T g)) := by
    intro g
    have lim := (((hT g).pow 2).sub (hT (g * g))).div_const 2
    have e : ∀ n : ℕ, ((ρ n g : Matrix (Fin 2) (Fin 2) R)).det =
        (((ρ n g : Matrix (Fin 2) (Fin 2) R)).trace ^ 2 -
          ((ρ n (g * g) : Matrix (Fin 2) (Fin 2) R)).trace) / 2 := by
      intro n
      rw [hmul, ← two_det, mul_div_cancel_left₀ _ h2]
    simp only [← e] at lim
    exact lim
  have D1 : detOf T 1 = 1 := by
    apply tendsto_nhds_unique (Tdet 1)
    have : (fun n => ((ρ n 1 : Matrix (Fin 2) (Fin 2) R)).det) = fun _ => (1 : R) := by
      funext n
      rw [map_one, Units.val_one, Matrix.det_one]
    rw [this]
    exact tendsto_const_nhds
  have Dmul : ∀ g h : G, detOf T (g * h) = detOf T g * detOf T h := by
    intro g h
    apply tendsto_nhds_unique (Tdet (g * h))
    have : (fun n => ((ρ n (g * h) : Matrix (Fin 2) (Fin 2) R)).det) =
        fun n => ((ρ n g : Matrix (Fin 2) (Fin 2) R)).det *
          ((ρ n h : Matrix (Fin 2) (Fin 2) R)).det := by
      funext n
      rw [hmul, Matrix.det_mul]
    rw [this]
    exact (Tdet g).mul (Tdet h)
  refine ⟨⟨T1, Tcomm, Tcub⟩, Tdet, D1, Dmul, ?_⟩
  intro hc hu
  apply hu.continuous
  apply Filter.Frequently.of_forall
  intro n
  exact (Units.continuous_val.comp (hc n)).matrix_trace
