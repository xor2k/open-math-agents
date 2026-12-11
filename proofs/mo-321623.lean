import OMAStatements.S_mo_321623

open Set Filter
open scoped Topology

namespace OMA.Mo321623

private theorem mul_eq_zero_of_square
    {S : Type*} {A : Subalgebra ℝ (S → ℝ)} {x : S} {L : A →ₗ[ℝ] ℝ}
    (hpos : ∀ f : A, (∀ y, 0 ≤ (f : S → ℝ) y) →
      (f : S → ℝ) x = 0 → 0 ≤ L f)
    {g h : A} (hg : (g : S → ℝ) x = 0) (hh : (h : S → ℝ) x = 0)
    (hz : L (h * h) = 0) : L (g * h) = 0 := by
  have hlin (r : ℝ) : 0 ≤ L (g * g) + 2 * r * L (g * h) := by
    let u : A := g + r • h
    have hu : (u : S → ℝ) x = 0 := by
      change (g : S → ℝ) x + r * (h : S → ℝ) x = 0
      simp [hg, hh]
    have hn := hpos (u * u) (fun y => mul_self_nonneg ((u : S → ℝ) y))
      (show (u : S → ℝ) x * (u : S → ℝ) x = 0 by simp [hu])
    dsimp only [u] at hn
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_add, map_smul, smul_eq_mul, mul_comm h g, hz, mul_zero, add_zero] at hn
    linarith
  by_contra hb
  let r : ℝ := -(L (g * g) + 1) / (2 * L (g * h))
  have he : L (g * g) + 2 * r * L (g * h) = -1 := by
    dsimp only [r]
    field_simp [hb]
    ring
  have hn := hlin r
  rw [he] at hn
  norm_num at hn

end OMA.Mo321623

theorem OMA.solution : type_of% @OMA.S_mo_321623.main := by
  intro S A P L hP h0 hd x ⟨n, hn⟩
  have hpos (f : A) (hf : ∀ y, 0 ≤ (f : S → ℝ) y)
      (hx : (f : S → ℝ) x = 0) : 0 ≤ L x f := by
    have hlim : Tendsto (slope (fun t => P t f x) 0) (𝓝[Ioi (0 : ℝ)] 0)
        (𝓝 (L x f)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).mp
        (hd f x).Ioi_of_Ici
    apply ge_of_tendsto hlim
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0)] with t ht
    have ht' : 0 < t := ht
    rw [slope_def_field, h0, hx, sub_zero, sub_zero]
    exact div_nonneg (hP t ht' f hf x) ht'.le
  induction n with
  | zero =>
      intro l hl hv
      exact hn l (by omega) hv
  | succ k ih =>
      by_cases hk : k < 2
      · intro l hl hv
        exact hn l (by omega) hv
      apply ih
      intro l hl hv
      by_cases hlt : k + 1 < l.length
      · exact hn l hlt hv
      cases l with
      | nil => simp at hl
      | cons g l =>
          have hlen : l.length = k := by
            simp only [List.length_cons] at hl hlt
            omega
          have hg := hv g (by simp)
          have hv' (f : A) (hf : f ∈ l) : (f : S → ℝ) x = 0 :=
            hv f (List.mem_cons_of_mem _ hf)
          have hh : (l.prod : S → ℝ) x = 0 := by
            cases l with
            | nil => simp at hlen; omega
            | cons a l =>
                change (a : S → ℝ) x * (l.prod : S → ℝ) x = 0
                rw [hv' a (by simp), zero_mul]
          have hz : L x (l.prod * l.prod) = 0 := by
            rw [← List.prod_append]
            apply hn
            · simp only [List.length_append, hlen]
              omega
            · simpa only [List.mem_append, or_self] using hv'
          exact OMA.Mo321623.mul_eq_zero_of_square hpos hg hh hz
