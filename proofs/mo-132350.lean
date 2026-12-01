import OMAStatements.S_mo_132350

open OMA.S_mo_132350

-- The endpoint towards the second center lies in its interval, with strictness
-- at the endpoint of that interval facing the first center.
private lemma corner_interval {c r z R : ℝ} (hr : r ≤ R) (h : |c - z| < r + R) :
    if decide (c ≤ z) then z - R < c + r ∧ c + r ≤ z + R
    else z - R ≤ c - r ∧ c - r < z + R := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  by_cases hs : c ≤ z
  · simp [hs]
    constructor <;> linarith
  · have hz : z ≤ c := le_of_lt (lt_of_not_ge hs)
    simp [hs]
    constructor <;> linarith

private lemma overlap_of_same_corner {c r u R v S : ℝ}
    (hR : r ≤ R) (hS : r ≤ S) (hu : |c - u| < r + R) (hv : |c - v| < r + S)
    (hside : decide (c ≤ u) = decide (c ≤ v)) : |u - v| < R + S := by
  have hu' := corner_interval hR hu
  have hv' := corner_interval hS hv
  rw [← hside] at hv'
  rw [abs_lt]
  cases hs : decide (c ≤ u) <;> simp [hs] at hu' hv' <;>
    constructor <;> linarith [hu'.1, hu'.2, hv'.1, hv'.2]

private theorem bound_hit : Bound hit := by
  intro n a s hsize hdisjoint
  -- Erel Segal-Halevi's corner argument, https://math.stackexchange.com/questions/400296
  let corner (i : Fin n) : Bool × Bool :=
    (decide (a.x ≤ (s i).x), decide (a.y ≤ (s i).y))
  have hinj : Function.Injective corner := by
    intro i j hij
    by_contra hne
    apply hdisjoint i j hne
    exact ⟨overlap_of_same_corner (hsize i).1 (hsize j).1 (hsize i).2.1 (hsize j).2.1
        (congrArg Prod.fst hij),
      overlap_of_same_corner (hsize i).1 (hsize j).1 (hsize i).2.2 (hsize j).2.2
        (congrArg Prod.snd hij)⟩
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective corner hinj

theorem OMA.solution : type_of% @OMA.S_mo_132350.main := by
  refine ⟨bound_hit, ?_⟩
  intro hbound
  let a : Sq := ⟨0, 0, 1, by norm_num⟩
  -- Four corner centers and one edge-midpoint center in the square [-2, 2]².
  let centers : Fin 5 → ℝ × ℝ := ![(-2, -2), (-2, 2), (2, -2), (2, 2), (0, 2)]
  let s (i : Fin 5) : Sq := ⟨(centers i).1, (centers i).2, 1, by norm_num⟩
  have htouch (i : Fin 5) : a.r ≤ (s i).r ∧ touch a (s i) := by
    fin_cases i <;> norm_num [a, s, centers, touch]
  have hdisjoint (i j : Fin 5) : i ≠ j → ¬hit (s i) (s j) := by
    fin_cases i <;> fin_cases j <;> norm_num [s, centers, hit]
  exact (by decide : ¬ (5 : ℕ) ≤ 4) (hbound 5 a s htouch hdisjoint)
