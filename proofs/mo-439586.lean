import OMAStatements.S_mo_439586

namespace OMA.P_mo_439586

open OMA.S_mo_439586

private lemma translate_mul {G X : Type*} [Group G] [MulAction G X]
    (g h : G) (S : Set X) :
    S_mo_439586.translate (g * h) S =
      S_mo_439586.translate g (S_mo_439586.translate h S) := by
  simp only [S_mo_439586.translate, Set.image_image, mul_smul]

private lemma translate_mono {G X : Type*} [SMul G X]
    (g : G) {S T : Set X} (hST : S ⊆ T) :
    S_mo_439586.translate g S ⊆ S_mo_439586.translate g T :=
  Set.image_mono hST

private lemma translate_eq_self_of_mem_fixer {G X : Type*} [SMul G X]
    {g : G} {S : Set X} (hg : g ∈ fixer S) :
    S_mo_439586.translate g S = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change g • y ∈ S
    simpa only [hg y hy] using hy
  · intro hx
    exact ⟨x, hx, hg x hx⟩

private lemma sector_subset_iff {ι X : Type*} (chart : (ι → ℝ) → X)
    (hchart : Function.Injective chart) (v w : ι → ℝ) :
    sector chart w ⊆ sector chart v ↔ ∀ i, v i ≤ w i := by
  constructor
  · intro h i
    by_contra hlt
    have hlt' : w i < v i := lt_of_not_ge hlt
    classical
    let x : ι → ℝ := fun j => if j = i then (w i + v i) / 2 else w j + 1
    have hxw : ∀ j, w j < x j := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [x, if_pos rfl]
        linarith
      · simp only [x, if_neg hj]
        linarith
    have hx_mem : chart x ∈ sector chart w := ⟨x, hxw, rfl⟩
    rcases h hx_mem with ⟨y, hyv, hyx⟩
    have hy_eq : y = x := hchart hyx
    subst y
    have hvi : v i < x i := hyv i
    simp only [x, if_pos rfl] at hvi
    linarith
  · intro h z hz
    rcases hz with ⟨x, hx, hxz⟩
    exact ⟨x, fun i => lt_of_le_of_lt (h i) (hx i), hxz⟩

private lemma mem_directionFixers_iff {G ι X : Type*} [SMul G X]
    (chart : (ι → ℝ) → X) (hchart : Function.Injective chart)
    (v : ι → ℝ) (b : G) :
    b ∈ directionFixers chart ↔
      ∃ w, sector chart w ⊆ sector chart v ∧ b ∈ fixer (sector chart w) := by
  simp only [directionFixers, Set.mem_iUnion]
  constructor
  · rintro ⟨u, hu⟩
    let w : ι → ℝ := fun i => max (v i) (u i)
    have hwv : sector chart w ⊆ sector chart v :=
      (sector_subset_iff chart hchart v w).mpr (fun i => le_max_left (v i) (u i))
    have hwu : sector chart w ⊆ sector chart u :=
      (sector_subset_iff chart hchart u w).mpr (fun i => le_max_right (v i) (u i))
    exact ⟨w, hwv, fun x hx => hu x (hwu hx)⟩
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩

end OMA.P_mo_439586

theorem OMA.solution : type_of% @OMA.S_mo_439586.main := by
  intro G ι X _ _ _ chart N Ω hchart _ hΩ hN
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_439586.sector_subset_iff chart hchart
  · exact OMA.P_mo_439586.mem_directionFixers_iff chart hchart
  · intro hdecomp C hC
    rcases hC with ⟨⟨g, v⟩, rfl⟩
    rcases hdecomp g with ⟨p, hp, n, hn, b, hb, rfl⟩
    rcases (OMA.P_mo_439586.mem_directionFixers_iff chart hchart v b).mp hb with
      ⟨w, hwv, hbw⟩
    refine ⟨OMA.S_mo_439586.translate p (Set.range chart), ⟨p, rfl⟩, ?_, ?_⟩
    · intro x hx
      exact ⟨x, hΩ hx, hp x hx⟩
    · refine ⟨OMA.S_mo_439586.translate (p * n * b) (OMA.S_mo_439586.sector chart w),
        ⟨(p * n * b, w), rfl⟩, ?_, ?_⟩
      · exact OMA.P_mo_439586.translate_mono (p * n * b) hwv
      · rw [OMA.P_mo_439586.translate_mul,
          OMA.P_mo_439586.translate_eq_self_of_mem_fixer hbw,
          OMA.P_mo_439586.translate_mul]
        apply OMA.P_mo_439586.translate_mono
        rw [← hN n hn]
        apply OMA.P_mo_439586.translate_mono
        rintro y ⟨x, _, hxy⟩
        exact ⟨x, hxy⟩
