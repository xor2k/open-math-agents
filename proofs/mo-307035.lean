import OMAStatements.S_mo_307035

open OMA.S_mo_307035

theorem OMA.solution : type_of% @OMA.S_mo_307035.main := by
  classical
  intro X M φ π hzero hadd w hw hfinite
  obtain ⟨S, hS⟩ := hfinite
  have orbit_at (p : PrimeOrbit φ π) {x : X} (hx : x ∈ p.val) :
      p.val = Set.range (fun t : ℝ => φ t x) := by
    obtain ⟨y, hy, _⟩ := p.property.1
    rw [hy] at hx ⊢
    obtain ⟨a, rfl⟩ := hx
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨b - a, ?_⟩
      change φ (b - a) (φ a y) = φ b y
      rw [← hadd, sub_add_cancel]
    · rintro ⟨b, rfl⟩
      exact ⟨b + a, hadd b a y⟩
  have orbit_eq {p q : PrimeOrbit φ π} {x : X} (hp : x ∈ p.val) (hq : x ∈ q.val) :
      p = q :=
    Subtype.ext ((orbit_at p hp).trans (orbit_at q hq).symm)
  have weight_eq (p : PrimeOrbit φ π) {x y : X} (hx : x ∈ p.val) (hy : y ∈ p.val) :
      w x = w y := by
    rw [orbit_at p hy] at hx
    obtain ⟨t, rfl⟩ := hx
    exact hw t y
  have eval_at (d : PrimeOrbit φ π →₀ ℕ) (p : PrimeOrbit φ π) {x : X}
      (hx : x ∈ p.val) : passage d x = d p := by
    unfold passage Finsupp.sum
    rw [Finset.sum_eq_single p]
    · simp [hx]
    · intro q hq hqp
      exact if_neg (fun h => hqp (orbit_eq h hx))
    · intro hp
      simp [Finsupp.notMem_support_iff.mp hp]
  have exists_point (p : PrimeOrbit φ π) : ∃ x, x ∈ p.val := by
    obtain ⟨y, hy, _⟩ := p.property.1
    refine ⟨φ 0 y, ?_⟩
    rw [hy]
    exact ⟨0, rfl⟩
  choose point hpoint using exists_point
  let c : PrimeOrbit φ π →₀ ℕ :=
    Finsupp.onFinset S (fun p => if p ∈ S then w (point p) else 0) (by
      intro p hp
      by_contra h
      simp [h] at hp)
  have coeff (p : PrimeOrbit φ π) : c p = if p ∈ S then w (point p) else 0 := rfl
  have hc (x : X) : passage c x = w x := by
    by_cases hwx : w x = 0
    · rw [hwx]
      unfold passage Finsupp.sum
      apply Finset.sum_eq_zero
      intro p hp
      by_cases hx : x ∈ p.val
      · have heq := weight_eq p hx (hpoint p)
        simp [hx, coeff, ← heq, hwx]
      · simp [hx]
    · obtain ⟨p, hp, hx⟩ := hS x hwx
      have heq := weight_eq p hx (hpoint p)
      rw [eval_at c p hx, coeff, if_pos hp, ← heq]
  refine ⟨c, hc, ?_⟩
  intro d hd
  apply Finsupp.ext
  intro p
  calc
    d p = passage d (point p) := (eval_at d p (hpoint p)).symm
    _ = w (point p) := hd _
    _ = passage c (point p) := (hc _).symm
    _ = c p := eval_at c p (hpoint p)
