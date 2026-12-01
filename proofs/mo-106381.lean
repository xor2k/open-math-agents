import OMAStatements.S_mo_106381

open OMA.S_mo_106381

private theorem product_bLe_right {M : Type*} [CommMonoidWithZero M] (a x : M) :
    BLe (a * x) x := by
  intro z hz
  rw [mul_assoc, hz, mul_zero]

-- As in Hovey, Palmieri and Strickland, Proposition 3.7.5, a nonzero smash
-- with a minimal class has that same Bousfield class.
private theorem atom_bLe_of_mul_ne_zero {M : Type*} [CommMonoidWithZero M]
    {a x : M} (ha : Atom a) (hax : a * x ≠ 0) : BLe a x := by
  have hproduct : BLe (a * x) a := by
    rw [mul_comm a x]
    exact product_bLe_right x a
  have hminimal := ha.2 (a * x) hax hproduct
  intro z hz
  exact hminimal z (product_bLe_right a x z hz)

theorem OMA.solution : type_of% @OMA.S_mo_106381.main := by
  intro M _ _ wedge hwedge
  constructor
  · rintro ⟨f, hatom, hunit⟩
    have hdetect (x : M) (hx : x ≠ 0) : ∃ n, f n * x ≠ 0 := by
      by_contra! hann
      have hzero := (hunit x).mp ((hwedge f x).mpr hann)
      exact hx (by simpa only [one_mul] using hzero)
    refine ⟨⟨f, hatom, ?_⟩, ?_, ?_⟩
    · intro a ha
      obtain ⟨n, hn⟩ := hdetect a ha.1
      have hna := atom_bLe_of_mul_ne_zero (hatom n) hn
      exact ⟨n, ha.2 (f n) (hatom n).1 hna, hna⟩
    · intro x hx
      obtain ⟨n, hn⟩ := hdetect x hx
      exact ⟨f n, hatom n, atom_bLe_of_mul_ne_zero (hatom n) hn⟩
    · intro a ha hzero
      obtain ⟨n, hn⟩ := hdetect a ha.1
      exact hn (atom_bLe_of_mul_ne_zero (hatom n) hn a hzero)
  · rintro ⟨⟨f, hatom, henumerates⟩, hcover, hself⟩
    refine ⟨f, hatom, fun z => ?_⟩
    rw [hwedge, one_mul]
    constructor
    · intro hann
      by_contra hz
      obtain ⟨a, ha, hbelow⟩ := hcover z hz
      obtain ⟨n, han, _⟩ := henumerates a ha
      have haz := han z (hann n)
      have hza : z * a = 0 := by simpa only [mul_comm z a] using haz
      exact hself a ha (hbelow a hza)
    · rintro rfl n
      exact mul_zero (f n)
