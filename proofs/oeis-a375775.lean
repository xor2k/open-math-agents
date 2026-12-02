import OMAStatements.S_oeis_a375775

private theorem pronic_admissible (q : ℕ) (hq : q.Prime) :
    ∃ x : ℤ, ∀ i : ℕ, ¬ (q : ℤ) ∣ x + (↑(i * (i + 1)) : ℤ) := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fact (1 < q) := ⟨hq.one_lt⟩
  let f : ZMod q → ZMod q := fun t => -(t * (t + 1))
  -- The inputs 0 and -1 collide, so this finite endomap misses a residue.
  have hnot : ¬ Function.Surjective f := by
    intro hsurj
    have hinj := Finite.injective_iff_surjective.mpr hsurj
    have heq : f 0 = f (-1) := by simp [f]
    have hne : (0 : ZMod q) ≠ -1 := by simp
    exact hne (hinj heq)
  obtain ⟨a, ha⟩ : ∃ a, ∀ t, f t ≠ a := by
    simpa only [Function.Surjective, not_forall, not_exists] using hnot
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective a
  refine ⟨x, fun i hd => ha (i : ZMod q) ?_⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  push_cast at hz
  rw [hx] at hz
  change -((i : ZMod q) * ((i : ZMod q) + 1)) = a
  rw [eq_comm, eq_neg_iff_add_eq_zero]
  exact hz

theorem OMA.solution : type_of% @OMA.S_oeis_a375775.main := by
  intro dickson K
  let offset (i : Fin (K + 2)) : ℕ := i.val * (i.val + 1)
  obtain ⟨p, _, hp⟩ := dickson (K + 2) (fun _ => 1) (fun i => (offset i : ℤ))
    (by omega) (fun _ => zero_lt_one) (by
      intro q hq
      obtain ⟨x, hx⟩ := pronic_admissible q hq
      exact ⟨x, fun i => by simpa [offset] using hx i.val⟩) 0
  have hprime (i : ℕ) (hi : i < K + 2) : (p + i * (i + 1)).Prime := by
    simpa only [one_mul, offset, ← Int.natCast_add, Int.toNat_natCast] using hp ⟨i, hi⟩
  refine ⟨p, ?_, ?_, fun i _ hi => hprime i (by omega)⟩
  · simpa using hprime 0 (by omega)
  · simpa using hprime 1 (by omega)
