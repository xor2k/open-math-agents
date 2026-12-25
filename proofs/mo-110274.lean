import OMAStatements.S_mo_110274

/-!
# Bousfield complement is an order-reversing involution turning joins into meets

Source: https://mathoverflow.net/questions/110274
Credit: @Kay0k1

Proof: the product is monotone because it distributes over joins, so y <= a x holds exactly when
m x y = bottom. This makes a a Galois connection with itself, the detection hypothesis upgrades
x <= a (a x) to equality, and the join and meet formulas follow. Scope: formal lattice properties
only, no explicit spectra. Partial fit.
-/

open OMA.S_mo_110274

theorem OMA.solution : type_of% @OMA.S_mo_110274.main := by
  intro L _ m hc hd hs
  have mono : ∀ x y z, y ≤ z → m x y ≤ m x z := by
    intro x y z h
    have h2 : m x (sSup {y, z}) = sSup (m x '' {y, z}) := hd x _
    have h3 : sSup ({y, z} : Set L) = z := by simp [h]
    rw [h3] at h2
    rw [h2]
    exact le_sSup ⟨y, by simp, rfl⟩
  have kill : ∀ x, m x (bcomp m x) = ⊥ := by
    intro x
    unfold bcomp
    rw [hd, eq_bot_iff]
    apply sSup_le
    rintro _ ⟨y, hy, rfl⟩
    exact le_of_eq hy
  have gal : ∀ x y, y ≤ bcomp m x ↔ m x y = ⊥ := by
    intro x y
    constructor
    · intro h
      exact eq_bot_iff.mpr ((mono x _ _ h).trans (le_of_eq (kill x)))
    · intro h
      exact le_sSup h
  have invol : ∀ x, bcomp m (bcomp m x) = x := by
    intro x
    apply le_antisymm
    · apply hs
      intro z hz
      have hz' : z ≤ bcomp m x := (gal x z).mpr hz
      exact eq_bot_iff.mpr ((mono (bcomp m (bcomp m x)) _ _ hz').trans
        (le_of_eq ((hc _ _).trans (kill (bcomp m x)))))
    · exact (gal _ _).mpr ((hc _ _).trans (kill x))
  have hsup : ∀ S : Set L, bcomp m (sSup S) = sInf (bcomp m '' S) := by
    intro S
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨s, hs', rfl⟩
      refine (gal s _).mpr ?_
      rw [hc]
      have h1 : m (bcomp m (sSup S)) (sSup S) = ⊥ := (hc _ _).trans (kill _)
      exact eq_bot_iff.mpr ((mono _ _ _ (le_sSup hs')).trans (le_of_eq h1))
    · refine (gal _ _).mpr ?_
      rw [hc, hd, eq_bot_iff]
      apply sSup_le
      rintro _ ⟨s, hs', rfl⟩
      have h1 : m s (sInf (bcomp m '' S)) = ⊥ := (gal s _).mp (sInf_le ⟨s, hs', rfl⟩)
      exact le_of_eq ((hc _ _).trans h1)
  refine ⟨kill, invol, hsup, ?_⟩
  intro S
  have key := hsup (bcomp m '' S)
  have himg : bcomp m '' (bcomp m '' S) = S := by
    rw [Set.image_image]; simp [invol]
  rw [himg] at key
  rw [← key, invol]
