import OMAStatements.S_mo_315192
open OMA.S_mo_315192
open scoped Manifold ContDiff

abbrev ZeroE := EuclideanSpace ℝ (Fin 0)

lemma nat_homotopy_constant {f g : C(ℕ, ℕ)} (h : f.Homotopy g) (x : ℕ) :
    f x = g x := by
  let p : C(unitInterval, ℕ) :=
    h.toContinuousMap.comp ⟨fun t => (t, x), continuous_id.prodMk continuous_const⟩
  have hp : (Set.range p).Subsingleton :=
    (isPreconnected_range p.continuous).subsingleton
  have hh : p 0 = p 1 := hp ⟨0, rfl⟩ ⟨1, rfl⟩
  change h (0, x) = h (1, x) at hh
  simpa only [h.apply_zero, h.apply_one] using hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315192.main) := by
  intro h
  have hi : Isometry (fun _ : ZeroE => (0 : ℕ)) := by
    intro x y
    rw [Subsingleton.elim y x, edist_self, edist_self]
  obtain ⟨e⟩ := h 0 ZeroE ℕ (fun _ => 0) hi (by
    intro P hP hpoly
    exact ⟨ContinuousMap.const P 0, fun m => Subsingleton.elim _ _⟩)
  obtain ⟨H⟩ := e.left_inv
  have h0 := nat_homotopy_constant H 0
  have h1 := nat_homotopy_constant H 1
  change e.invFun (e.toFun 0) = 0 at h0
  change e.invFun (e.toFun 1) = 1 at h1
  rw [Subsingleton.elim (e.toFun 1) (e.toFun 0), h0] at h1
  exact Nat.zero_ne_one h1
