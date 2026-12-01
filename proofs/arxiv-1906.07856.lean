import OMAStatements.S_arxiv_1906_07856

open OMA.S_arxiv_1906_07856

private theorem map_boxCharacter {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (boxes : Finset (Fin 3 → ℕ)) (u : Fin 3 → Rˣ) :
    f (boxCharacter boxes u) = boxCharacter boxes (fun j => Units.map f.toMonoidHom (u j)) := by
  simp [boxCharacter]

private theorem map_edgeFunction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (boxes : Finset (Fin 3 → ℕ)) (u : Fin 3 → Rˣ) :
    f (edgeFunction boxes u) = edgeFunction boxes (fun j => Units.map f.toMonoidHom (u j)) := by
  simp [edgeFunction, map_boxCharacter]

private theorem edge_dvd {R : Type*} [CommRing R] (boxes : Finset (Fin 3 → ℕ))
    (m : Fin 3 → ℤ) (t : Rˣ) (u : Fin 3 → Rˣ) :
    (1 - (↑(t⁻¹) : R)) ∣
      (↑(t⁻¹) : R) * edgeFunction boxes u - edgeFunction boxes (fun j => u j * t ^ (-m j)) := by
  let d : R := 1 - (↑(t⁻¹) : R)
  let I : Ideal R := Ideal.span {d}
  let q := Ideal.Quotient.mk I
  let qu := Units.map q.toMonoidHom
  have hd : q d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self d)
  have htInv : q (↑(t⁻¹) : R) = 1 := by
    change q (1 - (↑(t⁻¹) : R)) = 0 at hd
    rw [map_sub, map_one, sub_eq_zero] at hd
    exact hd.symm
  have ht : qu t = 1 := by
    have h : qu (t⁻¹) = 1 := Units.ext htInv
    simpa only [map_inv, inv_eq_one] using h
  have hshift : (fun j => qu (u j * t ^ (-m j))) = (fun j => qu (u j)) := by
    funext j
    rw [map_mul, map_zpow, ht, one_zpow, mul_one]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q ((↑(t⁻¹) : R) * edgeFunction boxes u -
    edgeFunction boxes (fun j => u j * t ^ (-m j))) = 0
  rw [map_sub, map_mul, htInv, one_mul, map_edgeFunction, map_edgeFunction, hshift, sub_self]

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_07856.main := by
  intro boxes m leg
  exact edge_dvd boxes m (character (leg 0)) (fun j => character (leg j.succ))
