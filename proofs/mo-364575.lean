import OMAStatements.S_mo_364575

open OMA.S_mo_364575
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_364575.main := by
  let f : ℤ →+ ℤ :=
    { toFun := fun n => n + n
      map_zero' := by simp
      map_add' := by intro a b; ac_rfl }
  let G : Fam := fun n => {n}
  let H : Fam := fun m => {n | f n = m}
  refine ⟨f, G, H, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro a b
    change ({a} : Set ℤ) + {b} = {a + b}
    simp
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · change (0 : ℤ) + 0 = 0
      simp
    · intro a b z hz
      obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp hz
      change x + x = a at hx
      change y + y = b at hy
      change z + z = a + b
      omega
    · intro n z hz
      have he : z = n := Set.mem_singleton_iff.mp hz
      subst z
      rfl
    · intro K hK hGK m z hz
      change f z = m at hz
      rw [← hz]
      exact hGK z (by simp [G])
  · intro hH
    have hz : (0 : ℤ) ∈ H 1 + H (-1) := by
      rw [hH.2 1 (-1), show (1 : ℤ) + (-1) = 0 by omega, hH.1]
      simp
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp hz
    change x + x = 1 at hx
    omega
  · rintro ⟨K, hK, hGK, _⟩
    have hz : (0 : ℤ) ∈ K 1 + K (-1) := by
      rw [hK.2 1 (-1), show (1 : ℤ) + (-1) = 0 by omega, hK.1]
      simp
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp hz
    have h1 : (1 : ℤ) ∈ K (1 + 1) := hGK 1 (by simp [G])
    have ht := Set.add_mem_add h1 hy
    rw [hK.2 (1 + 1) (-1), show (1 : ℤ) + 1 + (-1) = 1 by omega] at ht
    have hu := Set.add_mem_add ht hy
    rw [hK.2 1 (-1), show (1 : ℤ) + (-1) = 0 by omega, hK.1] at hu
    have he : (1 : ℤ) + y + y = 0 := Set.mem_singleton_iff.mp hu
    omega
