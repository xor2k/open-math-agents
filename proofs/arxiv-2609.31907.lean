import OMAStatements.S_arxiv_2609_31907

namespace OMA

private theorem triple_closure_commutes {G : Type*} [Group G] {u v w : G}
    (huv : u * v = v * u) (hvw : v * w = w * v) (hwu : w * u = u * w) :
    Subgroup.closure ({u, v, w} : Set G) ≤
      Subgroup.centralizer (Subgroup.closure ({u, v, w} : Set G) : Set G) := by
  -- adapted from `finite_group` in proofs/mo-317286.lean
  rw [Subgroup.centralizer_closure, Subgroup.closure_le]
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | assumption | symm; assumption

private theorem reverse_triples_commute {G : Type*} [Group G] (a b c : G)
    (hbc : b * c = a ^ 2) (hca : c * a = b ^ 2) (hab : a * b = c ^ 2) :
    (a * c * b) * (b * a * c) = (b * a * c) * (a * c * b) := by
  rw [pow_two] at hbc hca hab
  calc
    (a * c * b) * (b * a * c) = a * c * (c * a) * a * c := by
      simpa only [mul_assoc] using congr(a * c * $(hca.symm) * a * c)
    _ = a * (a * b) * a * a * c := by
      simpa only [mul_assoc] using congr(a * $(hab.symm) * a * a * c)
    _ = (b * c) * b * a * a * c := by
      simpa only [mul_assoc] using congr($(hbc.symm) * b * a * a * c)
    _ = b * c * b * (b * c) * c := by
      simpa only [mul_assoc] using congr(b * c * b * $(hbc.symm) * c)
    _ = b * c * (c * a) * c * c := by
      simpa only [mul_assoc] using congr(b * c * $(hca.symm) * c * c)
    _ = b * (a * b) * a * c * c := by
      simpa only [mul_assoc] using congr(b * $(hab.symm) * a * c * c)
    _ = b * a * b * a * (a * b) := by
      simpa only [mul_assoc] using congr(b * a * b * a * $(hab.symm))
    _ = b * a * b * (b * c) * b := by
      simpa only [mul_assoc] using congr(b * a * b * $(hbc.symm) * b)
    _ = (b * a * c) * (a * c * b) := by
      simpa only [mul_assoc] using congr(b * a * $(hca.symm) * c * b)

private theorem commute_of_first_mem {G : Type*} [Group G] (a b c : G)
    (hbc : b * c = a ^ 2) (hca : c * a = b ^ 2) (hab : a * b = c ^ 2)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (ha : a ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G)) :
    ∀ x y : G, x * y = y * x := by
  let S : Set G := {a * c * b, b * a * c, c * b * a}
  have hcomm := triple_closure_commutes (reverse_triples_commute a b c hbc hca hab)
    (reverse_triples_commute b c a hca hab hbc) (reverse_triples_commute c a b hab hbc hca)
  have hau : (a * c * b) * a = a * (a * c * b) :=
    Subgroup.mem_centralizer_iff.mp (hcomm ha) _ (Subgroup.subset_closure (by simp))
  have hcycle : a * (a * c * b) = (b * a * c) * a := calc
    a * (a * c * b) = (a ^ 2) * c * b := by simp only [pow_two, mul_assoc]
    _ = b * (c ^ 2) * b := by rw [← hbc]; simp only [pow_two, mul_assoc]
    _ = b * a * (b ^ 2) := by rw [← hab]; simp only [pow_two, mul_assoc]
    _ = (b * a * c) * a := by rw [← hca]; simp only [mul_assoc]
  -- Conjugation forces the three reverse triples to coincide.
  have hv : b * a * c = a * c * b := mul_right_cancel (hcycle.symm.trans hau.symm)
  have hw : c * b * a = a * c * b := by
    apply mul_left_cancel (a := a)
    simpa only [mul_assoc] using hau
  have hu_center : a * c * b ∈ Subgroup.center G := by
    rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top, ← hgen,
      Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hg | hg | hg <;> subst g
    · exact hau.symm
    · calc
        b * (a * c * b) = (b * a * c) * b := by simp only [mul_assoc]
        _ = (a * c * b) * b := by rw [hv]
    · calc
        c * (a * c * b) = c * (b * a * c) := congrArg (c * ·) hv.symm
        _ = (c * b * a) * c := by simp only [mul_assoc]
        _ = (a * c * b) * c := by rw [hw]
  have hH_center : Subgroup.closure S ≤ Subgroup.center G := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact hu_center
    · rwa [hv]
    · rwa [hw]
  have ha_center := Subgroup.mem_center_iff.mp (hH_center ha)
  have hb_bc : Commute b (b * c) := by
    rw [hbc]
    exact Commute.pow_right (ha_center b : Commute b a) 2
  have hbc_comm : b * c = c * b := mul_left_cancel (by
    simpa only [mul_assoc] using hb_bc.eq)
  have hall := triple_closure_commutes (ha_center b).symm hbc_comm (ha_center c)
  rw [hgen] at hall
  intro x y
  exact Subgroup.mem_centralizer_iff.mp (hall (Subgroup.mem_top y)) x (Subgroup.mem_top x)

private theorem cycle_triple {G : Type*} (u v w : G) :
    ({u, v, w} : Set G) = {v, w, u} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31907.main := by
  intro G _ a b c hbc hca hab hgen hmem
  rcases hmem with ha | hb | hc
  · exact commute_of_first_mem a b c hbc hca hab hgen ha
  · exact commute_of_first_mem b c a hca hab hbc
      (by rwa [← cycle_triple a b c])
      (by rwa [← cycle_triple (a * c * b) (b * a * c) (c * b * a)])
  · exact commute_of_first_mem c a b hab hbc hca
      (by rwa [cycle_triple c a b])
      (by rwa [cycle_triple (c * b * a) (a * c * b) (b * a * c)])
