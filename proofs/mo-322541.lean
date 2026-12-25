import OMAStatements.S_mo_322541

/-!
# Complete intersections: the conormal module I / I^2 is free on the defining equations

Source: https://mathoverflow.net/questions/322541
Credit: @Kay0k1

The boring case of the post made precise in codimension 2. If X is cut out by f, g, the
normal bundle is O(deg f) + O(deg g) restricted to X, hence extends to all of P^n, because
the conormal module I / I^2 of I = (f, g) is free over R / I on the classes of f and g.
Proved for any commutative ring R and f, g with g a nonzerodivisor and f a nonzerodivisor
modulo g: a f + b g lies in I^2 if and only if a and b lie in I. Thus the surjection
(R/I)^2 -> I/I^2, (a, b) -> a f + b g, is an isomorphism. Scope and caveat (partial fit):
this is exactly the complete intersection case that the post calls obvious, in codimension
2; no new example of an extending normal bundle (such as Horrocks-Mumford surfaces) and no
classification is formalized.
-/

open OMA.S_mo_322541

theorem OMA.solution : type_of% @OMA.S_mo_322541.main := by
  intro R _ f g hg hf a b
  constructor
  · intro h
    rw [pow_two, Ideal.span_pair_mul_span_pair] at h
    obtain ⟨x, z1, hz1, e1⟩ := Ideal.mem_span_insert.mp h
    obtain ⟨y, z2, hz2, e2⟩ := Ideal.mem_span_insert.mp hz1
    obtain ⟨y', z3, hz3, e3⟩ := Ideal.mem_span_insert.mp hz2
    obtain ⟨z, e4⟩ := Ideal.mem_span_singleton'.mp hz3
    have E : f * (a - x * f - (y + y') * g) = g * (z * g - b) := by
      linear_combination e1 + e2 + e3 - e4
    obtain ⟨w, hw⟩ := hf _ ⟨_, E⟩
    have ha : x * f + (y + y' + w) * g = a := by linear_combination -hw
    have E2 : f * (g * w) = g * (z * g - b) := by rw [← hw]; exact E
    have hb0 : g * (f * w - (z * g - b)) = 0 := by linear_combination E2
    have hb := hg _ hb0
    have hb' : (-w) * f + z * g = b := by linear_combination -hb
    exact ⟨Ideal.mem_span_pair.mpr ⟨x, y + y' + w, ha⟩, Ideal.mem_span_pair.mpr ⟨-w, z, hb'⟩⟩
  · rintro ⟨ha, hb⟩
    rw [pow_two]
    have hfI : f ∈ Ideal.span ({f, g} : Set R) := Ideal.subset_span (by simp)
    have hgI : g ∈ Ideal.span ({f, g} : Set R) := Ideal.subset_span (by simp)
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hfI) (Ideal.mul_mem_mul hb hgI)
