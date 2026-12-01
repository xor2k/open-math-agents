import OMAStatements.S_mo_374486

open OMA.S_mo_374486

namespace OMA_mo_374486

variable {K V E : Type} [Field K]
variable {s t : E → V} {A : Set V} {B : Set E}
variable {w z : E → K} {g : V → K}

private theorem indecomposable_iff_reachable :
    Indecomposable s t A B ↔ ∃ r : A, ∀ v : A, Nonempty (Walk s t B r v) := by
  classical
  constructor
  · rintro ⟨⟨r, hr⟩, h⟩
    let reachable (v : V) : Bool := decide (Nonempty (Walk s t B r v))
    have hedge (e : E) (he : e ∈ B) : reachable (s e) = reachable (t e) := by
      change decide (Nonempty (Walk s t B r (s e))) =
        decide (Nonempty (Walk s t B r (t e)))
      congr 1
      exact propext ⟨fun ⟨p⟩ => ⟨.fwd e he p⟩, fun ⟨p⟩ => ⟨.rev e he p⟩⟩
    have hroot : reachable r = true := decide_eq_true ⟨.nil r⟩
    refine ⟨⟨r, hr⟩, fun v => of_decide_eq_true ?_⟩
    exact (h reachable hedge r hr v v.property).symm.trans hroot
  · rintro ⟨r, h⟩
    refine ⟨⟨r, r.property⟩, ?_⟩
    intro f hf u hu v hv
    have hwalk {a b : V} (p : Walk s t B a b) : f a = f b := by
      induction p with
      | nil => rfl
      | fwd e he _ ih => exact ih.trans (hf e he)
      | rev e he _ ih => exact ih.trans (hf e he).symm
    obtain ⟨pu⟩ := h ⟨u, hu⟩
    obtain ⟨pv⟩ := h ⟨v, hv⟩
    exact (hwalk pu).symm.trans (hwalk pv)

private theorem pathWeight_gauge (hg : ∀ v, g v ≠ 0)
    (hedge : ∀ e, z e = g (t e) * w e / g (s e))
    {u v : V} (p : Path s t u v) :
    pathWeight z p = (g v / g u) * pathWeight w p := by
  induction p with
  | nil => simp [pathWeight, hg u]
  | snoc e _ ih =>
    simp only [pathWeight, ih, hedge e]
    field_simp [hg]

private theorem transport_ne_zero (hw : ∀ e ∈ B, w e ≠ 0)
    {u v : V} (p : Walk s t B u v) : transport w p ≠ 0 := by
  induction p with
  | nil => exact one_ne_zero
  | fwd e he _ ih => exact mul_ne_zero ih (hw e he)
  | rev e he _ ih => exact mul_ne_zero ih (inv_ne_zero (hw e he))

private theorem transport_gauge (hg : ∀ v, g v ≠ 0) (hw : ∀ e ∈ B, w e ≠ 0)
    (hedge : ∀ e, z e = g (t e) * w e / g (s e))
    {u v : V} (p : Walk s t B u v) :
    transport z p = (g v / g u) * transport w p := by
  induction p with
  | nil => simp [transport, hg u]
  | fwd e _ _ ih =>
    simp only [transport, ih, hedge e]
    field_simp [hg]
  | rev e he _ ih =>
    simp only [transport, ih, hedge e]
    field_simp [hg, hw e he]

private theorem valid_gauge {R : ∀ u v : V, Set (Path s t u v →₀ K)}
    (hvalid : Valid s t A B R w) (hg : ∀ v, g v ≠ 0)
    (hedge : ∀ e, z e = g (t e) * w e / g (s e)) :
    Valid s t A B R z := by
  refine ⟨?_, hvalid.2.1, ?_⟩
  · intro e
    simpa [hedge e, hg] using hvalid.1 e
  · intro u hu v rel hrel
    calc
      rel.sum (fun p c => c * pathWeight z p)
          = (g v / g u) * rel.sum (fun p c => c * pathWeight w p) := by
        simp only [Finsupp.sum, Finset.mul_sum, pathWeight_gauge hg hedge]
        exact Finset.sum_congr rfl fun p _ => by ac_rfl
      _ = 0 := by rw [hvalid.2.2 u hu v rel hrel, mul_zero]

private theorem existsUnique_normalized {R : ∀ u v : V, Set (Path s t u v →₀ K)}
    (hvalid : Valid s t A B R w) (r : A) (p : ∀ v : A, Walk s t B r v)
    (hroot : p r = .nil (r : V)) :
    ∃! z : E → K, Valid s t A B R z ∧ Isomorphic s t w z ∧
      ∀ v : A, transport z (p v) = 1 := by
  classical
  have hw (e : E) (he : e ∈ B) : w e ≠ 0 := (hvalid.1 e).2 he
  let g (v : V) : K := if hv : v ∈ A then (transport w (p ⟨v, hv⟩))⁻¹ else 1
  have hgOn (v : A) : g v = (transport w (p v))⁻¹ := by
    simp [g, v.property]
  have hg (v : V) : g v ≠ 0 := by
    by_cases hv : v ∈ A
    · rw [hgOn ⟨v, hv⟩]
      exact inv_ne_zero (transport_ne_zero hw (p ⟨v, hv⟩))
    · simp [g, hv]
  let z (e : E) : K := g (t e) * w e / g (s e)
  have hz (e : E) : z e = g (t e) * w e / g (s e) := rfl
  have hgr : g r = 1 := by rw [hgOn r, hroot, transport, inv_one]
  refine ⟨z, ⟨valid_gauge hvalid hg hz, ⟨g, hg, hz⟩, ?_⟩, ?_⟩
  · intro v
    rw [transport_gauge hg hw hz, hgr, hgOn v, div_one]
    exact inv_mul_cancel₀ (transport_ne_zero hw (p v))
  · rintro y ⟨_, ⟨a, ha, hy⟩, hnormalized⟩
    have hscale (v : A) : a v / a r = g v := by
      have h := (transport_gauge ha hw hy (p v)).symm.trans (hnormalized v)
      rw [hgOn]
      simpa only [one_div] using (eq_div_iff (transport_ne_zero hw (p v))).2 h
    funext e
    by_cases he : e ∈ B
    · obtain ⟨hs, ht⟩ := hvalid.2.1 e he
      rw [hy e, hz e, ← hscale ⟨t e, ht⟩, ← hscale ⟨s e, hs⟩]
      field_simp [ha]
    · have hzero : w e = 0 := by
        by_contra hne
        exact he ((hvalid.1 e).1 hne)
      simp [hy e, hz e, hzero]

end OMA_mo_374486

theorem OMA.solution : type_of% @OMA.S_mo_374486.main := by
  intro K V E _ s t A B R w hvalid
  exact ⟨OMA_mo_374486.indecomposable_iff_reachable,
    OMA_mo_374486.existsUnique_normalized hvalid⟩
