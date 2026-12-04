import OMAStatements.S_mo_291806
open OMA.S_mo_291806

lemma oma_mem_principal_norm {K : Type} [NormedField K] (S : Subring K)
    (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1) (s x : S) (hs : (s : K) ≠ 0) :
    x ∈ Ideal.span {s} ↔ ‖(x : K)‖ ≤ ‖(s : K)‖ := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    change ‖(s : K) * (y : K)‖ ≤ ‖(s : K)‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hS _).mp y.property)
  · intro hx
    have hspos : 0 < ‖(s : K)‖ := norm_pos_iff.mpr hs
    let y : S := ⟨(x : K) / (s : K), (hS _).mpr (by
      rw [norm_div, div_le_iff₀ hspos, one_mul]
      exact hx)⟩
    refine ⟨y, Subtype.ext ?_⟩
    change (x : K) = (s : K) * ((x : K) / (s : K))
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_291806.main := by
  classical
  intro F E _ _ _ f hf hd A B hA hB p hp
  let g : A →+* B := (f.comp A.subtype).codRestrict B fun a =>
    (hB _).mpr (by
      change ‖f (a : F)‖ ≤ 1
      rw [hf]
      exact (hA _).mp a.property)
  have hg (a : A) : (g a : E) = f (a : F) := rfl
  have hpB : (g p : E) ≠ 0 := by
    intro h
    have hn := hf (p : F)
    rw [← hg p, h, norm_zero] at hn
    exact hp (norm_eq_zero.mp hn.symm)
  let I : Ideal A := Ideal.span {p}
  let J : Ideal B := Ideal.span {g p}
  let q : A →+* B ⧸ J := (Ideal.Quotient.mk J).comp g
  have hIq : I ≤ RingHom.ker q := by
    apply Ideal.span_le.mpr
    intro a ha
    have h : a = p := Set.mem_singleton_iff.mp ha
    subst a
    change Ideal.Quotient.mk J (g p) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let Q : A ⧸ I →+* B ⧸ J := Ideal.Quotient.lift I q hIq
  have hQ (a : A) : Q (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (g a) := rfl
  have hinj : Function.Injective Q := by
    intro u v huv
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [hQ, hQ] at huv
    have hm : g (a - b) ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_sub, huv, sub_self]
    have hn := (oma_mem_principal_norm B hB (g p) (g (a - b)) hpB).mp hm
    rw [hg, hg, hf, hf] at hn
    have hm' := (oma_mem_principal_norm A hA p (a - b) hp).mpr hn
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm'
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hsurj : Function.Surjective Q := by
    intro v
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have hpos : 0 < ‖(g p : E)‖ := norm_pos_iff.mpr hpB
    have hle : ‖(g p : E)‖ ≤ 1 := (hB _).mp (g p).property
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hd (b : E) ‖(g p : E)‖ hpos
    have hx' : dist (f x) (b : E) < ‖(g p : E)‖ := by
      first | exact hx | simpa [dist_comm] using hx
    have hfx : ‖f x‖ ≤ 1 := by
      rw [← dist_zero_right]
      calc
        dist (f x) (0 : E) ≤ max (dist (f x) (b : E)) (dist (b : E) 0) :=
          IsUltrametricDist.dist_triangle_max _ _ _
        _ ≤ 1 := max_le (hx'.le.trans hle) (by
          rw [dist_zero_right]
          exact (hB _).mp b.property)
    let a : A := ⟨x, (hA x).mpr (by simpa only [hf] using hfx)⟩
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    rw [hQ]
    have hm : g a - b ∈ J := by
      apply (oma_mem_principal_norm B hB (g p) (g a - b) hpB).mpr
      change ‖(g a : E) - (b : E)‖ ≤ ‖(g p : E)‖
      rw [hg]
      exact (dist_eq_norm (f x) (b : E) ▸ hx'.le)
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  exact ⟨g, RingEquiv.ofBijective Q ⟨hinj, hsurj⟩, hg, hQ⟩
