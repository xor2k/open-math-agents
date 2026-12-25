import OMAStatements.S_mo_440545

/-!
# The invariants of the Wiles defect on the basic Hecke algebras: proofs

Source: https://mathoverflow.net/questions/440545
Credit: @Kay0k1
-/

open OMA.S_mo_440545

section

variable {O : Type} [CommRing O]

private lemma mem2 (m : O) (x : O × O) : x ∈ heckePair m ↔ m ∣ x.1 - x.2 := by
  unfold heckePair
  rw [RingHom.mem_eqLocus]
  simp only [RingHom.comp_apply, RingHom.coe_fst, RingHom.coe_snd, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]

private lemma mem3 (m : O) (x : O × O × O) :
    x ∈ heckeTriple m ↔ m ∣ x.1 - x.2.1 ∧ m ∣ x.1 - x.2.2 := by
  unfold heckeTriple
  rw [Subring.mem_inf, RingHom.mem_eqLocus, RingHom.mem_eqLocus]
  simp only [RingHom.comp_apply, RingHom.coe_fst, RingHom.coe_snd, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]

private lemma ker2 (m : O) (x : heckePair m) : x ∈ RingHom.ker (lam2 m) ↔ x.val.1 = 0 := by
  rw [RingHom.mem_ker]
  exact Iff.rfl

private lemma ker3 (m : O) (x : heckeTriple m) : x ∈ RingHom.ker (lam3 m) ↔ x.val.1 = 0 := by
  rw [RingHom.mem_ker]
  exact Iff.rfl

private lemma p2 (m : O) (x : heckePair m) :
    x ∈ RingHom.ker (lam2 m) ↔ x.val.1 = 0 ∧ m ∣ x.val.2 := by
  rw [ker2]
  constructor
  · intro h
    refine ⟨h, ?_⟩
    have hx := (mem2 m x.val).mp x.prop
    rw [h, zero_sub, dvd_neg] at hx
    exact hx
  · exact fun h => h.1

private lemma p3 (m : O) (x : heckeTriple m) :
    x ∈ RingHom.ker (lam3 m) ↔ x.val.1 = 0 ∧ m ∣ x.val.2.1 ∧ m ∣ x.val.2.2 := by
  rw [ker3]
  constructor
  · intro h
    have hx := (mem3 m x.val).mp x.prop
    rw [h, zero_sub, dvd_neg, zero_sub, dvd_neg] at hx
    exact ⟨h, hx⟩
  · exact fun h => h.1

private lemma p2sq (m : O) (x : heckePair m) :
    x ∈ RingHom.ker (lam2 m) ^ 2 ↔ x.val.1 = 0 ∧ m ^ 2 ∣ x.val.2 := by
  rw [sq]
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr s hs
      rw [p2] at hr hs
      refine ⟨?_, ?_⟩
      · show r.val.1 * s.val.1 = 0
        rw [hr.1, zero_mul]
      · show m ^ 2 ∣ r.val.2 * s.val.2
        rw [sq]
        exact mul_dvd_mul hr.2 hs.2
    · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      refine ⟨?_, ?_⟩
      · show a.val.1 + b.val.1 = 0
        rw [ha1, hb1, add_zero]
      · show m ^ 2 ∣ a.val.2 + b.val.2
        exact dvd_add ha2 hb2
  · rintro ⟨h1, c, hc⟩
    let g : heckePair m := ⟨(0, m), by rw [mem2]; simp⟩
    let d : heckePair m := ⟨(c, c), by rw [mem2]; simp⟩
    have hg : g ∈ RingHom.ker (lam2 m) := (ker2 m g).mpr rfl
    have hx : x = d * (g * g) := by
      apply Subtype.ext
      apply Prod.ext
      · show x.val.1 = c * (0 * 0)
        rw [h1]
        ring
      · show x.val.2 = c * (m * m)
        rw [hc]
        ring
    rw [hx]
    exact Ideal.mul_mem_left _ d (Ideal.mul_mem_mul hg hg)

private lemma p3sq (m : O) (x : heckeTriple m) :
    x ∈ RingHom.ker (lam3 m) ^ 2 ↔ x.val.1 = 0 ∧ m ^ 2 ∣ x.val.2.1 ∧ m ^ 2 ∣ x.val.2.2 := by
  rw [sq]
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr s hs
      rw [p3] at hr hs
      refine ⟨?_, ?_, ?_⟩
      · show r.val.1 * s.val.1 = 0
        rw [hr.1, zero_mul]
      · show m ^ 2 ∣ r.val.2.1 * s.val.2.1
        rw [sq]
        exact mul_dvd_mul hr.2.1 hs.2.1
      · show m ^ 2 ∣ r.val.2.2 * s.val.2.2
        rw [sq]
        exact mul_dvd_mul hr.2.2 hs.2.2
    · rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · show a.val.1 + b.val.1 = 0
        rw [ha1, hb1, add_zero]
      · show m ^ 2 ∣ a.val.2.1 + b.val.2.1
        exact dvd_add ha2 hb2
      · show m ^ 2 ∣ a.val.2.2 + b.val.2.2
        exact dvd_add ha3 hb3
  · rintro ⟨h1, ⟨b, hb⟩, ⟨c, hc⟩⟩
    let g1 : heckeTriple m := ⟨(0, m, 0), by rw [mem3]; simp⟩
    let g2 : heckeTriple m := ⟨(0, 0, m), by rw [mem3]; simp⟩
    let d1 : heckeTriple m := ⟨(b, b, b), by rw [mem3]; simp⟩
    let d2 : heckeTriple m := ⟨(c, c, c), by rw [mem3]; simp⟩
    have hg1 : g1 ∈ RingHom.ker (lam3 m) := (ker3 m g1).mpr rfl
    have hg2 : g2 ∈ RingHom.ker (lam3 m) := (ker3 m g2).mpr rfl
    have hx : x = d1 * (g1 * g1) + d2 * (g2 * g2) := by
      apply Subtype.ext
      apply Prod.ext
      · show x.val.1 = b * (0 * 0) + c * (0 * 0)
        rw [h1]
        ring
      · apply Prod.ext
        · show x.val.2.1 = b * (m * m) + c * (0 * 0)
          rw [hb]
          ring
        · show x.val.2.2 = b * (0 * 0) + c * (m * m)
          rw [hc]
          ring
    rw [hx]
    exact add_mem (Ideal.mul_mem_left _ d1 (Ideal.mul_mem_mul hg1 hg1))
      (Ideal.mul_mem_left _ d2 (Ideal.mul_mem_mul hg2 hg2))

private lemma ann2 (m : O) (hm : ∀ c : O, m * c = 0 → c = 0) (a : O) :
    (∃ y : heckePair m, (∀ z ∈ RingHom.ker (lam2 m), y * z = 0) ∧ lam2 m y = a) ↔ m ∣ a := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    let g : heckePair m := ⟨(0, m), by rw [mem2]; simp⟩
    have hg : g ∈ RingHom.ker (lam2 m) := (ker2 m g).mpr rfl
    have h0 : y.val.2 * m = 0 := congrArg (fun w : heckePair m => w.val.2) (hy g hg)
    have h2 : y.val.2 = 0 := hm _ (by rw [mul_comm]; exact h0)
    have hy' := (mem2 m y.val).mp y.prop
    rw [h2, sub_zero] at hy'
    exact hy'
  · rintro ⟨c, rfl⟩
    refine ⟨⟨(m * c, 0), by rw [mem2]; simp⟩, ?_, rfl⟩
    intro z hz
    have hz1 := (ker2 m z).mp hz
    apply Subtype.ext
    apply Prod.ext
    · show m * c * z.val.1 = 0
      rw [hz1, mul_zero]
    · show 0 * z.val.2 = 0
      exact zero_mul _

private lemma ann3 (m : O) (hm : ∀ c : O, m * c = 0 → c = 0) (a : O) :
    (∃ y : heckeTriple m, (∀ z ∈ RingHom.ker (lam3 m), y * z = 0) ∧ lam3 m y = a) ↔ m ∣ a := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    let g : heckeTriple m := ⟨(0, m, 0), by rw [mem3]; simp⟩
    have hg : g ∈ RingHom.ker (lam3 m) := (ker3 m g).mpr rfl
    have h0 : y.val.2.1 * m = 0 := congrArg (fun w : heckeTriple m => w.val.2.1) (hy g hg)
    have h2 : y.val.2.1 = 0 := hm _ (by rw [mul_comm]; exact h0)
    have hy' := ((mem3 m y.val).mp y.prop).1
    rw [h2, sub_zero] at hy'
    exact hy'
  · rintro ⟨c, rfl⟩
    refine ⟨⟨(m * c, 0, 0), by rw [mem3]; simp⟩, ?_, rfl⟩
    intro z hz
    have hz1 := (ker3 m z).mp hz
    apply Subtype.ext
    apply Prod.ext
    · show m * c * z.val.1 = 0
      rw [hz1, mul_zero]
    · apply Prod.ext
      · show 0 * z.val.2.1 = 0
        exact zero_mul _
      · show 0 * z.val.2.2 = 0
        exact zero_mul _

end

theorem OMA.solution : type_of% @OMA.S_mo_440545.main := by
  intro O _ m hm
  exact ⟨p2 m, p2sq m, ann2 m hm, p3 m, p3sq m, ann3 m hm⟩
