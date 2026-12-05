import OMAStatements.S_mo_393568

open OMA.S_mo_393568

namespace Mo393568Proof

lemma fraction_compare {a b A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (h : B / b ≤ A / a) :
    B / (A + B) ≤ b / (a + b) ∧
      (B / b < A / a → B / (A + B) < b / (a + b)) := by
  constructor
  · have h' := (div_le_div_iff₀ hb ha).mp h
    apply (div_le_div_iff₀ (add_pos hA hB) (add_pos ha hb)).mpr
    nlinarith only [h']
  · intro hs
    have hs' := (div_lt_div_iff₀ hb ha).mp hs
    apply (div_lt_div_iff₀ (add_pos hA hB) (add_pos ha hb)).mpr
    nlinarith only [hs']

lemma angle_compare {a b c A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h₁ : B / b ≤ A / a) (h₂ : C / c ≤ A / a) :
    angle A B C ≤ angle a b c ∧
      (B / b < A / a → angle A B C < angle a b c) := by
  obtain ⟨h₃, h₄⟩ := fraction_compare ha hb hA hB h₁
  obtain ⟨h₅, _⟩ := fraction_compare ha hc hA hC h₂
  have pB : 0 ≤ B / (A + B) := (div_pos hB (add_pos hA hB)).le
  have pC : 0 < C / (A + C) := div_pos hC (add_pos hA hC)
  have pb : 0 ≤ b / (a + b) := (div_pos hb (add_pos ha hb)).le
  have pc : 0 ≤ c / (a + c) := (div_pos hc (add_pos ha hc)).le
  have ub : b / (a + b) ≤ 1 :=
    (div_le_iff₀ (add_pos ha hb)).mpr (by linarith)
  have uc : c / (a + c) ≤ 1 :=
    (div_le_iff₀ (add_pos ha hc)).mpr (by linarith)
  have hu : b / (a + b) * (c / (a + c)) ≤ 1 := by
    simpa using mul_le_mul ub uc pc (by norm_num : (0 : ℝ) ≤ 1)
  have hp : -1 ≤ 1 - 2 * (b / (a + b)) * (c / (a + c)) := by
    linarith only [hu]
  have hq : 1 - 2 * (B / (A + B)) * (C / (A + C)) ≤ 1 := by
    have h := mul_nonneg pB pC.le
    linarith only [h]
  unfold angle
  constructor
  · apply Real.arccos_le_arccos
    have h := mul_le_mul h₃ h₅ pC.le pb
    linarith only [h]
  · intro hs
    have h := (mul_lt_mul_of_pos_right (h₄ hs) pC).trans_le
      (mul_le_mul_of_nonneg_left h₅ pb)
    have hlt : 1 - 2 * (b / (a + b)) * (c / (a + c)) <
        1 - 2 * (B / (A + B)) * (C / (A + C)) := by
      linarith only [h]
    exact Real.arccos_lt_arccos hp hlt hq

end Mo393568Proof

theorem OMA.solution : type_of% @OMA.S_mo_393568.main := by
  classical
  intro V _ _ corners B paths P Q
  let f : V → ℝ := fun v => Q.radius v / P.radius v
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax (v : V) : f v ≤ f m := hm v (Finset.mem_univ v)
  have propagate (x y : V) (hx : x ∉ B) (hxm : f x = f m)
      (edge : ∃ z, (y, z) ∈ corners x) : f y = f m := by
    apply le_antisymm (hmax y)
    by_contra! hlt
    have compare (t : V × V) :
        angle (Q.radius x) (Q.radius t.1) (Q.radius t.2) ≤
          angle (P.radius x) (P.radius t.1) (P.radius t.2) ∧
        (f t.1 < f x →
          angle (Q.radius x) (Q.radius t.1) (Q.radius t.2) <
            angle (P.radius x) (P.radius t.1) (P.radius t.2)) :=
      Mo393568Proof.angle_compare (P.pos x) (P.pos t.1) (P.pos t.2)
        (Q.pos x) (Q.pos t.1) (Q.pos t.2)
        (by change f t.1 ≤ f x; rw [hxm]; exact hmax t.1)
        (by change f t.2 ≤ f x; rw [hxm]; exact hmax t.2)
    obtain ⟨z, hz⟩ := edge
    have hs : (∑ t ∈ corners x, angle (Q.radius x) (Q.radius t.1) (Q.radius t.2)) <
        ∑ t ∈ corners x, angle (P.radius x) (P.radius t.1) (P.radius t.2) := by
      apply Finset.sum_lt_sum
      · intro t _
        exact (compare t).1
      · exact ⟨(y, z), hz, (compare (y, z)).2 (by simpa only [hxm] using hlt)⟩
    rw [Q.flat x hx, P.flat x hx] at hs
    exact (lt_irrefl _ hs)
  obtain ⟨w, hw, path⟩ := paths m
  have reach (u : V)
      (p : Relation.ReflTransGen (fun x y => ∃ z, (y, z) ∈ corners x) m u) :
      f u = f m ∨ ∃ v ∈ B, f v = f m := by
    induction p with
    | refl => exact Or.inl rfl
    | @tail x y _ edge ih =>
      rcases ih with hx | hv
      · by_cases hb : x ∈ B
        · exact Or.inr ⟨x, hb, hx⟩
        · exact Or.inl (propagate x y hb hx edge)
      · exact Or.inr hv
  have hboundary : ∃ v ∈ B, f v = f m := by
    rcases reach w path with he | hb
    · exact ⟨w, hw, he⟩
    · exact hb
  obtain ⟨v, hv, he⟩ := hboundary
  refine ⟨v, hv, fun u => ?_⟩
  change f u ≤ f v
  rw [he]
  exact hmax u
