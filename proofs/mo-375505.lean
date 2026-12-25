import OMAStatements.S_mo_375505

/-!
Source: https://mathoverflow.net/questions/375505
Credit: @Kay0k1

The value of an invariant cocycle on an edge depends only on the end points, so a cocycle is a
transport function on pairs of vertices; freeness gives an equivariant map from vertices to G.
-/

namespace OMA.P_mo_375505

section
variable {G A E₀ E₁ E₂ : Type} [Group G] [Group A] [MulAction G E₀] [MulAction G E₁]
  (s t : E₁ → E₀) (p q r : E₂ → E₁)
  (hs : ∀ (g : G) e, s (g • e) = g • s e) (ht : ∀ (g : G) e, t (g • e) = g • t e)
  (h1 : ∀ x y, ∃ e, s e = x ∧ t e = y)
  (h2 : ∀ a b c, s a = s c → t a = s b → t b = t c → ∃ w, p w = a ∧ q w = b ∧ r w = c)

include h1 h2 hs ht in
lemma transport (c : E₁ → A) (ci : ∀ (g : G) e, c (g • e) = c e)
    (cc : ∀ w, c (r w) = c (p w) * c (q w)) :
    ∃ v : E₀ → E₀ → A, (∀ e, v (s e) (t e) = c e) ∧ (∀ x y z, v x z = v x y * v y z) ∧
      ∀ (g : G) x y, v (g • x) (g • y) = v x y := by
  have mul (a b d) (h : s a = s d) (h' : t a = s b) (h'' : t b = t d) : c d = c a * c b := by
    obtain ⟨w, rfl, rfl, rfl⟩ := h2 a b d h h' h''
    exact cc w
  have ends (a b) (h : s a = s b) (h' : t a = t b) : c a = c b := by
    obtain ⟨l, l1, l2⟩ := h1 (t a) (t a)
    have e1 : c l = c l * c l := mul l l l rfl (l2.trans l1.symm) rfl
    have e2 : c l = 1 := by simpa using e1
    have := mul a l b h l1.symm (l2.trans h')
    rw [this, e2, mul_one]
  choose E hE1 hE2 using h1
  refine ⟨fun x y => c (E x y), fun e => ends _ _ (hE1 _ _) (hE2 _ _), fun x y z => ?_,
    fun g x y => ?_⟩
  · exact mul _ _ _ (by rw [hE1, hE1]) (by rw [hE2, hE1]) (by rw [hE2, hE2])
  · change c (E (g • x) (g • y)) = c (E x y)
    rw [← ci g (E x y)]
    exact ends _ _ (by rw [hs, hE1, hE1]) (by rw [ht, hE2, hE2])

lemma section_exists (free : ∀ (g : G) (x : E₀), g • x = x → g = 1) (x₀ : E₀) :
    ∃ γ : E₀ → G, γ x₀ = 1 ∧ ∀ (g : G) x, γ (g • x) = g * γ x := by
  classical
  let R := MulAction.orbitRel G E₀
  have ex (x : E₀) : ∃ g : G, g • (Quotient.mk R x).out = x := by
    have := Quotient.exact (Quotient.out_eq (Quotient.mk R x))
    obtain ⟨g, hg⟩ := R.symm this
    exact ⟨g, hg⟩
  choose γ hγ using ex
  have eq (g : G) (x : E₀) : γ (g • x) = g * γ x := by
    have e : Quotient.mk R (g • x) = Quotient.mk R x := Quotient.sound ⟨g, rfl⟩
    have a := hγ (g • x)
    rw [e] at a
    have b : (g * γ x) • (Quotient.mk R x).out = g • x := by rw [mul_smul, hγ]
    have d := free ((g * γ x)⁻¹ * γ (g • x)) (Quotient.mk R x).out (by
      rw [mul_smul, a, ← b, inv_smul_smul])
    exact (inv_mul_eq_one.mp d).symm
  exact ⟨fun x => γ x * (γ x₀)⁻¹, by simp, fun g x => by simp [eq, mul_assoc]⟩
end

end OMA.P_mo_375505

open CategoryTheory Simplicial OMA.S_mo_375505 OMA.P_mo_375505 in
theorem OMA.solution : type_of% @OMA.S_mo_375505.main := by
  intro G A _ _ E _ eqv free h1 h2 x₀
  have hs (g : G) (e : E _⦋1⦌) : E.δ 1 (g • e) = g • E.δ 1 e := eqv _ g e
  have ht (g : G) (e : E _⦋1⦌) : E.δ 0 (g • e) = g • E.δ 0 e := eqv _ g e
  have T (c : {c // Cocycle G A E c}) := transport (G := G) (fun e : E _⦋1⦌ => E.δ 1 e)
    (fun e : E _⦋1⦌ => E.δ 0 e)
    (fun w : E _⦋2⦌ => E.δ 2 w) (fun w : E _⦋2⦌ => E.δ 0 w) (fun w : E _⦋2⦌ => E.δ 1 w)
    hs ht h1 h2 (fun e => c.1 (Quotient.mk _ e))
    (fun g e => congrArg c.1 (Quotient.sound ⟨g, rfl⟩)) c.2
  choose v v1 v2 v3 using T
  have v0 (c x) : v c x x = 1 := by simpa using v2 c x x x
  let hol (c : {c // Cocycle G A E c}) : G →* A :=
    { toFun := fun g => v c x₀ (g • x₀)
      map_one' := by simp [v0]
      map_mul' := fun g h => by
        rw [v2 c x₀ (g • x₀), mul_smul, v3] }
  refine ⟨hol, ?_, ?_, ?_⟩
  · rintro c g e he he'
    change v c x₀ (g • x₀) = _
    rw [← v1, he, he']
  · intro φ
    obtain ⟨γ, γ0, γe⟩ := section_exists free x₀
    let c : MulAction.orbitRel.Quotient G (E _⦋1⦌) → A :=
      Quotient.lift (fun e => φ ((γ (E.δ 1 e))⁻¹ * γ (E.δ 0 e))) (by
        rintro a b ⟨g, rfl⟩
        simp only [hs, ht, γe]
        congr 1
        group)
    have f1 (w : E _⦋2⦌) : E.δ 1 (E.δ 1 w) = E.δ 1 (E.δ 2 w) :=
      (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_δ E (i := 1) (j := 1) (n := 0) le_rfl) w).symm
    have f2 (w : E _⦋2⦌) : E.δ 0 (E.δ 1 w) = E.δ 0 (E.δ 0 w) :=
      ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_δ E (i := 0) (j := 0) (n := 0) le_rfl) w
    have f3 (w : E _⦋2⦌) : E.δ 0 (E.δ 2 w) = E.δ 1 (E.δ 0 w) :=
      ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_δ E (i := 0) (j := 1) (n := 0) (Fin.zero_le _)) w
    have cc : Cocycle G A E c := by
      intro w
      change φ _ = φ _ * φ _
      rw [← map_mul, f1, f2, f3]
      congr 1
      group
    refine ⟨⟨c, cc⟩, ?_⟩
    ext g
    change v _ x₀ (g • x₀) = _
    obtain ⟨e, e1, e2⟩ := h1 x₀ (g • x₀)
    have := v1 ⟨c, cc⟩ e
    rw [e1, e2] at this
    rw [this]
    change φ ((γ (E.δ 1 e))⁻¹ * γ (E.δ 0 e)) = _
    rw [e1, e2, γe, γ0]
    simp
  · intro c c'
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h (Quotient.mk _ x₀), fun g => ?_⟩
      obtain ⟨e, e1, e2⟩ := h1 x₀ (g • x₀)
      change v c' x₀ (g • x₀) = _ * v c x₀ (g • x₀) * _
      have a := v1 c e
      have b := v1 c' e
      have k := hh e
      rw [e1, e2] at a b k
      rw [a, b, k]
      have : (Quotient.mk _ (g • x₀) : MulAction.orbitRel.Quotient G (E _⦋0⦌)) =
        Quotient.mk _ x₀ := Quotient.sound ⟨g, rfl⟩
      rw [this]
    · rintro ⟨a, ha⟩
      have ha' (g : G) : a * v c' x₀ (g • x₀) = v c x₀ (g • x₀) * a := by
        have := ha g
        change v c' x₀ (g • x₀) = _ * v c x₀ (g • x₀) * _ at this
        rw [this]; group
      refine ⟨Quotient.lift (fun x => (v c x₀ x)⁻¹ * a * v c' x₀ x) ?_, ?_⟩
      · rintro x y ⟨g, rfl⟩
        simp only
        rw [v2 c x₀ (g • x₀) (g • y), v2 c' x₀ (g • x₀) (g • y), v3, v3, mul_inv_rev]
        have := ha' g
        calc _ = (v c x₀ y)⁻¹ * (v c x₀ (g • x₀))⁻¹ * (a * v c' x₀ (g • x₀)) * v c' x₀ y := by group
          _ = _ := by rw [this]; group
      · intro e
        change _ = ((v c x₀ _)⁻¹ * a * v c' x₀ _)⁻¹ * _ * ((v c x₀ _)⁻¹ * a * v c' x₀ _)
        have := v1 c e
        have k := v1 c' e
        simp only at this k
        rw [← this, ← k, v2 c x₀ (E.δ 1 e) (E.δ 0 e), v2 c' x₀ (E.δ 1 e) (E.δ 0 e)]
        group
