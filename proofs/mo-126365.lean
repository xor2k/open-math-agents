import OMAStatements.S_mo_126365

open OMA.S_mo_126365

namespace OMA.S_mo_126365.Proof

private lemma mul_transgr {G : Type} (mul : G → G → G) (m : Int)
    (c : G → G → Int) (x y : G × Int) :
    m * transgrCochain m c x y =
      x.2 + y.2 + c x.1 y.1 - (extMul mul m c x y).2 := by
  unfold transgrCochain
  apply Int.mul_ediv_cancel'
  refine ⟨(x.2 + y.2 + c x.1 y.1) / m, ?_⟩
  have h := Int.emod_add_mul_ediv (x.2 + y.2 + c x.1 y.1) m
  omega

private lemma ext_assoc {G : Type} (mul : G → G → G) (m : Int) (c : G → G → Int)
    (ha : ∀ a b d : G, mul (mul a b) d = mul a (mul b d))
    (hc : ∀ a b d : G, m ∣ cobound2 mul c a b d) (x y z : G × Int) :
    extMul mul m c (extMul mul m c x y) z =
      extMul mul m c x (extMul mul m c y z) := by
  apply Prod.ext
  · exact ha x.1 y.1 z.1
  · obtain ⟨k, hk⟩ := hc x.1 y.1 z.1
    unfold cobound2 at hk
    let u := x.2 + y.2 + c x.1 y.1
    let v := y.2 + z.2 + c y.1 z.1
    have hu := Int.emod_add_mul_ediv u m
    have hv := Int.emod_add_mul_ediv v m
    have hrel : x.2 + v % m + c x.1 (mul y.1 z.1) =
        (u % m + z.2 + c (mul x.1 y.1) z.1) + m * (k + u / m - v / m) := by
      rw [Int.mul_sub, Int.mul_add]
      dsimp only [u, v] at hu hv ⊢
      omega
    change (u % m + z.2 + c (mul x.1 y.1) z.1) % m =
      (x.2 + v % m + c x.1 (mul y.1 z.1)) % m
    rw [hrel, Int.add_mul_emod_self_left]

end OMA.S_mo_126365.Proof

open OMA.S_mo_126365.Proof

theorem OMA.solution : type_of% @OMA.S_mo_126365.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G mul m ha hm
    have hm0 : m ≠ 0 := by omega
    constructor
    · intro c hc w x y z
      have hb : ∀ a b d, m * bockstein mul m c a b d = cobound2 mul c a b d :=
        fun a b d => Int.mul_ediv_cancel' (hc a b d)
      apply Int.eq_of_mul_eq_mul_left hm0
      simp only [cobound3, Int.mul_zero, Int.mul_add, Int.mul_sub, hb, cobound2, ha]
      omega
    · intro c c' η _ hd
      let a := fun x y => (c' x y - c x y - cobound1 mul η x y) / m
      have hmul : ∀ x y, m * a x y = c' x y - c x y - cobound1 mul η x y :=
        fun x y => Int.mul_ediv_cancel' (hd x y)
      refine ⟨a, ?_⟩
      intro x y z
      have h : cobound2 mul c' x y z =
          cobound2 mul c x y z + m * cobound2 mul a x y z := by
        simp only [cobound2, Int.mul_sub, Int.mul_add, hmul, cobound1, ha]
        omega
      unfold bockstein
      rw [h, Int.add_mul_ediv_left _ _ hm0]
      omega
  · intro G mul one m c ha he hm hn hc
    have hassoc := ext_assoc mul m c ha hc
    refine ⟨fun _ _ _ _ _ _ => hassoc _ _ _, ?_, ?_, ?_⟩
    · intro g z hz hzm
      simp only [extMul, (he g).1, (he g).2, (hn g).1, (hn g).2, Int.zero_add,
        Int.add_zero, Int.emod_eq_of_lt hz hzm, and_self]
    · intro z₁ z₂
      simp only [transgrCochain, fiberFundCocycle, (hn one).1, Int.add_zero]
    · intro g₁ g₂ g₃ z₁ z₂ z₃ _ _ _ _ _ _
      apply Int.eq_of_mul_eq_mul_left (show m ≠ 0 by omega)
      have hb : m * bockstein mul m c g₁ g₂ g₃ = cobound2 mul c g₁ g₂ g₃ :=
        Int.mul_ediv_cancel' (hc g₁ g₂ g₃)
      rw [hb]
      simp only [cobound2, Int.mul_sub, Int.mul_add, mul_transgr mul, hassoc]
      simp only [extMul]
      omega
  · refine ⟨?_, ?_, ?_⟩
    · intro ⟨a, b⟩
      cases a <;> cases b <;> decide
    · intro ⟨a, b⟩ ⟨d, e⟩ ⟨f, g⟩
      cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> cases g <;> decide
    · intro η h
      let e := (false, false)
      let x := (true, false)
      let y := (false, true)
      let z := (true, true)
      have h₁ : 1 = η x y - η e y + η x z - η x x := h x x y
      have h₂ : 0 = η y x - η z x + η x z - η x y := h x y x
      have h₃ : 0 = η x x - η z x + η y e - η y x := h y x x
      have h₄ : 0 = η e y - η e y + η e y - η e e := h e e y
      have h₅ : 0 = η e e - η y e + η y e - η y e := h y e e
      omega
