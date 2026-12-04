import OMAStatements.S_mo_146793

open OMA.S_mo_146793

universe u

lemma mo146793_component {A : Type u} [Ring A] (B : Subring A)
    (I J : Ideal A) [I.IsTwoSided] [J.IsTwoSided]
    (hd : I ⊓ J = ⊥) (e : A) (he : e ∈ I) (hc : 1 - e ∈ J)
    (hsep : Sep (B.map (Ideal.Quotient.mk J))) :
    ∃ l : List (A × A), (l.map (fun p => p.1 * p.2)).sum = e ∧
      ∀ (a : A) (G : Type u) [AddCommGroup G] (f : A → A → G), Balanced B f →
        (l.map (fun p => f (a * p.1) p.2)).sum =
          (l.map (fun p => f p.1 (p.2 * a))).sum := by
  classical
  let Q := A ⧸ J
  let q : A →+* Q := Ideal.Quotient.mk J
  have hab (x y : A) (hx : x ∈ I) (hy : y ∈ J) : x * y = 0 := by
    have hm : x * y ∈ I ⊓ J := ⟨I.mul_mem_right y hx, J.mul_mem_left x hy⟩
    rwa [hd, Ideal.mem_bot] at hm
  have hba (x y : A) (hx : x ∈ J) (hy : y ∈ I) : x * y = 0 := by
    have hm : x * y ∈ I ⊓ J := ⟨I.mul_mem_left x hy, J.mul_mem_right y hx⟩
    rwa [hd, Ideal.mem_bot] at hm
  have hcomm (a : A) : e * a = a * e := by
    have h₁ := hab (e * a) (1 - e) (I.mul_mem_right a he) hc
    have h₂ := hba (1 - e) (a * e) hc (I.mul_mem_left a he)
    rw [mul_sub, mul_one, sub_eq_zero] at h₁
    rw [sub_mul, one_mul, sub_eq_zero] at h₂
    exact h₁.trans ((mul_assoc e a e).trans h₂.symm)
  have heq : q e = 1 := by
    have h : q (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at h
  have hsame (a b : A) (h : q a = q b) : e * a = e * b := by
    have hz : q (a - b) = 0 := by rw [map_sub, h, sub_self]
    have hm : a - b ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hp := hab e (a - b) he hm
    rwa [mul_sub, sub_eq_zero] at hp
  have hsurj : Function.Surjective q := by
    first | exact Ideal.Quotient.mk_surjective | exact Ideal.Quotient.mk_surjective J
  let r : Q → A := fun z => Classical.choose (hsurj z)
  have hr (z : Q) : q (r z) = z := Classical.choose_spec (hsurj z)
  let s : Q → A := fun z => e * r z
  have hsm (a : A) : s (q a) = e * a := hsame _ _ (hr (q a))
  have hqs (z : Q) : q (s z) = z := by
    change q (e * r z) = z
    rw [map_mul, heq, one_mul, hr]
  have hs_zero : s 0 = 0 := by
    simpa only [map_zero, mul_zero] using hsm 0
  have hs_one : s 1 = e := by
    simpa only [map_one, mul_one] using hsm 1
  have hs_add (x y : Q) : s (x + y) = s x + s y := by
    calc
      s (x + y) = s (q (r x + r y)) := by rw [map_add, hr, hr]
      _ = s x + s y := by rw [hsm, mul_add]
  have hs_left (a : A) (z : Q) : s (q a * z) = a * s z := by
    calc
      s (q a * z) = s (q (a * r z)) := by rw [map_mul, hr]
      _ = a * s z := by
        rw [hsm]
        change e * (a * r z) = a * (e * r z)
        rw [← mul_assoc, hcomm a, mul_assoc]
  have hs_right (z : Q) (a : A) : s (z * q a) = s z * a := by
    calc
      s (z * q a) = s (q (r z * a)) := by rw [map_mul, hr]
      _ = s z * a := by rw [hsm, ← mul_assoc]
  have hs_mul (x y : Q) : s (x * y) = s x * s y := by
    calc
      s (x * y) = s (q (s x) * y) := by rw [hqs]
      _ = s x * s y := hs_left _ _
  have hs_sum (l : List Q) : (l.map s).sum = s l.sum := by
    induction l with
    | nil => exact hs_zero.symm
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, hs_add]
  obtain ⟨l, hl, hcentral⟩ := hsep
  refine ⟨l.map (fun p => (s p.1, s p.2)), ?_, ?_⟩
  · calc
      _ = ((l.map (fun p => p.1 * p.2)).map s).sum := by
        simp only [List.map_map, Function.comp_def, hs_mul]
      _ = e := by rw [hs_sum, hl, hs_one]
  · intro a G _ f hf
    let F : Q → Q → G := fun x y => f (s x) (s y)
    have hF : Balanced (B.map q) F := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y z
        change f (s (x + y)) (s z) = f (s x) (s z) + f (s y) (s z)
        rw [hs_add, hf.1]
      · intro x y z
        change f (s x) (s (y + z)) = f (s x) (s y) + f (s x) (s z)
        rw [hs_add, hf.2.1]
      · rintro ⟨b, hb⟩ x y
        obtain ⟨c, hcb, hq⟩ := hb
        change f (s (x * b)) (s y) = f (s x) (s (b * y))
        rw [← hq, hs_right, hs_left]
        exact hf.2.2 ⟨c, hcb⟩ _ _
    have hh := hcentral (q a) G F hF
    simpa only [F, hs_left, hs_right, List.map_map, Function.comp_def] using hh

theorem OMA.solution : type_of% @OMA.S_mo_146793.main := by
  intro A _ B I J _ _ hd e heB heI hcJ hJ hI
  have hd' : J ⊓ I = ⊥ := by simpa only [inf_comm] using hd
  have hcI : 1 - (1 - e) ∈ I := by simpa only [sub_sub_cancel] using heI
  obtain ⟨l, hl, hcentral⟩ := mo146793_component B I J hd e heI hcJ hJ
  obtain ⟨m, hm, hcentral'⟩ := mo146793_component B J I hd' (1 - e) hcJ hcI hI
  refine ⟨l ++ m, ?_, ?_⟩
  · rw [List.map_append, List.sum_append, hl, hm]
    abel
  · intro a G _ f hf
    simp only [List.map_append, List.sum_append, hcentral a G f hf, hcentral' a G f hf]
