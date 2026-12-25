import OMAStatements.S_mo_107440

namespace OMA.P107440

open OMA.S_mo_107440

section one
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
  {d : M →ₗ[R] M} {F : ℤ → Submodule R M}

lemma mem_Z {r s : ℤ} {x : M} : x ∈ Z d F r s ↔ x ∈ F s ∧ d x ∈ F (s + r) := Iff.rfl

lemma cls_eq {r s : ℤ} {x y : M} (hx : x ∈ Z d F r s) (hy : y ∈ Z d F r s)
    (h : x - y ∈ Bd d F r s) : cls d F r s x hx = cls d F r s y hy :=
  (Submodule.Quotient.eq _).2 h

lemma cls_zero {r s : ℤ} {x : M} (hx : x ∈ Z d F r s) :
    cls d F r s x hx = 0 ↔ x ∈ Bd d F r s :=
  Submodule.Quotient.mk_eq_zero _

lemma cls_surj {r s : ℤ} (p : Page d F r s) : ∃ x hx, cls d F r s x hx = p := by
  obtain ⟨⟨x, hx⟩, h⟩ := Submodule.Quotient.mk_surjective _ p
  exact ⟨x, hx, h⟩

lemma pageDiff_unique (hF : IsFiltered d F) (r s t : ℤ) (ht : t = s + r) :
    ∃! D, IsPageDiff d F r s t D := by
  subst ht
  have h0 : ∀ x ∈ Z d F r s, d x ∈ Z d F r (s + r) := fun x hx =>
    ⟨hx.2, by show d (d x) ∈ F _; rw [hF.1]; exact zero_mem _⟩
  refine ⟨Submodule.mapQ _ _ (d.restrict h0) ?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩ h
    change x ∈ Bd d F r s at h
    show d x ∈ Bd d F r (s + r)
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hz
    rw [map_add, hF.1, add_zero]
    refine Submodule.mem_sup_right (Submodule.mem_map.2 ⟨y, ?_, rfl⟩)
    rwa [show s + r - r + 1 = s + 1 by ring]
  · intro x hx hy; rfl
  · intro D hD
    refine LinearMap.ext fun p => ?_
    obtain ⟨x, hx, rfl⟩ := cls_surj p
    exact hD x hx (h0 x hx)

end one

section two
variable {R A B C : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
  {dA : A →ₗ[R] A} {FA : ℤ → Submodule R A} {dB : B →ₗ[R] B} {FB : ℤ → Submodule R B}
  {dC : C →ₗ[R] C} {FC : ℤ → Submodule R C} {i : A →ₗ[R] B} {q : B →ₗ[R] C}

/-- Lifting of elements of `Z 1`. -/
lemma lift1 (H : IsShortExact dA FA dB FB dC FC i q) {s : ℤ} {c : C} (hc : c ∈ FC s)
    (hd : dC c ∈ FC (s + 1)) : ∃ b, q b = c ∧ b ∈ FB s ∧ dB b ∈ FB (s + 1) := by
  obtain ⟨hA, hB, hC, hi, hq, inj, ex, sA, sC, E1⟩ := H
  obtain ⟨b, hb, h⟩ := E1 s c ⟨hc, hd⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hz
  have hw1 : w ∈ FC s := by have := hw.1; rwa [show s - 1 + 1 = s by ring] at this
  rw [← sC] at hw1
  obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.1 hw1
  have hy1 : y ∈ FC (s + 1) := hy.1
  rw [← sC] at hy1
  obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.1 hy1
  refine ⟨b - y' - dB w', ?_, ?_, ?_⟩
  · rw [map_sub, map_sub, hq, sub_sub, e]; abel
  · exact sub_mem (sub_mem hb.1 (hB.2.1 (by omega) hy')) (hB.2.2 _ _ hw')
  · rw [map_sub, map_sub, hB.1, sub_zero]
    exact sub_mem hb.2 (hB.2.2 _ _ hy')

lemma pull (H : IsShortExact dA FA dB FB dC FC i q) {s : ℤ} {b : B} (hb : b ∈ FB s)
    (h : q b = 0) : ∃ a ∈ FA s, i a = b := by
  obtain ⟨hA, hB, hC, hi, hq, inj, ex, sA, sC, E1⟩ := H
  obtain ⟨a, rfl⟩ := (ex b).1 h
  exact ⟨a, (sA _ _).1 hb, rfl⟩

/-- A snake triple lands in the right groups. -/
lemma snake_mem (H : IsShortExact dA FA dB FB dC FC i q) {r s t : ℤ} (ht : t = s + 1) {b : B}
    {a : A} (hb : b ∈ FB s) (ha : a ∈ FA t) (h : dB b - i a ∈ Z dB FB 1 (s + r)) :
    q b ∈ Z dC FC r s ∧ a ∈ Z dA FA r t := by
  obtain ⟨hA, hB, hC, hi, hq, inj, ex, sA, sC, E1⟩ := H
  have q0 : ∀ a, q (i a) = 0 := fun a => (ex _).2 ⟨a, rfl⟩
  refine ⟨⟨?_, ?_⟩, ha, ?_⟩
  · rw [← sC]; exact Submodule.mem_map_of_mem hb
  · show dC (q b) ∈ FC _
    rw [← hq, ← sC]
    refine Submodule.mem_map.2 ⟨_, h.1, ?_⟩
    rw [map_sub, q0, sub_zero]
  · show dA a ∈ FA _
    rw [← sA, hi]
    have h2 : dB (dB b - i a) ∈ FB (s + r + 1) := h.2
    rw [map_sub, hB.1, zero_sub, neg_mem_iff] at h2
    rwa [ht, show s + 1 + r = s + r + 1 by ring]

lemma snake_zero (H : IsShortExact dA FA dB FB dC FC i q) {r s t : ℤ} (hr : 2 ≤ r)
    (ht : t = s + 1) {b : B} {a : A} (hb : b ∈ FB s) (ha : a ∈ FA t)
    (h : dB b - i a ∈ Z dB FB 1 (s + r)) (h0 : q b ∈ Bd dC FC r s) : a ∈ Bd dA FA r t := by
  have H' := H
  obtain ⟨hA, hB, hC, hi, hq, inj, ex, sA, sC, E1⟩ := H'
  have q0 : ∀ a, q (i a) = 0 := fun a => (ex _).2 ⟨a, rfl⟩
  subst ht
  obtain ⟨c1, hc1, z, hz, e⟩ := Submodule.mem_sup.1 h0
  obtain ⟨c2, hc2, rfl⟩ := Submodule.mem_map.1 hz
  have hc1d : dC c1 ∈ FC (s + r) := by
    have := hc1.2; rwa [show s + 1 + (r - 1) = s + r by ring] at this
  have hc2d : dC c2 ∈ FC s := by
    have := hc2.2; rwa [show s - r + 1 + (r - 1) = s by ring] at this
  obtain ⟨b1, e1, m1, n1⟩ := lift1 H hc1.1 (hC.2.1 (by omega) hc1d)
  obtain ⟨b1', e1', m1', n1'⟩ := lift1 H hc1d (by rw [hC.1]; exact zero_mem _)
  obtain ⟨b2, e2, m2, n2⟩ := lift1 H hc2.1 (hC.2.1 (by omega) hc2d)
  obtain ⟨b3, e3, m3, n3⟩ := lift1 H hc2d (by rw [hC.1]; exact zero_mem _)
  obtain ⟨a1, ha1, f1⟩ := pull H (s := s + 2) (b := dB b1 - b1')
    (sub_mem (hB.2.1 (by omega) n1) (hB.2.1 (by omega) m1')) (by rw [map_sub, hq, e1, e1', sub_self])
  obtain ⟨a2, ha2, f2⟩ := pull H (s := s - r + 2) (b := dB b2 - b3)
    (sub_mem (hB.2.1 (by omega) n2) (hB.2.1 (by omega) m3)) (by rw [map_sub, hq, e2, e3, sub_self])
  obtain ⟨a0, ha0, f0⟩ := pull H (s := s) (b := b - b1 - b3)
    (sub_mem (sub_mem hb (hB.2.1 (by omega) m1)) m3)
    (by rw [map_sub, map_sub, e1, e3, ← e]; abel)
  obtain ⟨a3, ha3, f3⟩ := pull H (s := s + r) (b := b1' - (dB b - i a))
    (sub_mem m1' h.1) (by rw [map_sub, map_sub, hq, q0, e1', sub_zero, ← e, map_add, hC.1]; abel)
  have key : a = (a1 + a3) + dA (a0 - a2) := by
    apply inj
    have g0 := congrArg dB f0
    have g2 := congrArg dB f2
    simp only [map_sub, hB.1, zero_sub] at g0 g2
    rw [map_add, map_add, hi, map_sub, map_sub, f1, f3, g0, g2]
    abel
  have da1 : dA a1 ∈ FA (s + r + 1) := by
    rw [← sA, hi, f1, map_sub, hB.1, zero_sub]; exact neg_mem n1'
  have da3 : dA a3 ∈ FA (s + r + 1) := by
    rw [← sA, hi, f3, map_sub]; exact sub_mem n1' h.2
  have m13 : a1 + a3 ∈ FA (s + 2) := add_mem ha1 (hA.2.1 (by omega) ha3)
  have ex13 : dA (a0 - a2) = a - (a1 + a3) := by
    conv_rhs => rw [key]
    abel
  rw [key]
  refine add_mem (Submodule.mem_sup_left ⟨?_, ?_⟩)
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem ⟨?_, ?_⟩))
  · rwa [show s + 1 + 1 = s + 2 by ring]
  · show dA (a1 + a3) ∈ FA _
    rw [map_add, show s + 1 + 1 + (r - 1) = s + r + 1 by ring]
    exact add_mem da1 da3
  · exact sub_mem (hA.2.1 (by omega) ha0) (hA.2.1 (by omega) ha2)
  · show dA (a0 - a2) ∈ FA _
    rw [ex13, show s + 1 - r + 1 + (r - 1) = s + 1 by ring]
    exact sub_mem ha (hA.2.1 (by omega) m13)

lemma snake_exists (H : IsShortExact dA FA dB FB dC FC i q) {r s : ℤ} (hr : 2 ≤ r) {c : C}
    (hc : c ∈ Z dC FC r s) : ∃ b ∈ FB s, ∃ a ∈ FA (s + 1), q b = c ∧
      dB b - i a ∈ Z dB FB 1 (s + r) := by
  have H' := H
  obtain ⟨hA, hB, hC, hi, hq, inj, ex, sA, sC, E1⟩ := H'
  obtain ⟨b, e, m, n⟩ := lift1 H hc.1 (hC.2.1 (by omega) hc.2)
  obtain ⟨b', e', m', n'⟩ := lift1 H hc.2 (by rw [hC.1]; exact zero_mem _)
  obtain ⟨a, ha, f⟩ := pull H (s := s + 1) (b := dB b - b')
    (sub_mem n (hB.2.1 (by omega) m')) (by rw [map_sub, hq, e, e', sub_self])
  exact ⟨b, m, a, ha, e, by rw [f, sub_sub_cancel]; exact ⟨m', n'⟩⟩

/-- The module of snake triples. -/
def snake (dB : B →ₗ[R] B) (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (i : A →ₗ[R] B)
    (r s : ℤ) : Submodule R (B × A) :=
  (FB s).comap (LinearMap.fst R B A) ⊓ (FA (s + 1)).comap (LinearMap.snd R B A) ⊓
    (Z dB FB 1 (s + r)).comap (dB ∘ₗ LinearMap.fst R B A - i ∘ₗ LinearMap.snd R B A)

lemma boundary_unique (H : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    ∃! δ, IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ := by
  have mm : ∀ x : snake dB FA FB i r s, q x.1.1 ∈ Z dC FC r s ∧ x.1.2 ∈ Z dA FA r (s + 1) :=
    fun x => snake_mem H rfl x.2.1.1 x.2.1.2 x.2.2
  let π : snake dB FA FB i r s →ₗ[R] Page dC FC r s :=
    (Submodule.mkQ _) ∘ₗ LinearMap.codRestrict (Z dC FC r s)
      (q ∘ₗ LinearMap.fst R B A ∘ₗ (snake dB FA FB i r s).subtype) (fun x => (mm x).1)
  let ρ : snake dB FA FB i r s →ₗ[R] Page dA FA r (s + 1) :=
    (Submodule.mkQ _) ∘ₗ LinearMap.codRestrict (Z dA FA r (s + 1))
      (LinearMap.snd R B A ∘ₗ (snake dB FA FB i r s).subtype) (fun x => (mm x).2)
  have hπ : ∀ x, π x = cls dC FC r s (q x.1.1) (mm x).1 := fun x => rfl
  have hρ : ∀ x, ρ x = cls dA FA r (s + 1) x.1.2 (mm x).2 := fun x => rfl
  have sur : Function.Surjective π := by
    intro p
    obtain ⟨c, hc, rfl⟩ := cls_surj p
    obtain ⟨b, hb, a, ha, rfl, h⟩ := snake_exists H hr hc
    exact ⟨⟨(b, a), ⟨hb, ha⟩, h⟩, rfl⟩
  have ker : LinearMap.ker π ≤ LinearMap.ker ρ := by
    intro x hx
    rw [LinearMap.mem_ker, hπ, cls_zero] at hx
    rw [LinearMap.mem_ker, hρ, cls_zero]
    exact snake_zero H hr rfl x.2.1.1 x.2.1.2 x.2.2 hx
  let δ : Page dC FC r s →ₗ[R] Page dA FA r (s + 1) :=
    (Submodule.liftQ _ ρ ker) ∘ₗ (LinearMap.quotKerEquivOfSurjective π sur).symm.toLinearMap
  have hδ : ∀ x, δ (π x) = ρ x := by
    intro x
    show Submodule.liftQ _ ρ ker ((LinearMap.quotKerEquivOfSurjective π sur).symm (π x)) = ρ x
    have : (LinearMap.quotKerEquivOfSurjective π sur).symm (π x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this]; rfl
  refine ⟨δ, ?_, ?_⟩
  · intro b hb a ha h
    exact ⟨(mm ⟨(b, a), ⟨hb, ha⟩, h⟩).1, (mm ⟨(b, a), ⟨hb, ha⟩, h⟩).2, hδ ⟨(b, a), ⟨hb, ha⟩, h⟩⟩
  · intro δ' h'
    refine LinearMap.ext fun p => ?_
    obtain ⟨x, rfl⟩ := sur p
    obtain ⟨hc, ha, e⟩ := h' x.1.1 x.2.1.1 x.1.2 x.2.1.2 x.2.2
    rw [hδ, hπ, hρ]; exact e

lemma anticomm (H : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (hr : 2 ≤ r) {s t u v : ℤ}
    (ht : t = s + 1) (hu : u = s + r) (hv : v = u + 1)
    {δ : Page dC FC r s →ₗ[R] Page dA FA r t} {δ' : Page dC FC r u →ₗ[R] Page dA FA r v}
    {D : Page dA FA r t →ₗ[R] Page dA FA r v} {D' : Page dC FC r s →ₗ[R] Page dC FC r u}
    (h1 : IsBoundary dA FA dB FB dC FC i q r s t δ) (h2 : IsBoundary dA FA dB FB dC FC i q r u v δ')
    (h3 : IsPageDiff dA FA r t v D) (h4 : IsPageDiff dC FC r s u D') (x) :
    D (δ x) = -δ' (D' x) := by
  have H' := H
  obtain ⟨hA, hB, hC, hi, hq, inj, ex, sA, sC, E1⟩ := H'
  have q0 : ∀ a, q (i a) = 0 := fun a => (ex _).2 ⟨a, rfl⟩
  subst ht hu hv
  obtain ⟨c, hc, rfl⟩ := cls_surj x
  obtain ⟨b, hb, a, ha, rfl, h⟩ := snake_exists H hr hc
  obtain ⟨_, ha', e1⟩ := h1 b hb a ha h
  have m1 : dA a ∈ Z dA FA r (s + r + 1) := by
    refine ⟨?_, by show dA (dA a) ∈ FA _; rw [hA.1]; exact zero_mem _⟩
    have := ha'.2; rwa [show s + 1 + r = s + r + 1 by ring] at this
  have e0 : q (dB b - i a) = dC (q b) := by rw [map_sub, q0, sub_zero, hq]
  obtain ⟨hc', hn, e2⟩ := h2 (dB b - i a) h.1 (-dA a) (neg_mem m1.1) (by
    have : dB (dB b - i a) - i (-dA a) = 0 := by
      rw [map_sub, hB.1, map_neg, hi]; abel
    rw [this]; exact zero_mem _)
  have m2 : dC (q b) ∈ Z dC FC r (s + r) := by rw [← e0]; exact hc'
  rw [e1, h3 a ha' m1, h4 (q b) hc m2]
  have e3 : cls dC FC r (s + r) (dC (q b)) m2 = cls dC FC r (s + r) (q (dB b - i a)) hc' := by
    apply cls_eq; rw [e0, sub_self]; exact zero_mem _
  rw [e3, e2]
  symm
  rw [neg_eq_iff_eq_neg]
  rfl

lemma detects (H : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (hr : 2 ≤ r) (s : ℤ)
    (δ : Page dC FC r s →ₗ[R] Page dA FA r (s + 1))
    (h1 : IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ) (c : C) (hc : c ∈ FC s) (h0 : dC c = 0) :
    ∃ b ∈ FB s, ∃ a ∈ FA (s + 1), q b = c ∧ dB b = i a ∧ dA a = 0 ∧
          ∃ (hc : c ∈ Z dC FC r s) (ha : a ∈ Z dA FA r (s + 1)),
            δ (cls dC FC r s c hc) = cls dA FA r (s + 1) a ha := by
  have H' := H
  obtain ⟨hA, hB, hC, hi, hq, inj, ex, sA, sC, E1⟩ := H'
  obtain ⟨b, e, m, n⟩ := lift1 H hc (by rw [h0]; exact zero_mem _)
  obtain ⟨a, ha, f⟩ := pull H n (by rw [hq, e, h0])
  refine ⟨b, m, a, ha, e, f.symm, ?_, ?_⟩
  · apply inj; rw [hi, f, hB.1, map_zero]
  · subst e
    exact h1 b m a ha (by rw [f, sub_self]; exact zero_mem _)

end two

lemma post (P V : Type) [Ring P] [AddCommGroup V] [Module P V] (D : P →+ P) (dV : V →+ V)
      (δ : V →+ P) (Δ α β : P) (v₁ α' : V) (ε : ℤ)
      (cΔ : ∀ x, Commute Δ x) (cβ : ∀ x, Commute β x)
      (LΔ : ∀ x, D (Δ * x) = D Δ * x + Δ * D x) (Lβ : ∀ x, D (β * x) = D β * x + β * D x)
      (sΔ : ∀ v, δ (Δ • v) = Δ * δ v) (sβ : ∀ v, δ (β • v) = β * δ v)
      (h1 : δ v₁ = α) (h2 : δ α' = β) (h3 : D Δ = ε • (α * β ^ 2)) (h4 : D β = 0)
      (h5 : ∀ v, D (δ v) = -δ (dV v))
      (k : ℕ) (T : AddSubgroup V) (hT : Set.InjOn δ T) (t1 : dV (Δ ^ (k + 1) • β • α') ∈ T)
      (t2 : Δ ^ k • β ^ 4 • v₁ ∈ T) :
        dV (Δ ^ (k + 1) • β • α') = -((ε * (k + 1)) • (Δ ^ k • β ^ 4 • v₁)) ∧
        ((3 : ℤ) • (Δ ^ k • β ^ 4 • v₁) = 0 → 3 ∣ k + 1 →
          dV (Δ ^ (k + 1) • β • α') = 0) := by
  have pΔ : ∀ (n : ℕ) v, δ (Δ ^ n • v) = Δ ^ n * δ v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ', mul_smul, sΔ, ih, mul_assoc]
  have pβ : ∀ (n : ℕ) v, δ (β ^ n • v) = β ^ n * δ v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ', mul_smul, sβ, ih, mul_assoc]
  have dβ : D (β * β) = 0 := by rw [Lβ, h4]; simp
  have dΔ : ∀ n : ℕ, D (Δ ^ (n + 1) * (β * β)) =
      (ε * (n + 1)) • (Δ ^ n * (β ^ 4 * α)) := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, pow_one, LΔ, dβ, h3]
      have : α * β ^ 2 * (β * β) = β ^ 4 * α := by
        rw [((cβ α).pow_left 4).eq]; simp only [mul_assoc, pow_succ, pow_zero, one_mul]
      rw [pow_zero, one_mul, mul_zero, add_zero, smul_mul_assoc, this]
      simp only [Nat.cast_zero, zero_add, mul_one]
    | succ n ih =>
      rw [pow_succ', mul_assoc, LΔ, ih, h3]
      have e1 : α * β ^ 2 * (Δ ^ (n + 1) * (β * β)) = Δ ^ (n + 1) * (β ^ 4 * α) := by
        rw [((cβ α).pow_left 4).eq, ← mul_assoc, ← ((cΔ (α * β ^ 2)).pow_left (n + 1)).eq]
        simp only [mul_assoc, pow_succ, pow_zero, one_mul]
      rw [smul_mul_assoc, e1, mul_smul_comm, ← mul_assoc Δ, ← pow_succ', ← add_smul]
      congr 1
      push_cast; ring
  have main : dV (Δ ^ (k + 1) • β • α') = -((ε * (k + 1)) • (Δ ^ k • β ^ 4 • v₁)) := by
    apply hT t1 (neg_mem (zsmul_mem t2 _))
    have := h5 (Δ ^ (k + 1) • β • α')
    rw [pΔ, sβ, h2, dΔ] at this
    rw [map_neg, map_zsmul, pΔ, pβ, h1, this, neg_neg]
  refine ⟨main, fun h30 hk => ?_⟩
  obtain ⟨m, hm⟩ := hk
  have : (ε * ((k : ℤ) + 1)) = (ε * m) * 3 := by
    have : ((k : ℤ) + 1) = 3 * m := by exact_mod_cast hm
    rw [this]; ring
  rw [main, this, mul_smul, h30, smul_zero, neg_zero]

end OMA.P107440

open OMA.P107440 in
theorem OMA.solution : type_of% @OMA.S_mo_107440.main := by
  refine ⟨?_, post⟩
  intro R A B C _ _ _ _ _ _ _ dA FA dB FB dC FC i q H r hr
  refine ⟨fun s => pageDiff_unique H.1 r s _ rfl, fun s => pageDiff_unique H.2.2.1 r s _ rfl,
    boundary_unique H hr, ?_, detects H hr⟩
  intro s t u v ht hu hv δ δ' D D' h1 h2 h3 h4
  have key := anticomm H hr ht hu hv h1 h2 h3 h4
  refine ⟨key, fun inj x y z hx hy => ?_⟩
  apply inj
  rw [map_neg, ← hy, ← hx, key, neg_neg]
