import OMAStatements.S_mo_264121
import Mathlib

namespace OMA.H264121

open OMA.S_mo_264121

theorem p1 {R : Type} [CommRing R] (p : Laurent2 R) :
    (isRegOnX p ∧ isRegOnY p ↔ isPoly2 p) ∧
    (isRegOnX p ∧ isGmInv p ↔ isPolyInXY p) ∧
    (isRegOnY p ∧ isGmInv p ↔ isPolyInXY p) ∧
    (isPoly2 p ∧ isGmInv p ↔ isPolyInXY p) := by
  unfold isRegOnX isRegOnY isPoly2 isPolyInXY isGmInv
  refine ⟨⟨fun ⟨h1, h2⟩ i j h => h.elim (h2 i j) (h1 i j),
      fun h => ⟨fun i j hj => h i j (Or.inr hj), fun i j hi => h i j (Or.inl hi)⟩⟩,
    ⟨fun ⟨h1, h2⟩ => ⟨h2, fun n hn => h1 n n hn⟩, fun ⟨hg, hn⟩ => ⟨fun i j hj => ?_, hg⟩⟩,
    ⟨fun ⟨h1, h2⟩ => ⟨h2, fun n hn => h1 n n hn⟩, fun ⟨hg, hn⟩ => ⟨fun i j hi => ?_, hg⟩⟩,
    ⟨fun ⟨h1, h2⟩ => ⟨h2, fun n hn => h1 n n (Or.inl hn)⟩, fun ⟨hg, hn⟩ => ⟨fun i j hij => ?_, hg⟩⟩⟩
  · by_cases h : i = j
    · subst h; exact hn i hj
    · exact hg i j h
  · by_cases h : i = j
    · subst h; exact hn i hi
    · exact hg i j h
  · by_cases h : i = j
    · subst h; exact hn i (hij.elim id id)
    · exact hg i j h

theorem p1b {k : Type} [Field k] (p : k × k) : gmAct (1:k) p = p ∧
    (∀ α β : k, α ≠ 0 → β ≠ 0 → gmAct α (gmAct β p) = gmAct (α * β) p) ∧
    (∀ α : k, α ≠ 0 → (inPuncturedPlane (gmAct α p) ↔ inPuncturedPlane p)) := by
  refine ⟨by simp [gmAct], fun α β _ _ => ?_, fun α hα => by simp [inPuncturedPlane, gmAct, hα]⟩
  refine Prod.ext ?_ ?_ <;> simp only [gmAct, mul_inv] <;> ring

theorem qinv {k : Type} [Field k] [DecidableEq k] (α : k) (p : k × k) (hα : α ≠ 0) :
    qDbl (gmAct α p) = qDbl p := by
  have e : α * p.1 * (α⁻¹ * p.2) = p.1 * p.2 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hα, one_mul]
  simp only [qDbl, gmAct, e]
  by_cases h : p.1 * p.2 = 0 <;> simp [h, hα]

theorem qsep {k : Type} [Field k] [DecidableEq k] (p₁ p₂ : k × k)
    (h1 : inPuncturedPlane p₁) (h2 : inPuncturedPlane p₂) :
    (qDbl p₁ = qDbl p₂ ↔ ∃ α : k, α ≠ 0 ∧ gmAct α p₁ = p₂) := by
  constructor
  · obtain ⟨x, y⟩ := p₁
    obtain ⟨x', y'⟩ := p₂
    simp only [inPuncturedPlane] at h1 h2
    intro h
    by_cases hxy : x * y = 0 <;> by_cases hxy' : x' * y' = 0
    · by_cases hx : x = 0 <;> by_cases hx' : x' = 0
      · have hy : y ≠ 0 := h1.resolve_left (not_not.2 hx)
        have hy' : y' ≠ 0 := h2.resolve_left (not_not.2 hx')
        refine ⟨y / y', div_ne_zero hy hy', ?_⟩
        subst hx hx'
        simp only [gmAct, mul_zero, Prod.mk.injEq, true_and, inv_div]
        field_simp
      · simp [qDbl, hxy', hx, hx'] at h
      · simp [qDbl, hxy, hx, hx'] at h
      · have hy : y = 0 := (mul_eq_zero.1 hxy).resolve_left hx
        have hy' : y' = 0 := (mul_eq_zero.1 hxy').resolve_left hx'
        refine ⟨x' / x, div_ne_zero hx' hx, ?_⟩
        subst hy hy'
        simp only [gmAct, mul_zero, Prod.mk.injEq, and_true]
        field_simp
    · by_cases hx : x = 0 <;> simp [qDbl, hxy, hxy', hx] at h
    · by_cases hx' : x' = 0 <;> simp [qDbl, hxy, hxy', hx'] at h
    · simp [qDbl, hxy, hxy'] at h
      have hx : x ≠ 0 := left_ne_zero_of_mul hxy
      have hx' : x' ≠ 0 := left_ne_zero_of_mul hxy'
      refine ⟨x' / x, div_ne_zero hx' hx, ?_⟩
      simp only [gmAct, Prod.mk.injEq, inv_div]
      constructor
      · field_simp
      · field_simp
        linear_combination h
  · rintro ⟨α, hα, rfl⟩
    exact (qinv α p₁ hα).symm

theorem qsurj {k : Type} [Field k] [DecidableEq k] (d : DoubledLine k) :
    ∃ u : {p : k × k // inPuncturedPlane p}, qDbl u.1 = d := by
  cases d with
  | origin1 => exact ⟨⟨(1, 0), Or.inl one_ne_zero⟩, by simp [qDbl]⟩
  | origin2 => exact ⟨⟨(0, 1), Or.inr one_ne_zero⟩, by simp [qDbl]⟩
  | nonzero t ht => exact ⟨⟨(t, 1), Or.inr one_ne_zero⟩, by simp [qDbl, ht]⟩

def gDbl {k : Type} [Field k] {Y : Type} (f : {p : k × k // inPuncturedPlane p} → Y) :
    DoubledLine k → Y
  | .origin1 => f ⟨(1, 0), Or.inl one_ne_zero⟩
  | .origin2 => f ⟨(0, 1), Or.inr one_ne_zero⟩
  | .nonzero t _ => f ⟨(t, 1), Or.inr one_ne_zero⟩

theorem quniv {k : Type} [Field k] [DecidableEq k] {Y : Type}
    (f : {p : k × k // inPuncturedPlane p} → Y)
    (hf : ∀ (α : k) (_ : α ≠ 0) (u : {p : k × k // inPuncturedPlane p})
           (hu' : inPuncturedPlane (gmAct α u.1)), f ⟨gmAct α u.1, hu'⟩ = f u)
    (u : {p : k × k // inPuncturedPlane p}) : gDbl f (qDbl u.1) = f u := by
  obtain ⟨⟨x, y⟩, hu⟩ := u
  by_cases hxy : x * y = 0
  · by_cases hx : x = 0
    · have hy : y ≠ 0 := hu.resolve_left (not_not.2 hx)
      have e : gmAct y (x, y) = (0, 1) := by simp [gmAct, hx, hy]
      have := hf y hy ⟨(x, y), hu⟩ (by rw [e]; exact Or.inr one_ne_zero)
      have hq : qDbl (x, y) = DoubledLine.origin2 := by simp [qDbl, hx]
      show gDbl f (qDbl (x, y)) = _
      rw [hq, ← this]
      simp only [gDbl]
      congr 1
      exact Subtype.ext e.symm
    · have hy : y = 0 := (mul_eq_zero.1 hxy).resolve_left hx
      have e : gmAct x⁻¹ (x, y) = (1, 0) := by simp [gmAct, hx, hy]
      have := hf x⁻¹ (inv_ne_zero hx) ⟨(x, y), hu⟩ (by rw [e]; exact Or.inl one_ne_zero)
      have hq : qDbl (x, y) = DoubledLine.origin1 := by simp [qDbl, hx, hy]
      show gDbl f (qDbl (x, y)) = _
      rw [hq, ← this]
      simp only [gDbl]
      congr 1
      exact Subtype.ext e.symm
  · have hy : y ≠ 0 := right_ne_zero_of_mul hxy
    have e : gmAct y (x, y) = (x * y, 1) := by
      simp only [gmAct, inv_mul_cancel₀ hy, Prod.mk.injEq, and_true]; ring
    have := hf y hy ⟨(x, y), hu⟩ (by rw [e]; exact Or.inr one_ne_zero)
    have hq : qDbl (x, y) = DoubledLine.nonzero (x * y) hxy := by simp [qDbl, hxy]
    show gDbl f (qDbl (x, y)) = _
    rw [hq, ← this]
    simp only [gDbl]
    congr 1
    exact Subtype.ext e.symm

theorem part3 (G X Q₁ Q₂ : Type) (act : G → X → X)
    (U₁ U₂ : X → Prop) [DecidablePred U₁] [DecidablePred U₂]
    (q₁ : {x : X // U₁ x} → Q₁) (q₂ : {x : X // U₂ x} → Q₂)
    (hU1 : ∀ g x, U₁ x → U₁ (act g x))
    (hU2 : ∀ g x, U₂ x → U₂ (act g x))
    (hq1 : ∀ g (u : {x : X // U₁ x}) (hu' : U₁ (act g u.1)), q₁ ⟨act g u.1, hu'⟩ = q₁ u)
    (hq2 : ∀ g (u : {x : X // U₂ x}) (hu' : U₂ (act g u.1)), q₂ ⟨act g u.1, hu'⟩ = q₂ u)
    (hu1 : ∀ (Y : Type) (f : {x : X // U₁ x} → Y),
        (∀ g (u : {x : X // U₁ x}) (hu' : U₁ (act g u.1)), f ⟨act g u.1, hu'⟩ = f u) →
        ∃ g₁ : Q₁ → Y,
          (∀ u, g₁ (q₁ u) = f u) ∧
          (∀ g₁' : Q₁ → Y, (∀ u, g₁' (q₁ u) = f u) → g₁' = g₁))
    (hu2 : ∀ (Y : Type) (f : {x : X // U₂ x} → Y),
        (∀ g (u : {x : X // U₂ x}) (hu' : U₂ (act g u.1)), f ⟨act g u.1, hu'⟩ = f u) →
        ∃ g₂ : Q₂ → Y,
          (∀ u, g₂ (q₂ u) = f u) ∧
          (∀ g₂' : Q₂ → Y, (∀ u, g₂' (q₂ u) = f u) → g₂' = g₂)) :
      ∃ q : {x : X // U₁ x ∨ U₂ x} → Quot (GlueRel q₁ q₂),
        (∀ g (u : {x : X // U₁ x ∨ U₂ x}) (hu' : U₁ (act g u.1) ∨ U₂ (act g u.1)),
          q ⟨act g u.1, hu'⟩ = q u) ∧
        (∀ (Y : Type) (f : {x : X // U₁ x ∨ U₂ x} → Y),
          (∀ g (u : {x : X // U₁ x ∨ U₂ x}) (hu' : U₁ (act g u.1) ∨ U₂ (act g u.1)),
            f ⟨act g u.1, hu'⟩ = f u) →
          ∃ g : Quot (GlueRel q₁ q₂) → Y,
            (∀ u, g (q u) = f u) ∧
            (∀ g' : Quot (GlueRel q₁ q₂) → Y, (∀ u, g' (q u) = f u) → g' = g)) := by
  let q : {x : X // U₁ x ∨ U₂ x} → Quot (GlueRel q₁ q₂) := fun u =>
    if h : U₁ u.1 then Quot.mk _ (Sum.inl (q₁ ⟨u.1, h⟩))
    else Quot.mk _ (Sum.inr (q₂ ⟨u.1, u.2.resolve_left h⟩))
  have key1 : ∀ u (h1 : U₁ u.1), q u = Quot.mk _ (Sum.inl (q₁ ⟨u.1, h1⟩)) := by
    intro u h1
    simp only [q, dif_pos h1]
  have key2 : ∀ u (h2 : U₂ u.1), q u = Quot.mk _ (Sum.inr (q₂ ⟨u.1, h2⟩)) := by
    intro u h2
    by_cases h1 : U₁ u.1
    · rw [key1 u h1]
      exact Quot.sound (GlueRel.overlap u.1 h1 h2)
    · simp only [q, dif_neg h1]
  refine ⟨q, ?_, ?_⟩
  · intro g u hu'
    by_cases h1 : U₁ u.1
    · rw [key1 u h1, key1 ⟨act g u.1, hu'⟩ (hU1 g _ h1)]
      exact congrArg _ (congrArg _ (hq1 g ⟨u.1, h1⟩ _))
    · have h2 : U₂ u.1 := u.2.resolve_left h1
      rw [key2 u h2, key2 ⟨act g u.1, hu'⟩ (hU2 g _ h2)]
      exact congrArg _ (congrArg _ (hq2 g ⟨u.1, h2⟩ _))
  · intro Y f hf
    obtain ⟨g₁, hg1, hg1u⟩ := hu1 Y (fun u => f ⟨u.1, Or.inl u.2⟩)
      (fun g u hu' => hf g ⟨u.1, Or.inl u.2⟩ (Or.inl hu'))
    obtain ⟨g₂, hg2, hg2u⟩ := hu2 Y (fun u => f ⟨u.1, Or.inr u.2⟩)
      (fun g u hu' => hf g ⟨u.1, Or.inr u.2⟩ (Or.inr hu'))
    refine ⟨Quot.lift (Sum.elim g₁ g₂) ?_, ?_, ?_⟩
    · intro a b r
      cases r with
      | overlap x h1 h2 => simp [hg1, hg2]
    · intro u
      by_cases h1 : U₁ u.1
      · rw [key1 u h1]
        simp [hg1]
      · have h2 : U₂ u.1 := u.2.resolve_left h1
        rw [key2 u h2]
        simp [hg2]
    · intro g' hg'
      have e1 := hg1u (fun a => g' (Quot.mk _ (Sum.inl a))) (fun u => by
        have := hg' ⟨u.1, Or.inl u.2⟩
        rw [key1 _ u.2] at this
        exact this)
      have e2 := hg2u (fun a => g' (Quot.mk _ (Sum.inr a))) (fun u => by
        have := hg' ⟨u.1, Or.inr u.2⟩
        rw [key2 _ u.2] at this
        exact this)
      funext z
      induction z using Quot.ind with
      | mk a =>
        rcases a with a | b
        · exact congrFun e1 a
        · exact congrFun e2 b

theorem conj {k : Type} [Field k] (M : Mat2 k) (hM : inNilpCone M) (h0 : M ≠ m2Zero) :
    isGL2Conj M m2Jordan ∧ isGL2Conj m2Jordan M := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨h1, h2⟩ := hM
  simp only [m2Tr, m2Det] at h1 h2
  have hd : d = -a := by linear_combination h1
  subst hd
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · subst hb hc
      have : a = 0 := by
        have : a * a = 0 := by linear_combination -h2
        exact mul_self_eq_zero.1 this
      subst this
      exact absurd (by simp [m2Zero]) h0
    · refine ⟨⟨⟨a, 1, c, 0⟩, ?_, ?_⟩, ⟨⟨0, -1, -c, a⟩, ?_, ?_⟩⟩
      · simp only [m2Det]; intro h; apply hc; linear_combination -h
      · simp only [m2Mul, m2Jordan, Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination h2 | linear_combination -h2
      · simp only [m2Det]; intro h; apply hc; linear_combination -h
      · simp only [m2Mul, m2Jordan, Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination h2 | linear_combination -h2
  · refine ⟨⟨⟨b, 0, -a, 1⟩, ?_, ?_⟩, ⟨⟨1, 0, a, b⟩, ?_, ?_⟩⟩
    · simp only [m2Det]; intro h; apply hb; linear_combination h
    · simp only [m2Mul, m2Jordan, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination h2 | linear_combination -h2
    · simp only [m2Det]; intro h; apply hb; linear_combination h
    · simp only [m2Mul, m2Jordan, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination h2 | linear_combination -h2

theorem jordanU {k : Type} [Field k] :
    inNilpCone (m2Jordan (k := k)) ∧ m2Jordan (k := k) ≠ m2Zero := by
  refine ⟨⟨by simp [m2Tr, m2Jordan], by simp [m2Det, m2Jordan]⟩, fun h => ?_⟩
  have := congrArg Mat2.b h
  simp [m2Jordan, m2Zero] at this

end OMA.H264121

open OMA.S_mo_264121 in
theorem OMA.solution : type_of% @OMA.S_mo_264121.main := by
  refine ⟨⟨fun R _ p => OMA.H264121.p1 p, fun k _ p => OMA.H264121.p1b p⟩,
    fun k _ _ => ⟨⟨?_, ?_, ?_, ?_⟩, fun α p hα => OMA.H264121.qinv α p hα,
      OMA.H264121.qsep, ?_, ?_⟩, OMA.H264121.part3, fun k _ _ => ?_⟩
  · simp [chart1, chart2]
  · intro t ht; simp [chart1, chart2, ht]
  · intro t₁ t₂ h
    unfold chart1 at h
    by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;> simp [h1, h2] at h ⊢
    exact h
  · intro t₁ t₂ h
    unfold chart2 at h
    by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;> simp [h1, h2] at h ⊢
    exact h
  · intro Y f hf
    refine ⟨OMA.H264121.gDbl f, OMA.H264121.quniv f hf, fun g' hg' => ?_⟩
    funext d
    obtain ⟨u, rfl⟩ := OMA.H264121.qsurj d
    rw [hg', OMA.H264121.quniv f hf]
  · rintro ⟨h, hh⟩
    have a := hh (1, 0) (Or.inl one_ne_zero)
    have b := hh (0, 1) (Or.inr one_ne_zero)
    simp [qDbl] at a b
    rw [a] at b
    cases b
  · have hJ := OMA.H264121.jordanU (k := k)
    refine ⟨⟨⟨by simp [m2Tr, m2Zero], by simp [m2Det, m2Zero]⟩, hJ.1, hJ.2⟩,
      fun M hM h0 => (OMA.H264121.conj M hM h0).1, ?_, ?_, ?_⟩
    · rintro S hS hinv ⟨M0, hM0⟩ M hM h0
      have hSJ : S m2Jordan :=
        hinv M0 _ hM0 (OMA.H264121.conj M0 (hS M0 hM0).1 (hS M0 hM0).2).1
      exact hinv _ M hSJ (OMA.H264121.conj M hM h0).2
    · intro p
      have e1 := (OMA.H264121.p1 p.1).1
      have e2 := (OMA.H264121.p1 p.2).1
      constructor
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact ⟨e1.1 ⟨a, c⟩, e2.1 ⟨b, d⟩⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨(e1.2 a).1, (e2.2 b).1⟩, (e1.2 a).2, (e2.2 b).2⟩
    · intro Y f hf
      refine ⟨fun _ => f ⟨m2Jordan, hJ⟩, fun u => ?_, fun g' hg' => ?_⟩
      · exact (hf u ⟨m2Jordan, hJ⟩ (OMA.H264121.conj u.1 u.2.1 u.2.2).1).symm
      · funext x
        cases x
        exact hg' ⟨m2Jordan, hJ⟩
