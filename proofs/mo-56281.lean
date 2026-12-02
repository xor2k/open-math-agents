import OMAStatements.S_mo_56281

namespace OMA.Mo56281

open Finset OMA.S_mo_56281

variable {E V W : Type*} [Fintype E] [DecidableEq V] [DecidableEq W]

private theorem push_add (p : E → V) (f g : E → ℤ) (v : V) :
    push p (fun e => f e + g e) v = push p f v + push p g v := by
  unfold push
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

private theorem push_sub (p : E → V) (f g : E → ℤ) (v : V) :
    push p (fun e => f e - g e) v = push p f v - push p g v := by
  unfold push
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

private theorem push_mul (p : E → V) (k : ℤ) (f : E → ℤ) (v : V) :
    push p (fun e => k * f e) v = k * push p f v := by
  unfold push
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

private theorem push_comp [Fintype V] (p : E → V) (q : V → W) (f : E → ℤ) (w : W) :
    push q (push p f) w = push (q ∘ p) f w := by
  unfold push
  calc
    (∑ v, if q v = w then ∑ e, if p e = v then f e else 0 else 0) =
        ∑ v, ∑ e, if p e = v then (if q v = w then f e else 0) else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases hv : q v = w <;> simp [hv]
    _ = _ := by
      rw [sum_comm]
      simp

private theorem push_section [Fintype V] [DecidableEq E] (p : E → V) (r : V → E)
    (hr : Function.RightInverse r p) (f : V → ℤ) (v : V) : push p (push r f) v = f v := by
  have hpr : ∀ u, p (r u) = u := hr
  rw [push_comp]
  simp [push, hpr]

private theorem sum_push [Fintype V] (p : E → V) (f : E → ℤ) :
    (∑ v, push p f v) = ∑ e, f e := by
  simpa [push] using (push_comp p (fun _ => ()) f ())

private theorem push_nonneg (p : E → V) (f : E → ℤ) (hf : ∀ e, 0 ≤ f e) (v : V) :
    0 ≤ push p f v := by
  unfold push
  apply sum_nonneg
  intro e _
  split
  · exact hf e
  · exact le_rfl

private theorem push_eq_one_of_sum [Fintype V] (p : E → V) (z : E → ℤ)
    (hs : (∑ e, z e) = (Fintype.card V : ℤ)) (hle : ∀ v, 1 ≤ push p z v) (v : V) :
    push p z v = 1 := by
  have hsum : (∑ _ : V, (1 : ℤ)) = ∑ u, push p z u := by
    rw [sum_push, hs]
    simp
  exact ((sum_eq_sum_iff_of_le fun u _ => hle u).mp hsum v (mem_univ v)).symm

omit [Fintype E] in
private theorem anchor_bounds [Fintype V] [DecidableEq E]
    (r : V → E) (hr : Function.Injective r) (e : E) :
    0 ≤ anchor r e ∧ anchor r e ≤ 1 := by
  classical
  by_cases he : ∃ v, r v = e
  · obtain ⟨v, rfl⟩ := he
    simp [anchor, push, hr.eq_iff]
  · push Not at he
    simp [anchor, push, he]

variable [Fintype V] [DecidableEq E]

private theorem push_anchor (p : E → V) (r : V → E) (hr : Function.RightInverse r p) (v : V) :
    push p (anchor r) v = 1 :=
  push_section p r hr (fun _ => 1) v

/-- The net flow from the columns on a single color class, before scaling. -/
private def fiberFlow (p : E → V) (r : V → E) (f : E → ℤ) (e : E) : ℤ :=
  f e - push r (push p f) e

private theorem push_fiberFlow (p : E → V) (r : V → E) (hr : Function.RightInverse r p)
    (f : E → ℤ) (v : V) : push p (fiberFlow p r f) v = 0 := by
  change push p (fun e => f e - push r (push p f) e) v = 0
  rw [push_sub, push_section p r hr, sub_self]

private theorem fiberFlow_of_const (p : E → V) (r : V → E) (f : E → ℤ) (k : ℤ)
    (hf : ∀ v, push p f v = k) (e : E) : fiberFlow p r f e = f e - k * anchor r e := by
  have hf' : push p f = fun _ => k := funext hf
  have hk : (fun _ : V => k) = fun _ => k * (1 : ℤ) := by simp
  rw [fiberFlow, hf', hk, push_mul, anchor]

private theorem sum_columns (p : E → V) (r : V → E) (f : E → ℤ) (k : ℤ) (e : E) :
    (∑ i, f i * column k i (r (p i)) e) = k * fiberFlow p r f e := by
  unfold fiberFlow column
  rw [push_comp]
  calc
    _ = ∑ i, k * ((if i = e then f i else 0) - (if r (p i) = e then f i else 0)) := by
      apply sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib]
      simp [push]

private theorem combination_eq (a b c : E → V) (r s t : V → E) (f g h : E → ℤ) (e : E) :
    combination a b c r s t f g h e =
      15 * fiberFlow a r f e + 10 * fiberFlow b s g e + 6 * fiberFlow c t h e := by
  simp only [combination, sum_add_distrib, sum_columns]

end OMA.Mo56281

open Finset OMA.S_mo_56281 OMA.Mo56281 in
theorem OMA.solution : type_of% @OMA.S_mo_56281.main := by
  intro m n a b c r s t hr hs ht
  constructor
  · intro e
    obtain ⟨hr₀, hr₁⟩ := anchor_bounds r hr.injective e
    obtain ⟨hs₀, hs₁⟩ := anchor_bounds s hs.injective e
    obtain ⟨ht₀, ht₁⟩ := anchor_bounds t ht.injective e
    unfold lower
    constructor <;> omega
  constructor
  · rintro ⟨z, hz, hza, hzb, hzc⟩
    have hzb' (v : Fin n) : push b (fun e => -2 * z e) v = -2 := by
      rw [push_mul, hzb, mul_one]
    refine ⟨z, (fun e => -2 * z e), z, ?_⟩
    intro e
    rw [combination_eq, fiberFlow_of_const a r z 1 hza,
      fiberFlow_of_const b s _ (-2) hzb', fiberFlow_of_const c t z 1 hzc]
    have he : 0 ≤ z e := by rcases hz e with hz0 | hz1 <;> omega
    unfold lower
    linarith
  · rintro ⟨f, g, h, hdom⟩
    -- The slack is a weighted sum of three functions with prescribed fiber totals.
    let F (e : Fin m) := fiberFlow a r f e + anchor r e
    let G (e : Fin m) := fiberFlow b s g e - 2 * anchor s e
    let H (e : Fin m) := fiberFlow c t h e + anchor t e
    let z (e : Fin m) := 15 * F e + 10 * G e + 6 * H e
    have hz_nonneg (e : Fin m) : 0 ≤ z e := by
      have he := hdom e
      rw [combination_eq] at he
      unfold lower at he
      dsimp only [z, F, G, H]
      linarith
    have hF (v : Fin n) : push a F v = 1 := by
      simp [F, push_add, push_fiberFlow a r hr, push_anchor a r hr]
    have hG (v : Fin n) : push b G v = -2 := by
      simp [G, push_sub, push_mul, push_fiberFlow b s hs, push_anchor b s hs]
    have hH (v : Fin n) : push c H v = 1 := by
      simp [H, push_add, push_fiberFlow c t ht, push_anchor c t ht]
    have sum_F : (∑ e, F e) = (n : ℤ) := by
      rw [← sum_push a F]
      simp [hF]
    have sum_G : (∑ e, G e) = -2 * (n : ℤ) := by
      rw [← sum_push b G]
      simp [hG, mul_comm]
    have sum_H : (∑ e, H e) = (n : ℤ) := by
      rw [← sum_push c H]
      simp [hH]
    have sum_z : (∑ e, z e) = (Fintype.card (Fin n) : ℤ) := by
      simp only [z, sum_add_distrib, ← mul_sum, sum_F, sum_G, sum_H, Fintype.card_fin]
      ring
    have push_z (p : Fin m → Fin n) (v : Fin n) :
        push p z v = 15 * push p F v + 10 * push p G v + 6 * push p H v := by
      simp only [z, push_add, push_mul]
    -- Each fiber sum is 1 modulo its respective prime, so each is at least 1.
    have hza : ∀ v, push a z v = 1 := by
      refine push_eq_one_of_sum a z sum_z ?_
      intro v
      have h₀ := push_nonneg a z hz_nonneg v
      have hv := push_z a v
      rw [hF] at hv
      omega
    have hzb : ∀ v, push b z v = 1 := by
      refine push_eq_one_of_sum b z sum_z ?_
      intro v
      have h₀ := push_nonneg b z hz_nonneg v
      have hv := push_z b v
      rw [hG] at hv
      omega
    have hzc : ∀ v, push c z v = 1 := by
      refine push_eq_one_of_sum c z sum_z ?_
      intro v
      have h₀ := push_nonneg c z hz_nonneg v
      have hv := push_z c v
      rw [hH] at hv
      omega
    refine ⟨z, ?_, hza, hzb, hzc⟩
    intro e
    have he : z e ≤ push a z (a e) := by
      unfold push
      have hle := single_le_sum (f := fun i => if a i = a e then z i else 0)
        (fun i (_ : i ∈ univ) => by split <;> simp [hz_nonneg]) (mem_univ e)
      simpa using hle
    rw [hza] at he
    have h₀ := hz_nonneg e
    omega
