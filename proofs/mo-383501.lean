import OMAStatements.S_mo_383501
import Mathlib

open OMA.S_mo_383501

theorem OMA.solution : type_of% @OMA.S_mo_383501.main := by
  intro A B M _ _ _ _ _ _ C _ _ p j r d h z u act hp hk hz hhz hr hj ha hu hact
  have split : ∀ t ∈ Algebra.adjoin ℚ ({h} : Set B),
      ∃ (q : ℚ) (b : B), t = algebraMap ℚ B q + h * b := by
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = h := hx
      exact ⟨0, 1, by simp⟩
    | algebraMap q => exact ⟨q, 0, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨q, b, rfl⟩ := ix
      obtain ⟨s, c, rfl⟩ := iy
      exact ⟨q + s, b + c, by rw [map_add]; ring⟩
    | mul x y _ _ ix iy =>
      obtain ⟨q, b, rfl⟩ := ix
      obtain ⟨s, c, rfl⟩ := iy
      refine ⟨q * s, b * (algebraMap ℚ B s + h * c) + algebraMap ℚ B q * c, ?_⟩
      rw [map_mul]
      ring
  have lifts : ∀ x, ∃ a, p a = x ∧ Normalized r a := by
    intro x
    obtain ⟨a, rfl⟩ := hp x
    obtain ⟨q, b, hb⟩ := split _ (ha a)
    let w := b - d b • z
    have dw : d w = 0 := by simp [w, hz]
    have hw : h * w = h * b := by simp [w, mul_sub, hhz]
    have pw : p (j w) = 0 := (hk _).mpr ⟨w, dw, rfl⟩
    exact ⟨a - j w, by rw [map_sub, pw, sub_zero],
      q, by rw [map_sub, hr, hw, hb, add_sub_cancel_right]⟩
  refine ⟨lifts, ?_⟩
  have choices := lifts
  choose f pf nf using choices
  have congrP (a : A) (na : Normalized r a) (b c : A) (e : p b = p c) :
      p (a * b) = p (a * c) := by
    obtain ⟨q, hq⟩ := na
    obtain ⟨w, dw, ew⟩ := (hk (b - c)).mp (by rw [map_sub, e, sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub, ← mul_sub, ← ew, hj, hq, ← Algebra.smul_def]
    exact (hk _).mpr ⟨q • w, by rw [map_smul, dw, smul_zero], rfl⟩
  let μ : M → M → M := fun x y => p (f x * f y)
  have rule : ProductRule p r μ := by
    intro a na b
    change p (f (p a) * f (p b)) = _
    rw [mul_comm, congrP _ (nf _) _ a (pf (p a)), mul_comm]
    exact congrP a na _ b (pf (p b))
  refine ⟨μ, ⟨rule, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨b, rfl⟩ := hp x
    rw [rule 1 ⟨1, by simp⟩, one_mul]
  · intro x y
    exact congrArg p (mul_comm (f x) (f y))
  · intro x y w
    have nxy : Normalized r (f x * f y) := by
      obtain ⟨q, eq⟩ := nf x
      obtain ⟨s, es⟩ := nf y
      exact ⟨q * s, by rw [map_mul, eq, es, map_mul]⟩
    calc
      μ (μ x y) w = μ (p (f x * f y)) (p (f w)) := by rw [pf]
      _ = p ((f x * f y) * f w) := rule _ nxy _
      _ = p (f x * (f y * f w)) := by rw [mul_assoc]
      _ = μ (p (f x)) (p (f y * f w)) := (rule _ (nf x) _).symm
      _ = μ x (μ y w) := by rw [pf]
  · intro x y w
    obtain ⟨a, rfl, na⟩ := lifts x
    obtain ⟨b, rfl⟩ := hp y
    obtain ⟨c, rfl⟩ := hp w
    rw [← map_add, rule a na, rule a na, rule a na, mul_add, map_add]
  · intro x q y
    obtain ⟨a, rfl, na⟩ := lifts x
    obtain ⟨b, rfl⟩ := hp y
    rw [← map_smul, rule a na, rule a na, mul_smul_comm, map_smul]
  · intro c y
    obtain ⟨b, rfl⟩ := hp y
    rw [rule _ (hu c), hact]
  · intro ν hν
    funext x y
    obtain ⟨a, rfl, na⟩ := lifts x
    obtain ⟨b, rfl⟩ := hp y
    exact (hν.1 a na b).trans (rule a na b).symm
