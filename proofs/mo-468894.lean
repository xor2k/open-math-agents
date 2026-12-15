import OMAStatements.S_mo_468894
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_468894.Proof

private lemma norm_mul (D : ℤ) (u v : ℤ × ℤ) :
    qNorm D (qMul D u v) = qNorm D u * qNorm D v := by
  dsimp [qNorm, qMul]
  ring

private lemma mul_conj (D : ℤ) (u : ℤ × ℤ) (hu : IsQuadUnit D u) :
    qMul D u (qConj D u) = (1, 0) := by
  unfold IsQuadUnit qNorm at hu
  apply Prod.ext <;> dsimp [qMul, qConj]
  · linear_combination hu
  · ring

private lemma disc_cases {D : ℤ} (hD : IsNegDisc D) :
    D < -4 ∨ D = -4 ∨ D = -3 := by
  rcases hD with ⟨h, hm | hm⟩ <;> omega

private lemma bounds {D x y : ℤ} (hD : IsNegDisc D) (hu : IsQuadUnit D (x,y)) :
    (x = -1 ∨ x = 0 ∨ x = 1) ∧ (y = -1 ∨ y = 0 ∨ y = 1) ∧ (D < -4 → y = 0) := by
  have hd : 4 * discNorm D - discTrace D * discTrace D = -D := by
    rcases hD with ⟨_, hm | hm⟩
    · simp [discNorm, discTrace, hm] <;> omega
    · have h : D % 4 ≠ 0 := by omega
      simp [discNorm, discTrace, h] <;> omega
  dsimp [IsQuadUnit, qNorm] at hu
  let s := 2 * x + discTrace D * y
  have he : s * s + (-D) * (y * y) = 4 := by
    dsimp [s]
    linear_combination 4 * hu - y * y * hd
  have hD3 : 3 ≤ -D := by rcases disc_cases hD with h | h | h <;> omega
  have hyy : 3 * (y * y) ≤ (-D) * (y * y) :=
    mul_le_mul_of_nonneg_right hD3 (mul_self_nonneg y)
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg s]
  have hs : -2 ≤ s ∧ s ≤ 2 := by constructor <;> nlinarith [mul_self_nonneg y]
  refine ⟨?_, by omega, ?_⟩
  · dsimp [s, discTrace] at hs
    split at hs <;> omega
  · intro h
    by_contra hn
    have hy' : y = -1 ∨ y = 1 := by omega
    rcases hy' with rfl | rfl <;> nlinarith [mul_self_nonneg s]

private lemma ordinary {D : ℤ} (hD : IsNegDisc D) (hlt : D < -4) (u : ℤ × ℤ) :
    IsQuadUnit D u ↔ (u = (1, 0) ∨ u = (-1, 0)) := by
  constructor
  · obtain ⟨x,y⟩ := u
    intro hu
    obtain ⟨hx, _, hy⟩ := bounds hD hu
    specialize hy hlt
    subst y
    rcases hx with rfl | rfl | rfl <;> simp [IsQuadUnit, qNorm] at hu ⊢
  · rintro (rfl | rfl) <;> simp [IsQuadUnit, qNorm]

private lemma gaussian (u : ℤ × ℤ) :
    IsQuadUnit (-4) u ↔
      (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1)) := by
  constructor
  · obtain ⟨x,y⟩ := u
    intro hu
    obtain ⟨hx, hy, _⟩ := bounds (by unfold IsNegDisc; decide) hu
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      (revert hu; unfold IsQuadUnit; decide)
  · rintro (rfl | rfl | rfl | rfl) <;> unfold IsQuadUnit <;> decide

private lemma eisenstein (u : ℤ × ℤ) :
    IsQuadUnit (-3) u ↔ (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨
      u = (0, -1) ∨ u = (-1, 1) ∨ u = (1, -1)) := by
  constructor
  · obtain ⟨x,y⟩ := u
    intro hu
    obtain ⟨hx, hy, _⟩ := bounds (by unfold IsNegDisc; decide) hu
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      (revert hu; unfold IsQuadUnit; decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> unfold IsQuadUnit <;> decide

private lemma small {N : ℕ} {a : ℤ} (hd : (N : ℤ) ∣ a)
    (hl : -(N : ℤ) < a) (hr : a < (N : ℤ)) : a = 0 := by
  rcases lt_trichotomy a 0 with h | h | h
  · have := Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hd)
    omega
  · exact h
  · have := Int.le_of_dvd h hd
    omega

private lemma full {D : ℤ} (hD : IsNegDisc D) (N : ℕ) (hN : 3 ≤ N)
    (u : ℤ × ℤ) (hu : IsQuadUnit D u) (hc : qCongrMod N u (1, 0)) : u = (1, 0) := by
  obtain ⟨x,y⟩ := u
  obtain ⟨hx, hy, _⟩ := bounds hD hu
  dsimp [qCongrMod] at hc
  have h1 := small hc.1 (by omega) (by omega)
  have h2 := small hc.2 (by omega) (by omega)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private lemma point {D : ℤ} (hD : IsNegDisc D) (N : ℕ) (hN : 4 ≤ N)
    (u v : ℤ × ℤ) (hu : IsQuadUnit D u) (hne : u ≠ (1, 0))
    (hc : qCongrMod N (qMul D u v) v) : ¬ HasExactOrderMod N v := by
  intro ho
  obtain ⟨x,y⟩ := v
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
  by_cases hm : u = (-1, 0)
  · subst u
    apply ho.2 2 (by decide) (by omega)
    dsimp [qMul] at ha hb
    refine ⟨⟨-a, ?_⟩, ⟨-b, ?_⟩⟩ <;> norm_num [qScale] <;> linarith
  have det : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ qNorm D (u.1 - 1, u.2) = (k : ℤ) := by
    rcases disc_cases hD with h | rfl | rfl
    · exact ((ordinary hD h u).mp hu).elim (fun h => (hne h).elim) (fun h => (hm h).elim)
    · rcases (gaussian u).mp hu with rfl | rfl | rfl | rfl
      · contradiction
      · contradiction
      all_goals exact ⟨2, by decide, by decide, by decide⟩
    · rcases (eisenstein u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl
      · contradiction
      · contradiction
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
  obtain ⟨k, hk, hk', hd⟩ := det
  apply ho.2 k hk (by omega)
  dsimp [qMul] at ha hb
  refine ⟨⟨(u.1 - 1 + discTrace D * u.2) * a + discNorm D * u.2 * b, ?_⟩,
          ⟨(u.1 - 1) * b - u.2 * a, ?_⟩⟩ <;>
    dsimp [qScale] <;> rw [← hd] <;> dsimp [qNorm]
  · linear_combination (u.1 - 1 + discTrace D * u.2) * ha + discNorm D * u.2 * hb
  · linear_combination (u.1 - 1) * hb - u.2 * ha

private lemma witness :
    ∃ u v : ℤ × ℤ, IsQuadUnit (-3) u ∧ u ≠ (1, 0) ∧
      qCongrMod 3 (qMul (-3) u v) v ∧ HasExactOrderMod 3 v := by
  refine ⟨(-1, 1), (1, 1), by unfold IsQuadUnit; decide, by decide,
    by unfold qCongrMod; decide, by decide, ?_⟩
  intro k hk hk' hc
  have h := hc.1
  norm_num [qScale] at h
  omega

private abbrev ringData (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.mul_add

private lemma fourth (R : CommRingData) (i : R.Carrier) (hi : R.mul i i = R.neg R.one) :
    let E : ShortWeierstrass R := ⟨R.neg R.one, R.zero⟩
    let f : R.Carrier × R.Carrier → R.Carrier × R.Carrier := fun p => (R.neg p.1, R.mul i p.2)
    ∀ x y, OnShortWeierstrass R E x y →
      OnShortWeierstrass R E (f (x, y)).1 (f (x, y)).2 ∧ f (f (x, y)) = (x, R.neg y) := by
  letI := ringData R
  intro E f x y h
  change i * i = -1 at hi
  change y * y = x * x * x + -1 * x + 0 at h
  change i * y * (i * y) = -x * -x * -x + -1 * -x + 0 ∧ (- -x, i * (i * y)) = (x, -y)
  constructor
  · rw [mul_mul_mul_comm, hi, h]
    ring
  · rw [neg_neg, ← mul_assoc, hi, neg_one_mul]

private lemma third (R : CommRingData) (z : R.Carrier)
    (hz : R.add (R.add (R.mul z z) z) R.one = R.zero) :
    let E : ShortWeierstrass R := ⟨R.zero, R.one⟩
    let f : R.Carrier × R.Carrier → R.Carrier × R.Carrier := fun p => (R.mul z p.1, p.2)
    (∀ x y, OnShortWeierstrass R E x y →
      OnShortWeierstrass R E (f (x, y)).1 (f (x, y)).2 ∧ f (f (f (x, y))) = (x, y)) ∧
    (OnShortWeierstrass R E R.zero R.one ∧ f (R.zero, R.one) = (R.zero, R.one)) := by
  letI := ringData R
  intro E f
  change z * z + z + 1 = 0 at hz
  have hz3 : z * z * z = 1 := by linear_combination (z - 1) * hz
  constructor
  · intro x y h
    change y * y = x * x * x + 0 * x + 1 at h
    change y * y = z * x * (z * x) * (z * x) + 0 * (z * x) + 1 ∧
      (z * (z * (z * x)), y) = (x, y)
    constructor
    · rw [h, mul_mul_mul_comm z x z x, mul_mul_mul_comm (z * z) (x * x) z x, hz3]
      ring
    · rw [← mul_assoc, ← mul_assoc, hz3, one_mul]
  · change (1 : R.Carrier) * 1 = 0 * 0 * 0 + 0 * 0 + 1 ∧ (z * 0, (1 : R.Carrier)) = (0, 1)
    simp

private lemma free (α β : Type) [DecidableEq α] [DecidableEq β]
    (G : List α) (e : α) (m : α → α → α) (i : α → α)
    (X : List β) (f : α → β → β)
    (hg : G.Nodup) (he : e ∈ G)
    (hm : ∀ g ∈ G, ∀ h ∈ G, m g h ∈ G)
    (hi : ∀ g ∈ G, i g ∈ G)
    (hassoc : ∀ g ∈ G, ∀ h ∈ G, ∀ k ∈ G, m (m g h) k = m g (m h k))
    (hone : ∀ g ∈ G, m e g = g)
    (hinv : ∀ g ∈ G, m (i g) g = e)
    (hx : X.Nodup)
    (hf : ∀ g ∈ G, ∀ x ∈ X, f g x ∈ X)
    (hid : ∀ x ∈ X, f e x = x)
    (hmul : ∀ g ∈ G, ∀ h ∈ G, ∀ x ∈ X, f (m g h) x = f g (f h x))
    (hfree : ∀ g ∈ G, ∀ x ∈ X, f g x = x → g = e) :
    G.length ∣ X.length := by
  let O (x : β) := G.toFinset.image (fun g => f g x)
  have mem (x y : β) : y ∈ O x ↔ ∃ g ∈ G, f g x = y := by
    simp [O]
  have cancel (g : α) (h : g ∈ G) (a : α) (ha : a ∈ G) :
      m (i g) (m g a) = a := by
    rw [← hassoc _ (hi _ h) _ h _ ha, hinv _ h, hone _ ha]
  have card (x : β) (h : x ∈ X) : (O x).card = G.length := by
    unfold O
    rw [← List.toFinset_card_of_nodup hg]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' := List.mem_toFinset.mp ha
    have hb' := List.mem_toFinset.mp hb
    change f a x = f b x at hab
    have hfix : f (m (i b) a) x = x := by
      rw [hmul _ (hi _ hb') _ ha' _ h, hab, ← hmul _ (hi _ hb') _ hb' _ h,
        hinv _ hb', hid _ h]
    have eq := hfree _ (hm _ (hi _ hb') _ ha') _ h hfix
    calc
      a = m (i (i b)) (m (i b) a) := (cancel _ (hi _ hb') _ ha').symm
      _ = m (i (i b)) (m (i b) b) := by rw [eq, hinv _ hb']
      _ = b := cancel _ (hi _ hb') _ hb'
  rw [← List.toFinset_card_of_nodup hx, Finset.card_eq_sum_card_image O X.toFinset]
  apply Finset.dvd_sum
  intro t ht
  obtain ⟨x, h, rfl⟩ := Finset.mem_image.mp ht
  have h' := List.mem_toFinset.mp h
  have fiber : X.toFinset.filter (fun y => O y = O x) = O x := by
    ext y
    rw [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hy, eq⟩
      rw [← eq, mem]
      exact ⟨e, he, hid _ hy⟩
    · intro hy
      obtain ⟨g, hg', rfl⟩ := (mem x y).mp hy
      have hy' := hf _ hg' _ h'
      refine ⟨hy', Finset.eq_of_subset_of_card_le ?_ (by rw [card _ h', card _ hy'])⟩
      intro z hz
      obtain ⟨a, ha, rfl⟩ := (mem _ _).mp hz
      exact (mem _ _).mpr ⟨m a g, hm _ ha _ hg', hmul _ ha _ hg' _ h'⟩
  rw [fiber, card _ h']

end OMA.S_mo_468894.Proof

open OMA.S_mo_468894 OMA.S_mo_468894.Proof

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_468894.main := by
  refine ⟨?_, witness, ?_, ?_, ?_, fourth, third, free, ?_⟩
  · intro D hD
    refine ⟨norm_mul D, mul_conj D, ordinary hD, ?_, ?_, full hD, ?_, point hD⟩
    · rintro rfl
      exact gaussian
    · rintro rfl
      exact eisenstein
    · exact ⟨(-1, 0), by simp [IsQuadUnit, qNorm], by decide, by unfold qCongrMod; decide⟩
  · rintro D a b c ⟨ha, hac, hb, hba, _, he, _⟩
    nlinarith [mul_nonneg (show 0 ≤ a + b by omega) (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_left hac ha.le]
  · decide +kernel
  · decide +kernel
  · decide +kernel
