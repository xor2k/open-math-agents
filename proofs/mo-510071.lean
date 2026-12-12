import OMAStatements.S_mo_510071
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.OrderOfElement

open scoped BigOperators

namespace Mo510071

private def merge {H : Type*} [Mul H] (n : ℕ) (i : Fin n)
    (g : Fin (n + 1) → H) (j : Fin n) : H :=
  if j.val < i.val then g j.castSucc
  else if j.val = i.val then g i.castSucc * g i.succ
  else g j.succ

private def coboundary {H K M : Type*} [Mul H] [CommRing K] [AddCommGroup M]
    [Module K M] (act : H → M →ₗ[K] M) (n : ℕ) (c : (Fin n → H) → M)
    (g : Fin (n + 1) → H) : M :=
  act (g 0) (c (Fin.tail g)) +
    (∑ i : Fin n, ((-1 : K) ^ (i.val + 1)) • c (merge n i g)) +
    ((-1 : K) ^ (n + 1)) • c (Fin.init g)

private theorem merge_snoc {H : Type*} [Mul H] {n : ℕ} (i : Fin n)
    (g : Fin (n + 1) → H) (x : H) :
    merge (n + 1) i.castSucc (Fin.snoc g x) = Fin.snoc (merge n i g) x := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have hlt : ¬ n < i.val := by omega
    have hne : n ≠ i.val := by omega
    simp only [merge, Fin.val_last, Fin.val_castSucc, hlt, hne, if_false, Fin.snoc_last]
    exact Fin.snoc_last _ _
  · have hi : i.castSucc.succ = i.succ.castSucc := rfl
    have hj : j.castSucc.succ = j.succ.castSucc := rfl
    simp only [merge, Fin.val_castSucc, hi, hj, Fin.snoc_castSucc]

private theorem merge_last {H : Type*} [Mul H] {n : ℕ}
    (g : Fin (n + 1) → H) (x : H) :
    merge (n + 1) (Fin.last n) (Fin.snoc g x) =
      Fin.snoc (Fin.init g) (g (Fin.last n) * x) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
    simp [merge, hl]
  · simp [merge, j.isLt, Fin.init]

private theorem tail_snoc {H : Type*} {n : ℕ} (g : Fin (n + 1) → H) (x : H) :
    Fin.tail (α := fun _ : Fin (n + 1 + 1) => H) (Fin.snoc g x) =
      Fin.snoc (α := fun _ : Fin (n + 1) => H) (Fin.tail g) x := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
    simp [Fin.tail, hl]
  · have hj : j.castSucc.succ = j.succ.castSucc := rfl
    simp only [Fin.tail, hj, Fin.snoc_castSucc]

private def average {H M : Type*} [AddCommMonoid M] {m n : ℕ}
    (e : Fin m ≃ H) (c : (Fin (n + 1) → H) → M) (g : Fin n → H) : M :=
  ∑ k : Fin m, c (Fin.snoc g (e k))

private theorem sum_coboundary {H K M : Type*} [Group H] [CommRing K]
    [AddCommGroup M] [Module K M] (act : H → M →ₗ[K] M)
    {m n : ℕ} (e : Fin m ≃ H) (c : (Fin (n + 1) → H) → M)
    (g : Fin (n + 1) → H) :
    (∑ k : Fin m, coboundary act (n + 1) c (Fin.snoc g (e k))) =
      coboundary act n (average e c) g + ((-1 : K) ^ (n + 1 + 1)) • (m : K) • c g := by
  have hmid :
      (∑ k : Fin m, ∑ i : Fin n, ((-1 : K) ^ (i.val + 1)) •
          c (Fin.snoc (merge n i g) (e k))) =
      ∑ i : Fin n, ∑ k : Fin m, ((-1 : K) ^ (i.val + 1)) •
          c (Fin.snoc (merge n i g) (e k)) := Finset.sum_comm
  have hlast :
      (∑ k : Fin m, ((-1 : K) ^ (n + 1)) •
          c (Fin.snoc (Fin.init g) (g (Fin.last n) * e k))) =
      ∑ k : Fin m, ((-1 : K) ^ (n + 1)) •
          c (Fin.snoc (Fin.init g) (e k)) := by
    let σ := (e.trans (Equiv.mulLeft (g (Fin.last n)))).trans e.symm
    simpa [σ] using σ.sum_comp
      (fun k => ((-1 : K) ^ (n + 1)) • c (Fin.snoc (Fin.init g) (e k)))
  simp only [coboundary, average, Fin.sum_univ_castSucc, Fin.snoc_apply_zero, tail_snoc,
    merge_snoc, merge_last, Fin.init_snoc, Fin.val_castSucc, Fin.val_last,
    Finset.sum_add_distrib, map_sum, Finset.smul_sum, hmid, hlast,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_assoc]
  rw [← Nat.cast_smul_eq_nsmul K, smul_comm (m : K)]

private theorem coboundary_smul {H K M : Type*} [Mul H] [CommRing K]
    [AddCommGroup M] [Module K M] (act : H → M →ₗ[K] M)
    (n : ℕ) (a : K) (c : (Fin n → H) → M) (g : Fin (n + 1) → H) :
    coboundary act n (fun u => a • c u) g = a • coboundary act n c g := by
  simp only [coboundary, map_smul, smul_add, Finset.smul_sum]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
  · exact smul_comm _ _ _

private theorem finite_exact {H K M : Type*} [Group H] [CommRing K]
    [AddCommGroup M] [Module K M] {m : ℕ} (e : Fin m ≃ H) (m_inv : K)
    (hm : (m : K) * m_inv = 1) (act : H → M →ₗ[K] M) (p : ℕ)
    (c : (Fin (p + 1) → H) → M) (hc : ∀ g, coboundary act (p + 1) c g = 0) :
    ∃ b, ∀ g, coboundary act p b g = c g := by
  refine ⟨fun u => (((-1 : K) ^ (p + 1)) * m_inv) • average e c u, ?_⟩
  intro g
  have hz := sum_coboundary act e c g
  rw [show (∑ k : Fin m, coboundary act (p + 1) c (Fin.snoc g (e k))) = 0 by
    simp only [hc, Finset.sum_const_zero]] at hz
  have h : coboundary act p (average e c) g = ((-1 : K) ^ (p + 1)) • (m : K) • c g := by
    apply eq_of_sub_eq_zero
    simpa only [pow_succ (-1 : K) (p + 1), mul_neg, mul_one, neg_smul, sub_eq_add_neg]
      using hz.symm
  rw [coboundary_smul, h, ← mul_smul, ← mul_smul]
  have hs : ((-1 : K) ^ (p + 1)) * (-1 : K) ^ (p + 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    _ = (((-1 : K) ^ (p + 1) * (-1 : K) ^ (p + 1)) * ((m : K) * m_inv)) • c g := by
      ac_rfl
    _ = c g := by rw [hs, hm, mul_one, one_smul]

private theorem coboundary_pull {G H K M : Type*} [Mul G] [Mul H] [CommRing K]
    [AddCommGroup M] [Module K M] (π : G → H)
    (hπ : ∀ x y, π (x * y) = π x * π y) (act : H → M →ₗ[K] M)
    (n : ℕ) (c : (Fin n → H) → M) (g : Fin (n + 1) → G) :
    coboundary (fun t => act (π t)) n (fun u => c (π ∘ u)) g =
      coboundary act n c (π ∘ g) := by
  have hmerge (i : Fin n) : π ∘ merge n i g = merge n i (π ∘ g) := by
    funext j
    simp only [merge, Function.comp_apply]
    split_ifs <;> simp only [hπ]
  simp only [coboundary, hmerge, Function.comp_apply]
  rfl

end Mo510071

open Mo510071 in
theorem OMA.solution : type_of% @OMA.S_mo_510071.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H K M _ _ _ _ m e m_inv hm act _ _ p
    exact finite_exact e m_inv hm act p
  · intro G H K M _ _ _ _ _ m e m_inv hm π hπ act _ _ p
    dsimp only
    intro c cH hc hsurj hz
    change ∀ g, coboundary (fun t => act (π t)) (p + 1) c g = 0 at hz
    have hH (u : Fin (p + 1 + 1) → H) : coboundary act (p + 1) cH u = 0 := by
      classical
      choose lift hlift using hsurj
      have hg : π ∘ (lift ∘ u) = u := funext (fun j => hlift (u j))
      have heq : c = fun v => cH (π ∘ v) := funext hc
      rw [heq] at hz
      simpa only [coboundary_pull π hπ, hg] using hz (lift ∘ u)
    obtain ⟨bH, hbH⟩ := finite_exact e m_inv hm act p cH hH
    refine ⟨fun g => bH (π ∘ g), bH, fun _ => rfl, ?_⟩
    intro g
    change coboundary (fun t => act (π t)) p (fun v => bH (π ∘ v)) g = c g
    rw [coboundary_pull π hπ, hbH]
    exact (hc g).symm
  · intro E _ d step hstep hedge hbase
    have vanish (r p q : ℕ) (hr : 2 ≤ r) (hp : 1 ≤ p) :
        ∀ x : E r p q, x = 0 := by
      induction r, hr using Nat.le_induction with
      | base => exact hbase p q hp
      | succ r hr ih => exact hstep r p q hr ih
    have zero_d (r p q : ℕ) (hr : 2 ≤ r) (x : E r p q) : d r p q x = 0 :=
      vanish r (p + r) (q - (r - 1)) hr (by omega) _
    refine ⟨vanish, zero_d, ?_⟩
    intro r q hr
    induction r, hr using Nat.le_induction with
    | base => exact ⟨AddMonoidHom.id _, fun _ hx => hx, fun y => ⟨y, rfl⟩⟩
    | succ r hr ih =>
      obtain ⟨f, hf, hfs⟩ := ih
      let g := step r q hr (zero_d r 0 q hr)
      obtain ⟨hg, hgs⟩ := hedge r q hr (zero_d r 0 q hr)
      refine ⟨g.comp f, fun x hx => hf x (hg (f x) hx), ?_⟩
      intro y
      obtain ⟨z, rfl⟩ := hgs y
      obtain ⟨x, rfl⟩ := hfs z
      exact ⟨x, rfl⟩
  · intro G H M _ _ _ m hm e π φ φH hπ hfac hφ hsurj htf g
    let : Fintype H := Fintype.ofEquiv (Fin m) e
    have hcard : Fintype.card H = m := by simpa using (Fintype.card_congr e).symm
    have hmul (a b : H) : φH (a * b) = φH a + φH b := by
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      rw [← hπ, ← hfac, ← hfac, ← hfac, hφ]
    have hone : φH 1 = 0 := by
      have h := hmul 1 1
      apply add_right_cancel (b := φH 1)
      simpa only [one_mul, zero_add] using h.symm
    have hpow (x : H) (n : ℕ) : φH (x ^ n) = n • φH x := by
      induction n with
      | zero => simp [hone]
      | succ n ih => rw [pow_succ, hmul, ih, succ_nsmul]
    rw [hfac]
    apply htf m _ hm
    rw [← hpow, ← hcard, pow_card_eq_one, hone]
