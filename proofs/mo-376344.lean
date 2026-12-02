import OMAStatements.S_mo_376344

open OMA.S_mo_376344
open Finsupp

namespace OMA.Mo376344

universe u

/- The integral Heisenberg group with its center gives the counterexample suggested
by Oscar Randal-Williams in https://mathoverflow.net/questions/376344. -/
private structure Heisenberg : Type u where
  x : ℤ
  y : ℤ
  z : ℤ

private def Heisenberg.mul (a b : Heisenberg) : Heisenberg :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩

private def Heisenberg.inv (a : Heisenberg) : Heisenberg :=
  ⟨-a.x, -a.y, -a.z + a.x * a.y⟩

private instance : Group Heisenberg where
  mul := Heisenberg.mul
  one := ⟨0, 0, 0⟩
  inv := Heisenberg.inv
  mul_assoc a b c := by
    change (a.mul b).mul c = a.mul (b.mul c)
    dsimp only [Heisenberg.mul]
    congr 1 <;> ring
  one_mul a := by
    change Heisenberg.mul ⟨0, 0, 0⟩ a = a
    cases a
    simp [Heisenberg.mul]
  mul_one a := by
    change a.mul ⟨0, 0, 0⟩ = a
    cases a
    simp [Heisenberg.mul]
  inv_mul_cancel a := by
    change a.inv.mul a = ⟨0, 0, 0⟩
    dsimp only [Heisenberg.mul, Heisenberg.inv]
    congr 1 <;> ring

private theorem mul_x (a b : Heisenberg) : (a * b).x = a.x + b.x := rfl

private theorem mul_y (a b : Heisenberg) : (a * b).y = a.y + b.y := rfl

private theorem mul_z (a b : Heisenberg) : (a * b).z = a.z + b.z + a.x * b.y := rfl

private def a : Heisenberg := ⟨1, 0, 0⟩
private def b : Heisenberg := ⟨0, 1, 0⟩
private def c : Heisenberg := ⟨0, 0, 1⟩

private lemma barBoundary_single {G : Type*} [Group G] {n : ℕ}
    (w : Fin (n + 1) → G) (m : ℤ) :
    barBoundary G n (single w m) = single (fun i => w i.succ) m +
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
        single (Fin.contractNth j (· * ·) w) m := by
  simp only [barBoundary, lsum_single, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, lsingle_apply]

private lemma boundary_pair {G : Type*} [Group G] (p q : G) :
    barBoundary G 1 (single ![p, q] 1) =
      single ![q] 1 - single ![p * q] 1 + single ![p] 1 := by
  have h₀ : (fun i : Fin 1 => (![p, q] : Fin 2 → G) i.succ) = ![q] := by
    funext i
    fin_cases i
    rfl
  have h₁ : Fin.contractNth 0 (· * ·) ![p, q] = ![p * q] := by
    funext i
    fin_cases i
    rfl
  have h₂ : Fin.contractNth 1 (· * ·) ![p, q] = ![p] := by
    funext i
    fin_cases i
    rfl
  rw [barBoundary_single, Fin.sum_univ_two, h₀, h₁, h₂]
  norm_num [sub_eq_add_neg, add_assoc]

private lemma c_mem_center : c ∈ Subgroup.center Heisenberg := by
  apply Subgroup.mem_center_iff.mpr
  intro t
  change t.mul c = c.mul t
  simp [Heisenberg.mul, c, add_comm]

private lemma center_x {t : Heisenberg} (ht : t ∈ Subgroup.center Heisenberg) : t.x = 0 := by
  have h := congrArg Heisenberg.z (Subgroup.mem_center_iff.mp ht b)
  simp only [mul_z, b, zero_add, add_zero, zero_mul, mul_one] at h
  omega

private def chooseTwo (x : ℤ) : ℤ := x * (x - 1) / 2

private lemma two_mul_chooseTwo (x : ℤ) : 2 * chooseTwo x = x * (x - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self x).two_dvd

/- The binomial term cancels the contribution of the cross term in multiplication
to the cocycle identity. -/
private def cocycle (p q : Heisenberg) : ℤ :=
  p.x * q.z + chooseTwo p.x * q.y

private lemma two_mul_cocycle (p q : Heisenberg) :
    2 * cocycle p q = 2 * p.x * q.z + p.x * (p.x - 1) * q.y := by
  simp only [cocycle, mul_add, ← mul_assoc, two_mul_chooseTwo]

private lemma cocycle_condition (p q r : Heisenberg) :
    cocycle q r - cocycle (p * q) r + cocycle p (q * r) - cocycle p q = 0 := by
  have h : 2 * (cocycle q r - cocycle (p * q) r + cocycle p (q * r) - cocycle p q) = 0 := by
    rw [mul_sub, mul_add, mul_sub]
    simp only [two_mul_cocycle, mul_x, mul_y, mul_z]
    ring
  omega

private noncomputable def cochain : Chains Heisenberg 2 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun w => cocycle (w 0) (w 1)

private lemma cochain_single (w : Fin 2 → Heisenberg) (m : ℤ) :
    cochain (single w m) = m * cocycle (w 0) (w 1) := by
  simp [cochain]

private lemma cochain_boundary : cochain.comp (barBoundary Heisenberg 2) = 0 := by
  apply Finsupp.lhom_ext
  intro w m
  rw [LinearMap.comp_apply, barBoundary_single, map_add, map_sum, Fin.sum_univ_three]
  simp only [map_smul, cochain_single, LinearMap.zero_apply, zsmul_eq_mul]
  change m * cocycle (w 1) (w 2) +
    ((-1 : ℤ) ^ 1 * (m * cocycle (w 0 * w 1) (w 2)) +
      (-1 : ℤ) ^ 2 * (m * cocycle (w 0) (w 1 * w 2)) +
      (-1 : ℤ) ^ 3 * (m * cocycle (w 0) (w 1))) = 0
  linear_combination m * cocycle_condition (w 0) (w 1) (w 2)

private lemma cochain_subgroup (z : Chains Heisenberg 2)
    (hz : z ∈ subgroupChains (Subgroup.center Heisenberg) 2) : cochain z = 0 := by
  rw [cochain, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hwK : ∀ i, w i ∈ Subgroup.center Heisenberg := (Finsupp.mem_supported ℤ z).mp hz hw
  simp [cocycle, chooseTwo, center_x (hwK 0)]

private lemma cochain_vanishes :
    (barBoundary Heisenberg 2).range ⊔ subgroupChains (Subgroup.center Heisenberg) 2 ≤
      cochain.ker := by
  exact sup_le (LinearMap.range_le_ker_iff.mpr cochain_boundary)
    (fun z hz => LinearMap.mem_ker.mpr (cochain_subgroup z hz))

/- The relation `a * b = c * (b * a)` makes the boundary equal to `-[c]`. -/
private noncomputable def cycle : Chains Heisenberg 2 :=
  single ![a, b] 1 - single ![b, a] 1 - single ![c, b * a] 1

private lemma relative_cycle : barBoundary Heisenberg 1 cycle ∈
    subgroupChains (Subgroup.center Heisenberg) 1 := by
  have hmul : c * (b * a) = a * b := rfl
  have hboundary : barBoundary Heisenberg 1 cycle = -single ![c] 1 := by
    simp only [cycle, map_sub, boundary_pair]
    rw [hmul]
    abel
  rw [hboundary]
  apply Submodule.neg_mem
  apply Finsupp.single_mem_supported
  intro i
  fin_cases i
  exact c_mem_center

private lemma cochain_conjugation_single (g : Heisenberg) (w : Fin 2 → Heisenberg) (m : ℤ) :
    cochain (conjugation g 2 (single w m)) =
      m * cocycle (g * w 0 * g⁻¹) (g * w 1 * g⁻¹) := by
  simp only [conjugation, lmapDomain_apply, mapDomain_single, cochain_single]

private lemma cochain_difference : cochain (conjugation a 2 cycle - cycle) = 1 := by
  simp only [cycle, map_sub, cochain_conjugation_single, cochain_single]
  rfl

end OMA.Mo376344

open OMA.Mo376344 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376344.main) := by
  intro h
  have htrivial := h Heisenberg (Subgroup.center Heisenberg) a
    (fun _ ht => Subgroup.mem_center_iff.mp ht a)
  have hmem := htrivial.2 1 cycle relative_cycle
  have hzero := LinearMap.mem_ker.mp (cochain_vanishes hmem)
  exact one_ne_zero (cochain_difference.symm.trans hzero)
