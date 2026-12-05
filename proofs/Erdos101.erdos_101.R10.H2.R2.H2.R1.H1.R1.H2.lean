import OMAReductions.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H1_R1
open MvPolynomial
open scoped BigOperators

namespace Erdos101Interpolation

lemma finrank_restrictDegree_le (d : ℕ) :
    Module.finrank ℝ ↥(restrictDegree (Fin 2) ℝ d) ≤ (d + 1) ^ 2 := by
  classical
  let V := restrictDegree (Fin 2) ℝ d
  let exponent (a : Fin 2 → Fin (d + 1)) : Fin 2 →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun j => (a j).val) (fun j _ => Finset.mem_univ j)
  let coefficients : ↥V →ₗ[ℝ] ((Fin 2 → Fin (d + 1)) → ℝ) :=
    LinearMap.pi fun a => (MvPolynomial.lcoeff ℝ (exponent a)).comp V.subtype
  have hinj : Function.Injective coefficients := by
    intro P Q hPQ
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    by_cases hm : ∀ j, m j ≤ d
    · let a : Fin 2 → Fin (d + 1) := fun j => ⟨m j, Nat.lt_succ_of_le (hm j)⟩
      have ha : exponent a = m := by
        apply Finsupp.ext
        intro j
        simp only [exponent, Finsupp.onFinset_apply, a]
      have h := congrFun hPQ a
      change coeff (exponent a) (P : MvPolynomial (Fin 2) ℝ) =
        coeff (exponent a) (Q : MvPolynomial (Fin 2) ℝ) at h
      simpa only [ha] using h
    · have hzero (F : ↥V) : coeff m (F : MvPolynomial (Fin 2) ℝ) = 0 := by
        by_contra h
        exact hm ((mem_restrictDegree (Fin 2) (F : MvPolynomial (Fin 2) ℝ) d).mp
          F.property m (MvPolynomial.mem_support_iff.mpr h))
      exact (hzero P).trans (hzero Q).symm
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]
    using LinearMap.finrank_le_finrank_of_injective hinj

set_option maxHeartbeats 1000000 in
lemma exists_redundant (d : ℕ)
    (T : Fin ((d + 1) ^ 2 + 1) → Finset (Fin 2 → ℝ)) :
    ∃ i, ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
      (∀ j, j ≠ i → ∀ p ∈ T j, eval p F = 0) →
      ∀ p ∈ T i, eval p F = 0 := by
  classical
  by_contra h
  have hw : ∀ i : Fin ((d + 1) ^ 2 + 1),
      ∃ (F : MvPolynomial (Fin 2) ℝ) (p : Fin 2 → ℝ),
        F.totalDegree ≤ d ∧ p ∈ T i ∧ eval p F ≠ 0 ∧
          ∀ j, j ≠ i → ∀ q ∈ T j, eval q F = 0 := by
    intro i
    by_contra hi
    apply h
    refine ⟨i, ?_⟩
    intro F hF hrest p hp
    by_contra hval
    exact hi ⟨F, p, hF, hp, hval, hrest⟩
  choose F p hF hp hne hrest using hw
  let V := restrictDegree (Fin 2) ℝ d
  let v : Fin ((d + 1) ^ 2 + 1) → ↥V := fun i =>
    ⟨F i, restrictTotalDegree_le_restrictDegree (Fin 2) ℝ d
      ((mem_restrictTotalDegree (Fin 2) d (F i)).mpr (hF i))⟩
  have hli : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let e : ↥V →ₗ[ℝ] ℝ := (MvPolynomial.aeval (p i)).toLinearMap.comp V.subtype
    have he (j : Fin ((d + 1) ^ 2 + 1)) : e (v j) = eval (p i) (F j) := by
      change MvPolynomial.aeval (p i) (F j) = eval (p i) (F j)
      rw [MvPolynomial.aeval_eq_eval]
    have hs := congrArg (fun z : ↥V => e z) hc
    change e (∑ j, c j • v j) = e 0 at hs
    simp only [map_sum, LinearMap.map_smul, map_zero, he, smul_eq_mul] at hs
    have hsum : (∑ j, c j * eval (p i) (F j)) = c i * eval (p i) (F i) := by
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
      intro j _ hji
      rw [hrest j i hji.symm (p i) (hp i), mul_zero]
    rw [hsum] at hs
    exact (mul_eq_zero.mp hs).resolve_right (hne i)
  have hc := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hc
  exact (Nat.not_succ_le_self ((d + 1) ^ 2)) (hc.trans (finrank_restrictDegree_le d))

end Erdos101Interpolation

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H1_R1.H2 := by
  classical
  unfold H2
  intro d α hα
  let n : ℕ := (d + 1) ^ 2
  have ht : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  let β : ℝ := (α / 2) / ((n + 1 : ℕ) : ℝ)
  have hβ : 0 < β := div_pos (div_pos hα (by norm_num)) ht
  refine ⟨β, hβ, ?_⟩
  intro L S
  dsimp only
  intro hL hsample
  let vanishes (F : MvPolynomial (Fin 2) ℝ) (l : Fin 3 → ℝ) : Prop :=
    ∀ p ∈ S l, eval p F = 0
  let Good : Finset (Fin (n + 1) → ↥L) :=
    Finset.univ.filter fun f =>
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ j, vanishes F (f j).val
  have hlower : α * (L.card : ℝ) ^ (n + 1) ≤ (Good.card : ℝ) := by
    simpa only [Good, vanishes, n] using hsample
  have hgood (f : Fin (n + 1) → ↥L) :
      f ∈ Good ↔ ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ j, vanishes F (f j).val := by
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
  let redundant (f : Fin (n + 1) → ↥L) (i : Fin (n + 1)) : Prop :=
    ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
      (∀ j, j ≠ i → vanishes F (f j).val) → vanishes F (f i).val
  let fiber (k : Fin (n + 1) × (Fin n → ↥L)) : Finset (Fin (n + 1) → ↥L) :=
    Good.filter fun f => k.1.removeNth f = k.2 ∧ redundant f k.1
  have hmem (k : Fin (n + 1) × (Fin n → ↥L)) (f : Fin (n + 1) → ↥L) :
      f ∈ fiber k ↔ f ∈ Good ∧ k.1.removeNth f = k.2 ∧ redundant f k.1 := by
    simp only [fiber, Finset.mem_filter]
  have hcover : Good ⊆ Finset.univ.biUnion fiber := by
    intro f hf
    obtain ⟨i, hi⟩ := Erdos101Interpolation.exists_redundant d (fun j => S (f j).val)
    exact Finset.mem_biUnion.mpr
      ⟨(i, i.removeNth f), Finset.mem_univ _, (hmem (i, i.removeNth f) f).mpr ⟨hf, rfl, hi⟩⟩
  by_contra hnone
  have hfiber (k : Fin (n + 1) × (Fin n → ↥L)) :
      ((fiber k).card : ℝ) ≤ β * (L.card : ℝ) := by
    by_cases hk : (fiber k).Nonempty
    · obtain ⟨f, hf⟩ := hk
      obtain ⟨hfg, hforget, _⟩ := (hmem k f).mp hf
      obtain ⟨F, hF0, hFd, hFall⟩ := (hgood f).mp hfg
      have hinj : (fiber k).card ≤ (L.filter (vanishes F)).card := by
        apply Finset.card_le_card_of_injOn (fun g : Fin (n + 1) → ↥L => (g k.1).val)
        · intro g hg
          change g ∈ fiber k at hg
          obtain ⟨_, hgforget, hgred⟩ := (hmem k g).mp hg
          change (g k.1).val ∈ L.filter (vanishes F)
          refine Finset.mem_filter.mpr ⟨(g k.1).property, hgred F hFd ?_⟩
          intro j hj
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj
          have heq : g (k.1.succAbove r) = f (k.1.succAbove r) :=
            congrFun (hgforget.trans hforget.symm) r
          rw [← hr, heq]
          exact hFall (k.1.succAbove r)
        · intro g hg g' hg' hval
          change g ∈ fiber k at hg
          change g' ∈ fiber k at hg'
          have hpivot : g k.1 = g' k.1 := Subtype.ext hval
          have htail : k.1.removeNth g = k.1.removeNth g' :=
            ((hmem k g).mp hg).2.1.trans ((hmem k g').mp hg').2.1.symm
          calc
            g = k.1.insertNth (g k.1) (k.1.removeNth g) :=
              (Fin.insertNth_self_removeNth k.1 g).symm
            _ = k.1.insertNth (g' k.1) (k.1.removeNth g') := by rw [hpivot, htail]
            _ = g' := Fin.insertNth_self_removeNth k.1 g'
      have hlt : ((L.filter (vanishes F)).card : ℝ) < β * (L.card : ℝ) := by
        apply lt_of_not_ge
        intro hmany
        apply hnone
        refine ⟨F, hF0, hFd, ?_⟩
        simpa only [vanishes] using hmany
      exact (Nat.cast_le.mpr hinj).trans hlt.le
    · have hz : (fiber k).card = 0 := by
        by_contra h
        exact hk (Finset.card_pos.mp (Nat.pos_of_ne_zero h))
      rw [hz, Nat.cast_zero]
      exact mul_nonneg hβ.le (Nat.cast_nonneg _)
  have hcount : Good.card ≤ ∑ k, (fiber k).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hscale : ((n + 1 : ℕ) : ℝ) * β = α / 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ (α / 2) (ne_of_gt ht)
  have hupper : (Good.card : ℝ) ≤ (α / 2) * (L.card : ℝ) ^ (n + 1) := calc
    (Good.card : ℝ) ≤ ∑ k, ((fiber k).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hcount
    _ ≤ ∑ _k : Fin (n + 1) × (Fin n → ↥L), β * (L.card : ℝ) :=
      Finset.sum_le_sum fun k _ => hfiber k
    _ = ((n + 1 : ℕ) : ℝ) * (L.card : ℝ) ^ n * (β * (L.card : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, Nat.cast_pow]
    _ = (((n + 1 : ℕ) : ℝ) * β) * (L.card : ℝ) ^ (n + 1) := by
      rw [pow_succ (L.card : ℝ) n]
      ring
    _ = (α / 2) * (L.card : ℝ) ^ (n + 1) := by rw [hscale]
  have hLpos : (0 : ℝ) < L.card := by
    exact_mod_cast (Finset.card_pos.mpr hL)
  have hhalf : α / 2 < α := by linarith
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hhalf (pow_pos hLpos _))) (hlower.trans hupper)
