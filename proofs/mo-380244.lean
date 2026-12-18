import OMAStatements.S_mo_380244
import Mathlib

open OMA.S_mo_380244 Finset Filter Topology
namespace CSProof

variable {n : ℕ} (z : Fin n → ℚ)

lemma roots (g : Fin n × Fin n → ℚ) :
    ∏ p ∈ posRoots n, g p = ∏ i, ∏ j ∈ Ioi i, g (i,j) :=
  prod_finset_product _ univ Ioi (by simp [posRoots])

lemma det : weylDenom z = (Matrix.vandermonde (-z)).det := by
  rw [weylDenom, roots, Matrix.det_vandermonde]
  simp [sub_eq_add_neg, add_comm]

lemma perm (w : Equiv.Perm (Fin n)) :
    weylDenom (z ∘ w) = permSignQ w * weylDenom z := by
  rw [det, det]
  exact Matrix.det_permute w (Matrix.vandermonde (-z))

lemma spec (lam : Fin n → ℕ) (hz : ∀ i, z i ≠ 0) :
    macdonaldSum 0 lam z = schurVal lam z := by
  unfold macdonaldSum schurVal weylAlternant
  rw [sum_div]
  refine sum_congr rfl fun w _ => ?_
  have h (x y : ℚ) (hx : x ≠ 0) :
      (1 - 0 * (y / x)) / (1 - y / x) = x / (x - y) := by
    rw [← div_self hx, ← sub_div, zero_mul, sub_zero, div_self hx, one_div, inv_div]
  simp_rw [h _ _ (hz _), prod_div_distrib, pow_add, prod_mul_distrib]
  have e : (∏ p ∈ posRoots n, z (w p.1)) = ∏ i, z (w i) ^ rhoWeight n i := by
    rw [roots]
    simp [Fin.card_Ioi, rhoWeight]
  rw [e, ← mul_div_assoc]
  change _ / weylDenom (z ∘ w) = _
  rw [perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with s | s <;>
    simp [permSignQ, s, div_neg, neg_div]

lemma symm (lam : Fin n → ℕ) (w : Equiv.Perm (Fin n)) (t : ℚ) :
    macdonaldSum t lam (z ∘ w) = macdonaldSum t lam z := by
  unfold macdonaldSum
  exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ (fun _ => rfl)

lemma lim (lam : Fin n → ℕ) (ε : ℚ) (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q →
      |whittakerCS (1 / (q : ℚ)) lam z - schurVal lam z| < ε := by
  have hc : Continuous (fun t => |whittakerCS t lam z - schurVal lam z|) := by
    unfold whittakerCS csDeformedDenom
    fun_prop
  have ht := (hc.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℚ))
  have ev := ht.eventually (gt_mem_nhds (show |whittakerCS 0 lam z - schurVal lam z| < ε by
    simpa [whittakerCS, csDeformedDenom] using he))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  exact ⟨N+1, by omega, fun q hq => hN q (by omega)⟩

variable (a b c d : Fin n) (f : (Fin n → ℚ) → ℚ) (t : ℚ)

def T (t : ℚ) (a b : Fin n) (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ) :=
  ((z a - t * z b) * f (z ∘ Equiv.swap a b) - (1 - t) * z b * f z) / (z a - z b)

def P (a b : Fin n) (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ) :=
  (z a * f z - z b * f (z ∘ Equiv.swap a b)) / (z a - z b)

lemma twice : (z ∘ Equiv.swap a b) ∘ Equiv.swap a b = z := by
  ext i
  simp

lemma triple (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ((z ∘ Equiv.swap a b) ∘ Equiv.swap b c) ∘ Equiv.swap a b =
    ((z ∘ Equiv.swap b c) ∘ Equiv.swap a b) ∘ Equiv.swap b c := by
  funext i
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> grind

set_option maxHeartbeats 4000000 in
lemma braid (hz : Function.Injective z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    T t a b (T t b c (T t a b f)) z = T t b c (T t a b (T t b c f)) z ∧
    P a b (P b c (P a b f)) z = P b c (P a b (P b c f)) z := by
  have x := hz.ne ab
  have y := hz.ne ac
  have u := hz.ne bc
  constructor <;>
    simp only [T, P, twice, triple z a b c ab ac bc, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm,
      Equiv.swap_apply_of_ne_of_ne ab ac] <;>
    field_simp <;> ring

lemma far (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    T t a b (T t c d f) z = T t c d (T t a b f) z := by
  have e : (z ∘ Equiv.swap a b) ∘ Equiv.swap c d =
      (z ∘ Equiv.swap c d) ∘ Equiv.swap a b := by
    funext i
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> grind
  simp only [T, e, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne ac ad, Equiv.swap_apply_of_ne_of_ne bc bd,
    Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm,
    Equiv.swap_apply_of_ne_of_ne ad.symm bd.symm, div_eq_mul_inv]
  ring

lemma quad (h : z a ≠ z b) :
    T t a b (T t a b f) z = (1 - t) * T t a b f z + t * f z := by
  simp only [T, twice, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  field_simp
  ring

lemma deg (h : z a ≠ z b) :
    T 0 a b f z = P a b (fun w => f (w ∘ Equiv.swap a b)) z ∧
    P a b (P a b f) z = P a b f z := by
  constructor
  · simp [T, P, twice]
  · simp only [P, twice, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    field_simp
    ring

lemma fixed (h : z a ≠ z b) (hf : f (z ∘ Equiv.swap a b) = f z) :
    T t a b f z = f z ∧ P a b f z = f z := by
  simp only [T, P, hf]
  constructor <;> field_simp <;> ring

end CSProof

open CSProof

theorem OMA.solution : type_of% @OMA.S_mo_380244.main := by
  constructor
  · intro n lam z _ hz
    refine ⟨by simp [whittakerCS, csDeformedDenom], spec z lam hz, ?_, lim z lam⟩
    intro w
    refine ⟨?_, CSProof.symm z lam w⟩
    rw [← spec z lam hz, ← spec (z ∘ w) lam (fun i => hz (w i))]
    exact CSProof.symm z lam w 0
  · intro n t f z hz
    unfold demazureLusztig demazureOp adjSwap
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact quad z ⟨i, by omega⟩ ⟨i+1, hi⟩ f t (hz.ne (by simp only [ne_eq, Fin.mk.injEq]; omega))
    · intro i j hi hj hij
      exact far z ⟨i, by omega⟩ ⟨i+1, hi⟩ ⟨j, by omega⟩ ⟨j+1, hj⟩ f t
        (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)
    · intro i hi hj
      exact (braid z ⟨i, by omega⟩ ⟨i+1, hi⟩ ⟨i+2, hj⟩ f t hz
        (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)).1
    · intro i hi
      exact deg z ⟨i, by omega⟩ ⟨i+1, hi⟩ f (hz.ne (by simp only [ne_eq, Fin.mk.injEq]; omega))
    · intro i hi hj
      exact (braid z ⟨i, by omega⟩ ⟨i+1, hi⟩ ⟨i+2, hj⟩ f t hz
        (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)).2
    · intro hf i hi
      exact fixed z ⟨i, by omega⟩ ⟨i+1, hi⟩ f t (hz.ne (by simp only [ne_eq, Fin.mk.injEq]; omega)) (hf _ z)
