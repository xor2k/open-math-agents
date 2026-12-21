import OMAStatements.S_mo_395050
import Mathlib
open OMA.S_mo_395050

namespace OMA_Helpers

variable {V A I K : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A] [Group K]

open Finset

lemma uniqueExp {T : Module.End ℂ V} {v u w : V} (h : ExpAt T v u)
    (h' : ExpAt T v w) : u = w := by
  obtain ⟨c,m,hc,dc,zc,rfl⟩ := h
  obtain ⟨d,n,hd,dd,zd,rfl⟩ := h'
  have e : c = d := by
    funext j
    induction j with
    | zero => exact hc.trans hd.symm
    | succ j ih =>
      apply smul_right_injective V (show (j : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero j)
      dsimp only
      rw [← dc, ← dd, ih]
  subst d
  rcases le_total m n with h | h
  · exact sum_subset (range_mono h) fun j _ hj => zc j (by simpa using hj)
  · exact (sum_subset (range_mono h) fun j _ hj => zd j (by simpa using hj)).symm

lemma stable (T : Module.End ℂ V) (W : Submodule ℂ V) (v : V)
    (h : ∀ t : ℂ, ∃ w ∈ W, ExpAt (t • T) v w) : T v ∈ W := by
  obtain ⟨w,_,hw⟩ := h 1
  rw [one_smul] at hw
  obtain ⟨c,N,hc,dc,zc,_⟩ := hw
  have E : T v = c 1 := by simpa [hc] using dc 0
  rw [E, ← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  let l := f.comp W.mkQ
  let p := ∑ n ∈ range N, Polynomial.monomial n (l (c n))
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    obtain ⟨u,hu,eu⟩ := h t
    have e : ExpAt (t • T) v (∑ n ∈ range N, t^n • c n) := by
      refine ⟨fun n => t^n • c n,N,by simp [hc],?_,fun n hn => by simp [zc n hn],rfl⟩
      intro n
      simp only [LinearMap.smul_apply, map_smul, dc, pow_succ, smul_smul]
      ring_nf
    rw [uniqueExp eu e] at hu
    have H : l (∑ n ∈ range N, t^n • c n) = 0 := by
      simp only [l, LinearMap.comp_apply, Submodule.mkQ_apply, map_zero,
        (Submodule.Quotient.mk_eq_zero W).mpr hu]
    simpa [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using H
  change l (c 1) = 0
  by_cases hn : 1 < N
  · simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn] using
      congrArg (fun q : Polynomial ℂ => q.coeff 1) hp
  · simp [zc 1 (by omega)]

lemma productExp (T : Module.End ℂ V) (S : Module.End ℂ A)
    (L : A →ₗ[ℂ] Module.End ℂ V)
    (der : ∀ a v, T (L a v) = L (S a) v + L a (T v))
    {a b : A} {v w : V} (ha : ExpAt S a b) (hv : ExpAt T v w) :
    ExpAt T (L a v) (L b w) := by
  obtain ⟨c,m,hc,dc,zc,rfl⟩ := ha
  obtain ⟨d,n,hd,dd,zd,rfl⟩ := hv
  let F := fun p : ℕ × ℕ => L (c p.1) (d p.2)
  let B := range m ×ˢ range n
  have hz (p : ℕ × ℕ) (h : p ∉ B) : F p = 0 := by
    by_cases e : m ≤ p.1
    · simp [F, zc _ e]
    · have r : n ≤ p.2 := by simp [B] at h; exact h (by omega)
      simp [F, zd _ r]
  refine ⟨fun k => ∑ p ∈ antidiagonal k, F p, m+n, by simp [F,hc,hd], ?_, ?_, ?_⟩
  · intro k
    rw [map_sum, smul_sum]
    trans ∑ p ∈ antidiagonal (k+1), ((p.1 : ℂ) • F p + (p.2 : ℂ) • F p)
    · rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ' (f := fun p => (p.2 : ℂ) • F p)]
      simp only [Nat.cast_zero, zero_smul, zero_add, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      simp [F, der, dc, dd]
    · apply sum_congr rfl
      intro p hp
      rw [← add_smul, ← Nat.cast_add, mem_antidiagonal.mp hp, Nat.cast_add, Nat.cast_one]
  · intro k hk
    apply sum_eq_zero
    intro p hp
    apply hz
    simp [B]
    have := mem_antidiagonal.mp hp
    omega
  · rw [map_sum L, LinearMap.sum_apply]
    simp only [map_sum]
    change _ = ∑ i ∈ range m, ∑ j ∈ range n, F (i,j)
    rw [← sum_product']
    have hm : ∀ p ∈ B, p.1 + p.2 ∈ range (m+n) := by
      simp only [B, mem_product, mem_range]
      intro p hp
      omega
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) hm F]
    apply sum_congr rfl
    intro k _
    symm
    apply sum_subset
    · exact fun p hp => mem_antidiagonal.mpr (mem_filter.mp hp).2
    · intro p hp hn
      exact hz p fun h => hn (mem_filter.mpr ⟨h,mem_antidiagonal.mp hp⟩)

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_395050.main := by
  intro V A I K _ _ _ _ _ O g x br Ad L diag D ad gen span scale adj lie localInt
  constructor
  · intro cover
    choose W hW hv hw using cover
    choose r reg exp using localInt
    let F (k : K) (v : V) : V :=
      (r (W v v) (hW v v) k ⟨v,hv v v⟩).val
    have agree (k : K) (v : V) (U : Submodule ℂ V) (h : Piece diag U) (u : v ∈ U) :
        F k v = (r U h k ⟨v,u⟩).val := by
      induction k using gen
      · simp [F]
      · intro i k ih
        dsimp [F] at ih ⊢
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        apply uniqueExp (exp _ (hW v v) i _)
        rw [ih]
        exact exp U h i _
    let R : K →* Module.End ℂ V :=
      { toFun := fun k =>
          { toFun := F k
            map_add' := by
              intro v w
              let a : W v w := ⟨v,hv v w⟩
              let b : W v w := ⟨w,hw v w⟩
              rw [agree k (v+w) _ (hW v w) (a+b).property, agree k v _ (hW v w) a.property,
                agree k w _ (hW v w) b.property]
              exact congrArg Subtype.val (map_add (r _ (hW v w) k) a b)
            map_smul' := by
              intro t v
              let a : W v v := ⟨v,hv v v⟩
              rw [agree k (t • v) _ (hW v v) (t • a).property]
              exact congrArg Subtype.val (map_smul (r _ (hW v v) k) t a) }
        map_one' := by
          ext v
          change F 1 v = v
          simp [F]
        map_mul' := by
          intro k j
          ext v
          change F (k*j) v = F k (F j v)
          rw [agree k _ _ (hW v v) (r _ (hW v v) j ⟨v,hv v v⟩).property]
          simp [F] }
    have er (i : I) (v : V) : ExpAt (D i) v (R (g i) v) :=
      exp _ (hW v v) i ⟨v,hv v v⟩
    refine ⟨R, ⟨⟨?_,er,?_⟩,?_⟩,?_⟩
    · intro v l
      exact reg _ (hW v v) ⟨v,hv v v⟩ (l.comp (W v v).subtype)
    · intro v w
      refine ⟨W v w,(hW v w).1,hv v w,hw v w,?_⟩
      intro k u hu
      change F k u ∈ W v w
      rw [agree k _ _ (hW v w) hu]
      exact Subtype.property _
    · apply gen
      · simp
      · intro i k ih a v
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
          Module.End.mul_apply, ih]
        apply uniqueExp (er i _)
        refine productExp (D i) (ad i) L ?_ (adj i _) (er i _)
        intro b u
        exact (sub_eq_iff_eq_add.mp (lie (x i,x i) b u).symm)
    · intro S hs
      ext k v
      induction k using gen
      · simp
      · intro i k ih
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ih]
        exact uniqueExp (hs.1.2.1 i _) (er i _)
  · rintro ⟨R,⟨⟨_,er,fin⟩,_⟩,_⟩ v w
    obtain ⟨W,hW,hv,hw,inv⟩ := fin v w
    refine ⟨W,⟨hW,?_⟩,hv,hw⟩
    intro a u hu
    have ha : a ∈ Submodule.span ℂ (Set.range x) := by simp [span]
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      apply stable (D i)
      intro t
      obtain ⟨j,hj⟩ := scale i t
      refine ⟨_,inv (g j) u hu,?_⟩
      have e : D j = t • D i := by
        dsimp [D,diag]
        rw [hj, ← map_smul]
        rfl
      rw [← e]
      exact er j u
    | zero => change L 0 u ∈ W; simp
    | add a b _ _ h₁ h₂ =>
      change L ((a,a) + (b,b)) u ∈ W
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem h₁ h₂
    | smul t a _ h =>
      change L (t • (a,a)) u ∈ W
      rw [map_smul, LinearMap.smul_apply]
      exact W.smul_mem t h
