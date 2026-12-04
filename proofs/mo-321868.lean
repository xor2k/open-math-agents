import OMAStatements.S_mo_321868

open OMA.S_mo_321868
open scoped TensorProduct

namespace OMA.Mo321868

variable {k M N : Type} [CommRing k]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

def tensorSum (l : List (Module.Dual k M × Module.Dual k N)) :
    Module.Dual k M ⊗[k] Module.Dual k N :=
  (l.map fun p => p.1 ⊗ₜ[k] p.2).sum

lemma exists_tensorSum (x : Module.Dual k M ⊗[k] Module.Dual k N) :
    ∃ l, tensorSum l = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨[], rfl⟩
  | tmul f g => exact ⟨[(f, g)], by simp [tensorSum]⟩
  | add x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨l ++ m, by simp [tensorSum]⟩

def evalSum (u : M) (l : List (Module.Dual k M × Module.Dual k N)) :
    Module.Dual k N :=
  (l.map fun p => p.1 u • p.2).sum

lemma distrib_tensorSum (u : M) (v : N)
    (l : List (Module.Dual k M × Module.Dual k N)) :
    TensorProduct.dualDistrib k M N (tensorSum l) (u ⊗ₜ[k] v) = evalSum u l v := by
  induction l with
  | nil => simp [tensorSum, evalSum]
  | cons p l ih =>
    change TensorProduct.dualDistrib k M N (p.1 ⊗ₜ[k] p.2 + tensorSum l) (u ⊗ₜ[k] v) =
      (p.1 u • p.2 + evalSum u l) v
    simp [ih, smul_eq_mul]

lemma tensorSum_eliminate (f : Module.Dual k M) (u : M)
    (l : List (Module.Dual k M × Module.Dual k N)) :
    tensorSum (l.map fun p => (f u • p.1 - p.1 u • f, p.2)) =
      f u • tensorSum l - f ⊗ₜ[k] evalSum u l := by
  induction l with
  | nil => simp [tensorSum, evalSum]
  | cons p l ih =>
    change (f u • p.1 - p.1 u • f) ⊗ₜ[k] p.2 +
        tensorSum (l.map fun p => (f u • p.1 - p.1 u • f, p.2)) =
      f u • (p.1 ⊗ₜ[k] p.2 + tensorSum l) - f ⊗ₜ[k] (p.1 u • p.2 + evalSum u l)
    simp only [ih, TensorProduct.sub_tmul, TensorProduct.tmul_add, smul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel

lemma tensorSum_eq_zero [IsDomain k]
    [Module.IsTorsionFree k (Module.Dual k M ⊗[k] Module.Dual k N)]
    (l : List (Module.Dual k M × Module.Dual k N))
    (h : TensorProduct.dualDistrib k M N (tensorSum l) = 0) : tensorSum l = 0 := by
  generalize hn : l.length = n
  induction n generalizing l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp hn
    subst l
    rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons p l =>
      have hlen : l.length = n := by simpa using hn
      obtain ⟨f, g⟩ := p
      have hl : tensorSum ((f, g) :: l) = f ⊗ₜ[k] g + tensorSum l := rfl
      by_cases hf : f = 0
      · have htail : tensorSum ((f, g) :: l) = tensorSum l := by rw [hl, hf, TensorProduct.zero_tmul, zero_add]
        rw [htail] at h ⊢
        exact ih l h hlen
      · have hex : ∃ u : M, f u ≠ 0 := by
          by_contra! hzero
          exact hf (LinearMap.ext hzero)
        obtain ⟨u, hu⟩ := hex
        have he : f u • g + evalSum u l = 0 := by
          ext v
          have hv := LinearMap.congr_fun h (u ⊗ₜ[k] v)
          rw [distrib_tensorSum] at hv
          simpa [evalSum] using hv
        have he' : evalSum u l = -(f u • g) := eq_neg_of_add_eq_zero_right he
        let l' := l.map fun p => (f u • p.1 - p.1 u • f, p.2)
        have hs : tensorSum l' = f u • tensorSum ((f, g) :: l) := by
          dsimp only [l']
          simp only [tensorSum_eliminate, he', TensorProduct.tmul_neg,
            TensorProduct.tmul_smul, hl, smul_add]
          abel
        have h' : TensorProduct.dualDistrib k M N (tensorSum l') = 0 := by
          rw [hs, map_smul, h, smul_zero]
        have hz := ih l' h' (by simpa [l'] using hlen)
        rw [hs] at hz
        exact (smul_eq_zero.mp hz).resolve_left hu

end OMA.Mo321868

theorem OMA.solution : type_of% @OMA.S_mo_321868.main := by
  intro k _ _ M N _ _ _ _ _ x y h
  apply sub_eq_zero.mp
  obtain ⟨l, hl⟩ := OMA.Mo321868.exists_tensorSum (x - y)
  rw [← hl]
  apply OMA.Mo321868.tensorSum_eq_zero
  rw [hl, map_sub, h, sub_self]
