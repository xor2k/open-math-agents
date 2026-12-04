import OMAStatements.S_mo_154761
open OMA.S_mo_154761
open Matrix Polynomial

namespace Mo154761

abbrev F := ZMod 2
abbrev M := Matrix (Fin 2) (Fin 2) F
abbrev V := Fin 2 → F

def a : M := !![0, 1; -1, -1]

lemma a_cube : a ^ 3 = 1 := by decide

def A : GL (Fin 2) F :=
  Units.mkOfMulEqOne a (a ^ 2) (by rw [← pow_succ']; exact a_cube)

lemma A_cube : A ^ 3 = 1 := by
  apply Units.ext
  exact a_cube

lemma group_mem (g : GL (Fin 2) F) (hg : g ∈ Subgroup.zpowers A) :
    g = 1 ∨ g = A ∨ g = A ^ 2 := by
  obtain ⟨k, rfl⟩ := hg
  change A ^ k = 1 ∨ A ^ k = A ∨ A ^ k = A ^ 2
  have h3 : A ^ (3 : ℤ) = 1 := by exact A_cube
  have hh : A ^ k = A ^ (k % 3) := by
    calc
      A ^ k = A ^ (k % 3 + 3 * (k / 3)) := by
        exact congrArg (fun t : ℤ => A ^ t) (by omega)
      _ = A ^ (k % 3) := by rw [_root_.zpow_add, _root_.zpow_mul, h3, _root_.one_zpow, mul_one]
  rw [hh]
  have h0 := Int.emod_nonneg k (by decide : (3 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h | h | h
  · left
    rw [h, zpow_zero]
  · right
    left
    rw [h, zpow_one]
  · right
    right
    rw [h]
    rfl

lemma group_char : ¬ ringChar F ∣ Nat.card (Subgroup.zpowers A) := by
  have h : Nat.card (Subgroup.zpowers A) ∣ 3 := by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one A_cube
  rw [ZMod.ringChar_zmod_n]
  exact fun hd => (by decide : ¬ 2 ∣ 3) (hd.trans h)

lemma vectors (v : V) :
    v = 0 ∨ v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
  have h : ∀ w : V, w = 0 ∨ w = ![1, 0] ∨ w = ![0, 1] ∨ w = ![1, 1] := by decide
  exact h v

lemma irreducible : IsIrreducible (Subgroup.zpowers A) := by
  refine ⟨by decide, ?_⟩
  intro W hW
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  have hne : ∃ v : V, v ∈ W ∧ v ≠ 0 := by
    by_contra! h
    apply hw
    apply bot_unique
    intro w hw
    simpa using h w hw
  obtain ⟨v, hv, hv0⟩ := hne
  let e : V := ![1, 0]
  let f : V := ![0, 1]
  let u : V := ![1, 1]
  have hA (w : V) (hw : w ∈ W) : a *ᵥ w ∈ W :=
    hW A (Subgroup.mem_zpowers A) w hw
  have he : a *ᵥ e = f := by decide
  have hf : a *ᵥ f = u := by decide
  have hu : a *ᵥ u = e := by decide
  have em : e ∈ W := by
    rcases vectors v with h | h | h | h
    · exact (hv0 h).elim
    · simpa [h, e] using hv
    · have hfm : f ∈ W := by simpa [h, f] using hv
      exact hu ▸ hA u (hf ▸ hA f hfm)
    · have hum : u ∈ W := by simpa [h, u] using hv
      exact hu ▸ hA u hum
  have fm : f ∈ W := he ▸ hA e em
  have um : u ∈ W := hf ▸ hA f fm
  apply top_unique
  intro w _
  rcases vectors w with h | h | h | h
  · exact h.symm ▸ W.zero_mem
  · exact h.symm ▸ em
  · exact h.symm ▸ fm
  · exact h.symm ▸ um

lemma exists_eigen : ∃ r : AlgebraicClosure F, r ^ 2 + r + 1 = 0 := by
  let K := AlgebraicClosure F
  let p : K[X] := X ^ 2 + X + 1
  have hd : p.degree = 2 := by
    dsimp [p]
    compute_degree <;> norm_num
  have h : p.degree ≠ 0 := by
    rw [hd]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p h
  exact ⟨r, by simpa [p, IsRoot] using hr⟩

lemma not_absolute : ¬ IsAbsIrreducible (Subgroup.zpowers A) := by
  intro h
  obtain ⟨r, hr⟩ := exists_eigen
  let K := AlgebraicClosure F
  let e : Fin 2 → K := ![1, r]
  let W : Submodule K (Fin 2 → K) := Submodule.span K {e}
  let aK : Matrix (Fin 2) (Fin 2) K := a.map (algebraMap F K)
  have htwo : (2 : K) = 0 := by
    have hz : (2 : F) = 0 := by decide
    calc
      (2 : K) = algebraMap F K (2 : F) := (map_natCast (algebraMap F K) 2).symm
      _ = 0 := by rw [hz, map_zero]
  have he : aK *ᵥ e = r • e := by
    ext i
    fin_cases i
    · simp [aK, a, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [aK, a, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hr + (1 + r) * htwo
  have ha (v : Fin 2 → K) (hv : v ∈ W) : aK *ᵥ v ∈ W := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [Matrix.mulVec_smul, he]
    exact W.smul_mem c (W.smul_mem r (Submodule.subset_span (by simp)))
  have hinv (g : GL (Fin 2) F) (hg : g ∈ Subgroup.zpowers A)
      (v : Fin 2 → K) (hv : v ∈ W) :
      ((g : M).map (algebraMap F K)) *ᵥ v ∈ W := by
    rcases group_mem g hg with rfl | rfl | rfl
    · simpa using hv
    · exact ha v hv
    · change ((a ^ 2).map (algebraMap F K)) *ᵥ v ∈ W
      rw [pow_two, Matrix.map_mul, ← Matrix.mulVec_mulVec]
      exact ha _ (ha v hv)
  rcases h.2 K W hinv with hb | ht
  · have hm : e ∈ W := Submodule.subset_span (by simp)
    rw [hb, Submodule.mem_bot] at hm
    have hc := congrFun hm 0
    simp [e] at hc
  · let f : Fin 2 → K := ![0, 1]
    have hm : f ∈ W := ht ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    have cz : c = 0 := by simpa [e, f] using hc0
    simp [e, f, cz] at hc1

end Mo154761

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154761.main) := by
  intro h
  exact Mo154761.not_absolute
    (h Mo154761.F 2 (Subgroup.zpowers Mo154761.A) Mo154761.group_char Mo154761.irreducible)
