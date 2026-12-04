import OMAStatements.S_mo_471764

open OMA.S_mo_471764

namespace OMA.Mo471764Proof

variable {R : Type} [Ring R]

lemma nonzero_mem {D : Submodule Rᵐᵒᵖ R} (hD : D ≠ ⊥) :
    ∃ x ∈ D, x ≠ (0 : R) := by
  by_contra! h
  apply hD
  apply le_antisymm ?_ bot_le
  intro x hx
  simpa using h x hx

lemma ne_bot_of_mem {D : Submodule Rᵐᵒᵖ R} {x : R} (hx : x ∈ D) (hx0 : x ≠ 0) :
    D ≠ ⊥ := by
  intro hD
  rw [hD] at hx
  exact hx0 (by simpa using hx)

lemma noExtension {S : Type} (hdim : HasFiniteRightUniformDim R)
    (D : S → Submodule Rᵐᵒᵖ R) (s₀ : S)
    (step : ∀ s : S, ∃ J : Submodule Rᵐᵒᵖ R, ∃ t : S,
      J ≠ ⊥ ∧ J ⊓ D s = ⊥ ∧ D s ⊔ J ≤ D t) : False := by
  classical
  choose J next hJ hd hle using step
  let s : ℕ → S := fun n => Nat.rec s₀ (fun _ x => next x) n
  have hs (n : ℕ) : D (s n) ⊔ J (s n) ≤ D (s (n + 1)) := hle (s n)
  have hprev (n k : ℕ) (hk : k < n) : J (s k) ≤ D (s n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with hkn | hk'
      · subst k
        exact le_trans le_sup_right (hs n)
      · exact le_trans (ih hk') (le_trans le_sup_left (hs n))
  apply hdim
  refine ⟨fun n => J (s n), fun n => hJ (s n), fun n => ?_⟩
  have hb : (⨆ (k : ℕ) (_ : k < n), J (s k)) ≤ D (s n) :=
    iSup_le fun k => iSup_le fun hk => hprev n k hk
  exact le_antisymm (le_trans (inf_le_inf le_rfl hb) (hd (s n)).le) bot_le

def Uniform (U : Submodule Rᵐᵒᵖ R) : Prop :=
  ∀ A B : Submodule Rᵐᵒᵖ R, A ≤ U → B ≤ U → A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥

lemma exists_uniform (hdim : HasFiniteRightUniformDim R)
    (I : Submodule Rᵐᵒᵖ R) (hI : I ≠ ⊥) :
    ∃ U : Submodule Rᵐᵒᵖ R, U ≤ I ∧ U ≠ ⊥ ∧ Uniform U := by
  classical
  by_contra h
  have split : ∀ X : Submodule Rᵐᵒᵖ R, X ≤ I → X ≠ ⊥ →
      ∃ A B : Submodule Rᵐᵒᵖ R, A ≤ X ∧ B ≤ X ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊓ B = ⊥ := by
    intro X hXI hX
    have hn : ¬ Uniform X := fun hu => h ⟨X, hXI, hX, hu⟩
    unfold Uniform at hn
    push Not at hn
    exact hn
  let S := {p : Submodule Rᵐᵒᵖ R × Submodule Rᵐᵒᵖ R //
    p.1 ≤ I ∧ p.1 ≠ ⊥ ∧ p.1 ⊓ p.2 = ⊥}
  refine noExtension hdim (fun s : S => s.1.2) ⟨(I, ⊥), le_rfl, hI, by simp⟩ ?_
  rintro ⟨⟨X, D⟩, hXI, hX, hXD⟩
  obtain ⟨A, B, hAX, hBX, hA, hB, hAB⟩ := split X hXI hX
  have hBD : B ⊓ D = ⊥ :=
    le_antisymm (le_trans (inf_le_inf hBX le_rfl) hXD.le) bot_le
  have hAD : A ⊓ (D ⊔ B) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro w hw
    obtain ⟨d, hd, b, hb, he⟩ := Submodule.mem_sup.mp hw.2
    have hdX : d ∈ X := by
      have hm := X.sub_mem (hAX hw.1) (hBX hb)
      rwa [← he, add_sub_cancel_right] at hm
    have hd0 : d = 0 := by
      have hm : d ∈ X ⊓ D := ⟨hdX, hd⟩
      rw [hXD] at hm
      simpa using hm
    rw [hd0, zero_add] at he
    subst w
    have hm : b ∈ A ⊓ B := ⟨hw.1, hb⟩
    rwa [hAB] at hm
  exact ⟨B, ⟨(A, D ⊔ B), le_trans hAX hXI, hA, hAD⟩, hB, hBD, le_rfl⟩

def leftMul (u : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun := fun t => u * t
  map_add' := mul_add u
  map_smul' := by
    intro c t
    change u * (t * c.unop) = (u * t) * c.unop
    rw [mul_assoc]

lemma uniform_mul (hns : IsRightNonsingular R)
    {U : Submodule Rᵐᵒᵖ R} (hU : Uniform U) (b z : R)
    (hz : z ∈ U) (hbz : b * z ≠ 0) :
    ∀ a ∈ U, b * a = 0 → a = 0 := by
  intro a ha hba
  by_contra ha0
  let K := U ⊓ rAnn b
  have hK : K ≠ ⊥ := ne_bot_of_mem (show a ∈ K from ⟨ha, hba⟩) ha0
  apply hbz
  apply hns
  intro J hJ
  let M := J.map (leftMul z)
  have hMU : M ≤ U := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hx
    exact U.smul_mem (MulOpposite.op t) hz
  by_cases hM : M = ⊥
  · obtain ⟨t, ht, ht0⟩ := nonzero_mem hJ
    have hm : z * t ∈ M := Submodule.mem_map.mpr ⟨t, ht, rfl⟩
    rw [hM] at hm
    have hzt : z * t = 0 := by simpa using hm
    apply ne_bot_of_mem ?_ ht0
    exact ⟨show (b * z) * t = 0 by rw [mul_assoc, hzt, mul_zero], ht⟩
  · have hKM : K ⊓ M ≠ ⊥ := hU K M inf_le_left hMU hK hM
    obtain ⟨x, ⟨hxK, hxM⟩, hx0⟩ := nonzero_mem hKM
    obtain ⟨t, ht, he⟩ := Submodule.mem_map.mp hxM
    change z * t = x at he
    have ht0 : t ≠ 0 := by
      intro ht0
      apply hx0
      rw [← he, ht0, mul_zero]
    have hbx : b * x = 0 := hxK.2
    apply ne_bot_of_mem ?_ ht0
    exact ⟨show (b * z) * t = 0 by rw [mul_assoc, he, hbx], ht⟩

lemma exists_uniform_mul (hsp : IsSemiprime R) (hns : IsRightNonsingular R)
    (hdim : HasFiniteRightUniformDim R) (K : Submodule Rᵐᵒᵖ R) (hK : K ≠ ⊥) :
    ∃ U : Submodule Rᵐᵒᵖ R, ∃ b ∈ U,
      U ≤ K ∧ U ≠ ⊥ ∧ ∀ a ∈ U, b * a = 0 → a = 0 := by
  classical
  obtain ⟨U, hUK, hU, hUnif⟩ := exists_uniform hdim K hK
  obtain ⟨z, hz, hz0⟩ := nonzero_mem hU
  have hr : ∃ r : R, z * r * z ≠ 0 := by
    by_contra! h
    exact hz0 (hsp z h)
  obtain ⟨r, hr⟩ := hr
  exact ⟨U, z * r, U.smul_mem (MulOpposite.op r) hz, hUK, hU, uniform_mul hns hUnif _ _ hz hr⟩

end OMA.Mo471764Proof

open OMA.Mo471764Proof

theorem OMA.solution : type_of% @OMA.S_mo_471764.main := by
  intro R inst hsp hns hdim I _
  classical
  by_contra h
  let S := {p : Submodule Rᵐᵒᵖ R × R //
    p.1 ≤ I ∧ p.2 ∈ p.1 ∧ ∀ a ∈ p.1, p.2 * a = 0 → a = 0}
  refine noExtension hdim (fun s : S => s.1.1)
    ⟨(⊥, 0), bot_le, Submodule.zero_mem _, fun _ ha _ => by simpa using ha⟩ ?_
  rintro ⟨⟨D, y⟩, hDI, hyD, hyinj⟩
  let K := I ⊓ rAnn y
  have hK : K ≠ ⊥ := fun hK => h ⟨y, hDI hyD, hK⟩
  obtain ⟨U, b, hb, hUK, hU, hbinj⟩ := exists_uniform_mul hsp hns hdim K hK
  have hUD : U ⊓ D = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro w hw
    simpa using hyinj w hw.2 ((hUK hw.1).2)
  have hsum : ∀ w ∈ D ⊔ U, (y + b) * w = 0 → w = 0 := by
    intro w hw hw0
    obtain ⟨d, hd, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    have hyu : y * u = 0 := (hUK hu).2
    have hprod : y * d + b * (d + u) = 0 := by
      rw [add_mul, mul_add y, hyu, add_zero] at hw0
      exact hw0
    have he : y * d = -(b * (d + u)) := by
      calc
        y * d = y * d + b * (d + u) - b * (d + u) := by abel
        _ = -(b * (d + u)) := by rw [hprod, zero_sub]
    have hydU : y * d ∈ U := by
      rw [he]
      exact U.neg_mem (U.smul_mem (MulOpposite.op (d + u)) hb)
    have hyd0 : y * d = 0 := by
      have hm : y * d ∈ U ⊓ D := ⟨hydU, D.smul_mem (MulOpposite.op d) hyD⟩
      rw [hUD] at hm
      simpa using hm
    have hd0 := hyinj d hd hyd0
    have hbu : b * u = 0 := by simpa [hd0] using hprod
    simpa [hd0] using hbinj u hu hbu
  have hyb : y + b ∈ D ⊔ U := Submodule.mem_sup.mpr ⟨y, hyD, b, hb, rfl⟩
  exact ⟨U, ⟨(D ⊔ U, y + b), sup_le hDI (le_trans hUK inf_le_left), hyb, hsum⟩,
    hU, hUD, le_rfl⟩
