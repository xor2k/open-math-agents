import OMAStatements.S_mo_446921
import Mathlib

open OMA.S_mo_446921
namespace CechProof

variable {V : Type} [AddCommGroup V] {n m : ℕ}

lemma cancel (g : Fin (n+1) → Fin n → V)
    (h : ∀ i j : Fin n, i ≤ j → g i.castSucc j + g j.succ i = 0) :
    ∑ i, ∑ j, g i j = 0 := by
  let A (i : Fin (n+1)) (j : Fin n) := if i.val ≤ j.val then g i j else 0
  let B (i : Fin (n+1)) (j : Fin n) := if i.val ≤ j.val then 0 else g i j
  have e : g = fun i j => A i j + B i j := by
    funext i j
    by_cases h' : i.val ≤ j.val <;> simp [A, B, h']
  rw [e]
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => ∑ j, B i j)]
  have l : ∑ j, A (Fin.last n) j = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (by simp)
  have z : ∑ j, B 0 j = 0 :=
    Finset.sum_eq_zero fun j _ => if_pos (by simp)
  rw [l, z, add_zero, zero_add, Finset.sum_comm (f := fun (i : Fin n) j => B i.succ j),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i ≤ j
  · simpa [A, B, show i.val ≤ j.val from hij, show ¬ j.val + 1 ≤ i.val by omega] using h i j hij
  · simp [A, B, show ¬ i.val ≤ j.val from hij, show j.val + 1 ≤ i.val by omega]

lemma twice (p : ℕ) (c : (Fin (p+1) → Fin m) → V) :
    cechDiff (p+1) (cechDiff p c) = 0 := by
  funext f
  simp only [cechDiff, Finset.smul_sum, Pi.zero_apply]
  apply cancel
  intro i j hij
  have E : (fun t : Fin (p+1) => f (i.castSucc.succAbove (j.succAbove t))) =
      fun t => f (j.succ.succAbove (i.succAbove t)) := by
    funext t
    congr 1
    apply Fin.ext
    unfold Fin.succAbove
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  rw [E, smul_smul, smul_smul, Fin.val_castSucc, Fin.val_succ, pow_succ,
    ← add_smul]
  ring_nf
  simp

def pre (j : Fin m) (f : Fin n → Fin m) : Fin (n+1) → Fin m :=
  Fin.cons j f

lemma face (j : Fin m) (f : Fin (n+1) → Fin m) (i : Fin (n+1)) :
    (fun t => pre j f (i.succ.succAbove t)) =
      pre j (fun t => f (i.succAbove t)) := by
  funext t
  cases t using Fin.cases with
  | zero => simp [pre]
  | succ t =>
    have e : i.succ.succAbove t.succ = (i.succAbove t).succ := by
      apply Fin.ext
      unfold Fin.succAbove
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    rw [e]
    simp [pre]

variable {R : Type} [CommRing R] [Module R V] {d r : ℕ}
  {u : Fin r → Fin d → ℤ} {cones : Fin m → Finset (Fin r)}
  {F : Fin r → ℤ → Submodule R V} {χ : Fin d → ℤ}

lemma vanish (ρ : Fin r) (j : Fin m) (hj : ρ ∈ cones j)
    (h : F ρ (latticePair χ (u ρ)) = ⊥)
    (c : (Fin 1 → Fin m) → V) (hc : IsCechCochain u cones F χ c)
    (hz : cechDiff 0 c = 0) : c = 0 := by
  have H := Submodule.mem_finsetInf.mp (hc (fun _ => j)) ρ (by simp [coneInter, hj])
  rw [h, Submodule.mem_bot] at H
  funext f
  have E := congrFun hz (pre j f)
  have e : (fun t : Fin 1 => pre j f ((1 : Fin 2).succAbove t)) = fun _ => j := by
    funext t
    fin_cases t
    rfl
  have e0 : (fun t => pre j f ((0 : Fin 2).succAbove t)) = f := by
    funext t
    simp [Fin.succAbove, pre]
  unfold cechDiff at E
  rw [Fin.sum_univ_two, e, e0, H] at E
  simpa using E

lemma contract (j : Fin m)
    (h : ∀ ρ, ρ ∉ cones j → F ρ (latticePair χ (u ρ)) = ⊤)
    (p : ℕ) (c : (Fin (p+2) → Fin m) → V) (hc : IsCechCochain u cones F χ c)
    (hz : cechDiff (p+1) c = 0) :
    ∃ b, IsCechCochain u cones F χ b ∧ cechDiff p b = c := by
  refine ⟨fun f => c (pre j f), ?_, ?_⟩
  · intro f
    apply Submodule.mem_finsetInf.mpr
    intro ρ hρ
    by_cases hj : ρ ∈ cones j
    · apply Submodule.mem_finsetInf.mp (hc (pre j f)) ρ
      simp only [coneInter, Finset.mem_filter, Finset.mem_univ, true_and] at *
      intro i
      cases i using Fin.cases <;> simp [pre, hj, hρ]
    · rw [h ρ hj]
      trivial
  · funext f
    have E := congrFun hz (pre j f)
    have e : (fun t => pre j f ((0 : Fin (p+3)).succAbove t)) = f := by
      funext t
      simp [Fin.succAbove, pre]
    unfold cechDiff at E
    rw [Fin.sum_univ_succ] at E
    simp only [e, face, Fin.val_zero, pow_zero,
      one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, Pi.zero_apply] at E
    exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact E : c f - cechDiff p (fun g => c (pre j g)) f = 0)).symm

lemma incompatible (R : Type) [CommRing R] [Nontrivial R] :
    ¬ ∃ e₁ e₂ : Fin 2 → R, ∀ ρ ∈ p3Cones 3,
      witnessFiltration R ρ 0 = ⊥ ∨ witnessFiltration R ρ 0 = ⊤ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₁ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₂ := by
  rintro ⟨x, y, h⟩
  let A := witnessFiltration R 0 0
  let B := witnessFiltration R 1 0
  let C := witnessFiltration R 2 0
  let a : Fin 2 → R := fun i => if i.val = 0 then 1 else 0
  let b : Fin 2 → R := fun i => if i.val = 1 then 1 else 0
  let c : Fin 2 → R := fun _ => 1
  have ha : a ∈ A := ⟨1, (one_smul R a).symm⟩
  have hb : b ∈ B := ⟨1, (one_smul R b).symm⟩
  have hc : c ∈ C := ⟨1, (one_smul R c).symm⟩
  have ab : a ∉ B := by
    rintro ⟨t, ht⟩
    change a = t • b at ht
    simpa [a, b] using congrFun ht 0
  have bc : b ∉ C := by
    rintro ⟨t, ht⟩
    change b = t • c at ht
    have e := congrFun ht 0
    have f := congrFun ht 1
    simp [b, c] at e f
    exact zero_ne_one (e.trans f.symm)
  have ca : c ∉ A := by
    rintro ⟨t, ht⟩
    change c = t • a at ht
    simpa [a, c] using congrFun ht 1
  have pick (i : Fin 4) (hi : i ∈ p3Cones 3) (v w : Fin 2 → R)
      (hv : v ∈ witnessFiltration R i 0) (hw : w ∉ witnessFiltration R i 0)
      (hn : v ≠ 0) :
      witnessFiltration R i 0 = lineSubmodule x ∨ witnessFiltration R i 0 = lineSubmodule y := by
    rcases h i hi with e | e | e
    · rw [e, Submodule.mem_bot] at hv
      contradiction
    · rw [e] at hw
      exact False.elim (hw trivial)
    · exact e
  have u := pick 0 (by decide) a c ha ca (by intro e; simpa [a] using congrFun e 0)
  have v := pick 1 (by decide) b a hb ab (by intro e; simpa [b] using congrFun e 1)
  have w := pick 2 (by decide) c b hc bc (by intro e; simpa [c] using congrFun e 0)
  change A = _ ∨ A = _ at u
  change B = _ ∨ B = _ at v
  change C = _ ∨ C = _ at w
  grind

lemma rays (R : Type) [CommRing R] (χ : Fin 3 → ℤ) :
    (∃ i, witnessFiltration R i (latticePair χ (p3Rays i)) = ⊥) ∧
    (χ ≠ 0 → ∃ i, latticePair χ (p3Rays i) ≤ -1) := by
  have e0 : latticePair χ (p3Rays 0) = χ 0 := by
    unfold latticePair
    rw [Fin.sum_univ_three]
    change χ 0 * (1) + χ 1 * (0) + χ 2 * (0) = _
    ring
  have e1 : latticePair χ (p3Rays 1) = χ 1 := by
    unfold latticePair
    rw [Fin.sum_univ_three]
    change χ 0 * (0) + χ 1 * (1) + χ 2 * (0) = _
    ring
  have e2 : latticePair χ (p3Rays 2) = χ 2 := by
    unfold latticePair
    rw [Fin.sum_univ_three]
    change χ 0 * (0) + χ 1 * (0) + χ 2 * (1) = _
    ring
  have e3 : latticePair χ (p3Rays 3) = -χ 0 - χ 1 - χ 2 := by
    unfold latticePair
    rw [Fin.sum_univ_three]
    change χ 0 * (-1) + χ 1 * (-1) + χ 2 * (-1) = _
    ring
  constructor
  · by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [e0, e1, e2, e3] at h0 h1 h2 h3
    have aux (i : Fin 4) (x : ℤ) (hx : witnessFiltration R i x ≠ ⊥) :
        x ≤ 0 ∧ (i = 3 → x ≤ -1) := by
      fin_cases i <;> simp [witnessFiltration] at hx ⊢ <;> grind
    have := (aux _ _ h0).1
    have := (aux _ _ h1).1
    have := (aux _ _ h2).1
    have := (aux _ _ h3).2 rfl
    omega
  · intro hn
    by_contra! h
    apply hn
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [e0, e1, e2, e3] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp <;> omega

end CechProof

open CechProof

theorem OMA.solution : type_of% @OMA.S_mo_446921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R V _ _ _ d r m u cones F χ p c hc
    refine ⟨?_, twice p c⟩
    intro f
    apply Submodule.mem_finsetInf.mpr
    intro ρ hρ
    unfold cechDiff
    apply Submodule.sum_mem
    intro q _
    apply zsmul_mem
    apply Submodule.mem_finsetInf.mp (hc (fun t => f (q.succAbove t))) ρ
    simp only [coneInter, Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact fun t => hρ _
  · intro R V _ _ _ d r m u cones F b cover hb χ hex c hc hz
    obtain ⟨ρ, hρ⟩ := hex
    obtain ⟨j, hj⟩ := cover ρ
    exact vanish ρ j hj (hb ρ _ hρ) c hc hz
  · intro R V _ _ _ d r m u cones F a ha χ j h p c hc hz
    exact contract j (fun ρ hn => ha ρ _ (h ρ hn)) p c hc hz
  · intro d r hr u w a b hw hu
    have eq (χ : Fin d → ℤ) (i : Fin r) :
        (∑ j ∈ Finset.univ.erase i, w j * latticePair χ (u j)) +
          w i * latticePair χ (u i) = 0 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [latticePair, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      simp_rw [mul_left_comm (w _) (χ t)]
      rw [← Finset.mul_sum, hu, mul_zero]
    constructor
    · intro χ h i
      have H : (∑ j ∈ Finset.univ.erase i, w j * latticePair χ (u j)) ≤
          ∑ j ∈ Finset.univ.erase i, w j * b j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j).le
      have := eq χ i
      omega
    · intro χ h i
      have ne : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      have H : (∑ j ∈ Finset.univ.erase i, w j * a j) <
          ∑ j ∈ Finset.univ.erase i, w j * latticePair χ (u j) :=
        Finset.sum_lt_sum_of_nonempty ne fun j _ => mul_lt_mul_of_pos_left (h j) (hw j)
      have := eq χ i
      omega
  · intro R _ _
    refine ⟨incompatible R, ?_, ?_⟩
    · intro χ c hc hz
      obtain ⟨i, hi⟩ := (rays R χ).1
      have cover : ∀ i, ∃ j, i ∈ p3Cones j := by decide
      obtain ⟨j, hj⟩ := cover i
      exact vanish i j hj hi c hc hz
    · intro χ hn p c hc hz
      obtain ⟨i, hi⟩ := (rays R χ).2 hn
      refine contract i ?_ p c hc hz
      intro ρ hρ
      simp [p3Cones] at hρ
      subst ρ
      generalize latticePair χ (p3Rays i) = x at *
      fin_cases i <;> simp [witnessFiltration, hi]
