import OMAStatements.S_mo_309644

namespace OMA.P_mo_309644

open Set OMA.S_mo_309644

private theorem stage_mono {α : Type} (step : Set (Set α) → Set (Set α)) :
    Monotone (stage step) := by
  apply monotone_nat_of_le_succ
  intro j
  exact subset_union_left

private theorem stable_later {α : Type} {step : Set (Set α) → Set (Set α)}
    {i j : ℕ} (hij : i ≤ j) (hi : stage step (i + 1) = stage step i) :
    stage step (j + 1) = stage step j := by
  induction hij with
  | refl => exact hi
  | @step k _ ih =>
    rw [stage, ih]
    exact ih

private theorem outputs_iUnion_stages {α : Type} {n : ℕ}
    (f : (Fin n → Set α) → Set α) :
    outputs f (⋃ j, stage (outputs f) j) ⊆ ⋃ j, stage (outputs f) j := by
  classical
  rintro v ⟨z, hz, rfl⟩
  choose k hk using fun i => mem_iUnion.mp (hz i)
  let j := Finset.univ.sup k
  apply mem_iUnion.mpr
  refine ⟨j + 1, Or.inr ⟨z, ?_, rfl⟩⟩
  intro i
  exact stage_mono (outputs f) (Finset.le_sup (Finset.mem_univ i)) (hk i)

private theorem termination_iff (α : Type) (n : ℕ) (f : (Fin n → Set α) → Set α) :
    terminates (outputs f) ↔ Infinite α ∨
      stage (outputs f) (Nat.card α + 1) = stage (outputs f) (Nat.card α) := by
  constructor
  · rintro (⟨_, j, hj, heq⟩ | ⟨hinf, _⟩)
    · exact Or.inr (stable_later hj heq)
    · exact Or.inl hinf
  · intro h
    rcases finite_or_infinite α with hfin | hinf
    · exact Or.inl ⟨hfin, Nat.card α, le_rfl, h.resolve_left hfin.not_infinite⟩
    · exact Or.inr ⟨hinf, outputs_iUnion_stages f⟩

private theorem unary_outputs {α : Type} (r : Set α → Set α) (S : Set (Set α)) :
    outputs (fun z : Fin 1 → Set α => r (z 0)) S = r '' S := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, hz 0, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun _ => s, fun _ => hs, rfl⟩

/-- From the singleton seed the joint iteration adds `∅`, `{0, 1}`, `{0, 2}` and then `univ`,
alternating between the two unary rules. -/
private theorem joint_counterexample :
    ¬ ∀ (α : Type) (n m : ℕ) (f : (Fin n → Set α) → Set α)
      (g : (Fin m → Set α) → Set α),
      terminates (outputs f) → terminates (outputs g) → terminates (joint f g) := by
  classical
  intro hall
  let base : Set (Fin 3) := {0}
  let a : Set (Fin 3) := ∅
  let b : Set (Fin 3) := {0, 1}
  let c : Set (Fin 3) := {0, 2}
  let d : Set (Fin 3) := univ
  let F (s : Set (Fin 3)) := if s = b then c else a
  let G (s : Set (Fin 3)) := if s = a then b else if s = c then d else base
  let f (z : Fin 1 → Set (Fin 3)) := F (z 0)
  let g (z : Fin 1 → Set (Fin 3)) := G (z 0)
  let S₀ := seed (Fin 3)
  let S₁ := insert a S₀
  let S₂ := insert b S₁
  let S₃ := insert c S₂
  have hbase : base ∈ S₀ := ⟨0, rfl⟩
  have not_seed {s : Set (Fin 3)} {x y : Fin 3} (hxy : x ≠ y)
      (hx : x ∈ s) (hy : y ∈ s) : s ∉ S₀ := by
    rintro ⟨i, rfl⟩
    exact hxy ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)
  have ha : a ∉ S₀ := by
    rintro ⟨i, hi⟩
    have : i ∈ a := hi ▸ mem_singleton i
    exact this
  have hb : b ∉ S₀ := not_seed (x := 0) (y := 1) (by decide) (by simp [b]) (by simp [b])
  have hc : c ∉ S₀ := not_seed (x := 0) (y := 2) (by decide) (by simp [c]) (by simp [c])
  have hd : d ∉ S₀ := not_seed (x := 0) (y := 1) (by decide) (by simp [d]) (by simp [d])
  have hba : b ≠ a := ne_of_mem_of_not_mem' (show (0 : Fin 3) ∈ b by simp [b]) (by simp [a])
  have hca : c ≠ a := ne_of_mem_of_not_mem' (show (0 : Fin 3) ∈ c by simp [c]) (by simp [a])
  have hcb : c ≠ b := ne_of_mem_of_not_mem' (show (2 : Fin 3) ∈ c by simp [c]) (by simp [b])
  have hb₁ : b ∉ S₁ := by simp [S₁, hba, hb]
  have hc₁ : c ∉ S₁ := by simp [S₁, hca, hc]
  have hc₂ : c ∉ S₂ := by simp [S₂, hcb, hc₁]
  have f_mem {S : Set (Set (Fin 3))} (hS : base ∈ S) (v : Set (Fin 3)) :
      v ∈ outputs f S ↔ v = a ∨ (v = c ∧ b ∈ S) := by
    rw [show outputs f S = F '' S from unary_outputs F S]
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases h : s = b
      · exact Or.inr ⟨if_pos h, h ▸ hs⟩
      · exact Or.inl (if_neg h)
    · rintro (rfl | ⟨rfl, hbS⟩)
      · exact ⟨base, hS, if_neg (ne_of_mem_of_not_mem hbase hb)⟩
      · exact ⟨b, hbS, if_pos rfl⟩
  have g_mem {S : Set (Set (Fin 3))} (hS : base ∈ S) (v : Set (Fin 3)) :
      v ∈ outputs g S ↔ v = base ∨ (v = b ∧ a ∈ S) ∨ (v = d ∧ c ∈ S) := by
    rw [show outputs g S = G '' S from unary_outputs G S]
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases h : s = a
      · exact Or.inr (Or.inl ⟨if_pos h, h ▸ hs⟩)
      · by_cases h' : s = c
        · exact Or.inr (Or.inr ⟨by simp [G, h', hca], h' ▸ hs⟩)
        · exact Or.inl (by simp [G, h, h'])
    · rintro (rfl | ⟨rfl, haS⟩ | ⟨rfl, hcS⟩)
      · refine ⟨base, hS, ?_⟩
        simp [G, ne_of_mem_of_not_mem hbase ha, ne_of_mem_of_not_mem hbase hc]
      · exact ⟨a, haS, if_pos rfl⟩
      · exact ⟨c, hcS, by simp [G, hca]⟩
  have hf₁ : stage (outputs f) 1 = S₁ := by
    ext v
    change v ∈ S₀ ∪ outputs f S₀ ↔ v ∈ S₁
    simp only [mem_union, f_mem hbase, hb, and_false, or_false, S₁, mem_insert_iff]
    exact or_comm
  have hf : terminates (outputs f) := by
    refine Or.inl ⟨inferInstance, 1, by simp, ?_⟩
    rw [stage, hf₁, union_eq_left]
    intro v hv
    rcases (f_mem (mem_insert_of_mem a hbase) v).mp hv with hva | ⟨_, hbS⟩
    · exact mem_insert_iff.mpr (Or.inl hva)
    · exact (hb₁ hbS).elim
  have hg : terminates (outputs g) := by
    refine Or.inl ⟨inferInstance, 0, Nat.zero_le _, ?_⟩
    change S₀ ∪ outputs g S₀ = S₀
    rw [union_eq_left]
    intro v hv
    have hv' : v = base := by simpa [g_mem hbase, ha, hc] using hv
    exact hv' ▸ hbase
  have joint_step {S : Set (Set (Fin 3))} (hS : base ∈ S) (v : Set (Fin 3)) :
      v ∈ S ∪ joint f g S ↔ v ∈ S ∨ v = a ∨ (v = b ∧ a ∈ S) ∨
        (v = c ∧ b ∈ S) ∨ (v = d ∧ c ∈ S) := by
    simp only [joint, mem_union, f_mem hS, g_mem hS]
    have h : v = base → v ∈ S := fun heq => heq.symm ▸ hS
    tauto
  let step := joint f g
  have hs₁ : stage step 1 = S₁ := by
    ext v
    change v ∈ S₀ ∪ joint f g S₀ ↔ v ∈ S₁
    simp only [joint_step hbase, ha, hb, hc, and_false, or_false, S₁, mem_insert_iff]
    exact or_comm
  have hs₂ : stage step 2 = S₂ := by
    ext v
    rw [stage, hs₁]
    have ha₁ : a ∈ S₁ := mem_insert _ _
    simp only [step, joint_step (mem_insert_of_mem a hbase), ha₁, hb₁, hc₁, and_true,
      and_false, or_false, S₂, S₁, mem_insert_iff]
    tauto
  have hbase₂ : base ∈ S₂ := mem_insert_of_mem b (mem_insert_of_mem a hbase)
  have hs₃ : stage step 3 = S₃ := by
    ext v
    rw [stage, hs₂]
    have ha₂ : a ∈ S₂ := mem_insert_of_mem _ (mem_insert _ _)
    have hb₂ : b ∈ S₂ := mem_insert _ _
    simp only [step, joint_step hbase₂, ha₂, hb₂, hc₂, and_true, and_false, or_false,
      S₃, S₂, S₁, mem_insert_iff]
    tauto
  have hd₄ : d ∈ stage step 4 := by
    rw [stage, hs₃]
    exact Or.inr (Or.inr ⟨fun _ => c, fun _ => mem_insert _ _, by simp [g, G, hca]⟩)
  have hd₃ : d ∉ stage step 3 := by
    have hda : d ≠ a := ne_of_mem_of_not_mem' (mem_univ (0 : Fin 3)) (by simp [a])
    have hdb : d ≠ b := ne_of_mem_of_not_mem' (mem_univ (2 : Fin 3)) (by simp [b])
    have hdc : d ≠ c := ne_of_mem_of_not_mem' (mem_univ (1 : Fin 3)) (by simp [c])
    simp [hs₃, S₃, S₂, S₁, hda, hdb, hdc, hd]
  rcases hall (Fin 3) 1 1 f g hf hg with ⟨_, j, hj, hstable⟩ | ⟨hinf, _⟩
  · have h := stable_later (j := 3) (by simpa only [Nat.card_fin] using hj) hstable
    exact hd₃ (h ▸ hd₄)
  · exact hinf.false

private theorem cardinal_counterexample :
    ¬ ∀ α : Type, Cardinal.mk (obtainable α) = Cardinal.mk α := by
  intro hall
  let f (_ : Fin 0 → Set Unit) : Set Unit := ∅
  have houtput (S : Set (Set Unit)) : outputs f S = {∅} := by
    ext v
    constructor
    · rintro ⟨z, _, rfl⟩
      exact mem_singleton _
    · intro hv
      exact ⟨Fin.elim0, fun i => i.elim0, (mem_singleton_iff.mp hv).symm⟩
  have hterm : terminates (outputs f) := by
    refine Or.inl ⟨inferInstance, 1, by simp [Nat.card_eq_fintype_card], ?_⟩
    rw [stage, stage, houtput, houtput, union_assoc, union_self]
  have hempty : (∅ : Set Unit) ∈ obtainable Unit :=
    ⟨0, f, hterm, 1, Or.inr (by rw [houtput]; exact mem_singleton _)⟩
  have hunit : ({()} : Set Unit) ∈ obtainable Unit :=
    ⟨0, f, hterm, 0, ⟨(), rfl⟩⟩
  have hcard : Cardinal.mk (obtainable Unit) ≤ 1 := by
    rw [hall Unit, Cardinal.mk_unit]
  have heq := (Cardinal.mk_le_one_iff_set_subsingleton.mp hcard) hunit hempty
  exact (Set.singleton_ne_empty ()) heq

end OMA.P_mo_309644

theorem OMA.solution : type_of% @OMA.S_mo_309644.main :=
  ⟨OMA.P_mo_309644.termination_iff, OMA.P_mo_309644.joint_counterexample,
    OMA.P_mo_309644.cardinal_counterexample⟩
