import OMAStatements.S_mo_168885

namespace OMA.S_mo_168885.Proof

open Equiv (Perm)
open Equiv.Perm

private abbrev Full {α : Type*} (σ : Perm α) : Prop :=
  ∀ x y, σ.SameCycle x y

private abbrev Cycles (α : Type*) := {σ : Perm α // Full σ}

private lemma invariant {α : Type*} {p : α → Prop} {σ : Perm α}
    (h : ∀ x, ¬p x → σ x = x) (x : α) : p (σ x) ↔ p x := by
  by_cases hx : p x
  · refine iff_of_true ?_ hx
    by_contra hn
    have e : σ x = x := σ.injective (h (σ x) hn)
    exact hn (e.symm ▸ hx)
  · rw [h x hx]

private lemma cycle_mem {α : Type*} {p : α → Prop} {σ : Perm α}
    (h : ∀ x, p (σ x) ↔ p x) {x y : α} (hc : σ.SameCycle x y) (hx : p x) : p y := by
  obtain ⟨i, rfl⟩ := hc
  have hp := (((σ.subtypePerm h) ^ i) ⟨x, hx⟩).property
  rwa [subtypePerm_zpow, subtypePerm_apply] at hp

private lemma cycle_agree {α : Type*} {p : α → Prop} {σ τ : Perm α}
    (hs : ∀ x, p (σ x) ↔ p x) (ht : ∀ x, p (τ x) ↔ p x)
    (h : ∀ x, p x → σ x = τ x) {x y : α} (hx : p x) (hy : p y) :
    σ.SameCycle x y ↔ τ.SameCycle x y := by
  have e : σ.subtypePerm hs = τ.subtypePerm ht :=
    Equiv.ext fun z => Subtype.ext (h z z.property)
  rw [← sameCycle_subtypePerm (h := hs) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩),
    ← sameCycle_subtypePerm (h := ht) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩), e]

private lemma fixed_cycle {α : Type*} {σ : Perm α} {x y : α}
    (h : σ x = x) (hc : σ.SameCycle x y) : x = y := by
  obtain ⟨i, hi⟩ := hc
  exact (zpow_apply_eq_self_of_apply_eq_self h i).symm.trans hi

private lemma lift_mem {α : Type*} {p : α → Prop} [DecidablePred p]
    (π : Perm (Subtype p)) (x : α) : p (ofSubtype π x) ↔ p x :=
  invariant (fun _ hx => ofSubtype_apply_of_not_mem π hx) x

private lemma complement_invariant {α : Type*} {p : α → Prop} {τ : Perm α}
    (ht : ∀ x, p x → τ x = x) (x : α) : ¬p (τ x) ↔ ¬p x :=
  invariant (p := fun y => ¬p y) (fun y hy => ht y (not_not.mp hy)) x

private lemma glue_pos {α : Type*} {p : α → Prop} [DecidablePred p]
    (π : Perm (Subtype p)) {τ : Perm α} (ht : ∀ x, p x → τ x = x)
    {x : α} (hx : p x) : (ofSubtype π * τ) x = (π ⟨x, hx⟩).val := by
  rw [mul_apply, ht x hx, ofSubtype_apply_of_mem _ hx]

private lemma glue_neg {α : Type*} {p : α → Prop} [DecidablePred p]
    (π : Perm (Subtype p)) {τ : Perm α} (ht : ∀ x, p x → τ x = x)
    {x : α} (hx : ¬p x) : (ofSubtype π * τ) x = τ x := by
  exact ofSubtype_apply_of_not_mem _ ((complement_invariant ht x).mpr hx)

private lemma glue_mem {α : Type*} {p : α → Prop} [DecidablePred p]
    (π : Perm (Subtype p)) {τ : Perm α} (ht : ∀ x, p x → τ x = x) (x : α) :
    p ((ofSubtype π * τ) x) ↔ p x := by
  rw [mul_apply, lift_mem π]
  exact not_iff_not.mp (complement_invariant ht x)

private lemma glue_cycle_pos {α : Type*} {p : α → Prop} [DecidablePred p]
    {π : Perm (Subtype p)} (hπ : Full π) {τ : Perm α} (ht : ∀ x, p x → τ x = x)
    {x y : α} (hx : p x) (hy : p y) : (ofSubtype π * τ).SameCycle x y := by
  apply (sameCycle_subtypePerm (h := glue_mem π ht) (x := ⟨x,hx⟩) (y := ⟨y,hy⟩)).mp
  have e : (ofSubtype π * τ).subtypePerm (glue_mem π ht) = π :=
    Equiv.ext fun z => Subtype.ext (glue_pos π ht z.property)
  rw [e]
  exact hπ _ _

private lemma glue_cycle_neg {α : Type*} {p : α → Prop} [DecidablePred p]
    (π : Perm (Subtype p)) {τ : Perm α} (ht : ∀ x, p x → τ x = x)
    {x y : α} (hx : ¬p x) (hy : ¬p y) :
    (ofSubtype π * τ).SameCycle x y ↔ τ.SameCycle x y :=
  cycle_agree (p := fun z => ¬p z)
    (fun z => not_congr (glue_mem π ht z))
    (complement_invariant ht) (fun _ => glue_neg π ht) hx hy

private lemma full_cycleOn {α : Type*} {σ : Perm α} (h : Full σ) :
    σ.IsCycleOn (Set.univ : Set α) :=
  ⟨⟨fun _ _ => Set.mem_univ _, σ.injective.injOn, fun y _ =>
      ⟨σ.symm y, Set.mem_univ _, σ.apply_symm_apply y⟩⟩,
    fun x _ y _ => h x y⟩

private lemma cycle_period {α : Type*} [Fintype α] {σ : Perm α} (h : Full σ) (a : α) :
    (σ ^ Fintype.card α) a = a := by
  have hc : σ.IsCycleOn (↑(Finset.univ : Finset α) : Set α) := by
    simpa using full_cycleOn h
  exact (hc.pow_apply_eq (Finset.mem_univ a)).mpr (dvd_refl _)

private noncomputable def orbitOrder {α : Type*} [Fintype α] {σ : Perm α}
    (h : Full σ) (a : α) : Fin (Fintype.card α) ≃ α := by
  classical
  have hc : σ.IsCycleOn (↑(Finset.univ : Finset α) : Set α) := by
    simpa using full_cycleOn h
  refine Equiv.ofBijective (fun i : Fin (Fintype.card α) => (σ ^ i.val) a) ⟨?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hz : (σ ^ (i.val : ℤ)) a = (σ ^ (j.val : ℤ)) a := by simpa using hij
    have hm := (hc.zpow_apply_eq_zpow_apply (Finset.mem_univ a)).mp hz
    change (i.val : ℤ) % (Fintype.card α : ℤ) =
      (j.val : ℤ) % (Fintype.card α : ℤ) at hm
    have hi : (i.val : ℤ) < (Fintype.card α : ℤ) := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < (Fintype.card α : ℤ) := by exact_mod_cast j.isLt
    rw [Int.emod_eq_of_lt (by omega) hi, Int.emod_eq_of_lt (by omega) hj] at hm
    exact_mod_cast hm
  · intro b
    obtain ⟨i, hi, he⟩ := hc.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
    exact ⟨⟨i, hi⟩, he⟩

private lemma full_eq_of_powers {α : Type*} [Fintype α] {σ τ : Perm α}
    (hs : Full σ) (ht : Full τ) (a : α)
    (h : ∀ i < Fintype.card α, (σ ^ i) a = (τ ^ i) a) : σ = τ := by
  apply Equiv.ext
  intro x
  obtain ⟨i, hi⟩ := (orbitOrder hs a).surjective x
  change (σ ^ i.val) a = x at hi
  rw [← hi]
  have hnext : (σ ^ (i.val + 1)) a = (τ ^ (i.val + 1)) a := by
    by_cases hlt : i.val + 1 < Fintype.card α
    · exact h _ hlt
    · have he : i.val + 1 = Fintype.card α := by omega
      rw [he, cycle_period hs, cycle_period ht]
  simpa only [pow_succ', mul_apply, ← h _ i.isLt] using hnext

private lemma permCongr_zpow_at {α β : Type*} (e : α ≃ β) (σ : Perm α) (i : ℤ) (x : α) :
    ((e.permCongr σ) ^ i) (e x) = e ((σ ^ i) x) := by
  change ((e.permCongrHom σ) ^ i) (e x) = _
  rw [← map_zpow]
  change e ((σ ^ i) (e.symm (e x))) = _
  rw [Equiv.symm_apply_apply]

private lemma permCongr_cycle {α β : Type*} (e : α ≃ β) (σ : Perm α) (x y : α) :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, e.injective ((permCongr_zpow_at e σ i x).symm.trans h)⟩
  · rintro ⟨i, h⟩
    exact ⟨i, (permCongr_zpow_at e σ i x).trans (congrArg e h)⟩

private lemma full_permCongr {α : Type*} {σ : Perm α} (h : Full σ) (e : Perm α) :
    Full (e.permCongr σ) := by
  intro x y
  simpa only [Equiv.apply_symm_apply] using
    (permCongr_cycle e σ (e.symm x) (e.symm y)).mpr (h _ _)

private lemma card_cycles {α : Type*} [Fintype α] (a : α) :
    Nat.card (Cycles α) = (Fintype.card α - 1).factorial := by
  classical
  let ρ := (Finset.univ : Finset α).toList.formPerm
  have hρ : Full ρ := by
    intro x y
    exact ((Finset.univ : Finset α).nodup_toList.isCycleOn_formPerm).2
      (Finset.mem_toList.mpr (Finset.mem_univ x)) (Finset.mem_toList.mpr (Finset.mem_univ y))
  let f (e : Perm {x : α // x ≠ a}) : Cycles α :=
    ⟨(ofSubtype e).permCongr ρ, full_permCongr hρ (ofSubtype e)⟩
  have hf (e : Perm {x : α // x ≠ a}) : ofSubtype e a = a :=
    ofSubtype_apply_of_not_mem e (not_not_intro rfl)
  have he (e : Perm {x : α // x ≠ a}) (i : ℕ) :
      ((f e).val ^ i) a = ofSubtype e ((ρ ^ i) a) := by
    conv_lhs => rw [← hf e]
    simpa only [zpow_natCast] using permCongr_zpow_at (ofSubtype e) ρ (i : ℤ) a
  have hb : Function.Bijective f := by
    constructor
    · intro e g heg
      apply Equiv.ext
      intro x
      apply Subtype.ext
      obtain ⟨i, hi⟩ := (orbitOrder hρ a).surjective x.val
      change (ρ ^ i.val) a = x.val at hi
      have hh := (he e i.val).symm.trans
        ((congrArg (fun c : Cycles α => (c.val ^ i.val) a) heg).trans (he g i.val))
      rw [hi, ofSubtype_apply_of_mem e x.property, ofSubtype_apply_of_mem g x.property] at hh
      exact hh
    · intro σ
      let g : Perm α := (orbitOrder hρ a).symm.trans (orbitOrder σ.property a)
      have hg (i : Fin (Fintype.card α)) : g ((ρ ^ i.val) a) = (σ.val ^ i.val) a := by
        change g (orbitOrder hρ a i) = orbitOrder σ.property a i
        simp [g]
      have hpos : 0 < Fintype.card α := @Fintype.card_pos _ _ ⟨a⟩
      have hga : g a = a := by
        simpa using hg ⟨0, hpos⟩
      have hfix (x : α) (hx : ¬(x ≠ a)) : g x = x := by rwa [not_ne_iff.mp hx]
      let e := g.subtypePerm (p := fun x => x ≠ a) (invariant hfix)
      have heg : ofSubtype e = g := by
        apply ofSubtype_subtypePerm
        intro x hx hxa
        exact hx (hxa.symm ▸ hga)
      refine ⟨e, Subtype.ext (full_eq_of_powers (f e).property σ.property a ?_)⟩
      intro i hi
      rw [he, heg]
      exact hg ⟨i, hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hb), Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private abbrev Regular {n : ℕ} (d : ℕ) (σ : Perm (Fin n)) : Prop :=
  ∀ x y, x ≠ y → σ.SameCycle x y → LabelSeparated d x y

private abbrev Good {n : ℕ} (d : ℕ) (s : Finset (Fin n)) :=
  {σ : Perm (Fin n) // (∀ x, x ∉ s → σ x = x) ∧ Regular d σ}

private abbrev Blocks {n : ℕ} (d : ℕ) (s : Finset (Fin n)) (a : Fin n) :=
  {c : Finset (Fin n) // c ∈ s.powerset ∧ a ∈ c ∧ (↑c : Set (Fin n)).Pairwise (LabelSeparated d)}

private lemma fixes_block {n d : ℕ} {s c : Finset (Fin n)}
    (τ : Good d (s \ c)) (x : Fin n) (hx : x ∈ c) : τ.val x = x :=
  τ.property.1 x (fun h => (Finset.mem_sdiff.mp h).2 hx)

private noncomputable def merge {n d : ℕ} {s : Finset (Fin n)} {a : Fin n}
    (c : Blocks d s a) (π : Cycles (↥c.val)) (τ : Good d (s \ c.val)) : Good d s := by
  classical
  let g := ofSubtype π.val * τ.val
  have ht := fixes_block τ
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    have hc : x ∉ c.val := fun h => hx (Finset.mem_powerset.mp c.property.1 h)
    exact (glue_neg π.val ht hc).trans (τ.property.1 x (fun h => hx (Finset.mem_sdiff.mp h).1))
  · intro x y hne hcyc
    by_cases hx : x ∈ c.val
    · have hy := cycle_mem (glue_mem π.val ht) hcyc hx
      exact c.property.2.2 hx hy hne
    · have hy : y ∉ c.val := fun hy => hx (cycle_mem (glue_mem π.val ht) hcyc.symm hy)
      exact τ.property.2 x y hne ((glue_cycle_neg π.val ht hx hy).mp hcyc)

private lemma merge_orbit {n d : ℕ} {s : Finset (Fin n)} {a x : Fin n}
    (c : Blocks d s a) (π : Cycles (↥c.val)) (τ : Good d (s \ c.val)) :
    (merge c π τ).val.SameCycle a x ↔ x ∈ c.val := by
  classical
  change (ofSubtype π.val * τ.val).SameCycle a x ↔ _
  exact ⟨fun h => cycle_mem (glue_mem π.val (fixes_block τ)) h c.property.2.1,
    glue_cycle_pos π.property (fixes_block τ) c.property.2.1⟩

private lemma restrict_regular {n d : ℕ} {b : Finset (Fin n)} {σ : Perm (Fin n)}
    (hσ : Regular d σ) (hb : ∀ x, σ x ∈ b ↔ x ∈ b) :
    Regular d (ofSubtype (σ.subtypePerm hb)) := by
  intro x y hne hcyc
  by_cases hx : x ∈ b
  · have hy := cycle_mem (lift_mem (σ.subtypePerm hb)) hcyc hx
    exact hσ x y hne ((cycle_agree (lift_mem (σ.subtypePerm hb)) hb
      (fun z hz => ofSubtype_apply_of_mem (σ.subtypePerm hb) hz) hx hy).mp hcyc)
  · exact (hne (fixed_cycle (ofSubtype_apply_of_not_mem (σ.subtypePerm hb) hx) hcyc)).elim

private noncomputable def decomposition {n d : ℕ} {s : Finset (Fin n)} {a : Fin n}
    (ha : a ∈ s) :
    (Σ c : Blocks d s a, Cycles (↥c.val) × Good d (s \ c.val)) ≃ Good d s := by
  classical
  refine Equiv.ofBijective (fun z => merge z.1 z.2.1 z.2.2) ⟨?_, ?_⟩
  · rintro ⟨c, π, τ⟩ ⟨c', π', τ'⟩ he
    change merge c π τ = merge c' π' τ' at he
    have hcc : c = c' := by
      apply Subtype.ext
      exact Finset.ext fun x => (merge_orbit c π τ).symm.trans (he ▸ merge_orbit c' π' τ')
    subst c'
    have hval (x : Fin n) : (ofSubtype π.val * τ.val) x = (ofSubtype π'.val * τ'.val) x :=
      congrArg (fun u : Good d s => u.val x) he
    have hπ : π = π' := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact Subtype.ext ((glue_pos π.val (fixes_block τ) x.property).symm.trans
        ((hval x).trans (glue_pos π'.val (fixes_block τ') x.property)))
    have hτ : τ = τ' := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ c.val
      · exact (fixes_block τ x hx).trans (fixes_block τ' x hx).symm
      · exact (glue_neg π.val (fixes_block τ) hx).symm.trans
          ((hval x).trans (glue_neg π'.val (fixes_block τ') hx))
    subst π'
    subst τ'
    rfl
  · intro σ
    let c : Finset (Fin n) := Finset.univ.filter (σ.val.SameCycle a)
    have hc (x : Fin n) : x ∈ c ↔ σ.val.SameCycle a x := by simp [c]
    have hcs : c ⊆ s := by
      intro x hx
      by_contra hn
      have e : x = a := fixed_cycle (σ.property.1 x hn) ((hc x).mp hx).symm
      exact hn (e.symm ▸ ha)
    let t : Blocks d s a := ⟨c, Finset.mem_powerset.mpr hcs,
      (hc a).mpr (SameCycle.refl _ _), fun x hx y hy hne =>
        σ.property.2 x y hne (((hc x).mp hx).symm.trans ((hc y).mp hy))⟩
    have hci (x : Fin n) : σ.val x ∈ c ↔ x ∈ c := by
      rw [hc, hc, sameCycle_apply_right]
    have hbi (x : Fin n) : σ.val x ∈ s \ c ↔ x ∈ s \ c := by
      simp only [Finset.mem_sdiff, hci, invariant σ.property.1]
    let π : Cycles (↥c) := ⟨σ.val.subtypePerm hci, fun x y => sameCycle_subtypePerm.mpr
      (((hc x).mp x.property).symm.trans ((hc y).mp y.property))⟩
    let τ : Good d (s \ c) := ⟨ofSubtype (σ.val.subtypePerm hbi),
      fun _ => ofSubtype_apply_of_not_mem _, restrict_regular σ.property.2 hbi⟩
    refine ⟨⟨t, π, τ⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
    change (ofSubtype π.val * τ.val) x = σ.val x
    by_cases hx : x ∈ c
    · exact glue_pos π.val (fixes_block τ) hx
    · rw [glue_neg π.val (fixes_block τ) hx]
      by_cases hs : x ∈ s
      · exact ofSubtype_apply_of_mem (σ.val.subtypePerm hbi) (Finset.mem_sdiff.mpr ⟨hs, hx⟩)
      · exact (τ.property.1 x (fun h => hs (Finset.mem_sdiff.mp h).1)).trans
          (σ.property.1 x hs).symm

private lemma good_empty {n d : ℕ} : Nat.card (Good (n := n) d ∅) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨1, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro x y hne hcyc
    exact (hne (sameCycle_one.mp hcyc)).elim
  · intro σ
    exact Subtype.ext (Equiv.ext fun x => σ.property.1 x (Finset.notMem_empty x))

private lemma good_step {n d : ℕ} (s : Finset (Fin n)) (a : Fin n) (ha : a ∈ s) :
    Nat.card (Good d s) = by
      classical
      exact ∑ c ∈ s.powerset, if a ∈ c ∧ (↑c : Set (Fin n)).Pairwise (LabelSeparated d)
        then (c.card - 1).factorial * Nat.card (Good d (s \ c)) else 0 := by
  classical
  let _ : Fintype (Blocks d s a) := Fintype.ofFinite _
  rw [← Nat.card_congr (decomposition (d := d) ha), Nat.card_sigma]
  let p (c : Finset (Fin n)) := a ∈ c ∧ (↑c : Set (Fin n)).Pairwise (LabelSeparated d)
  let f (c : Finset (Fin n)) := (c.card - 1).factorial * Nat.card (Good d (s \ c))
  calc
    _ = ∑ c : Blocks d s a, f c.val := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Nat.card_prod, card_cycles (⟨a, c.property.2.1⟩ : ↥c.val), Fintype.card_coe]
    _ = ∑ c ∈ s.powerset.filter p, f c :=
      (Finset.sum_subtype _ (fun x => Finset.mem_filter) f).symm
    _ = _ := Finset.sum_filter p f

private lemma subset_step {n d : ℕ} (s : Finset (Fin n)) :
    subsetCount d s = by
      classical
      exact if hs : s.Nonempty then
        ∑ c ∈ s.powerset, if s.min' hs ∈ c ∧ (↑c : Set (Fin n)).Pairwise (LabelSeparated d)
          then (c.card - 1).factorial * subsetCount d (s \ c) else 0
      else 1 := by
  classical
  conv_lhs => unfold subsetCount; rw [WellFounded.fix_eq]
  rfl

private lemma count_good {n d : ℕ} (s : Finset (Fin n)) :
    Nat.card (Good d s) = subsetCount d s := by
  classical
  induction s using (measure fun s : Finset (Fin n) => s.card).wf.induction with
  | h s ih =>
    rw [subset_step]
    split
    next hs =>
      rw [good_step s (s.min' hs) (Finset.min'_mem s hs)]
      apply Finset.sum_congr rfl
      intro c _
      split
      next hc =>
        have hlt : (s \ c).card < s.card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => (Finset.mem_sdiff.mp hx).1, ?_⟩
          intro heq
          have hm : s.min' hs ∈ s \ c := heq.symm ▸ Finset.min'_mem s hs
          exact (Finset.mem_sdiff.mp hm).2 hc.1
        rw [ih (s \ c) hlt]
      next => rfl
    next hs =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact good_empty

private lemma full_count (n d : ℕ) :
    Nat.card {σ : Perm (Fin n) // Regular d σ} = subsetCount d (Finset.univ : Finset (Fin n)) := by
  rw [← count_good (d := d) (Finset.univ : Finset (Fin n))]
  apply Nat.card_congr
  exact Equiv.subtypeEquivProp (funext fun σ => propext (by simp))

end OMA.S_mo_168885.Proof

theorem OMA.solution : type_of% @OMA.S_mo_168885.main := by
  intro n d _
  exact OMA.S_mo_168885.Proof.full_count n d
