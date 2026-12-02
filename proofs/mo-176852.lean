import OMAStatements.S_mo_176852

open OMA.S_mo_176852 Finset

namespace OMA.Mo176852

variable {R G P : Type*} {a : R → G} {f g : R → P}

private theorem sphere_iff (hf : localInj a f) :
    sphere a f g ↔ localInj a g ∧ ∀ i j, a i = a j → f i ≠ g j := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h.2 (fun _ => true)
    · intro i j ha
      by_cases hij : i = j
      · subst j
        exact h.1 i
      · intro he
        exact hij (h.2 (fun k => decide (k = j)) i j ha (by simpa [hij] using he))
  · rintro ⟨hg, hcross⟩
    refine ⟨fun i => hcross i i rfl, ?_⟩
    intro pick i j ha hp
    cases hi : pick i <;> cases hj : pick j
    · exact hf i j ha (by simpa [hi, hj] using hp)
    · exact (hcross i j ha (by simpa [hi, hj] using hp)).elim
    · exact (hcross j i ha.symm (by simpa [hi, hj] using hp.symm)).elim
    · exact hg i j ha (by simpa [hi, hj] using hp)

section Counting

variable [Fintype R] [DecidableEq G] [DecidableEq P]

@[simp] private theorem mem_fiber {i : R} {c : G} : i ∈ fiber a c ↔ a i = c := by
  simp [fiber]

private theorem card_image_fiber (h : localInj a f) (c : G) :
    ((fiber a c).image f).card = (fiber a c).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  exact h i j ((mem_fiber.mp hi).trans (mem_fiber.mp hj).symm) hij

-- The two choices in each row occupy disjoint columns within a color, as in Hell's
-- MathOverflow question 176852.
private theorem card_bound [Fintype P] (hf : localInj a f) (h : sphere a f g) (c : G) :
    2 * (fiber a c).card ≤ Fintype.card P := by
  obtain ⟨hg, hcross⟩ := (sphere_iff hf).mp h
  have hd : Disjoint ((fiber a c).image f) ((fiber a c).image g) := by
    rw [Finset.disjoint_left]
    intro v hvf hvg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvf
    obtain ⟨j, hj, hjg⟩ := Finset.mem_image.mp hvg
    exact hcross i j ((mem_fiber.mp hi).trans (mem_fiber.mp hj).symm) hjg.symm
  have hc := Finset.card_le_univ (((fiber a c).image f) ∪ ((fiber a c).image g))
  rw [Finset.card_union_of_disjoint hd, card_image_fiber hf, card_image_fiber hg] at hc
  omega

variable [Fintype P]

private def available (a : R → G) (f : R → P) (c : G) : Finset P :=
  ((fiber a c).image f)ᶜ

private theorem mem_available {c : G} {v : P} :
    v ∈ available a f c ↔ ∀ i, a i = c → f i ≠ v := by
  simp [available, Finset.mem_image, not_exists, not_and]

private theorem card_available (h : localInj a f) (c : G) :
    (available a f c).card = Fintype.card P - (fiber a c).card := by
  rw [available, Finset.card_compl, card_image_fiber h]

private theorem exists_sphere (hf : localInj a f)
    (hcard : ∀ c, 2 * (fiber a c).card ≤ Fintype.card P) : ∃ g, sphere a f g := by
  classical
  have he (c : G) : Nonempty ((fiber a c) ↪ (available a f c)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe, card_available hf]
    have := hcard c
    omega
  let e (c : G) := (he c).some
  let image (i : R) : available a f (a i) := e (a i) ⟨i, mem_fiber.mpr rfl⟩
  have hcoe {c : G} {i : R} (hi : a i = c) :
      (image i).val = (e c ⟨i, mem_fiber.mpr hi⟩).val := by
    subst c
    rfl
  refine ⟨fun i => (image i).val, (sphere_iff hf).mpr ⟨?_, ?_⟩⟩
  · intro i j hij h
    have heq : (⟨i, mem_fiber.mpr hij⟩ : fiber a (a j)) = ⟨j, mem_fiber.mpr rfl⟩ := by
      apply (e (a j)).injective
      apply Subtype.ext
      exact (hcoe hij).symm.trans (h.trans (hcoe (i := j) rfl))
    exact congrArg Subtype.val heq
  · intro i j ha
    exact mem_available.mp (image j).property i ha

end Counting

private def SingletonColumn (f : R → P) (i : R) : Prop :=
  ∀ j, f j = f i → j = i

private theorem surjective_of_convexHull {d : ℕ} {p : R → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : ∀ c, x ∈ convexHull ℝ (p '' {i | f i = c})) : Function.Surjective f := by
  intro c
  by_contra! h
  have he : {i | f i = c} = (∅ : Set R) := Set.eq_empty_iff_forall_notMem.mpr h
  simpa [he] using hx c

private theorem singletonColumn_eq {d : ℕ} {p : R → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hp : Function.Injective p) (hx : ∀ c, x ∈ convexHull ℝ (p '' {i | f i = c}))
    {i j : R} (hi : SingletonColumn f i) (hj : SingletonColumn f j) : i = j := by
  have hpoint {k : R} (hk : SingletonColumn f k) : x = p k := by
    have he : {i | f i = f k} = {k} := by
      ext i
      exact ⟨fun h => hk i h, fun h => congrArg f h⟩
    simpa [he] using hx (f k)
  exact hp ((hpoint hi).symm.trans (hpoint hj))

-- Some moved column occurs in a color in which every column has a row of another color.
private theorem exists_moved_color (hf : Function.Surjective f) (hlocal : localInj a f)
    (hunique : ∀ ⦃i j⦄, SingletonColumn f i → SingletonColumn f j → i = j)
    (σ : Equiv.Perm P) {u : P} (hu : σ u ≠ u) :
    ∃ i, σ (f i) ≠ f i ∧ ∀ j, a j = a i → ∃ k, a k ≠ a i ∧ f k = f j := by
  classical
  have partner {i} (hn : ¬ SingletonColumn f i) : ∃ j, a j ≠ a i ∧ f j = f i := by
    unfold SingletonColumn at hn
    push Not at hn
    obtain ⟨j, hji, hne⟩ := hn
    exact ⟨j, fun he => hne (hlocal j i he hji), hji⟩
  by_cases hs : ∃ s, SingletonColumn f s
  · obtain ⟨s, hs⟩ := hs
    have hsafe {i} (hi : a i ≠ a s) : ∀ j, a j = a i → ∃ k, a k ≠ a i ∧ f k = f j := by
      intro j hj
      obtain ⟨k, hka, hkf⟩ := partner
        (fun h => hi (hj.symm.trans (congrArg a (hunique h hs))))
      exact ⟨k, by simpa [hj] using hka, hkf⟩
    have hmove : ∃ v, σ v ≠ v ∧ v ≠ f s := by
      by_cases h : u = f s
      · exact ⟨σ u, fun huv => hu (σ.injective huv), fun h' => hu (h'.trans h.symm)⟩
      · exact ⟨u, hu, h⟩
    obtain ⟨v, hv, hvs⟩ := hmove
    obtain ⟨i, rfl⟩ := hf v
    by_cases hia : a i = a s
    · obtain ⟨k, hka, hkf⟩ := partner (fun h => hvs (congrArg f (hunique h hs)))
      exact ⟨k, by simpa [hkf] using hv, hsafe (by simpa [hia] using hka)⟩
    · exact ⟨i, hv, hsafe hia⟩
  · obtain ⟨i, rfl⟩ := hf u
    refine ⟨i, hu, ?_⟩
    intro j hj
    obtain ⟨k, hka, hkf⟩ := partner (fun h => hs ⟨j, h⟩)
    exact ⟨k, by simpa [hj] using hka, hkf⟩

private noncomputable def compatible [Fintype P] (f g : R → P) : Finset (Equiv.Perm P) := by
  classical
  exact univ.filter (fun σ => ∀ i, σ (f i) = f i ∨ σ (f i) = g i)

@[simp] private theorem mem_compatible [Fintype P] {σ : Equiv.Perm P} :
    σ ∈ compatible f g ↔ ∀ i, σ (f i) = f i ∨ σ (f i) = g i := by
  simp [compatible]

private theorem exists_isolating_sphere [Fintype R] [Fintype P] [DecidableEq G] [DecidableEq P]
    (hsize : 3 ≤ Fintype.card P) (hlocal : localInj a f) (hf : Function.Surjective f)
    (hunique : ∀ ⦃i j⦄, SingletonColumn f i → SingletonColumn f j → i = j)
    (hcard : ∀ c, 2 * (fiber a c).card ≤ Fintype.card P) :
    ∃ g, sphere a f g ∧ isolates f g := by
  classical
  let candidates : Finset (R → P) := univ.filter (sphere a f)
  have hcand {h : R → P} : h ∈ candidates ↔ sphere a f h := by simp [candidates]
  obtain ⟨g₀, hg₀⟩ := exists_sphere hlocal hcard
  obtain ⟨g, hg, hmin⟩ := candidates.exists_min_image (fun h => (compatible f h).card)
    ⟨g₀, hcand.mpr hg₀⟩
  refine ⟨g, hcand.mp hg, ?_⟩
  intro σ hσ u
  by_contra hu
  obtain ⟨i, hi, hsafe⟩ := exists_moved_color hf hlocal hunique σ hu
  obtain ⟨hginj, hcross⟩ := (sphere_iff hlocal).mp (hcand.mp hg)
  have hσi : σ (f i) = g i := (hσ i).resolve_left hi
  have hv : g i ∈ available a f (a i) := mem_available.mpr fun j hj => hcross j i hj
  have hspare : 1 < (available a f (a i)).card := by
    rw [card_available hlocal]
    have := hcard (a i)
    omega
  obtain ⟨⟨z, hz⟩, hzne⟩ := Fintype.exists_ne_of_one_lt_card
    (by simpa only [Fintype.card_coe] using hspare) (⟨g i, hv⟩ : available a f (a i))
  have hzv : z ≠ g i := fun h => hzne (Subtype.ext h)
  -- Transpose two unused columns in the second choices of this color.
  let swap := Equiv.swap (g i) z
  let g' (j : R) := if a j = a i then swap (g j) else g j
  have hnew : sphere a f g' := by
    apply (sphere_iff hlocal).mpr
    constructor
    · intro j k hjk he
      by_cases hk : a k = a i
      · simp only [g', if_pos (hjk.trans hk), if_pos hk] at he
        exact hginj j k hjk (swap.injective he)
      · have hj : a j ≠ a i := fun h => hk (hjk.symm.trans h)
        exact hginj j k hjk (by simpa only [g', if_neg hj, if_neg hk] using he)
    · intro j k hjk
      by_cases hk : a k = a i
      · have hfix : swap (f j) = f j := Equiv.swap_apply_of_ne_of_ne
          (mem_available.mp hv j (hjk.trans hk)) (mem_available.mp hz j (hjk.trans hk))
        intro he
        apply hcross j k hjk
        apply swap.injective
        simpa only [hfix, g', if_pos hk] using he
      · simpa only [g', if_neg hk] using hcross j k hjk
  -- Unchanged rows force any compatible permutation to preserve the support of σ.
  let moved : Set P := {c | σ c ≠ c}
  have hagree {τ : Equiv.Perm P} (hτ : τ ∈ compatible f g') {c : P}
      (hc : c ∈ moved) : τ c = c ∨ τ c = σ c := by
    obtain ⟨j, rfl⟩ := hf c
    change σ (f j) ≠ f j at hc
    obtain ⟨k, hka, hkf⟩ : ∃ k, a k ≠ a i ∧ f k = f j := by
      by_cases hj : a j = a i
      · exact hsafe j hj
      · exact ⟨j, hj, rfl⟩
    have hgk : σ (f k) = g k := (hσ k).resolve_left (by simpa only [hkf] using hc)
    simpa only [g', if_neg hka, ← hgk, hkf] using mem_compatible.mp hτ k
  have hsubset : compatible f g' ⊆ compatible f g := by
    intro τ hτ
    have hmaps : Set.MapsTo τ moved moved := by
      intro c hc
      rcases hagree hτ hc with ht | ht
      · rwa [ht]
      · rw [ht]
        exact fun h => hc (σ.injective h)
    have hsurj := ((Set.toFinite moved).injOn_iff_bijOn_of_mapsTo hmaps).mp τ.injective.injOn
    have hout : Set.MapsTo τ movedᶜ movedᶜ := hsurj.surjOn.mapsTo_compl τ.injective
    apply mem_compatible.mpr
    intro j
    by_cases ht : τ (f j) = f j
    · exact Or.inl ht
    · right
      by_cases hm : f j ∈ moved
      · exact ((hagree hτ hm).resolve_left ht).trans ((hσ j).resolve_left hm)
      · have hnewj := (mem_compatible.mp hτ j).resolve_left ht
        by_cases ha : a j = a i
        · have hv' : τ (f j) ≠ g i := by
            intro he
            have hmv : g i ∈ moved := by
              rw [← hσi]
              exact fun h => hi (σ.injective h)
            exact hout hm (he.symm ▸ hmv)
          have hjv : g j ≠ g i := by
            intro he
            obtain rfl := hginj j i ha he
            exact hm hi
          have hjz : g j ≠ z := by
            intro he
            apply hv'
            simpa only [g', if_pos ha, swap, he, Equiv.swap_apply_right] using hnewj
          simpa only [g', if_pos ha, swap, Equiv.swap_apply_of_ne_of_ne hjv hjz] using hnewj
        · simpa only [g', if_neg ha] using hnewj
  have hnot : σ ∉ compatible f g' := by
    intro h
    have hσi' := (mem_compatible.mp h i).resolve_left hi
    have hgi' : g' i = z := by simp [g', swap]
    exact hzv (hgi'.symm.trans (hσi'.symm.trans hσi))
  have hne : compatible f g' ≠ compatible f g := by
    intro he
    exact hnot (he ▸ mem_compatible.mpr hσ)
  exact (not_lt_of_ge (hmin g' (hcand.mpr hnew)))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩))

private theorem bool_not_isolates {f g : R → Bool} (h : sphere a f g) : ¬ isolates f g := by
  intro hiso
  have hswap (i : R) : Equiv.swap false true (f i) = f i ∨ Equiv.swap false true (f i) = g i := by
    right
    have hne := h.1 i
    cases hfi : f i <;> cases hgi : g i <;> simp_all
  have hfix := hiso (Equiv.swap false true) hswap false
  simp at hfix

-- Extend the bijection on the periodic points by the identity.
private theorem exists_perm_of_fixedPointFree [Finite P] [Nonempty P]
    (h : P → P) (hfix : ∀ i, h i ≠ i) :
    ∃ σ : Equiv.Perm P, (∀ i, σ i = i ∨ σ i = h i) ∧ ∃ i, σ i ≠ i := by
  classical
  let x : P := Classical.choice inferInstance
  have hperiodic : (Function.periodicPts h).Nonempty := by
    have period {i j : ℕ} (hij : i < j) (he : h^[i] x = h^[j] x) :
        (Function.periodicPts h).Nonempty := by
      refine ⟨h^[i] x, Function.mk_mem_periodicPts (n := j - i) (by omega) ?_⟩
      change h^[j - i] (h^[i] x) = h^[i] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact he.symm
    obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => h^[k] x)
    exact (lt_or_gt_of_ne hne).elim (fun hij => period hij he) (fun hji => period hji he.symm)
  let e : Equiv.Perm (Function.periodicPts h) := (Function.bijOn_periodicPts h).equiv h
  let σ : Equiv.Perm P := Equiv.Perm.ofSubtype e
  have heq {i : P} (hi : i ∈ Function.periodicPts h) : σ i = h i :=
    Equiv.Perm.ofSubtype_apply_of_mem e hi
  refine ⟨σ, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Function.periodicPts h
    · exact Or.inr (heq hi)
    · exact Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem e hi)
  · obtain ⟨i, hi⟩ := hperiodic
    exact ⟨i, (heq hi).symm ▸ hfix i⟩

private theorem star_case (n : ℕ) (hn : 3 ≤ n) :
    localInj (@starColor (Fin n)) starFace ∧
      (∀ c, 2 * (fiber (@starColor (Fin n)) c).card ≤ n + 1) ∧
      ¬ ∃ g, sphere (@starColor (Fin n)) starFace g ∧ isolates starFace g := by
  classical
  have hlocal : localInj (@starColor (Fin n)) starFace := by
    rintro (v | o) (w | t) ha hf <;> simp_all [starColor, starFace]
  refine ⟨hlocal, ?_, ?_⟩
  · intro c
    cases c with
    | none =>
      have he : fiber (@starColor (Fin n)) none = {Sum.inr none} := by
        ext i
        cases i with
        | inl v => simp [starColor]
        | inr o => cases o <;> simp [starColor]
      rw [he, Finset.card_singleton]
      omega
    | some v =>
      have he : fiber (@starColor (Fin n)) (some v) = {Sum.inl v, Sum.inr (some v)} := by
        ext i
        cases i with
        | inl w => simp [starColor]
        | inr o => cases o <;> simp [starColor]
      have hc : (fiber (@starColor (Fin n)) (some v)).card = 2 := by simp [he]
      omega
  · rintro ⟨g, hg, hiso⟩
    obtain ⟨_, hcross⟩ := (sphere_iff hlocal).mp hg
    have hsome (v : Fin n) : ∃ w, g (Sum.inl v) = some w := by
      have hne : none ≠ g (Sum.inl v) := hcross (Sum.inr (some v)) (Sum.inl v) rfl
      cases he : g (Sum.inl v) with
      | none => exact (hne he.symm).elim
      | some w => exact ⟨w, rfl⟩
    choose h hh using hsome
    have hfix (v : Fin n) : h v ≠ v := by
      intro he
      exact hg.1 (Sum.inl v) (by change some v = g (Sum.inl v); rw [hh, he])
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨ρ, hρ, v, hv⟩ := exists_perm_of_fixedPointFree h hfix
    let σ : Equiv.Perm (Option (Fin n)) := Equiv.optionCongr ρ
    have hok : ∀ i, σ (starFace i) = starFace i ∨ σ (starFace i) = g i := by
      rintro (w | o)
      · change some (ρ w) = some w ∨ some (ρ w) = g (Sum.inl w)
        rw [hh w]
        exact (hρ w).imp (congrArg some) (congrArg some)
      · exact Or.inl rfl
    exact hv (Option.some.inj (hiso σ hok (some v)))

end OMA.Mo176852

theorem OMA.solution : type_of% @OMA.S_mo_176852.main := by
  refine ⟨?_, ?_, OMA.Mo176852.star_case⟩
  · intro rows colors r d a f p x hr hf hp hx
    constructor
    · rintro ⟨g, hg, _⟩ c
      simpa using OMA.Mo176852.card_bound hf hg c
    · intro hcard
      apply OMA.Mo176852.exists_isolating_sphere
        (by simpa using hr) hf (OMA.Mo176852.surjective_of_convexHull hx)
        (by
          intro i j hi hj
          exact OMA.Mo176852.singletonColumn_eq hp hx hi hj)
      simpa using hcard
  · intro rows colors a f g hs
    exact OMA.Mo176852.bool_not_isolates hs
