import OMAStatements.S_mo_515072

open OMA.S_mo_515072

namespace OMA.S_mo_515072

lemma pure_one_usum_eq_map_succ (U : Ultrafilter ℕ) :
    usum (pure (1 : ℕ)) U = U.map Nat.succ := by
  apply Ultrafilter.ext
  intro s
  calc
    s ∈ usum (pure (1 : ℕ)) U ↔
        {n : ℕ | {m : ℕ | n + m ∈ s} ∈ U} ∈ (pure (1 : ℕ) : Ultrafilter ℕ) :=
      Ultrafilter.eventually_add (pure (1 : ℕ)) U (fun n => n ∈ s)
    _ ↔ {m : ℕ | 1 + m ∈ s} ∈ U := Ultrafilter.mem_pure
    _ ↔ {m : ℕ | Nat.succ m ∈ s} ∈ U := by simp only [Nat.one_add]
    _ ↔ s ∈ U.map Nat.succ := Ultrafilter.mem_map.symm

lemma pure_one_usum_range (U : Ultrafilter ℕ) :
    (∃ V : Ultrafilter ℕ, usum (pure (1 : ℕ)) V = U) ↔ U ≠ pure (0 : ℕ) := by
  constructor
  · rintro ⟨V, hV⟩ hU
    have hmem : Set.range Nat.succ ∈ V.map Nat.succ := by
      change Set.range Nat.succ ∈ Filter.map Nat.succ (V : Filter ℕ)
      exact Filter.range_mem_map
    rw [← pure_one_usum_eq_map_succ V, hV, hU, Ultrafilter.mem_pure] at hmem
    obtain ⟨n, hn⟩ := Set.mem_range.mp hmem
    exact Nat.succ_ne_zero n hn
  · intro hU
    have hrange : Set.range Nat.succ = ({0} : Set ℕ)ᶜ := by
      apply Set.ext
      intro n
      change (∃ k : ℕ, Nat.succ k = n) ↔ n ∉ ({0} : Set ℕ)
      cases n with
      | zero => simp
      | succ n => exact ⟨fun _ => by simp, fun _ => ⟨n, rfl⟩⟩
    have hlarge : Set.range Nat.succ ∈ U := by
      rw [hrange]
      rcases U.mem_or_compl_mem ({0} : Set ℕ) with hz | hnz
      · have hle : (U : Filter ℕ) ≤ (pure (0 : ℕ) : Filter ℕ) :=
          Filter.le_pure_iff.mpr hz
        exact (hU (Ultrafilter.eq_of_le hle)).elim
      · exact hnz
    have hinj : Function.Injective Nat.succ := fun _ _ h => Nat.succ.inj h
    refine ⟨U.comap hinj hlarge, ?_⟩
    rw [pure_one_usum_eq_map_succ]
    apply Ultrafilter.eq_of_le
    rw [Ultrafilter.coe_map, Ultrafilter.coe_comap]
    exact Filter.map_comap_le

end OMA.S_mo_515072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515072.main) := by
  rintro ⟨M₀, M₁, mon₀, mon₁, e, hM₀, hM₁, hmul⟩
  letI : Monoid M₀ := mon₀
  letI : Monoid M₁ := mon₁
  letI : Nontrivial M₀ := hM₀
  letI : Nontrivial M₁ := hM₁
  let z : M₀ × M₁ := e (pure (0 : ℕ))
  let p : M₀ × M₁ := e (pure (1 : ℕ))
  have lift (x : M₀ × M₁) (hx : x ≠ z) : ∃ t : M₀ × M₁, p * t = x := by
    have hu : e.symm x ≠ (pure (0 : ℕ) : Ultrafilter ℕ) := by
      intro h
      apply hx
      calc
        x = e (e.symm x) := (e.apply_symm_apply x).symm
        _ = z := congrArg e h
    obtain ⟨U, hU⟩ := (pure_one_usum_range (e.symm x)).mpr hu
    refine ⟨e U, ?_⟩
    calc
      p * e U = e (usum (pure (1 : ℕ)) U) := (hmul (pure (1 : ℕ)) U).symm
      _ = e (e.symm x) := congrArg e hU
      _ = x := e.apply_symm_apply x
  obtain ⟨a, ha⟩ := exists_ne z.1
  obtain ⟨b, hb⟩ := exists_ne z.2
  obtain ⟨u, hu⟩ := lift (z.1, b) (fun h => hb (congrArg Prod.snd h))
  obtain ⟨v, hv⟩ := lift (a, z.2) (fun h => ha (congrArg Prod.fst h))
  let t : M₀ × M₁ := (u.1, v.2)
  have hfst := congrArg Prod.fst hu
  have hsnd := congrArg Prod.snd hv
  have ht : p * t = z := by
    apply Prod.ext
    · exact hfst
    · exact hsnd
  have heq : usum (pure (1 : ℕ)) (e.symm t) = pure (0 : ℕ) := by
    apply e.injective
    calc
      e (usum (pure (1 : ℕ)) (e.symm t)) = p * t := by
        rw [hmul, e.apply_symm_apply]
      _ = z := ht
  exact (pure_one_usum_range (pure (0 : ℕ))).mp ⟨e.symm t, heq⟩ rfl
