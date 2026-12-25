import OMAStatements.S_mo_485520

open OMA.S_mo_485520

namespace OMA.P_mo_485520

theorem joint (P : Type) [Preorder P] (D₁ D₂ : ℕ → Set P)
    (h₁ : ∀ n, IsDense (D₁ n)) (h₂ : ∀ n, IsDense (D₂ n)) (p : P) :
    ∃ G : Set P, p ∈ G ∧ IsGeneric D₁ G ∧ IsGeneric D₂ G := by
  classical
  have step : ∀ (n : ℕ) (q : P), ∃ s t : P, s ≤ q ∧ s ∈ D₁ n ∧ t ≤ s ∧ t ∈ D₂ n := by
    intro n q
    obtain ⟨s, hs, hs'⟩ := h₁ n q
    obtain ⟨t, ht, ht'⟩ := h₂ n s
    exact ⟨s, t, hs, hs', ht, ht'⟩
  choose s t hs hs' ht ht' using step
  let a : ℕ → P := Nat.rec p (fun n q => t n q)
  have ha : Antitone a := antitone_nat_of_succ_le fun n =>
    (ht n (a n)).trans (hs n (a n))
  let G : Set P := {q | ∃ n, a n ≤ q}
  have hp : p ∈ G := ⟨0, le_rfl⟩
  have hf : IsFilter G := by
    refine ⟨⟨p, hp⟩, ?_, ?_⟩
    · rintro q r ⟨n, hn⟩ hqr
      exact ⟨n, hn.trans hqr⟩
    · rintro q r ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨a (max m n), ⟨max m n, le_rfl⟩,
        (ha (le_max_left m n)).trans hm, (ha (le_max_right m n)).trans hn⟩
  exact ⟨G, hp, ⟨hf, fun n => ⟨s n (a n), ⟨n + 1, ht n (a n)⟩, hs' n (a n)⟩⟩,
    ⟨hf, fun n => ⟨a (n + 1), ⟨n + 1, le_rfl⟩, ht' n (a n)⟩⟩⟩

theorem real_agrees {G : Set CohenCond} (hG : IsFilter G)
    {p : CohenCond} (hp : p ∈ G) (i : ℕ) (hi : i < p.bits.length) :
    cohenReal G i = p.bits[i]'hi := by
  classical
  unfold cohenReal
  cases hb : p.bits[i]'hi
  · apply if_neg
    rintro ⟨q, hq, hj, htrue⟩
    obtain ⟨r, _, hrp, hrq⟩ := hG.2.2 hp hq
    have e₁ := (show p.bits <+: r.bits from hrp).getElem hi
    have e₂ := (show q.bits <+: r.bits from hrq).getElem hj
    have he := e₁.trans e₂.symm
    simp [hb, htrue] at he
  · exact if_pos ⟨p, hp, hi, hb⟩

theorem avoid (R : ℕ → ℕ → Bool) (p : CohenCond) :
    ∃ G : Set CohenCond, p ∈ G ∧ IsFilter G ∧
      (∀ (i : ℕ) (hi : i < p.bits.length), cohenReal G i = p.bits[i]'hi) ∧
      (∀ n : ℕ, cohenReal G ≠ R n) := by
  let D (n : ℕ) : Set CohenCond :=
    {q | ∃ (i : ℕ) (hi : i < q.bits.length), q.bits[i]'hi ≠ R n i}
  have hd : ∀ n, IsDense (D n) := by
    intro n q
    refine ⟨⟨q.bits ++ [!(R n q.bits.length)]⟩, ⟨_, rfl⟩, ?_⟩
    change ∃ (i : ℕ) (hi : i < (q.bits ++ [!(R n q.bits.length)]).length),
      (q.bits ++ [!(R n q.bits.length)])[i]'hi ≠ R n i
    refine ⟨q.bits.length, by simp, ?_⟩
    rw [List.getElem_append_right (Nat.le_refl _)]
    cases R n q.bits.length <;> simp
  obtain ⟨G, hp, hg, _⟩ := joint CohenCond D D hd hd p
  refine ⟨G, hp, hg.1, real_agrees hg.1 hp, ?_⟩
  intro n he
  obtain ⟨q, hq, i, hi, hne⟩ := hg.2 n
  exact hne ((real_agrees hg.1 hq i hi).symm.trans (congrFun he i))

def extendsBits (p : CohenCond) (x : ℕ → Bool) : Prop :=
  ∀ i (hi : i < p.bits.length), x i = p.bits[i]'hi

theorem forces_of_extensions (p : CohenCond) (X : Set (ℕ → Bool))
    (h : ∀ x, extendsBits p x → x ∈ X) : TildeForces p X := by
  exact ⟨fun _ => Set.univ, fun _ q => ⟨q, le_rfl, Set.mem_univ q⟩,
    fun G hG hp => h (cohenReal G) (real_agrees hG.1 hp)⟩

theorem open_decision (U : Set (ℕ → Bool)) (hU : IsOpen U) (p : CohenCond) :
    ∃ q : CohenCond, q ≤ p ∧ (TildeForces q U ∨ TildeForces q Uᶜ) := by
  classical
  by_cases ex : ∃ x ∈ U, extendsBits p x
  · obtain ⟨x, hx, hxp⟩ := ex
    obtain ⟨_, ⟨y, n, rfl⟩, hxy, hs⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hU
    let m := max n p.bits.length
    let q : CohenCond := ⟨List.ofFn (fun j : Fin m => x j)⟩
    have hlen : q.bits.length = m := List.length_ofFn
    have hbit (i : ℕ) (hi : i < q.bits.length) : q.bits[i]'hi = x i := List.getElem_ofFn hi
    have hqp : q ≤ p := by
      change p.bits <+: q.bits
      refine List.prefix_iff_getElem.mpr ⟨hlen ▸ le_max_right n p.bits.length, ?_⟩
      intro i hi
      rw [hbit]
      exact (hxp i hi).symm
    refine ⟨q, hqp, Or.inl (forces_of_extensions q U ?_)⟩
    intro z hz
    apply hs
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    have hm : i < q.bits.length := hlen ▸ hi.trans_le (le_max_left n p.bits.length)
    exact (hz i hm).trans ((hbit i hm).trans (PiNat.mem_cylinder_iff.mp hxy i hi))
  · exact ⟨p, le_rfl, Or.inr (forces_of_extensions p Uᶜ fun x hx h => ex ⟨x, h, hx⟩)⟩

end OMA.P_mo_485520

open OMA.P_mo_485520

theorem OMA.solution : type_of% @OMA.S_mo_485520.main := by
  refine ⟨joint, ?_, ?_, avoid, ?_, open_decision⟩
  · intro P Φ _ Gen Sat neg hF hg hn
    constructor
    · intro p q φ hqp h G hG hq
      exact h G hG ((hF G hG).2.1 hq hqp)
    · rintro p φ ⟨h, h'⟩
      obtain ⟨G, hG, hp⟩ := hg p
      exact (hn G hG φ).mp (h' G hG hp) (h G hG hp)
  · intro L U M N _ _ _ fM fN P Φ ιM ιN he GenM GenN SatM SatN neg φ ψ hg hn hM hN p
    rintro ⟨h, h'⟩
    have eqv : fM ∘ (![ιM p] : Fin 1 → M) = fN ∘ (![ιN p] : Fin 1 → N) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa using he p
    have hv := (fM.map_formula ψ ![ιM p]).mpr ((hM p).mp h)
    rw [eqv] at hv
    have h'' := (hN p).mpr ((fN.map_formula ψ ![ιN p]).mp hv)
    obtain ⟨G, hG, hp⟩ := hg p
    exact (hn G hG).mp (h' G hG hp) (h'' G hG hp)
  · rintro p X ⟨⟨D, hD, h⟩, ⟨E, hE, h'⟩⟩
    obtain ⟨G, hp, hd, he⟩ := joint CohenCond D E hD hE p
    exact h' G he hp (h G hd hp)
