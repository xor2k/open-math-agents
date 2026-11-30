import OMAStatements.S_mo_391410

open scoped BigOperators

namespace OMA.S_mo_391410.Aux

open Finset

lemma quot_equiv {X Y : Type*} (sX : Setoid X) (sY : Setoid Y) (R : X → Y → Prop)
    (h1 : ∀ x, ∃ y, R x y) (h2 : ∀ y, ∃ x, R x y)
    (h3 : ∀ x x' y y', R x y → R x' y' → (sX x x' ↔ sY y y'))
    (h4 : ∀ x y y', R x y → sY y y' → R x y') :
    ∃ e : Quotient sX ≃ Quotient sY, ∀ x y, R x y ↔ e (Quotient.mk _ x) = Quotient.mk _ y := by
  choose f hf using h1
  choose g hg using h2
  let F : Quotient sX → Quotient sY := Quotient.lift (fun x => Quotient.mk sY (f x))
    (fun a b hab => Quotient.sound ((h3 a b _ _ (hf a) (hf b)).1 hab))
  let G : Quotient sY → Quotient sX := Quotient.lift (fun y => Quotient.mk sX (g y))
    (fun a b hab => Quotient.sound ((h3 _ _ a b (hg a) (hg b)).2 hab))
  refine ⟨⟨F, G, ?_, ?_⟩, ?_⟩
  · intro q
    induction q using Quotient.ind with
    | _ x =>
      show Quotient.mk sX (g (f x)) = Quotient.mk sX x
      exact Quotient.sound ((h3 _ _ _ _ (hg (f x)) (hf x)).2 (Setoid.refl _))
  · intro q
    induction q using Quotient.ind with
    | _ y =>
      show Quotient.mk sY (f (g y)) = Quotient.mk sY y
      exact Quotient.sound ((h3 _ _ _ _ (hf (g y)) (hg y)).1 (Setoid.refl _))
  · intro x y
    show R x y ↔ Quotient.mk sY (f x) = Quotient.mk sY y
    rw [Quotient.eq]
    constructor
    · intro h
      exact (h3 _ _ _ _ (hf x) h).1 (Setoid.refl _)
    · intro h
      exact h4 _ _ _ (hf x) h

lemma third : thirdStageAllowsRepeat := by
  refine ⟨{0, 1}, {1, 2}, {0, 1}, ?_⟩
  decide

lemma mem_fc {α : Type*} (τ : Equiv.Perm α) (T : Finset α) (i : α) :
    i ∈ τ.finsetCongr T ↔ τ.symm i ∈ T := by
  simp [Equiv.finsetCongr_apply, Finset.mem_map_equiv]

lemma fc_symm_fc {α : Type*} (τ : Equiv.Perm α) (T : Finset α) :
    τ.symm.finsetCongr (τ.finsetCongr T) = T := by
  ext i; simp [mem_fc]

lemma fc_fc_symm {α : Type*} (τ : Equiv.Perm α) (T : Finset α) :
    τ.finsetCongr (τ.symm.finsetCongr T) = T := by
  ext i; simp [mem_fc]

def actP {n d : ℕ} (τ : Equiv.Perm (Fin n)) (m : Profile n d) : Profile n d :=
  ⟨fun T => m.1 (τ.symm.finsetCongr T), by
    obtain ⟨m, h0, hs, hsep⟩ := m
    refine ⟨?_, ?_, ?_⟩
    · simpa using h0
    · intro i
      rw [← Equiv.sum_comp τ.finsetCongr]
      simp only [mem_fc, fc_symm_fc]
      exact hs (τ.symm i)
    · intro i j hij
      obtain ⟨T, hT, hT'⟩ := hsep (τ.symm i) (τ.symm j) (by simpa using hij)
      refine ⟨τ.finsetCongr T, ?_, ?_⟩
      · show 0 < (m (τ.symm.finsetCongr (τ.finsetCongr T)) : ℕ)
        rw [fc_symm_fc]; exact hT
      · rw [mem_fc, mem_fc]; exact hT'⟩

lemma fc_one {n : ℕ} (T : Finset (Fin n)) : (1 : Equiv.Perm (Fin n)).symm.finsetCongr T = T := by
  ext i; rw [mem_fc]; rfl

lemma fc_mul {n : ℕ} (a b : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    (a * b).symm.finsetCongr T = b.symm.finsetCongr (a.symm.finsetCongr T) := by
  ext i; rw [mem_fc, mem_fc, mem_fc]; rfl

noncomputable instance instFT (n d : ℕ) : Fintype (Profile n d) := by
  classical
  unfold Profile
  infer_instance

instance instMA (n d : ℕ) : MulAction (Equiv.Perm (Fin n)) (Profile n d) where
  smul := actP
  one_smul m := by
    apply Subtype.ext; funext T
    show m.1 ((1 : Equiv.Perm (Fin n)).symm.finsetCongr T) = m.1 T
    rw [fc_one]
  mul_smul a b m := by
    apply Subtype.ext; funext T
    show m.1 ((a * b).symm.finsetCongr T) = m.1 (b.symm.finsetCongr (a.symm.finsetCongr T))
    rw [fc_mul]

lemma smul_val {n d : ℕ} (τ : Equiv.Perm (Fin n)) (m : Profile n d) (T : Finset (Fin n)) :
    (τ • m).1 T = m.1 (τ.symm.finsetCongr T) := rfl

lemma burnside_part (n d : ℕ) :
    Nat.card (Quotient (profileSetoid n d)) =
      (∑ σ : Equiv.Perm (Fin n), fixedProfiles n d σ) / n.factorial := by
  classical
  have hq : Quotient (profileSetoid n d) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Profile n d)) := by
    refine Quotient.congr (Equiv.refl _) ?_
    intro a b
    show (∃ σ : Equiv.Perm (Fin n), ∀ T, a.1 T = b.1 (σ.finsetCongr T)) ↔
      a ∈ MulAction.orbit _ b
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ⁻¹, ?_⟩
      apply Subtype.ext; funext T
      rw [smul_val, hσ]
      congr 1
    · rintro ⟨g, rfl⟩
      refine ⟨g⁻¹, fun T => ?_⟩
      rw [smul_val]
      congr 1
  have hfix : ∀ σ : Equiv.Perm (Fin n), fixedProfiles n d σ =
      Fintype.card (MulAction.fixedBy (Profile n d) σ) := by
    intro σ
    rw [fixedProfiles, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro m
    rw [MulAction.mem_fixedBy]
    constructor
    · intro h
      apply Subtype.ext; funext T
      rw [smul_val, h, fc_fc_symm]
    · intro h T
      have := congrArg (fun m' : Profile n d => m'.1 (σ.finsetCongr T)) h
      simp only [smul_val, fc_symm_fc] at this
      exact this
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Profile n d)
  simp only [hfix]
  rw [hb, Fintype.card_perm, Fintype.card_fin, Nat.mul_div_cancel _ (Nat.factorial_pos n),
    Nat.card_congr hq, Nat.card_eq_fintype_card]


variable {n d : ℕ}

def memb (C : FacetFamily n d) (l : Fin n ≃ {s // s ∈ C.1}) (v : Vertex n d) : Finset (Fin n) :=
  univ.filter (fun i => v ∈ (l i).1)

lemma mem_memb (C : FacetFamily n d) (l : Fin n ≃ {s // s ∈ C.1}) (v : Vertex n d) (i : Fin n) :
    i ∈ memb C l v ↔ v ∈ (l i).1 := by simp [memb]

def cnt (C : FacetFamily n d) (l : Fin n ≃ {s // s ∈ C.1}) (T : Finset (Fin n)) : ℕ :=
  (univ.filter (fun v => memb C l v = T)).card

lemma enc_iff (C : FacetFamily n d) (m : Profile n d) :
    Encodes C m ↔ ∃ l : Fin n ≃ {s // s ∈ C.1}, ∀ T : Finset (Fin n), T.Nonempty →
      cnt C l T = (m.1 T : ℕ) := Iff.rfl

lemma cnt_perm (C : FacetFamily n d) (l : Fin n ≃ {s // s ∈ C.1}) (τ : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) :
    (univ.filter (fun v => τ.finsetCongr (memb C l v) = T)).card =
      cnt C l (τ.symm.finsetCongr T) := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro rfl; rw [fc_symm_fc]
  · intro h; rw [h, fc_fc_symm]

lemma card_filter_equiv {α : Type*} [Fintype α] (e : α ≃ α) (p : α → Prop) [DecidablePred p] :
    (univ.filter (fun v => p (e v))).card = (univ.filter p).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext x
  simp [Finset.mem_map_equiv]

lemma enc_relabel (C : FacetFamily n d) (m m' : Profile n d) (h : Encodes C m)
    (hm : profileSetoid n d m m') : Encodes C m' := by
  obtain ⟨l, hl⟩ := (enc_iff _ _).1 h
  obtain ⟨τ, hτ⟩ := hm
  replace hτ : ∀ T, m.1 T = m'.1 (τ.finsetCongr T) := hτ
  refine ⟨τ.symm.trans l, fun T hT => ?_⟩
  have hmemb : ∀ v, memb C (τ.symm.trans l) v = τ.finsetCongr (memb C l v) := by
    intro v; ext j; rw [mem_memb, mem_fc, mem_memb]; rfl
  show cnt C (τ.symm.trans l) T = _
  unfold cnt
  simp only [hmemb]
  rw [cnt_perm, hl _ (by simpa [Equiv.finsetCongr_apply] using hT), hτ, fc_fc_symm]

lemma facet_of_face (C : FacetFamily n d) (s : Finset (Vertex n d)) (hs : s ∈ C.toComplex)
    (hc : s.card = d + 1) : s ∈ C.1 := by
  obtain ⟨_, t, ht, hst⟩ := hs
  have : s = t := Finset.eq_of_subset_of_card_le hst (by rw [C.2.2 t ht, hc])
  rw [this]; exact ht

lemma mem_toC (C : FacetFamily n d) (s : Finset (Vertex n d)) :
    s ∈ C.toComplex ↔ s.Nonempty ∧ ∃ t ∈ C.1, s ⊆ t := Iff.rfl

lemma facet_mem (C : FacetFamily n d) (t : Finset (Vertex n d)) (ht : t ∈ C.1) :
    t ∈ C.toComplex := by
  refine ⟨?_, t, ht, subset_refl _⟩
  rw [← Finset.card_pos, C.2.2 t ht]; omega

lemma enc_fwd (C C' : FacetFamily n d) (m m' : Profile n d) (h : Encodes C m) (h' : Encodes C' m')
    (hc : complexSetoid n d C C') : profileSetoid n d m m' := by
  obtain ⟨l, hl⟩ := (enc_iff _ _).1 h
  obtain ⟨l', hl'⟩ := (enc_iff _ _).1 h'
  obtain ⟨σ, hσ⟩ := hc
  replace hσ : ∀ s, (s ∈ C.toComplex) = (σ.finsetCongr s ∈ C'.toComplex) := hσ
  have hmap : ∀ t ∈ C.1, σ.finsetCongr t ∈ C'.1 := by
    intro t ht
    apply facet_of_face
    · rw [← hσ]; exact facet_mem C t ht
    · rw [Equiv.finsetCongr_apply, Finset.card_map, C.2.2 t ht]
  have hmap' : ∀ t ∈ C'.1, σ.symm.finsetCongr t ∈ C.1 := by
    intro t ht
    apply facet_of_face
    · rw [hσ, fc_fc_symm]; exact facet_mem C' t ht
    · rw [Equiv.finsetCongr_apply, Finset.card_map, C'.2.2 t ht]
  let φ : {s // s ∈ C.1} ≃ {s // s ∈ C'.1} :=
    ⟨fun t => ⟨σ.finsetCongr t.1, hmap _ t.2⟩, fun t => ⟨σ.symm.finsetCongr t.1, hmap' _ t.2⟩,
      fun t => Subtype.ext (fc_symm_fc σ t.1), fun t => Subtype.ext (fc_fc_symm σ t.1)⟩
  let τ : Equiv.Perm (Fin n) := l.trans (φ.trans l'.symm)
  have hl'τ : ∀ i, (l' (τ i)).1 = σ.finsetCongr (l i).1 := by
    intro i
    simp [τ, φ]
  have key : ∀ v, memb C' l' (σ v) = τ.finsetCongr (memb C l v) := by
    intro v; ext j
    rw [mem_memb, mem_fc, mem_memb]
    have := hl'τ (τ.symm j)
    rw [Equiv.apply_symm_apply] at this
    rw [this, mem_fc, Equiv.symm_apply_apply]
  refine ⟨τ, fun T => ?_⟩
  show m.1 T = m'.1 (τ.finsetCongr T)
  apply Fin.ext
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT
    have h0 : τ.finsetCongr (∅ : Finset (Fin n)) = ∅ := by simp [Equiv.finsetCongr_apply]
    rw [h0, m.2.1, m'.2.1]
  · rw [← hl T hT, ← hl' _ (by simpa [Equiv.finsetCongr_apply] using hT)]
    unfold cnt
    rw [← card_filter_equiv σ (fun v => memb C' l' v = τ.finsetCongr T)]
    simp only [key]
    rw [cnt_perm, fc_symm_fc]
    rfl


lemma enc_bwd (C C' : FacetFamily n d) (m m' : Profile n d) (h : Encodes C m) (h' : Encodes C' m')
    (hm : profileSetoid n d m m') : complexSetoid n d C C' := by
  classical
  obtain ⟨l, hl⟩ := (enc_iff _ _).1 h
  obtain ⟨l', hl'⟩ := (enc_iff _ _).1 h'
  obtain ⟨τ, hτ⟩ := hm
  replace hτ : ∀ T, m.1 T = m'.1 (τ.finsetCongr T) := hτ
  let f : Vertex n d → Finset (Fin n) := fun v => τ.finsetCongr (memb C l v)
  let g : Vertex n d → Finset (Fin n) := fun v => memb C' l' v
  have hne : ∀ c : Finset (Fin n), c ≠ ∅ →
      (univ.filter (fun v => f v = c)).card = (univ.filter (fun v => g v = c)).card := by
    intro c hc
    have hc' : c.Nonempty := Finset.nonempty_iff_ne_empty.2 hc
    show (univ.filter (fun v => τ.finsetCongr (memb C l v) = c)).card = cnt C' l' c
    rw [cnt_perm, hl _ (by simpa [Equiv.finsetCongr_apply] using hc'), hτ, fc_fc_symm,
      hl' c hc']
  have hall : ∀ c : Finset (Fin n),
      (univ.filter (fun v => f v = c)).card = (univ.filter (fun v => g v = c)).card := by
    intro c
    by_cases hc : c = ∅
    · subst hc
      have e1 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Vertex n d)))
        (t := (univ : Finset (Finset (Fin n)))) (f := f) (fun _ _ => mem_univ _)
      have e2 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Vertex n d)))
        (t := (univ : Finset (Finset (Fin n)))) (f := g) (fun _ _ => mem_univ _)
      rw [← Finset.add_sum_erase _ _ (mem_univ ∅)] at e1 e2
      have : ∑ x ∈ univ.erase (∅ : Finset (Fin n)), (univ.filter (fun v => f v = x)).card =
          ∑ x ∈ univ.erase (∅ : Finset (Fin n)), (univ.filter (fun v => g v = x)).card := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hne x (Finset.ne_of_mem_erase hx)
      omega
    · exact hne c hc
  let e : ∀ c, {v // f v = c} ≃ {v // g v = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hall c)
  let σ : Equiv.Perm (Vertex n d) := Equiv.ofFiberEquiv e
  have hσ : ∀ v, memb C' l' (σ v) = τ.finsetCongr (memb C l v) := fun v => Equiv.ofFiberEquiv_map e v
  have key : ∀ i, (l' (τ i)).1 = σ.finsetCongr (l i).1 := by
    intro i
    ext w
    rw [mem_fc, ← mem_memb, ← mem_memb]
    have := hσ (σ.symm w)
    rw [Equiv.apply_symm_apply] at this
    rw [this, mem_fc, Equiv.symm_apply_apply]
  refine ⟨σ, fun s => propext ?_⟩
  show s ∈ C.toComplex ↔ σ.finsetCongr s ∈ C'.toComplex
  rw [mem_toC, mem_toC]
  constructor
  · rintro ⟨hs, t, ht, hst⟩
    refine ⟨by simpa [Equiv.finsetCongr_apply] using hs, (l' (τ (l.symm ⟨t, ht⟩))).1,
      (l' _).2, ?_⟩
    rw [key, Equiv.apply_symm_apply]
    simp only [Equiv.finsetCongr_apply]
    exact Finset.map_subset_map.2 hst
  · rintro ⟨hs, t, ht, hst⟩
    refine ⟨by simpa [Equiv.finsetCongr_apply] using hs, (l (τ.symm (l'.symm ⟨t, ht⟩))).1,
      (l _).2, ?_⟩
    have := key (τ.symm (l'.symm ⟨t, ht⟩))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    simp only at this
    rw [this] at hst
    simp only [Equiv.finsetCongr_apply] at hst
    exact Finset.map_subset_map.1 hst


lemma enc_exists (C : FacetFamily n d) : ∃ m, Encodes C m := by
  classical
  have hcard : Fintype.card (Fin n) = Fintype.card {s // s ∈ C.1} := by
    rw [Fintype.card_fin, Fintype.card_coe, C.2.1]
  let l := Fintype.equivOfCardEq hcard
  have hfc : ∀ i, (l i).1.card = d + 1 := fun i => C.2.2 _ (l i).2
  have hbound : ∀ T : Finset (Fin n), T ≠ ∅ → cnt C l T < d + 2 := by
    intro T hT
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hT
    have : univ.filter (fun v => memb C l v = T) ⊆ (l i).1 := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      rw [← mem_memb, hv]; exact hi
    have := Finset.card_le_card this
    unfold cnt; rw [hfc] at this; omega
  let mf : Finset (Fin n) → Fin (d + 2) := fun T =>
    ⟨if T = ∅ then 0 else cnt C l T, by
      split_ifs with h
      · omega
      · exact hbound T h⟩
  have hmf : ∀ T, T ≠ ∅ → (mf T : ℕ) = cnt C l T := by
    intro T hT
    show (if T = ∅ then 0 else cnt C l T) = cnt C l T
    rw [if_neg hT]
  have hsum : ∀ i, (∑ T : Finset (Fin n), if i ∈ T then (mf T : ℕ) else 0) = d + 1 := by
    intro i
    have e1 : ∀ T : Finset (Fin n),
        (if i ∈ T then (mf T : ℕ) else 0) = if i ∈ T then cnt C l T else 0 := by
      intro T; split_ifs with h1
      · exact hmf T (Finset.ne_empty_of_mem h1)
      · rfl
    simp only [e1]
    rw [← Finset.sum_filter]
    have := Finset.card_eq_sum_card_fiberwise (s := univ.filter (fun v => i ∈ memb C l v))
      (t := univ.filter (fun T : Finset (Fin n) => i ∈ T)) (f := memb C l)
      (by intro v hv; simpa using hv)
    have hs : univ.filter (fun v => i ∈ memb C l v) = (l i).1 := by ext v; simp [mem_memb]
    rw [hs, hfc] at this
    refine Eq.trans ?_ this.symm
    apply Finset.sum_congr rfl
    intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    unfold cnt
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨(mem_memb _ _ _ _).1 (h ▸ hT), h⟩
    · rintro ⟨_, h⟩; exact h
  have hsep : ∀ i j : Fin n, i ≠ j → ∃ T, 0 < (mf T : ℕ) ∧ ¬(i ∈ T ↔ j ∈ T) := by
    intro i j hij
    have hne : (l i).1 ≠ (l j).1 := fun h => hij (l.injective (Subtype.ext h))
    obtain ⟨v, hvi, hvj⟩ : ∃ v ∈ (l i).1, v ∉ (l j).1 := by
      by_contra hc
      push_neg at hc
      exact hne (Finset.eq_of_subset_of_card_le hc (by rw [hfc, hfc]))
    refine ⟨memb C l v, ?_, ?_⟩
    · have hT : memb C l v ≠ ∅ := Finset.ne_empty_of_mem ((mem_memb _ _ _ _).2 hvi)
      rw [hmf _ hT]
      unfold cnt
      exact Finset.card_pos.2 ⟨v, by simp⟩
    · rw [mem_memb, mem_memb]; tauto
  refine ⟨⟨mf, ?_, hsum, hsep⟩, (enc_iff _ _).2 ⟨l, fun T hT => ?_⟩⟩
  · show (if (∅ : Finset (Fin n)) = ∅ then 0 else cnt C l ∅) = 0
    rw [if_pos rfl]
  · exact (hmf T (Finset.nonempty_iff_ne_empty.1 hT)).symm

lemma enc_surj (m : Profile n d) : ∃ C, Encodes C m := by
  classical
  obtain ⟨mv, h0, hs, hsep⟩ := m
  let I := Σ T : Finset (Fin n), Fin (mv T)
  have hI : Fintype.card I ≤ Fintype.card (Vertex n d) := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    calc ∑ T, (mv T : ℕ) ≤ ∑ T : Finset (Fin n), T.card * (mv T : ℕ) := by
          apply Finset.sum_le_sum
          intro T _
          rcases T.eq_empty_or_nonempty with h | h
          · subst h; simp [h0]
          · exact Nat.le_mul_of_pos_left _ h.card_pos
      _ = ∑ T : Finset (Fin n), ∑ i : Fin n, if i ∈ T then (mv T : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          simp [Finset.sum_ite_mem]
      _ = ∑ i : Fin n, ∑ T : Finset (Fin n), if i ∈ T then (mv T : ℕ) else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, (d + 1) := Finset.sum_congr rfl (fun i _ => hs i)
      _ = n * (d + 1) := by simp
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hI
  let facet : Fin n → Finset (Vertex n d) := fun i => (univ.filter (fun x : I => i ∈ x.1)).map ι
  have mem_facet : ∀ i x, ι x ∈ facet i ↔ i ∈ x.1 := by
    intro i x; simp [facet, Finset.mem_map']
  have card_facet : ∀ i, (facet i).card = d + 1 := by
    intro i
    rw [Finset.card_map, ← hs i]
    have : univ.filter (fun x : I => i ∈ x.1) =
        (univ.filter (fun T : Finset (Fin n) => i ∈ T)).sigma (fun T => univ) := by
      ext x; rw [Finset.mem_sigma]; simp
    rw [this, Finset.card_sigma, Finset.sum_filter]
    simp
  have facet_inj : Function.Injective facet := by
    intro i j hij
    by_contra hne
    obtain ⟨T, hT, hT'⟩ := hsep i j hne
    have h1 := mem_facet i ⟨T, ⟨0, hT⟩⟩
    have h2 := mem_facet j ⟨T, ⟨0, hT⟩⟩
    rw [hij] at h1
    exact hT' (h1.symm.trans h2)
  let F : Finset (Finset (Vertex n d)) := univ.image facet
  let C : FacetFamily n d := ⟨F, by
      rw [Finset.card_image_of_injective _ facet_inj, card_univ, Fintype.card_fin], by
      intro s hs
      simp only [F, mem_image] at hs
      obtain ⟨i, _, rfl⟩ := hs
      exact card_facet i⟩
  let l : Fin n ≃ {s // s ∈ C.1} := Equiv.ofBijective
    (fun i => ⟨facet i, mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun i j h => facet_inj (congrArg Subtype.val h), fun s => by
      obtain ⟨i, _, hi⟩ := mem_image.1 s.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hl : ∀ i, (l i).1 = facet i := fun i => rfl
  refine ⟨C, (enc_iff _ _).2 ⟨l, fun T hT => ?_⟩⟩
  have hmembι : ∀ x : I, memb C l (ι x) = x.1 := by
    intro x; ext i; rw [mem_memb, hl, mem_facet]
  have hrange : ∀ v, memb C l v = T → ∃ x, ι x = v := by
    intro v hv
    obtain ⟨i, hi⟩ := hT
    rw [← hv, mem_memb, hl] at hi
    simp only [facet, Finset.mem_map] at hi
    obtain ⟨x, _, hx⟩ := hi
    exact ⟨x, hx⟩
  unfold cnt
  have e1 : univ.filter (fun v => memb C l v = T) = (univ.filter (fun x : I => x.1 = T)).map ι := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hv
      obtain ⟨x, rfl⟩ := hrange v hv
      exact ⟨x, by rw [hmembι] at hv; exact hv, rfl⟩
    · rintro ⟨x, hx, rfl⟩; rw [hmembι, hx]
  rw [e1, Finset.card_map]
  have e2 : univ.filter (fun x : I => x.1 = T) =
      ({T} : Finset (Finset (Fin n))).sigma (fun T => univ) := by
    ext x; rw [Finset.mem_sigma]; simp
  rw [e2, Finset.card_sigma, Finset.sum_singleton, card_univ, Fintype.card_fin]

end OMA.S_mo_391410.Aux

open OMA.S_mo_391410 OMA.S_mo_391410.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_391410.main := by
  refine ⟨fun n d => ?_, third⟩
  obtain ⟨e, he⟩ := quot_equiv (complexSetoid n d) (profileSetoid n d) Encodes enc_exists
    enc_surj (fun x x' y y' h h' => ⟨enc_fwd x x' y y' h h', enc_bwd x x' y y' h h'⟩)
    (fun x y y' h hm => enc_relabel x y y' h hm)
  refine ⟨⟨e, he⟩, ?_⟩
  rw [Nat.card_congr e, burnside_part]
