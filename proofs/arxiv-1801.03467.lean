import OMAStatements.S_arxiv_1801_03467

open OMA.S_arxiv_1801_03467

namespace OMA.P_arxiv_1801_03467

section Transport

noncomputable def compProductOn {α R : Type*} [DecidableEq α] [CommRing R]
    (A B : ℕ → R) (S : Finset α) : R :=
  ∑ π : Finpartition S, A π.parts.card * ∏ b ∈ π.parts, B b.card

lemma compProduct_eq_compProductOn {R : Type} [CommRing R]
    (A B : ℕ → R) (n : ℕ) :
    compProduct A B n = compProductOn A B (Finset.univ : Finset (Fin n)) :=
  rfl

def mapSub {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (p : Finset α) : Finset β :=
  (S.attach.filter (fun x => x.1 ∈ p)).image (fun x => (e x).1)

lemma mapSub_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (p : Finset α) :
    mapSub e p ⊆ T := by
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨x, _, rfl⟩
  exact (e x).2

lemma mem_mapSub_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (p : Finset α) (y : β) :
    y ∈ mapSub e p ↔ ∃ hy : y ∈ T, (e.symm ⟨y, hy⟩).1 ∈ p := by
  constructor
  · intro hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    refine ⟨(e x).2, ?_⟩
    simpa using hx.2
  · rintro ⟨hy, hx⟩
    refine Finset.mem_image.2 ⟨e.symm ⟨y, hy⟩, ?_, ?_⟩
    · simp [hx]
    · simp

lemma card_mapSub {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) {p : Finset α} (hp : p ⊆ S) :
    (mapSub e p).card = p.card := by
  unfold mapSub
  rw [Finset.card_image_of_injective]
  · refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun x₁ _ x₂ _ h => Subtype.ext h) ?_
    intro x hxp
    exact ⟨⟨x, hp hxp⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hxp⟩, rfl⟩
  · intro x₁ x₂ h
    exact e.injective (Subtype.ext h)

lemma mapSub_symm_mapSub {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) {p : Finset α} (hp : p ⊆ S) :
    mapSub e.symm (mapSub e p) = p := by
  ext x
  rw [mem_mapSub_iff]
  constructor
  · rintro ⟨hx, h⟩
    rw [mem_mapSub_iff] at h
    rcases h with ⟨hy, h'⟩
    simpa using h'
  · intro hxp
    have hx : x ∈ S := hp hxp
    refine ⟨hx, ?_⟩
    rw [mem_mapSub_iff]
    refine ⟨(e ⟨x, hx⟩).2, ?_⟩
    simpa using hxp

def mapFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (P : Finpartition S) : Finpartition T :=
  Finpartition.ofExistsUnique (P.parts.image (mapSub e))
    (by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨p, _, rfl⟩
      exact mapSub_subset e p)
    (by
      intro y hy
      have huniq := P.existsUnique_mem (e.symm ⟨y, hy⟩).2
      rcases huniq with ⟨p, ⟨hp, hxp⟩, hpuniq⟩
      refine ⟨mapSub e p, ⟨Finset.mem_image_of_mem _ hp, ?_⟩, ?_⟩
      · rw [mem_mapSub_iff]
        exact ⟨hy, hxp⟩
      · rintro q ⟨hq, hyq⟩
        rcases Finset.mem_image.1 hq with ⟨p', hp', rfl⟩
        rw [mem_mapSub_iff] at hyq
        rcases hyq with ⟨hy', hxp'⟩
        have heq : p' = p := hpuniq p' ⟨hp', hxp'⟩
        rw [heq])
    (by
      intro hmem
      rcases Finset.mem_image.1 hmem with ⟨p, hp, hpe⟩
      have hc : (mapSub e p).card = p.card := card_mapSub e (P.le hp)
      rw [hpe, Finset.card_empty] at hc
      exact P.ne_empty hp (Finset.card_eq_zero.1 hc.symm))

lemma mapFinpartition_symm_mapFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (P : Finpartition S) :
    mapFinpartition e.symm (mapFinpartition e P) = P := by
  ext p
  simp only [mapFinpartition, Finpartition.ofExistsUnique_parts, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨p', hp', rfl⟩, rfl⟩
    rwa [mapSub_symm_mapSub e (P.le hp')]
  · intro hp
    exact ⟨mapSub e p, ⟨p, hp, rfl⟩, mapSub_symm_mapSub e (P.le hp)⟩

def finpartitionEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) : Finpartition S ≃ Finpartition T where
  toFun := mapFinpartition e
  invFun := mapFinpartition e.symm
  left_inv := mapFinpartition_symm_mapFinpartition e
  right_inv := mapFinpartition_symm_mapFinpartition e.symm

lemma card_parts_mapFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (P : Finpartition S) :
    (mapFinpartition e P).parts.card = P.parts.card := by
  simp only [mapFinpartition, Finpartition.ofExistsUnique_parts]
  refine Finset.card_image_of_injOn ?_
  intro p₁ hp₁ p₂ hp₂ h
  have h1 := mapSub_symm_mapSub e (P.le hp₁)
  have h2 := mapSub_symm_mapSub e (P.le hp₂)
  rw [← h1, h, h2]

lemma prod_mapFinpartition {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (P : Finpartition S) (B : ℕ → R) :
    ∏ b ∈ (mapFinpartition e P).parts, B b.card = ∏ b ∈ P.parts, B b.card := by
  simp only [mapFinpartition, Finpartition.ofExistsUnique_parts]
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl ?_
    intro p hp
    rw [card_mapSub e (P.le hp)]
  · intro p₁ hp₁ p₂ hp₂ h
    have h1 := mapSub_symm_mapSub e (P.le hp₁)
    have h2 := mapSub_symm_mapSub e (P.le hp₂)
    rw [← h1, h, h2]

lemma compProductOn_congr {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (A B : ℕ → R) :
    compProductOn A B S = compProductOn A B T := by
  unfold compProductOn
  refine Fintype.sum_equiv (finpartitionEquiv e) _ _ ?_
  intro P
  simp only [finpartitionEquiv, Equiv.coe_fn_mk, card_parts_mapFinpartition, prod_mapFinpartition]

def univFinEquiv (n : ℕ) : (Finset.univ : Finset (Fin n)) ≃ Fin n where
  toFun x := x.1
  invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma compProductOn_eq_compProduct {α : Type*} {R : Type} [DecidableEq α] [CommRing R]
    (A B : ℕ → R) (S : Finset α) :
    compProductOn A B S = compProduct A B S.card := by
  rw [compProduct_eq_compProductOn]
  exact compProductOn_congr (S.equivFin.trans (univFinEquiv S.card).symm) A B

end Transport

section BasicLaws

lemma goodwillieDeriv_X (R : Type) [CommRing R] (n : ℕ) :
    goodwillieDeriv (Polynomial.X : Polynomial R) n = idDeriv R n := by
  unfold goodwillieDeriv idDeriv
  rcases n with _ | _ | k
  · simp
  · simp
  · rw [Polynomial.iterate_derivative_X (by omega)]
    simp

lemma prod_idDeriv_eq_ite {R : Type} [CommRing R] (n : ℕ)
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (∏ b ∈ π.parts, idDeriv R b.card) = if π = ⊥ then 1 else 0 := by
  split_ifs with hπ
  · subst hπ
    refine Finset.prod_eq_one ?_
    intro b hb
    rcases Finpartition.mem_bot_iff.1 hb with ⟨x, _, rfl⟩
    simp [idDeriv]
  · by_cases hall : ∀ b ∈ π.parts, b.card = 1
    · exfalso
      apply hπ
      ext b
      rw [Finpartition.mem_bot_iff]
      constructor
      · intro hb
        rcases Finset.card_eq_one.1 (hall b hb) with ⟨x, rfl⟩
        exact ⟨x, Finset.mem_univ x, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hpx : π.part x ∈ π.parts := π.part_mem.2 hx
        rcases Finset.card_eq_one.1 (hall (π.part x) hpx) with ⟨y, hy⟩
        have hmem : x ∈ ({y} : Finset (Fin n)) := hy ▸ π.mem_part hx
        rw [Finset.mem_singleton] at hmem
        subst hmem
        rwa [← hy]
    · push_neg at hall
      rcases hall with ⟨b, hb, hbc⟩
      exact Finset.prod_eq_zero hb (by simp [idDeriv, hbc])

lemma compProduct_idDeriv_right (R : Type) [CommRing R] (A : ℕ → R) (n : ℕ) :
    compProduct A (idDeriv R) n = A n := by
  unfold compProduct
  simp_rw [prod_idDeriv_eq_ite, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [Finpartition.card_bot]

lemma compProduct_idDeriv_left (R : Type) [CommRing R] (A : ℕ → R) (n : ℕ) (hA0 : A 0 = 0) :
    compProduct (idDeriv R) A n = A n := by
  unfold compProduct
  rcases n with _ | m
  · have huniq : ∀ π : Finpartition (Finset.univ : Finset (Fin 0)), π = ⊥ := by
      intro π
      ext b
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
      rw [Finpartition.parts_eq_empty_iff.2 hempty, Finpartition.parts_eq_empty_iff.2 hempty]
    rw [Fintype.sum_eq_single (⊥ : Finpartition (Finset.univ : Finset (Fin 0)))
      (fun π hne => (hne (huniq π)).elim)]
    have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.2 Finset.univ_eq_empty
    simp [hbot, idDeriv, hA0]
  · set U : Finset (Fin (m + 1)) := Finset.univ
    have hUne : U ≠ ⊥ := by
      intro h
      have h0 : (0 : Fin (m + 1)) ∈ U := Finset.mem_univ 0
      rw [h] at h0
      exact Finset.notMem_empty _ h0
    let topP : Finpartition U := Finpartition.indiscrete hUne
    have hide : ∀ π : Finpartition U, idDeriv R π.parts.card = if π = topP then 1 else 0 := by
      intro π
      by_cases hπ : π = topP
      · subst hπ
        simp [topP, idDeriv]
      · have hc : π.parts.card ≠ 1 := by
          intro h1
          apply hπ
          rcases Finset.card_eq_one.1 h1 with ⟨b, hb⟩
          have hbu : b = U := by
            have hs := π.sup_parts
            rw [hb, Finset.sup_singleton] at hs
            exact hs
          ext x
          simp [topP, hb, hbu]
        simp [idDeriv, hc, hπ]
    simp_rw [hide, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [topP, U]

end BasicLaws

section Associativity

lemma finpartition_heq {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (hS : S₁ = S₂) (P₁ : Finpartition S₁) (P₂ : Finpartition S₂)
    (hp : P₁.parts = P₂.parts) : HEq P₁ P₂ := by
  subst hS
  exact heq_of_eq (Finpartition.ext hp)

lemma mem_sigma_part_of_mem_sup {α : Type*} [DecidableEq α] {S : Finset α}
    (π : Finpartition S) {d : Finset (Finset α)} (hd : d ⊆ π.parts)
    {b : Finset α} (hb : b ∈ π.parts) (hbd : b ⊆ d.sup id) : b ∈ d := by
  rcases π.nonempty_of_mem_parts hb with ⟨x, hxb⟩
  have hxs : x ∈ d.sup id := hbd hxb
  rw [Finset.mem_sup] at hxs
  rcases hxs with ⟨b', hb'd, hxb'⟩
  have hb' : b' ∈ π.parts := hd hb'd
  have heq : b = b' := π.eq_of_mem_parts hb hb' hxb hxb'
  rwa [heq]

lemma sup_filter_sub_eq {α : Type*} [DecidableEq α] {S : Finset α}
    (π : Finpartition S) {d : Finset (Finset α)} (hd : d ⊆ π.parts) :
    π.parts.filter (fun b => b ⊆ d.sup id) = d := by
  ext b
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hb, hbd⟩
    exact mem_sigma_part_of_mem_sup π hd hb hbd
  · intro hbd
    exact ⟨hd hbd, Finset.le_sup (f := id) hbd⟩

def assocToRho {α : Type*} [DecidableEq α] {S : Finset α}
    (π : Finpartition S) (σ : Finpartition π.parts) : Finpartition S :=
  Finpartition.ofExistsUnique (σ.parts.image (fun d => d.sup id))
    (by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨d, hd, rfl⟩
      intro x hx
      rw [Finset.mem_sup] at hx
      rcases hx with ⟨b, hbd, hxb⟩
      exact π.le (σ.le hd hbd) hxb)
    (by
      intro x hx
      have huniqπ := π.existsUnique_mem hx
      rcases huniqπ with ⟨b, ⟨hb, hxb⟩, _⟩
      have huniqσ := σ.existsUnique_mem hb
      rcases huniqσ with ⟨d, ⟨hd, hbd⟩, hduniq⟩
      refine ⟨d.sup id, ⟨Finset.mem_image_of_mem _ hd, ?_⟩, ?_⟩
      · exact Finset.mem_sup.2 ⟨b, hbd, hxb⟩
      · rintro u ⟨hu, hxu⟩
        rcases Finset.mem_image.1 hu with ⟨d', hd', rfl⟩
        rw [Finset.mem_sup] at hxu
        rcases hxu with ⟨b', hb'd', hxb'⟩
        have hb' : b' ∈ π.parts := σ.le hd' hb'd'
        have hbb' : b' = b := π.eq_of_mem_parts hb' hb hxb' hxb
        rw [hbb'] at hb'd'
        have hdd' : d' = d := hduniq d' ⟨hd', hb'd'⟩
        rw [hdd'])
    (by
      intro hmem
      rcases Finset.mem_image.1 hmem with ⟨d, hd, hde⟩
      rcases σ.nonempty_of_mem_parts hd with ⟨b, hbd⟩
      have hb : b ∈ π.parts := σ.le hd hbd
      rcases π.nonempty_of_mem_parts hb with ⟨x, hxb⟩
      have hx : x ∈ d.sup id := Finset.mem_sup.2 ⟨b, hbd, hxb⟩
      rw [hde] at hx
      exact Finset.notMem_empty x hx)

def assocToTau {α : Type*} [DecidableEq α] {S : Finset α}
    (π : Finpartition S) (σ : Finpartition π.parts)
    (u : (assocToRho π σ).parts) : Finpartition u.1 :=
  π.ofSubset (parts := π.parts.filter (fun b => b ⊆ u.1)) (Finset.filter_subset _ _) (by
    have hu := u.2
    simp only [assocToRho, Finpartition.ofExistsUnique_parts, Finset.mem_image] at hu
    rcases hu with ⟨d, hd, hdu⟩
    rw [← hdu, sup_filter_sub_eq π (σ.le hd)])

def assocInvPi {α : Type*} [DecidableEq α] {S : Finset α}
    (ρ : Finpartition S) (τ : ∀ u : ρ.parts, Finpartition u.1) : Finpartition S :=
  ρ.bind (fun u hu => τ ⟨u, hu⟩)

def assocInvSigma {α : Type*} [DecidableEq α] {S : Finset α}
    (ρ : Finpartition S) (τ : ∀ u : ρ.parts, Finpartition u.1) :
    Finpartition (assocInvPi ρ τ).parts :=
  Finpartition.ofExistsUnique (ρ.parts.attach.image (fun u => (τ u).parts))
    (by
      intro d hd
      rcases Finset.mem_image.1 hd with ⟨u, _, rfl⟩
      intro b hb
      exact (Finpartition.mem_bind (P := ρ) (Q := fun u hu => τ ⟨u, hu⟩)).2 ⟨u.1, u.2, hb⟩)
    (by
      intro b hb
      rw [assocInvPi, Finpartition.mem_bind] at hb
      rcases hb with ⟨u, hu, hbu⟩
      refine ⟨(τ ⟨u, hu⟩).parts, ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hbu⟩, ?_⟩
      rintro d ⟨hd, hbd⟩
      rcases Finset.mem_image.1 hd with ⟨v, _, rfl⟩
      rcases (τ v).nonempty_of_mem_parts hbd with ⟨x, hxb⟩
      have hxu : x ∈ u := (τ ⟨u, hu⟩).le hbu hxb
      have hxv : x ∈ v.1 := (τ v).le hbd hxb
      have huv : v.1 = u := ρ.eq_of_mem_parts v.2 hu hxv hxu
      have hv : v = ⟨u, hu⟩ := Subtype.ext huv
      rw [hv])
    (by
      intro hmem
      rcases Finset.mem_image.1 hmem with ⟨u, _, hue⟩
      have hus := (τ u).sup_parts
      rw [hue, Finset.sup_empty] at hus
      exact ρ.ne_empty u.2 hus.symm)

def assocEquiv {α : Type*} [DecidableEq α] (S : Finset α) :
    (Σ π : Finpartition S, Finpartition π.parts) ≃
      (Σ ρ : Finpartition S, ∀ u : ρ.parts, Finpartition u.1) where
  toFun x := ⟨assocToRho x.1 x.2, assocToTau x.1 x.2⟩
  invFun y := ⟨assocInvPi y.1 y.2, assocInvSigma y.1 y.2⟩
  left_inv x := by
    rcases x with ⟨π, σ⟩
    have hπ : assocInvPi (assocToRho π σ) (assocToTau π σ) = π := by
      ext b
      rw [assocInvPi, Finpartition.mem_bind]
      constructor
      · rintro ⟨u, hu, hb⟩
        exact (Finset.mem_filter.1 hb).1
      · intro hb
        have huniq := σ.existsUnique_mem hb
        rcases huniq with ⟨d, ⟨hd, hbd⟩, _⟩
        refine ⟨d.sup id, ?_, ?_⟩
        · simp only [assocToRho, Finpartition.ofExistsUnique_parts, Finset.mem_image]
          exact ⟨d, hd, rfl⟩
        · simp only [assocToTau, Finpartition.ofSubset_parts, Finset.mem_filter]
          exact ⟨hb, Finset.le_sup (f := id) hbd⟩
    refine Sigma.ext hπ ?_
    refine finpartition_heq (by dsimp only; rw [hπ]) _ _ ?_
    ext d
    simp only [assocInvSigma, Finpartition.ofExistsUnique_parts, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [assocToRho, Finpartition.ofExistsUnique_parts, Finset.mem_image] at hu
      rcases hu with ⟨d', hd', rfl⟩
      simpa [assocToTau, sup_filter_sub_eq π (σ.le hd')] using hd'
    · intro hd
      refine ⟨d.sup id, ?_, ?_⟩
      · simp only [assocToRho, Finpartition.ofExistsUnique_parts, Finset.mem_image]
        exact ⟨d, hd, rfl⟩
      · rw [assocToTau, Finpartition.ofSubset_parts]
        exact sup_filter_sub_eq π (σ.le hd)
  right_inv y := by
    rcases y with ⟨ρ, τ⟩
    have hρ : assocToRho (assocInvPi ρ τ) (assocInvSigma ρ τ) = ρ := by
      ext u
      simp only [assocToRho, assocInvSigma, Finpartition.ofExistsUnique_parts, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨d, ⟨v, hv, rfl⟩, rfl⟩
        simpa only [(τ ⟨v, hv⟩).sup_parts] using hv
      · intro hu
        exact ⟨(τ ⟨u, hu⟩).parts, ⟨u, hu, rfl⟩, (τ ⟨u, hu⟩).sup_parts⟩
    refine Sigma.ext hρ ?_
    have hparts : ∀ (u : (assocToRho (assocInvPi ρ τ) (assocInvSigma ρ τ)).parts),
        (assocToTau (assocInvPi ρ τ) (assocInvSigma ρ τ) u).parts =
          (τ ⟨u.1, Eq.mp (congrArg (fun X => u.1 ∈ X.parts) hρ) u.2⟩).parts := by
      intro u
      have hu : u.1 ∈ ρ.parts := Eq.mp (congrArg (fun X => u.1 ∈ X.parts) hρ) u.2
      simp only [assocToTau, Finpartition.ofSubset_parts]
      ext b
      rw [Finset.mem_filter]
      dsimp only [assocInvPi]
      rw [Finpartition.mem_bind]
      constructor
      · rintro ⟨⟨v, hv, hbv⟩, hvu⟩
        rcases (τ ⟨v, hv⟩).nonempty_of_mem_parts hbv with ⟨x, hxb⟩
        have hxv : x ∈ v := (τ ⟨v, hv⟩).le hbv hxb
        have hxu : x ∈ u.1 := hvu hxb
        have hvu' : v = u.1 := ρ.eq_of_mem_parts hv hu hxv hxu
        subst hvu'
        exact hbv
      · intro hbu
        exact ⟨⟨u.1, hu, hbu⟩, (τ ⟨u.1, hu⟩).le hbu⟩
    have finpartition_pi_heq : ∀ {ρ₁ ρ₂ : Finpartition S} (hρ' : ρ₁ = ρ₂)
        (τ₁ : ∀ u : ρ₁.parts, Finpartition u.1) (τ₂ : ∀ u : ρ₂.parts, Finpartition u.1),
        (∀ u : ρ₁.parts, (τ₁ u).parts = (τ₂ ⟨u.1, hρ' ▸ u.2⟩).parts) → HEq τ₁ τ₂ := by
      intro ρ₁ ρ₂ hρ' τ₁ τ₂ hτ
      subst hρ'
      exact heq_of_eq (funext fun u => Finpartition.ext (hτ u))
    exact finpartition_pi_heq hρ _ τ hparts

lemma assoc_card_eq {α : Type*} [DecidableEq α] {S : Finset α}
    (π : Finpartition S) (σ : Finpartition π.parts) :
    (assocToRho π σ).parts.card = σ.parts.card := by
  simp only [assocToRho, Finpartition.ofExistsUnique_parts]
  refine Finset.card_image_of_injOn ?_
  intro d₁ hd₁ d₂ hd₂ h
  dsimp only at h
  have h1 := sup_filter_sub_eq π (σ.le hd₁)
  have h2 := sup_filter_sub_eq π (σ.le hd₂)
  rw [← h1, h, h2]

lemma assoc_prod_B_eq {α R : Type*} [DecidableEq α] [CommRing R] {S : Finset α}
    (π : Finpartition S) (σ : Finpartition π.parts) (B : ℕ → R) :
    ∏ u : (assocToRho π σ).parts, B (assocToTau π σ u).parts.card =
      ∏ d ∈ σ.parts, B d.card := by
  refine Finset.prod_bij (fun u _ => π.parts.filter (fun b => b ⊆ u.1)) ?_ ?_ ?_ ?_
  · intro u _
    have hu := u.2
    simp only [assocToRho, Finpartition.ofExistsUnique_parts, Finset.mem_image] at hu
    rcases hu with ⟨d, hd, hdu⟩
    rw [← hdu, sup_filter_sub_eq π (σ.le hd)]
    exact hd
  · intro u₁ _ u₂ _ h
    have hu₁ := u₁.2
    have hu₂ := u₂.2
    simp only [assocToRho, Finpartition.ofExistsUnique_parts, Finset.mem_image] at hu₁ hu₂
    rcases hu₁ with ⟨d₁, hd₁, hdu₁⟩
    rcases hu₂ with ⟨d₂, hd₂, hdu₂⟩
    rw [← hdu₁, sup_filter_sub_eq π (σ.le hd₁), ← hdu₂, sup_filter_sub_eq π (σ.le hd₂)] at h
    exact Subtype.ext (by rw [← hdu₁, ← hdu₂, h])
  · intro d hd
    have hmem : d.sup id ∈ (assocToRho π σ).parts := by
      simp only [assocToRho, Finpartition.ofExistsUnique_parts, Finset.mem_image]
      exact ⟨d, hd, rfl⟩
    exact ⟨⟨d.sup id, hmem⟩, Finset.mem_univ _, sup_filter_sub_eq π (σ.le hd)⟩
  · intro u _
    rfl

lemma assoc_prod_C_eq {α R : Type*} [DecidableEq α] [CommRing R] {S : Finset α}
    (π : Finpartition S) (σ : Finpartition π.parts) (C : ℕ → R) :
    ∏ u : (assocToRho π σ).parts, ∏ b ∈ (assocToTau π σ u).parts, C b.card =
      ∏ b ∈ π.parts, C b.card := by
  have hpi : π = assocInvPi (assocToRho π σ) (assocToTau π σ) := by
    have h := (assocEquiv S).left_inv ⟨π, σ⟩
    exact (Sigma.mk.inj_iff.1 h).1.symm
  conv_rhs => rw [hpi]
  simp only [assocInvPi, Finpartition.bind_parts]
  rw [Finset.prod_biUnion (fun u₁ _ u₂ _ hne => by
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb₁ hb₂
    rcases (assocToTau π σ u₁).nonempty_of_mem_parts hb₁ with ⟨x, hxb⟩
    have hx₁ : x ∈ u₁.1 := (assocToTau π σ u₁).le hb₁ hxb
    have hx₂ : x ∈ u₂.1 := (assocToTau π σ u₂).le hb₂ hxb
    exact hne (Subtype.ext ((assocToRho π σ).eq_of_mem_parts u₁.2 u₂.2 hx₁ hx₂)))]
  show (∏ u ∈ (Finset.univ : Finset (assocToRho π σ).parts),
      ∏ b ∈ (assocToTau π σ u).parts, C b.card) = _
  rw [Finset.univ_eq_attach]

lemma compProduct_assoc (R : Type) [CommRing R] (A B C : ℕ → R) (n : ℕ) :
    compProduct (compProduct A B) C n = compProduct A (compProduct B C) n := by
  let S : Finset (Fin n) := Finset.univ
  have hlhs : compProduct (compProduct A B) C n =
      ∑ x : (Σ π : Finpartition S, Finpartition π.parts),
        A x.2.parts.card * (∏ d ∈ x.2.parts, B d.card) * (∏ b ∈ x.1.parts, C b.card) := by
    have h0 : compProduct (compProduct A B) C n =
        ∑ π : Finpartition S, compProduct A B π.parts.card * ∏ b ∈ π.parts, C b.card := rfl
    rw [h0]
    have hA : ∀ π : Finpartition S,
        compProduct A B π.parts.card = compProductOn A B π.parts :=
      fun π => (compProductOn_eq_compProduct A B π.parts).symm
    simp_rw [hA]
    unfold compProductOn
    simp_rw [Finset.sum_mul]
    rw [Fintype.sum_sigma]
  have hrhs : compProduct A (compProduct B C) n =
      ∑ y : (Σ ρ : Finpartition S, ∀ u : ρ.parts, Finpartition u.1),
        A y.1.parts.card * (∏ u : y.1.parts, B (y.2 u).parts.card) *
          (∏ u : y.1.parts, ∏ b ∈ (y.2 u).parts, C b.card) := by
    have h0 : compProduct A (compProduct B C) n =
        ∑ ρ : Finpartition S, A ρ.parts.card * ∏ u ∈ ρ.parts, compProduct B C u.card := rfl
    rw [h0]
    have h1 : ∀ ρ : Finpartition S,
        ∏ u ∈ ρ.parts, compProduct B C u.card =
          ∑ τ : (∀ u : ρ.parts, Finpartition u.1),
            (∏ u : ρ.parts, B (τ u).parts.card) *
              (∏ u : ρ.parts, ∏ b ∈ (τ u).parts, C b.card) := by
      intro ρ
      rw [← Finset.prod_attach ρ.parts (fun u => compProduct B C u.card), ← Finset.univ_eq_attach]
      have hB : ∀ u : ρ.parts, compProduct B C u.1.card = compProductOn B C u.1 :=
        fun u => (compProductOn_eq_compProduct B C u.1).symm
      simp_rw [hB]
      unfold compProductOn
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl ?_
      intro τ _
      rw [Finset.prod_mul_distrib]
    have h1' : ∀ ρ : Finpartition S,
        A ρ.parts.card * ∏ u ∈ ρ.parts, compProduct B C u.card =
          A ρ.parts.card * ∑ τ : (∀ u : ρ.parts, Finpartition u.1),
            (∏ u : ρ.parts, B (τ u).parts.card) *
              (∏ u : ρ.parts, ∏ b ∈ (τ u).parts, C b.card) :=
      fun ρ => congrArg (A ρ.parts.card * ·) (h1 ρ)
    simp_rw [h1', Finset.mul_sum]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl ?_
    intro ρ _
    refine Finset.sum_congr rfl ?_
    intro τ _
    rw [mul_assoc]
  rw [hlhs, hrhs]
  refine Fintype.sum_equiv (assocEquiv S) _ _ ?_
  rintro ⟨π, σ⟩
  change (A σ.parts.card * ∏ d ∈ σ.parts, B d.card) * ∏ b ∈ π.parts, C b.card =
      (A (assocToRho π σ).parts.card *
        ∏ u : (assocToRho π σ).parts, B (assocToTau π σ u).parts.card) *
        ∏ u : (assocToRho π σ).parts, ∏ b ∈ (assocToTau π σ u).parts, C b.card
  rw [assoc_card_eq, assoc_prod_B_eq, assoc_prod_C_eq]

end Associativity

section DayConv

lemma dayConv_eq_sum_range {R : Type} [CommRing R] (A B : ℕ → R) (n : ℕ) :
    dayConv A B n = ∑ k ∈ Finset.range (n + 1), (n.choose k) • (A (n - k) * B k) := by
  unfold dayConv
  have h1 : (∑ s : Finset (Fin n), A s.card * B (Finset.univ \ s).card) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, A s.card * B (n - s.card) := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_fin]
  rw [h1, Finset.sum_powerset, Finset.card_fin]
  have h2 : ∀ j ∈ Finset.range (n + 1),
      (∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard j, A t.card * B (n - t.card)) =
        (n.choose j) • (A j * B (n - j)) := by
    intro j _
    calc ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard j, A t.card * B (n - t.card)
        = ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (fun k => A k * B (n - k)) t.card := rfl
      _ = (Finset.univ : Finset (Fin n)).card.choose j • (A j * B (n - j)) :=
          Finset.sum_powersetCard j Finset.univ (fun k => A k * B (n - k))
      _ = (n.choose j) • (A j * B (n - j)) := by rw [Finset.card_fin]
  rw [Finset.sum_congr rfl h2]
  rw [← Finset.sum_range_reflect (fun k => (n.choose k) • (A k * B (n - k))) (n + 1)]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := Nat.lt_succ_iff.1 hk
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  rw [Nat.choose_symm hkn, Nat.sub_sub_self hkn]

lemma goodwillieDeriv_mul (R : Type) [CommRing R] (p q : Polynomial R) (n : ℕ) :
    goodwillieDeriv (p * q) n = dayConv (goodwillieDeriv p) (goodwillieDeriv q) n := by
  rw [dayConv_eq_sum_range]
  unfold goodwillieDeriv
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp [Polynomial.eval_mul]

def dayConvOn {α R : Type*} [DecidableEq α] [CommRing R] (A B : ℕ → R) (S : Finset α) : R :=
  ∑ T ∈ S.powerset, A T.card * B (S \ T).card

lemma mapSub_sdiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) {p : Finset α} (hp : p ⊆ S) :
    mapSub e (S \ p) = T \ mapSub e p := by
  ext y
  rw [mem_mapSub_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨hy, hmem⟩
    rw [Finset.mem_sdiff] at hmem
    refine ⟨hy, ?_⟩
    rw [mem_mapSub_iff]
    rintro ⟨_, hp'⟩
    exact hmem.2 hp'
  · rintro ⟨hy, hny⟩
    refine ⟨hy, Finset.mem_sdiff.2 ⟨(e.symm ⟨y, hy⟩).2, ?_⟩⟩
    intro hp'
    exact hny ((mem_mapSub_iff e p y).2 ⟨hy, hp'⟩)

lemma dayConvOn_congr {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (A B : ℕ → R) :
    dayConvOn A B S = dayConvOn A B T := by
  unfold dayConvOn
  refine Finset.sum_bij (fun p _ => mapSub e p)
    (fun p _ => Finset.mem_powerset.2 (mapSub_subset e p)) ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ h
    have h1 := mapSub_symm_mapSub e (Finset.mem_powerset.1 hp₁)
    have h2 := mapSub_symm_mapSub e (Finset.mem_powerset.1 hp₂)
    rw [← h1, h, h2]
  · intro q hq
    refine ⟨mapSub e.symm q, Finset.mem_powerset.2 (mapSub_subset e.symm q), ?_⟩
    exact mapSub_symm_mapSub e.symm (Finset.mem_powerset.1 hq)
  · intro p hp
    have hpS := Finset.mem_powerset.1 hp
    rw [card_mapSub e hpS, ← mapSub_sdiff e hpS, card_mapSub e Finset.sdiff_subset]

lemma dayConvOn_eq_dayConv {α : Type*} {R : Type} [DecidableEq α] [CommRing R]
    (A B : ℕ → R) (S : Finset α) :
    dayConvOn A B S = dayConv A B S.card := by
  have h : dayConvOn A B (Finset.univ : Finset (Fin S.card)) = dayConv A B S.card := by
    unfold dayConvOn dayConv
    rw [Finset.powerset_univ]
  rw [← h]
  exact dayConvOn_congr (S.equivFin.trans (univFinEquiv S.card).symm) A B

lemma distrib_sdiff_sup {α : Type*} [DecidableEq α] {S : Finset α}
    (π : Finpartition S) {T : Finset (Finset α)} (hT : T ⊆ π.parts) :
    (π.parts \ T).sup id = S \ T.sup id := by
  ext x
  rw [Finset.mem_sup, Finset.mem_sdiff, Finset.mem_sup]
  constructor
  · rintro ⟨b, hb, hxb⟩
    rw [Finset.mem_sdiff] at hb
    refine ⟨π.le hb.1 hxb, ?_⟩
    rintro ⟨b', hb'T, hxb'⟩
    have heq := π.eq_of_mem_parts hb.1 (hT hb'T) hxb hxb'
    rw [heq] at hb
    exact hb.2 hb'T
  · rintro ⟨hxS, hnx⟩
    refine ⟨π.part x, Finset.mem_sdiff.2 ⟨π.part_mem.2 hxS, ?_⟩, π.mem_part hxS⟩
    intro hmem
    exact hnx ⟨π.part x, hmem, π.mem_part hxS⟩

def distribUnionFinpartition {α : Type*} [DecidableEq α] {S : Finset α}
    (U : {U : Finset α // U ⊆ S}) (π₁ : Finpartition U.1) (π₂ : Finpartition (S \ U.1)) :
    Finpartition S :=
  Finpartition.ofExistsUnique (π₁.parts ∪ π₂.parts)
    (by
      intro b hb
      rcases Finset.mem_union.1 hb with hb₁ | hb₂
      · exact (π₁.le hb₁).trans U.2
      · exact (π₂.le hb₂).trans Finset.sdiff_subset)
    (by
      intro x hxS
      by_cases hxU : x ∈ U.1
      · rcases π₁.existsUnique_mem hxU with ⟨b, ⟨hb, hxb⟩, huniq⟩
        refine ⟨b, ⟨Finset.mem_union_left _ hb, hxb⟩, ?_⟩
        rintro b' ⟨hb', hxb'⟩
        rcases Finset.mem_union.1 hb' with hb'₁ | hb'₂
        · exact huniq b' ⟨hb'₁, hxb'⟩
        · exfalso
          exact (Finset.mem_sdiff.1 (π₂.le hb'₂ hxb')).2 hxU
      · have hxSU : x ∈ S \ U.1 := Finset.mem_sdiff.2 ⟨hxS, hxU⟩
        rcases π₂.existsUnique_mem hxSU with ⟨b, ⟨hb, hxb⟩, huniq⟩
        refine ⟨b, ⟨Finset.mem_union_right _ hb, hxb⟩, ?_⟩
        rintro b' ⟨hb', hxb'⟩
        rcases Finset.mem_union.1 hb' with hb'₁ | hb'₂
        · exfalso
          exact hxU (π₁.le hb'₁ hxb')
        · exact huniq b' ⟨hb'₂, hxb'⟩)
    (by
      intro hmem
      rcases Finset.mem_union.1 hmem with h₁ | h₂
      · exact π₁.bot_notMem h₁
      · exact π₂.bot_notMem h₂)

lemma distrib_parts_disjoint {α : Type*} [DecidableEq α] {S : Finset α}
    (U : {U : Finset α // U ⊆ S}) (π₁ : Finpartition U.1) (π₂ : Finpartition (S \ U.1)) :
    Disjoint π₁.parts π₂.parts := by
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  rcases π₁.nonempty_of_mem_parts hb₁ with ⟨x, hxb⟩
  exact (Finset.mem_sdiff.1 (π₂.le hb₂ hxb)).2 (π₁.le hb₁ hxb)

lemma subset_subtype_heq {α : Type*} [DecidableEq α] {S : Finset α}
    {P₁ P₂ : Finpartition S} (hP : P₁ = P₂)
    {T₁ T₂ : Finset (Finset α)} (h₁ : T₁ ⊆ P₁.parts) (h₂ : T₂ ⊆ P₂.parts) (hT : T₁ = T₂) :
    HEq (⟨T₁, h₁⟩ : {T : Finset (Finset α) // T ⊆ P₁.parts})
      (⟨T₂, h₂⟩ : {T : Finset (Finset α) // T ⊆ P₂.parts}) := by
  subst hP hT
  rfl

lemma prod_finpartition_heq {α : Type*} [DecidableEq α] {S : Finset α}
    {U₁ U₂ : {U : Finset α // U ⊆ S}} (hU : U₁ = U₂)
    (a₁ : Finpartition U₁.1) (b₁ : Finpartition (S \ U₁.1))
    (a₂ : Finpartition U₂.1) (b₂ : Finpartition (S \ U₂.1))
    (ha : a₁.parts = a₂.parts) (hb : b₁.parts = b₂.parts) :
    HEq (a₁, b₁) (a₂, b₂) := by
  subst hU
  obtain rfl := Finpartition.ext ha
  obtain rfl := Finpartition.ext hb
  rfl

def distribEquiv {α : Type*} [DecidableEq α] (S : Finset α) :
    (Σ π : Finpartition S, {T : Finset (Finset α) // T ⊆ π.parts}) ≃
      (Σ U : {U : Finset α // U ⊆ S}, Finpartition U.1 × Finpartition (S \ U.1)) where
  toFun x :=
    let U : {U : Finset α // U ⊆ S} :=
      ⟨x.2.1.sup id, Finset.sup_le (fun b hb => x.1.le (x.2.2 hb))⟩
    ⟨U, x.1.ofSubset x.2.2 rfl,
      x.1.ofSubset Finset.sdiff_subset (distrib_sdiff_sup x.1 x.2.2)⟩
  invFun y :=
    ⟨distribUnionFinpartition y.1 y.2.1 y.2.2,
      ⟨y.2.1.parts, Finset.subset_union_left⟩⟩
  left_inv x := by
    rcases x with ⟨π, ⟨T, hT⟩⟩
    let U : {U : Finset α // U ⊆ S} :=
      ⟨T.sup id, Finset.sup_le (fun b hb => π.le (hT hb))⟩
    have hπ : distribUnionFinpartition U
        (π.ofSubset hT rfl) (π.ofSubset Finset.sdiff_subset (distrib_sdiff_sup π hT)) = π := by
      ext b
      simp [distribUnionFinpartition, Finset.union_sdiff_of_subset hT]
    refine Sigma.ext hπ ?_
    exact subset_subtype_heq hπ _ hT rfl
  right_inv y := by
    rcases y with ⟨⟨U, hU⟩, ⟨π₁, π₂⟩⟩
    have hUeq : (⟨π₁.parts.sup id, Finset.sup_le fun b hb =>
        (distribUnionFinpartition ⟨U, hU⟩ π₁ π₂).le (Finset.mem_union_left _ hb)⟩ :
        {U : Finset α // U ⊆ S}) = ⟨U, hU⟩ := Subtype.ext π₁.sup_parts
    refine Sigma.ext hUeq ?_
    refine prod_finpartition_heq hUeq _ _ π₁ π₂ rfl ?_
    simp [distribUnionFinpartition, Finset.union_sdiff_cancel_left (distrib_parts_disjoint ⟨U, hU⟩ π₁ π₂)]

lemma compProduct_dayConv (R : Type) [CommRing R] (A B C : ℕ → R) (n : ℕ) :
    compProduct (dayConv A B) C n =
      dayConv (compProduct A C) (compProduct B C) n := by
  let S : Finset (Fin n) := Finset.univ
  have hlhs : compProduct (dayConv A B) C n =
      ∑ x : (Σ π : Finpartition S, {T : Finset (Finset (Fin n)) // T ⊆ π.parts}),
        (A x.2.1.card * ∏ b ∈ x.2.1, C b.card) *
          (B (x.1.parts \ x.2.1).card * ∏ b ∈ x.1.parts \ x.2.1, C b.card) := by
    unfold compProduct
    have hd : ∀ π : Finpartition S,
        dayConv A B π.parts.card = dayConvOn A B π.parts :=
      fun π => (dayConvOn_eq_dayConv A B π.parts).symm
    simp_rw [hd]
    unfold dayConvOn
    have hpow : ∀ π : Finpartition S,
        (∑ T ∈ π.parts.powerset, A T.card * B (π.parts \ T).card) =
          ∑ T : {T : Finset (Finset (Fin n)) // T ⊆ π.parts},
            A T.1.card * B (π.parts \ T.1).card := fun π => by
      rw [← Finset.sum_coe_sort π.parts.powerset]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_powerset) _ _ fun _ => rfl
    simp_rw [hpow, Finset.sum_mul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun T _ => ?_
    have hprod : ∏ b ∈ π.parts, C b.card = (∏ b ∈ T.1, C b.card) * ∏ b ∈ π.parts \ T.1, C b.card := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset T.2]
      exact Finset.prod_union (Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 h1)
    rw [hprod]
    ring
  have hrhs : dayConv (compProduct A C) (compProduct B C) n =
      ∑ y : (Σ U : {U : Finset (Fin n) // U ⊆ S}, Finpartition U.1 × Finpartition (S \ U.1)),
        (A y.2.1.parts.card * ∏ b ∈ y.2.1.parts, C b.card) *
          (B y.2.2.parts.card * ∏ b ∈ y.2.2.parts, C b.card) := by
    unfold dayConv
    have hAC : ∀ U : Finset (Fin n), compProduct A C U.card = compProductOn A C U :=
      fun U => (compProductOn_eq_compProduct A C U).symm
    have hBC : ∀ U : Finset (Fin n), compProduct B C (Finset.univ \ U).card = compProductOn B C (Finset.univ \ U) :=
      fun U => (compProductOn_eq_compProduct B C (Finset.univ \ U)).symm
    simp_rw [hAC, hBC]
    unfold compProductOn
    have hsum : (∑ U : Finset (Fin n),
        (∑ π₁ : Finpartition U, A π₁.parts.card * ∏ b ∈ π₁.parts, C b.card) *
        (∑ π₂ : Finpartition (S \ U), B π₂.parts.card * ∏ b ∈ π₂.parts, C b.card)) =
        ∑ U : {U : Finset (Fin n) // U ⊆ S},
          (∑ π₁ : Finpartition U.1, A π₁.parts.card * ∏ b ∈ π₁.parts, C b.card) *
          (∑ π₂ : Finpartition (S \ U.1), B π₂.parts.card * ∏ b ∈ π₂.parts, C b.card) := by
      refine Fintype.sum_equiv
        ⟨fun U => ⟨U, Finset.subset_univ U⟩, fun U => U.1, fun _ => rfl, fun _ => rfl⟩ _ _ ?_
      intro U
      rfl
    rw [hsum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [Fintype.sum_sigma]
  rw [hlhs, hrhs]
  refine Fintype.sum_equiv (distribEquiv S) _ _ ?_
  rintro ⟨π, ⟨T, hT⟩⟩
  simp only [distribEquiv, Equiv.coe_fn_mk, Finpartition.ofSubset_parts]

end DayConv

section ChainRule

lemma erase_nonempty_of_ne_singleton {α : Type*} [DecidableEq α]
    {B : Finset α} {a₀ : α} (ha₀B : a₀ ∈ B) (hB1 : B ≠ {a₀}) :
    (B.erase a₀).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hB1
  have : insert a₀ (B.erase a₀) = B := Finset.insert_erase ha₀B
  rw [h] at this
  simpa using this.symm

def insertSplitTo {α : Type*} [DecidableEq α] (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S)
    (Q : Finpartition (insert a₀ S)) :
    Finpartition S ⊕ Σ P : Finpartition S, P.parts :=
  let B := Q.part a₀
  have hB : B ∈ Q.parts := Q.part_mem.2 (Finset.mem_insert_self a₀ S)
  have ha₀B : a₀ ∈ B := Q.mem_part (Finset.mem_insert_self a₀ S)
  if hB1 : B = {a₀} then
    Sum.inl (Finpartition.ofExistsUnique (Q.parts.erase {a₀})
      (by
        intro p hp
        rcases Finset.mem_erase.1 hp with ⟨hpne, hpQ⟩
        intro x hx
        have hxins := Finset.mem_insert.1 (Q.le hpQ hx)
        rcases hxins with hxa | hxS
        · exfalso
          apply hpne
          rw [hxa] at hx
          exact (Q.eq_of_mem_parts hpQ hB hx ha₀B).trans hB1
        · exact hxS)
      (by
        intro x hxS
        have hxins : x ∈ insert a₀ S := Finset.mem_insert_of_mem hxS
        rcases Q.existsUnique_mem hxins with ⟨p, ⟨hpQ, hxp⟩, huniq⟩
        have hpne : p ≠ {a₀} := by
          intro hpeq
          rw [hpeq, Finset.mem_singleton] at hxp
          exact ha₀ (hxp ▸ hxS)
        refine ⟨p, ⟨Finset.mem_erase.2 ⟨hpne, hpQ⟩, hxp⟩, ?_⟩
        intro p' ⟨hp', hxp'⟩
        exact huniq p' ⟨(Finset.mem_erase.1 hp').2, hxp'⟩)
      (by
        intro hmem
        exact Q.bot_notMem (Finset.mem_erase.1 hmem).2))
  else
    let B' := B.erase a₀
    have hB'ne : B'.Nonempty := erase_nonempty_of_ne_singleton ha₀B hB1
    let P : Finpartition S := Finpartition.ofExistsUnique (insert B' (Q.parts.erase B))
      (by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp'
        · intro x hx
          rcases Finset.mem_erase.1 hx with ⟨hxa, hxB⟩
          exact (Finset.mem_insert.1 (Q.le hB hxB)).resolve_left hxa
        · rcases Finset.mem_erase.1 hp' with ⟨hpne, hpQ⟩
          intro x hx
          rcases Finset.mem_insert.1 (Q.le hpQ hx) with hxa | hxS
          · exfalso
            rw [hxa] at hx
            exact hpne (Q.eq_of_mem_parts hpQ hB hx ha₀B)
          · exact hxS)
      (by
        intro x hxS
        have hxa : x ≠ a₀ := fun h => ha₀ (h ▸ hxS)
        have hxins : x ∈ insert a₀ S := Finset.mem_insert_of_mem hxS
        rcases Q.existsUnique_mem hxins with ⟨p, ⟨hpQ, hxp⟩, huniq⟩
        by_cases hpB : p = B
        · refine ⟨B', ⟨Finset.mem_insert_self _ _, Finset.mem_erase.2 ⟨hxa, hpB ▸ hxp⟩⟩, ?_⟩
          rintro p' ⟨hp', hxp'⟩
          rcases Finset.mem_insert.1 hp' with rfl | hp'er
          · rfl
          · exfalso
            rcases Finset.mem_erase.1 hp'er with ⟨hp'ne, hp'Q⟩
            exact hp'ne ((huniq p' ⟨hp'Q, hxp'⟩).trans hpB)
        · refine ⟨p, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hpB, hpQ⟩), hxp⟩, ?_⟩
          rintro p' ⟨hp', hxp'⟩
          rcases Finset.mem_insert.1 hp' with rfl | hp'er
          · exfalso
            exact hpB (huniq B ⟨hB, (Finset.mem_erase.1 hxp').2⟩).symm
          · exact huniq p' ⟨(Finset.mem_erase.1 hp'er).2, hxp'⟩)
      (by
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · exact hB'ne.ne_empty h.symm
        · exact Q.bot_notMem (Finset.mem_erase.1 h).2)
    Sum.inr ⟨P, ⟨B', Finset.mem_insert_self _ _⟩⟩

def insertSplitInv {α : Type*} [DecidableEq α] (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S)
    (x : Finpartition S ⊕ Σ P : Finpartition S, P.parts) :
    Finpartition (insert a₀ S) :=
  match x with
  | Sum.inl P =>
    Finpartition.ofExistsUnique (insert {a₀} P.parts)
      (by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hpP
        · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
        · exact (P.le hpP).trans (Finset.subset_insert _ _))
      (by
        intro y hy
        rcases Finset.mem_insert.1 hy with hya | hyS
        · refine ⟨{a₀}, ⟨Finset.mem_insert_self _ _, hya ▸ Finset.mem_singleton_self _⟩, ?_⟩
          rintro p ⟨hp, hya'⟩
          rcases Finset.mem_insert.1 hp with rfl | hpP
          · rfl
          · exfalso
            exact ha₀ (hya ▸ P.le hpP hya')
        · rcases P.existsUnique_mem hyS with ⟨p, ⟨hpP, hyp⟩, huniq⟩
          refine ⟨p, ⟨Finset.mem_insert_of_mem hpP, hyp⟩, ?_⟩
          rintro p' ⟨hp', hyp'⟩
          rcases Finset.mem_insert.1 hp' with rfl | hp'P
          · exfalso
            rw [Finset.mem_singleton] at hyp'
            exact ha₀ (hyp' ▸ hyS)
          · exact huniq p' ⟨hp'P, hyp'⟩)
      (by
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · exact Finset.singleton_ne_empty a₀ h.symm
        · exact P.bot_notMem h)
  | Sum.inr ⟨P, ⟨A, hA⟩⟩ =>
    Finpartition.ofExistsUnique (insert (insert a₀ A) (P.parts.erase A))
      (by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp'
        · exact Finset.insert_subset_insert a₀ (P.le hA)
        · exact (P.le (Finset.mem_erase.1 hp').2).trans (Finset.subset_insert _ _))
      (by
        intro y hy
        rcases Finset.mem_insert.1 hy with hya | hyS
        · refine ⟨insert a₀ A,
              ⟨Finset.mem_insert_self _ _, hya ▸ Finset.mem_insert_self _ _⟩, ?_⟩
          rintro p ⟨hp, hya'⟩
          rcases Finset.mem_insert.1 hp with rfl | hp'
          · rfl
          · exfalso
            exact ha₀ (hya ▸ P.le (Finset.mem_erase.1 hp').2 hya')
        · by_cases hyA : y ∈ A
          · refine ⟨insert a₀ A, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hyA⟩, ?_⟩
            rintro p ⟨hp, hyp⟩
            rcases Finset.mem_insert.1 hp with rfl | hp'
            · rfl
            · exfalso
              rcases Finset.mem_erase.1 hp' with ⟨hpne, hpP⟩
              exact hpne (P.eq_of_mem_parts hpP hA hyp hyA)
          · rcases P.existsUnique_mem hyS with ⟨p, ⟨hpP, hyp⟩, huniq⟩
            have hpne : p ≠ A := fun h => hyA (h ▸ hyp)
            refine ⟨p, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hpne, hpP⟩), hyp⟩, ?_⟩
            rintro p' ⟨hp', hyp'⟩
            rcases Finset.mem_insert.1 hp' with rfl | hp''
            · exfalso
              rcases Finset.mem_insert.1 hyp' with hya' | hyA'
              · exact ha₀ (hya' ▸ hyS)
              · exact hyA hyA'
            · exact huniq p' ⟨(Finset.mem_erase.1 hp'').2, hyp'⟩)
      (by
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · exact Finset.insert_ne_empty a₀ A h.symm
        · exact P.bot_notMem (Finset.mem_erase.1 h).2)

def finpartitionInsertEquiv {α : Type*} [DecidableEq α] (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S) :
    Finpartition (insert a₀ S) ≃ Finpartition S ⊕ Σ P : Finpartition S, P.parts where
  toFun := insertSplitTo S a₀ ha₀
  invFun := insertSplitInv S a₀ ha₀
  left_inv Q := by
    dsimp only [insertSplitTo]
    split_ifs with hB1
    · ext p
      simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
      have hB : Q.part a₀ ∈ Q.parts := Q.part_mem.2 (Finset.mem_insert_self a₀ S)
      rw [hB1] at hB
      rw [Finset.insert_erase hB]
    · ext p
      simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
      have hB : Q.part a₀ ∈ Q.parts := Q.part_mem.2 (Finset.mem_insert_self a₀ S)
      have ha₀B : a₀ ∈ Q.part a₀ := Q.mem_part (Finset.mem_insert_self a₀ S)
      have hnotmem : (Q.part a₀).erase a₀ ∉ Q.parts.erase (Q.part a₀) := by
        intro hmem
        rcases Finset.mem_erase.1 hmem with ⟨hne, hmemQ⟩
        rcases erase_nonempty_of_ne_singleton ha₀B hB1 with ⟨x, hxer⟩
        have hxB : x ∈ Q.part a₀ := (Finset.mem_erase.1 hxer).2
        exact hne (Q.eq_of_mem_parts hmemQ hB hxer hxB)
      rw [Finset.erase_insert hnotmem, Finset.insert_erase ha₀B, Finset.insert_erase hB]
  right_inv x := by
    rcases x with P | ⟨P, ⟨A, hA⟩⟩
    · have hpart : (insertSplitInv S a₀ ha₀ (Sum.inl P)).part a₀ = {a₀} := by
        apply Finpartition.part_eq_of_mem
        · simp [insertSplitInv]
        · exact Finset.mem_singleton_self a₀
      simp only [insertSplitTo, hpart, ↓reduceDIte, Sum.inl.injEq]
      ext p
      simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
      have hnotmem : ({a₀} : Finset α) ∉ P.parts := by
        intro hmem
        exact ha₀ (P.le hmem (Finset.mem_singleton_self a₀))
      rw [Finset.erase_insert hnotmem]
    · have hpart : (insertSplitInv S a₀ ha₀ (Sum.inr ⟨P, ⟨A, hA⟩⟩)).part a₀ = insert a₀ A := by
        apply Finpartition.part_eq_of_mem
        · simp [insertSplitInv]
        · exact Finset.mem_insert_self a₀ A
      have hne : insert a₀ A ≠ {a₀} := by
        intro h
        rcases P.nonempty_of_mem_parts hA with ⟨x, hxA⟩
        have hxin : x ∈ insert a₀ A := Finset.mem_insert_of_mem hxA
        rw [h, Finset.mem_singleton] at hxin
        exact ha₀ (hxin ▸ P.le hA hxA)
      dsimp only [insertSplitTo]
      rw [dif_neg (by rw [hpart]; exact hne)]
      apply congrArg Sum.inr
      have ha₀A : a₀ ∉ A := fun h => ha₀ (P.le hA h)
      have hnotmem : insert a₀ A ∉ P.parts.erase A := by
        intro hmem
        exact ha₀ (P.le (Finset.mem_erase.1 hmem).2 (Finset.mem_insert_self a₀ A))
      refine Sigma.ext ?_ ?_
      · ext p
        simp only [Finpartition.ofExistsUnique_parts]
        rw [hpart]
        simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
        rw [Finset.erase_insert hnotmem, Finset.erase_insert ha₀A, Finset.insert_erase hA]
      · refine Subtype.heq_iff_coe_eq (fun p => ?_) |>.2
          (by dsimp only; rw [hpart]; exact Finset.erase_insert ha₀A)
        simp only [Finpartition.ofExistsUnique_parts]
        rw [hpart]
        simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
        rw [Finset.erase_insert hnotmem, Finset.erase_insert ha₀A, Finset.insert_erase hA]

lemma insertSplitInv_inl_parts_card {α : Type*} [DecidableEq α]
    (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S) (P : Finpartition S) :
    (insertSplitInv S a₀ ha₀ (Sum.inl P)).parts.card = P.parts.card + 1 := by
  simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
  have hnotmem : ({a₀} : Finset α) ∉ P.parts := fun h => ha₀ (P.le h (Finset.mem_singleton_self a₀))
  rw [Finset.card_insert_of_notMem hnotmem]

lemma insertSplitInv_inl_prod {α R : Type*} [DecidableEq α] [CommRing R]
    (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S) (P : Finpartition S) (f : ℕ → R) :
    ∏ b ∈ (insertSplitInv S a₀ ha₀ (Sum.inl P)).parts, f b.card =
      f 1 * ∏ b ∈ P.parts, f b.card := by
  simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
  have hnotmem : ({a₀} : Finset α) ∉ P.parts := fun h => ha₀ (P.le h (Finset.mem_singleton_self a₀))
  rw [Finset.prod_insert hnotmem, Finset.card_singleton]

lemma insertSplitInv_inr_parts_card {α : Type*} [DecidableEq α]
    (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S) (P : Finpartition S) (a : P.parts) :
    (insertSplitInv S a₀ ha₀ (Sum.inr ⟨P, a⟩)).parts.card = P.parts.card := by
  simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
  have hnotmem : insert a₀ a.1 ∉ P.parts.erase a.1 := fun h =>
    ha₀ (P.le (Finset.mem_erase.1 h).2 (Finset.mem_insert_self a₀ a.1))
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_add_one a.2]

lemma insertSplitInv_inr_prod {α R : Type*} [DecidableEq α] [CommRing R]
    (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S) (P : Finpartition S) (a : P.parts) (f : ℕ → R) :
    ∏ b ∈ (insertSplitInv S a₀ ha₀ (Sum.inr ⟨P, a⟩)).parts, f b.card =
      (∏ b ∈ P.parts.erase a.1, f b.card) * f (a.1.card + 1) := by
  simp only [insertSplitInv, Finpartition.ofExistsUnique_parts]
  have ha₀a : a₀ ∉ a.1 := fun h => ha₀ (P.le a.2 h)
  have hnotmem : insert a₀ a.1 ∉ P.parts.erase a.1 := fun h =>
    ha₀ (P.le (Finset.mem_erase.1 h).2 (Finset.mem_insert_self a₀ a.1))
  rw [Finset.prod_insert hnotmem, Finset.card_insert_of_notMem ha₀a, mul_comm]

lemma iterate_derivative_comp {R : Type} [CommRing R] (p q : Polynomial R) (n : ℕ) :
    Polynomial.derivative^[n] (p.comp q) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        (Polynomial.derivative^[π.parts.card] p).comp q *
          ∏ b ∈ π.parts, Polynomial.derivative^[b.card] q := by
  induction n with
  | zero =>
    have huniq : ∀ π : Finpartition (Finset.univ : Finset (Fin 0)), π = ⊥ := by
      intro π
      ext b
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
      have hp : π.parts = ∅ := Finpartition.parts_eq_empty_iff.2 hempty
      have hb : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ :=
        Finpartition.parts_eq_empty_iff.2 hempty
      rw [hp, hb]
    rw [Fintype.sum_eq_single (⊥ : Finpartition (Finset.univ : Finset (Fin 0)))
      (fun π hne => (hne (huniq π)).elim)]
    have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.2 Finset.univ_eq_empty
    simp [hbot]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
    let S : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n)
    have ha₀ : Fin.last n ∉ S := Finset.notMem_erase _ _
    have hins : insert (Fin.last n) S = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
    let e : (Finset.univ : Finset (Fin n)) ≃ S :=
      { toFun := fun i => ⟨i.1.castSucc, Finset.mem_erase.2
          ⟨Fin.castSucc_ne_last i.1, Finset.mem_univ _⟩⟩
        invFun := fun i => ⟨⟨i.1.1, by
          have hi := i.1.2
          have hne : i.1 ≠ Fin.last n := (Finset.mem_erase.1 i.2).1
          have hlt : i.1.1 ≠ n := fun h => hne (Fin.ext h)
          omega⟩, Finset.mem_univ _⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun i => by ext; rfl }
    have hS_ih : (∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        Polynomial.derivative ((Polynomial.derivative^[π.parts.card] p).comp q *
          ∏ b ∈ π.parts, Polynomial.derivative^[b.card] q)) =
        ∑ P : Finpartition S,
          Polynomial.derivative ((Polynomial.derivative^[P.parts.card] p).comp q *
            ∏ b ∈ P.parts, Polynomial.derivative^[b.card] q) := by
      refine Fintype.sum_equiv (finpartitionEquiv e) _ _ ?_
      intro π
      dsimp [finpartitionEquiv]
      rw [card_parts_mapFinpartition, prod_mapFinpartition e π (fun k => Polynomial.derivative^[k] q)]
    rw [hS_ih]
    have hstep : ∀ P : Finpartition S,
        Polynomial.derivative ((Polynomial.derivative^[P.parts.card] p).comp q *
          ∏ b ∈ P.parts, Polynomial.derivative^[b.card] q) =
        ((Polynomial.derivative^[P.parts.card + 1] p).comp q *
          (Polynomial.derivative^[1] q * ∏ b ∈ P.parts, Polynomial.derivative^[b.card] q)) +
        ∑ a ∈ P.parts, (Polynomial.derivative^[P.parts.card] p).comp q *
          ((∏ b ∈ P.parts.erase a, Polynomial.derivative^[b.card] q) *
            Polynomial.derivative^[a.card + 1] q) := by
      intro P
      have hd1 : Polynomial.derivative q = Polynomial.derivative^[1] q := rfl
      have hsuc : ∀ k : ℕ, Polynomial.derivative (Polynomial.derivative^[k] p) =
          Polynomial.derivative^[k + 1] p := fun k =>
        (Function.iterate_succ_apply' Polynomial.derivative k p).symm
      have hsucq : ∀ k : ℕ, Polynomial.derivative (Polynomial.derivative^[k] q) =
          Polynomial.derivative^[k + 1] q := fun k =>
        (Function.iterate_succ_apply' Polynomial.derivative k q).symm
      rw [Polynomial.derivative_mul, Polynomial.derivative_comp, Polynomial.derivative_prod_finset]
      rw [hsuc, hd1, Finset.mul_sum]
      refine congr_arg₂ (· + ·) ?_ ?_
      · rw [mul_comm (Polynomial.derivative^[1] q), mul_assoc]
      · refine Finset.sum_congr rfl ?_
        intro a _
        rw [hsucq]
    rw [Finset.sum_congr rfl (fun P _ => hstep P), Finset.sum_add_distrib]
    let hcopy : (Finpartition (Finset.univ : Finset (Fin (n + 1)))) ≃ Finpartition (insert (Fin.last n) S) :=
      { toFun := fun Q => Q.copy hins.symm
        invFun := fun Q => Q.copy hins
        left_inv := fun Q => by ext; rfl
        right_inv := fun Q => by ext; rfl }
    have hrhs_split : (∑ Q : Finpartition (Finset.univ : Finset (Fin (n + 1))),
        (Polynomial.derivative^[Q.parts.card] p).comp q *
          ∏ b ∈ Q.parts, Polynomial.derivative^[b.card] q) =
        (∑ P : Finpartition S,
          (Polynomial.derivative^[P.parts.card + 1] p).comp q *
            (Polynomial.derivative^[1] q * ∏ b ∈ P.parts, Polynomial.derivative^[b.card] q)) +
        (∑ P : Finpartition S, ∑ a ∈ P.parts,
          (Polynomial.derivative^[P.parts.card] p).comp q *
            ((∏ b ∈ P.parts.erase a, Polynomial.derivative^[b.card] q) *
              Polynomial.derivative^[a.card + 1] q)) := by
      have h1 : (∑ Q : Finpartition (Finset.univ : Finset (Fin (n + 1))),
          (Polynomial.derivative^[Q.parts.card] p).comp q *
            ∏ b ∈ Q.parts, Polynomial.derivative^[b.card] q) =
          ∑ x : Finpartition S ⊕ Σ P : Finpartition S, P.parts,
            (Polynomial.derivative^[(insertSplitInv S (Fin.last n) ha₀ x).parts.card] p).comp q *
              ∏ b ∈ (insertSplitInv S (Fin.last n) ha₀ x).parts, Polynomial.derivative^[b.card] q := by
        refine Fintype.sum_equiv (hcopy.trans (finpartitionInsertEquiv S (Fin.last n) ha₀)) _ _ ?_
        intro Q
        have hinj := (finpartitionInsertEquiv S (Fin.last n) ha₀).symm_apply_apply (Q.copy hins.symm)
        have hparts : (insertSplitInv S (Fin.last n) ha₀
            (finpartitionInsertEquiv S (Fin.last n) ha₀ (Q.copy hins.symm))).parts = Q.parts := by
          change ((finpartitionInsertEquiv S (Fin.last n) ha₀).symm
            (finpartitionInsertEquiv S (Fin.last n) ha₀ (Q.copy hins.symm))).parts = Q.parts
          rw [hinj]
          rfl
        change (Polynomial.derivative^[Q.parts.card] p).comp q *
            ∏ b ∈ Q.parts, Polynomial.derivative^[b.card] q =
          (Polynomial.derivative^[(insertSplitInv S (Fin.last n) ha₀
              (finpartitionInsertEquiv S (Fin.last n) ha₀ (Q.copy hins.symm))).parts.card] p).comp q *
            ∏ b ∈ (insertSplitInv S (Fin.last n) ha₀
              (finpartitionInsertEquiv S (Fin.last n) ha₀ (Q.copy hins.symm))).parts,
              Polynomial.derivative^[b.card] q
        rw [hparts]
      rw [h1, Fintype.sum_sum_type]
      refine congr_arg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl ?_
        intro P _
        rw [insertSplitInv_inl_parts_card,
          insertSplitInv_inl_prod S (Fin.last n) ha₀ P (fun k => Polynomial.derivative^[k] q)]
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl ?_
        intro P _
        rw [← Finset.sum_coe_sort P.parts (fun a =>
          (Polynomial.derivative^[P.parts.card] p).comp q *
            ((∏ b ∈ P.parts.erase a, Polynomial.derivative^[b.card] q) *
              Polynomial.derivative^[a.card + 1] q))]
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [insertSplitInv_inr_parts_card,
          insertSplitInv_inr_prod S (Fin.last n) ha₀ P a (fun k => Polynomial.derivative^[k] q)]
    exact hrhs_split.symm

lemma goodwillieDeriv_comp (R : Type) [CommRing R] (p q : Polynomial R) (hq : q.eval 0 = 0)
    (n : ℕ) :
    goodwillieDeriv (p.comp q) n =
      compProduct (goodwillieDeriv p) (goodwillieDeriv q) n := by
  unfold goodwillieDeriv compProduct
  rw [iterate_derivative_comp, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro π _
  rw [Polynomial.eval_mul, Polynomial.eval_comp, hq, Polynomial.eval_prod]

end ChainRule

end OMA.P_arxiv_1801_03467

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_03467.main :=
  ⟨OMA.P_arxiv_1801_03467.goodwillieDeriv_comp,
   OMA.P_arxiv_1801_03467.goodwillieDeriv_X,
   fun R _ A n => ⟨OMA.P_arxiv_1801_03467.compProduct_idDeriv_right R A n,
     OMA.P_arxiv_1801_03467.compProduct_idDeriv_left R A n⟩,
   OMA.P_arxiv_1801_03467.compProduct_assoc,
   OMA.P_arxiv_1801_03467.goodwillieDeriv_mul,
   OMA.P_arxiv_1801_03467.compProduct_dayConv⟩
