import OMAStatements.S_mo_463360
open OMA.S_mo_463360
open Finset
open scoped BigOperators

namespace Mo463360

variable {α : Type} [DecidableEq α]

def patch (F : Finset α) (v : α) : Finset (Finset α) :=
  F.image fun a => insert v (F.erase a)

def step (S : Finset (Finset α)) (F : Finset α) (v : α) :=
  S.erase F ∪ patch F v

def incident (S : Finset (Finset α)) (v : α) :=
  S.filter (v ∈ ·)

lemma patch_inj {F : Finset α} {v : α} (hv : v ∉ F) :
    Set.InjOn (fun a => insert v (F.erase a)) (↑F : Set α) := by
  intro a ha b hb h
  by_contra hn
  have ha' : a ∈ insert v (F.erase b) := mem_insert_of_mem (mem_erase.mpr ⟨hn, ha⟩)
  change insert v (F.erase a) = insert v (F.erase b) at h
  rw [← h] at ha'
  simp [show a ≠ v from fun h' => hv (h' ▸ ha)] at ha'

lemma patch_card {F : Finset α} {v : α} (hv : v ∉ F) : (patch F v).card = F.card :=
  card_image_of_injOn (patch_inj hv)

lemma patch_pure {F G : Finset α} {v : α} (hv : v ∉ F) (hG : G ∈ patch F v) :
    G.card = F.card := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hG
  rw [card_insert_of_notMem (fun h => hv (mem_of_mem_erase h)), card_erase_add_one ha]

lemma patch_mem_v {F G : Finset α} {v : α} (hG : G ∈ patch F v) : v ∈ G := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hG
  exact mem_insert_self _ _

lemma patch_subset {F G : Finset α} {v : α} (hG : G ∈ patch F v) : G ⊆ insert v F := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hG
  exact insert_subset_insert v (erase_subset _ _)

lemma patch_union {F : Finset α} {v : α} (hc : 1 < F.card) :
    (patch F v).biUnion id = insert v F := by
  ext x
  constructor
  · intro hx
    obtain ⟨G, hG, hx⟩ := mem_biUnion.mp hx
    exact patch_subset hG hx
  · intro hx
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < F.card)
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ ha, mem_insert_self _ _⟩
    · have hpos : 0 < (F.erase x).card := by have := card_erase_add_one hx; omega
      obtain ⟨a, ha⟩ := card_pos.mp hpos
      obtain ⟨hne, ha⟩ := mem_erase.mp ha
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ ha,
        mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hne, hx⟩)⟩

lemma old_new_disjoint {S : Finset (Finset α)} {F : Finset α} {v : α}
    (hv : ∀ G ∈ S, v ∉ G) : Disjoint (S.erase F) (patch F v) :=
  disjoint_left.mpr fun _ hG hP => hv _ (mem_of_mem_erase hG) (patch_mem_v hP)

lemma step_card {S : Finset (Finset α)} {F : Finset α} {v : α}
    (hv : ∀ G ∈ S, v ∉ G) (hF : F ∈ S) (hc : F.card = 3) :
    (step S F v).card = S.card + 2 := by
  rw [step, card_union_of_disjoint (old_new_disjoint hv), patch_card (hv F hF), hc]
  have := card_erase_add_one hF
  omega

lemma step_vertices {S : Finset (Finset α)} {F : Finset α} {v : α}
    (hF : F ∈ S) (hc : 1 < F.card) :
    (step S F v).biUnion id = insert v (S.biUnion id) := by
  ext x
  simp only [step, mem_biUnion, mem_union, mem_insert, mem_erase, id_eq]
  constructor
  · rintro ⟨G, (⟨_, hG⟩ | hG), hx⟩
    · exact Or.inr ⟨G, hG, hx⟩
    · rcases mem_insert.mp (patch_subset hG hx) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨F, hF, h⟩
  · intro hx
    have help : x ∈ insert v F → ∃ G, (G ≠ F ∧ G ∈ S ∨ G ∈ patch F v) ∧ x ∈ G := by
      intro hx
      rw [← patch_union hc] at hx
      obtain ⟨G, hG, h⟩ := mem_biUnion.mp hx
      exact ⟨G, Or.inr hG, h⟩
    rcases hx with rfl | ⟨G, hG, hx⟩
    · exact help (mem_insert_self _ _)
    · by_cases h : G = F
      · exact help (mem_insert_of_mem (h ▸ hx))
      · exact ⟨G, Or.inl ⟨h, hG⟩, hx⟩

lemma incident_new {S : Finset (Finset α)} {F : Finset α} {v : α}
    (hv : ∀ G ∈ S, v ∉ G) : incident (step S F v) v = patch F v := by
  ext G
  simp only [incident, step, mem_filter, mem_union, mem_erase]
  exact ⟨fun ⟨h, hx⟩ => h.elim (fun h' => (hv G h'.2 hx).elim) id,
    fun h => ⟨Or.inr h, patch_mem_v h⟩⟩

lemma incident_step {S : Finset (Finset α)} {F : Finset α} {v x : α}
    (hv : ∀ G ∈ S, v ∉ G) (hF : F ∈ S) (hc : F.card = 3) (hxv : x ≠ v) :
    (incident (step S F v) x).card = (incident S x).card + if x ∈ F then 1 else 0 := by
  have he : incident (step S F v) x =
      (incident S x).erase F ∪ (patch F v).filter (x ∈ ·) := by
    ext G
    simp only [incident, step, mem_union, mem_filter, mem_erase]
    tauto
  have hp : (patch F v).filter (x ∈ ·) = (F.erase x).image (fun a => insert v (F.erase a)) ∩
      (if x ∈ F then patch F v else ∅) := by
    ext G
    by_cases hx : x ∈ F
    · simp [hx, patch, and_comm, and_left_comm]
      constructor
      · rintro ⟨hxa, a, rfl, ha⟩
        have hne := (mem_erase.mp ((mem_insert.mp hxa).resolve_left hxv)).1
        exact ⟨⟨a, rfl, ha⟩, a, Ne.symm hne, rfl, ha⟩
      · rintro ⟨_, a, hxa, rfl, ha⟩
        exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hxa, hx⟩), a, rfl, ha⟩
    · simp only [hx, ↓reduceIte, inter_empty, notMem_empty, iff_false, mem_filter]
      rintro ⟨hG, hxG⟩
      exact (mem_insert.mp (patch_subset hG hxG)).elim hxv hx
  have hd : Disjoint ((incident S x).erase F) ((patch F v).filter (x ∈ ·)) :=
    disjoint_left.mpr fun G hG hP =>
      hv G (mem_filter.mp (mem_of_mem_erase hG)).1 (patch_mem_v (mem_filter.mp hP).1)
  rw [he, card_union_of_disjoint hd, hp]
  by_cases hx : x ∈ F
  · have hs : (F.erase x).image (fun a => insert v (F.erase a)) ⊆ patch F v :=
      image_subset_image (erase_subset _ _)
    rw [if_pos hx, inter_eq_left.mpr hs, card_image_of_injOn
      ((patch_inj (hv F hF)).mono (by simp)), if_pos hx]
    have h₁ := card_erase_add_one hx
    have h₂ : ((incident S x).erase F).card + 1 = (incident S x).card :=
      card_erase_add_one (mem_filter.mpr ⟨hF, hx⟩ : F ∈ incident S x)
    omega
  · have hn : F ∉ incident S x := fun h => hx (mem_filter.mp h).2
    simp [hx, erase_eq_of_notMem hn]

lemma step_recover {S : Finset (Finset α)} {F : Finset α} {v : α}
    (hv : ∀ G ∈ S, v ∉ G) (hF : F ∈ S) (hc : F.card = 3) :
    ((incident (step S F v) v).biUnion id).erase v = F ∧
    insert F ((step S F v).filter (v ∉ ·)) = S := by
  constructor
  · rw [incident_new hv, patch_union (by omega), erase_insert (hv F hF)]
  · have h : (step S F v).filter (v ∉ ·) = S.erase F := by
      ext G
      simp only [step, mem_filter, mem_union, mem_erase]
      exact ⟨fun ⟨hp, hn⟩ => hp.elim id (fun hp' => (hn (patch_mem_v hp')).elim),
        fun hp => ⟨Or.inl hp, hv G hp.2⟩⟩
    rw [h, insert_erase hF]

variable {n : ℕ}

noncomputable def cut (F : Finset (Fin n)) (h : F.Nonempty) (x : Fin n → ℝ) :=
  F.inf' h x

lemma continuous_cut (F : Finset (Fin n)) (h : F.Nonempty) : Continuous (cut F h) := by
  induction F using Finset.cons_induction_on with
  | empty => simp at h
  | cons a F ha ih =>
    by_cases hF : F.Nonempty
    · have he : cut (F.cons a ha) h = fun x => min (x a) (cut F hF x) := by
        funext x
        exact Finset.inf'_cons hF x
      rw [he]
      exact (continuous_apply a).min (ih hF)
    · have he : F = ∅ := by simpa using hF
      subst F
      convert (continuous_apply a : Continuous (fun x : Fin n → ℝ => x a)) using 1
      funext x
      exact Finset.inf'_singleton x

def bump (F : Finset (Fin n)) (t : ℝ) (i : Fin n) : ℝ := if i ∈ F then t else 0

lemma bump_sum (F : Finset (Fin n)) (t : ℝ) : ∑ i, bump F t i = (F.card : ℝ) * t := by
  simp [bump, sum_ite_mem]

noncomputable def up (F : Finset (Fin n)) (h : F.Nonempty) (v : Fin n) (x : Fin n → ℝ) :=
  fun i => x i - bump F (cut F h x) i + bump {v} (3 * cut F h x) i

noncomputable def down (F : Finset (Fin n)) (v : Fin n) (y : Fin n → ℝ) :=
  fun i => y i + bump F (y v / 3) i - bump {v} (y v) i

lemma continuous_up (F : Finset (Fin n)) (h : F.Nonempty) (v : Fin n) :
    Continuous (up F h v) := by
  apply continuous_pi
  intro i
  have hc := continuous_cut F h
  unfold up bump
  split_ifs <;> fun_prop

lemma continuous_down (F : Finset (Fin n)) (v : Fin n) :
    Continuous (down F v) := by
  apply continuous_pi
  intro i
  unfold down bump
  split_ifs <;> fun_prop

lemma cut_zero {F : Finset (Fin n)} {h : F.Nonempty} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) {a : Fin n} (ha : a ∈ F) (hz : x a = 0) : cut F h x = 0 := by
  apply le_antisymm
  · rw [← hz]
    exact inf'_le x ha
  · exact le_inf' h x fun i _ => hx i

lemma cut_shift {F : Finset (Fin n)} {h : F.Nonempty} {x y : Fin n → ℝ} {t : ℝ}
    (he : ∀ i ∈ F, y i = x i + t) : cut F h y = cut F h x + t := by
  obtain ⟨a, ha, hea⟩ := exists_mem_eq_inf' h x
  apply le_antisymm
  · change F.inf' h y ≤ _
    rw [cut, hea, ← he a ha]
    exact inf'_le y ha
  · exact le_inf' h y fun i hi => by
      rw [he i hi]
      exact add_le_add_left (inf'_le x hi) _

abbrev roundSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

noncomputable def step_homeo {S : Finset (Finset (Fin n))} {F : Finset (Fin n)} {v : Fin n}
    (hp : ∀ G ∈ S, G.card = 3) (hF : F ∈ S) (hv : ∀ G ∈ S, v ∉ G) :
    realization S ≃ₜ realization (step S F v) := by
  let h : F.Nonempty := card_pos.mp (by rw [hp F hF]; decide)
  have hc := hp F hF
  have hvF := hv F hF
  have hsub : ∀ G ∈ S, G ≠ F → ∃ a ∈ F, a ∉ G := by
    intro G hG hne
    by_contra! hh
    exact hne (eq_of_subset_of_card_le hh (by rw [hc, hp G hG])).symm
  have old_v (x : realization S) : x.val v = 0 := by
    obtain ⟨G, hG, hs⟩ := x.property.2
    exact by_contra fun hn => hv G hG (hs v hn)
  have new_min (y : realization (step S F v)) : cut F h y.val = 0 := by
    obtain ⟨G, hG, hs⟩ := y.property.2
    rcases mem_union.mp hG with hG | hG
    · obtain ⟨a, ha, haG⟩ := hsub G (mem_of_mem_erase hG) (mem_erase.mp hG).1
      exact cut_zero y.property.1.1 ha (by_contra fun hn => haG (hs a hn))
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hG
      apply cut_zero y.property.1.1 ha
      by_contra hn
      simpa [show a ≠ v from fun he => hvF (he ▸ ha)] using hs a hn
  have upp (x : realization S) : up F h v x.val ∈ realization (step S F v) := by
    have hx := x.property.1
    have hm : 0 ≤ cut F h x.val := le_inf' h _ fun i _ => hx.1 i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      have hi := hx.1 i
      by_cases hiF : i ∈ F
      · have hb : cut F h x.val ≤ x.val i := inf'_le _ hiF
        have hn : i ≠ v := fun he => hvF (he ▸ hiF)
        simp [up, bump, hiF, hn]
        linarith
      · by_cases hiv : i = v
        · subst i
          simp [up, bump, hvF]
          linarith
        · simpa [up, bump, hiF, hiv] using hi
    · simp only [up, sum_add_distrib, sum_sub_distrib, bump_sum, hc, card_singleton,
        Nat.cast_ofNat, Nat.cast_one, one_mul, hx.2]
      ring
    · obtain ⟨G, hG, hs⟩ := x.property.2
      by_cases he : G = F
      · subst G
        obtain ⟨a, ha, ha'⟩ := exists_mem_eq_inf' h x.val
        refine ⟨insert v (F.erase a), mem_union.mpr (Or.inr (mem_image_of_mem _ ha)), ?_⟩
        intro i hi
        by_cases hiv : i = v
        · exact mem_insert.mpr (Or.inl hiv)
        have hiF : i ∈ F := by
          by_contra hn
          exact hi (by simp [up, bump, hn, hiv, show x.val i = 0 by
            by_contra hn'; exact hn (hs i hn')])
        have hia : i ≠ a := by
          rintro rfl
          exact hi (by simp [up, bump, ha, hiv, cut, ha'])
        exact mem_insert_of_mem (mem_erase.mpr ⟨hia, hiF⟩)
      · obtain ⟨a, ha, haG⟩ := hsub G hG he
        have hz := cut_zero (h := h) hx.1 ha (by_contra fun hn => haG (hs a hn))
        refine ⟨G, mem_union.mpr (Or.inl (mem_erase.mpr ⟨he, hG⟩)), fun i hi => hs i ?_⟩
        simpa [up, bump, hz] using hi
  have downp (y : realization (step S F v)) : down F v y.val ∈ realization S := by
    have hy := y.property.1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      have hi := hy.1 i
      have hj := hy.1 v
      by_cases hiv : i = v
      · subst i
        simp [down, bump, hvF]
      · by_cases hiF : i ∈ F <;> simp [down, bump, hiv, hiF] <;> linarith
    · simp only [down, sum_sub_distrib, sum_add_distrib, bump_sum, hc, card_singleton,
        Nat.cast_ofNat, Nat.cast_one, one_mul, hy.2]
      ring
    · obtain ⟨G, hG, hs⟩ := y.property.2
      rcases mem_union.mp hG with hG | hG
      · have hz : y.val v = 0 := by_contra fun hn => hv G (mem_of_mem_erase hG) (hs v hn)
        refine ⟨G, mem_of_mem_erase hG, fun i hi => hs i ?_⟩
        simpa [down, bump, hz] using hi
      · refine ⟨F, hF, ?_⟩
        intro i hi
        by_contra hn
        by_cases he : i = v
        · subst i
          exact hi (by simp [down, bump, hvF])
        · have hz : y.val i = 0 := by
            by_contra hne
            exact (mem_insert.mp (patch_subset hG (hs i hne))).elim he hn
          exact hi (by simp [down, bump, hn, he, hz])
  refine
    { toFun := fun x => ⟨up F h v x.val, upp x⟩
      invFun := fun y => ⟨down F v y.val, downp y⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ((continuous_up F h v).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_down F v).comp continuous_subtype_val).subtype_mk _ }
  · intro x
    apply Subtype.ext
    funext i
    have he : up F h v x.val v = 3 * cut F h x.val := by simp [up, bump, hvF, old_v x]
    change down F v (up F h v x.val) i = x.val i
    unfold down
    rw [he]
    by_cases hiv : i = v <;> by_cases hiF : i ∈ F <;> simp [up, bump, hiv, hiF] <;> ring
  · intro y
    have he : cut F h (down F v y.val) = y.val v / 3 := by
      rw [cut_shift (x := y.val) (t := y.val v / 3), new_min, zero_add]
      intro i hi
      have hn : i ≠ v := fun he => hvF (he ▸ hi)
      simp [down, bump, hi, hn]
    apply Subtype.ext
    funext i
    change up F h v (down F v y.val) i = y.val i
    unfold up
    rw [he]
    by_cases hiv : i = v <;> by_cases hiF : i ∈ F <;> simp [down, bump, hiv, hiF] <;> ring

variable {n : ℕ}

def face (e : Fin 3 × Bool ↪ Fin n) (σ : Fin 3 → Bool) : Finset (Fin n) :=
  univ.image fun i => e (i, σ i)

def oct (e : Fin 3 × Bool ↪ Fin n) : Finset (Finset (Fin n)) :=
  univ.image (face e)

def seeds (e : Fin 3 × Bool ↪ Fin n) : Finset (Fin n) := univ.map e

@[simp] lemma mem_face (e : Fin 3 × Bool ↪ Fin n) (σ : Fin 3 → Bool) (i : Fin 3) (b : Bool) :
    e (i,b) ∈ face e σ ↔ σ i = b := by
  simp [face, e.injective.eq_iff, Prod.mk.injEq, eq_comm, and_comm]

lemma face_card (e : Fin 3 × Bool ↪ Fin n) (σ : Fin 3 → Bool) : (face e σ).card = 3 := by
  rw [face, card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.fst (e.injective h)

lemma oct_card (e : Fin 3 × Bool ↪ Fin n) : (oct e).card = 8 := by
  rw [oct, card_image_of_injective]
  · simp
  · intro σ τ h
    funext i
    have hh : e (i, σ i) ∈ face e τ := h ▸ (mem_face e σ i (σ i)).mpr rfl
    exact ((mem_face e τ i (σ i)).mp hh).symm

lemma oct_vertices (e : Fin 3 × Bool ↪ Fin n) : (oct e).biUnion id = seeds e := by
  ext i
  simp only [mem_biUnion, id_eq, seeds, mem_map]
  constructor
  · rintro ⟨G, hG, hi⟩
    rw [oct, mem_image] at hG
    obtain ⟨σ, _, rfl⟩ := hG
    rw [face, mem_image] at hi
    obtain ⟨j, _, hj⟩ := hi
    exact ⟨(j, σ j), mem_univ _, hj⟩
  · rintro ⟨⟨j,b⟩, _, rfl⟩
    refine ⟨face e (fun _ => b), ?_, (mem_face e (fun _ => b) j b).mpr rfl⟩
    rw [oct]
    exact mem_image_of_mem _ (mem_univ _)

noncomputable def fill (e : Fin 3 × Bool ↪ Fin n) (f : Fin 3 × Bool → ℝ) (i : Fin n) : ℝ :=
  if h : ∃ j, e j = i then f h.choose else 0

@[simp] lemma fill_apply (e : Fin 3 × Bool ↪ Fin n) (f : Fin 3 × Bool → ℝ) (j : Fin 3 × Bool) :
    fill e f (e j) = f j := by
  have h : ∃ k, e k = e j := ⟨j, rfl⟩
  rw [fill, dif_pos h, e.injective h.choose_spec]

lemma sum_seed (e : Fin 3 × Bool ↪ Fin n) (x : Fin n → ℝ)
    (hx : ∀ i, (¬ ∃ j, e j = i) → x i = 0) :
    ∑ i, x i = ∑ j : Fin 3, (x (e (j,true)) + x (e (j,false))) := by
  calc
    ∑ i, x i = ∑ i ∈ (univ : Finset (Fin 3 × Bool)).image e, x i := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      apply hx
      simpa using hi
    _ = ∑ j : Fin 3 × Bool, x (e j) := sum_image e.injective.injOn
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [add_comm]

abbrev Diamond := {z : EuclideanSpace ℝ (Fin 3) | ∑ i, |z.ofLp i| = 1}

noncomputable def signed (z : EuclideanSpace ℝ (Fin 3)) (j : Fin 3 × Bool) : ℝ :=
  max (if j.2 then z.ofLp j.1 else -z.ofLp j.1) 0

noncomputable def octHomeo (e : Fin 3 × Bool ↪ Fin n) : realization (oct e) ≃ₜ Diamond := by
  let f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun x => WithLp.toLp 2 (fun i => x (e (i,true)) - x (e (i,false)))
  have off (x : realization (oct e)) (i : Fin n) (h : ¬ ∃ j, e j = i) : x.val i = 0 := by
    obtain ⟨G, hG, hs⟩ := x.property.2
    obtain ⟨σ, _, rfl⟩ := mem_image.mp hG
    by_contra hn
    obtain ⟨j, _, hj⟩ := mem_image.mp (hs i hn)
    exact h ⟨(j, σ j), hj⟩
  have zeroPair (x : realization (oct e)) (i : Fin 3) :
      x.val (e (i,true)) = 0 ∨ x.val (e (i,false)) = 0 := by
    obtain ⟨G, hG, hs⟩ := x.property.2
    obtain ⟨σ, _, rfl⟩ := mem_image.mp hG
    cases hh : σ i
    · exact Or.inl (by_contra fun hn => by simpa [hh] using hs _ hn)
    · exact Or.inr (by_contra fun hn => by simpa [hh] using hs _ hn)
  have fmem (x : realization (oct e)) : f x.val ∈ Diamond := by
    change ∑ i : Fin 3, |x.val (e (i,true)) - x.val (e (i,false))| = 1
    rw [← x.property.1.2, sum_seed e x.val (off x)]
    apply sum_congr rfl
    intro i _
    rcases zeroPair x i with hh | hh
    · rw [hh, zero_sub, abs_neg, abs_of_nonneg (x.property.1.1 _), zero_add]
    · rw [hh, sub_zero, abs_of_nonneg (x.property.1.1 _), add_zero]
  have gmem (z : Diamond) : fill e (signed z.val) ∈ realization (oct e) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      unfold fill
      split
      · exact le_max_right _ _
      · rfl
    · rw [sum_seed e]
      · simp only [fill_apply, signed, Bool.false_eq_true, if_false, if_true]
        rw [← z.property]
        apply sum_congr rfl
        intro i _
        by_cases hz : 0 ≤ z.val.ofLp i
        · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), add_zero, abs_of_nonneg hz]
        · have hz' := le_of_lt (lt_of_not_ge hz)
          rw [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz'), zero_add, abs_of_nonpos hz']
      · intro i hi
        simp [fill, hi]
    · let σ : Fin 3 → Bool := fun i => decide (0 ≤ z.val.ofLp i)
      refine ⟨face e σ, mem_image_of_mem _ (mem_univ _), ?_⟩
      intro i hi
      by_cases hh : ∃ j, e j = i
      · obtain ⟨⟨j,b⟩, rfl⟩ := hh
        rw [fill_apply] at hi
        rw [mem_face]
        cases b <;> by_contra hn
        · have hz : 0 ≤ z.val.ofLp j := by simpa [σ] using hn
          exact hi (max_eq_right (neg_nonpos.mpr hz))
        · have hz : z.val.ofLp j ≤ 0 := le_of_lt (by simpa [σ] using hn)
          exact hi (max_eq_right hz)
      · exact (hi (by simp [fill, hh])).elim
  have cf : Continuous f := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_apply _).sub (continuous_apply _))
  have cg : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => fill e (signed z)) := by
    apply continuous_pi
    intro i
    unfold fill
    split
    · rename_i h
      have hh := (continuous_apply h.choose.1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))
      unfold signed
      cases h.choose.2 <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    · exact continuous_const
  refine
    { toFun := fun x => ⟨f x.val, fmem x⟩
      invFun := fun z => ⟨fill e (signed z.val), gmem z⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (cf.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (cg.comp continuous_subtype_val).subtype_mk _ }
  · intro x
    apply Subtype.ext
    funext i
    change fill e (signed (f x.val)) i = x.val i
    by_cases hh : ∃ j, e j = i
    · obtain ⟨⟨j,b⟩, rfl⟩ := hh
      rw [fill_apply]
      have hp := x.property.1.1 (e (j,true))
      have hm := x.property.1.1 (e (j,false))
      rcases zeroPair x j with hh | hh <;> cases b <;>
        simp [signed, f, hh, hp, hm, max_eq_left, max_eq_right, neg_nonpos.mpr]
    · rw [off x i hh]
      simp [fill, hh]
  · intro z
    apply Subtype.ext
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    funext i
    change fill e (signed z.val) (e (i,true)) - fill e (signed z.val) (e (i,false)) = z.val.ofLp i
    simp only [fill_apply, signed, Bool.false_eq_true, if_false, if_true]
    by_cases hz : 0 ≤ z.val.ofLp i
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · have hz' := le_of_lt (lt_of_not_ge hz)
      rw [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz'), zero_sub, neg_neg]

noncomputable def gauge (z : EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ i, |z.ofLp i|

lemma gauge_cont : Continuous gauge := by
  unfold gauge
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))).abs

lemma gauge_smul (t : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : gauge (t • z) = |t| * gauge z := by
  simp [gauge, Finset.mul_sum, abs_mul, PiLp.smul_apply, smul_eq_mul]

lemma gauge_pos (z : EuclideanSpace ℝ (Fin 3)) (hz : z ≠ 0) : 0 < gauge z := by
  have he : ∃ i, z.ofLp i ≠ 0 := by
    by_contra! h
    apply hz
    ext i
    exact h i
  obtain ⟨i, hi⟩ := he
  exact lt_of_lt_of_le (abs_pos.mpr hi) (single_le_sum (f := fun j => |z.ofLp j|) (fun j _ => abs_nonneg _) (mem_univ i))

noncomputable def diamondRound : Diamond ≃ₜ roundSphere := by
  have h₁ (x : Diamond) : gauge x.val = 1 := x.property
  have h₂ (x : roundSphere) : ‖x.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.property
  have hn (x : Diamond) : 0 < ‖x.val‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hh := h₁ x
    rw [he] at hh
    simp [gauge] at hh
  have hg (x : roundSphere) : 0 < gauge x.val := by
    apply gauge_pos
    intro he
    have hh := h₂ x
    rw [he, norm_zero] at hh
    norm_num at hh
  refine
    { toFun := fun x => ⟨‖x.val‖⁻¹ • x.val, ?_⟩
      invFun := fun x => ⟨(gauge x.val)⁻¹ • x.val, ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · simp [norm_smul, (hn x).ne']
  · change gauge ((gauge x.val)⁻¹ • x.val) = 1
    rw [gauge_smul, abs_of_pos (inv_pos.mpr (hg x)), inv_mul_cancel₀ (hg x).ne']
  · intro x
    apply Subtype.ext
    change (gauge (‖x.val‖⁻¹ • x.val))⁻¹ • (‖x.val‖⁻¹ • x.val) = x.val
    rw [gauge_smul, h₁, mul_one, abs_of_pos (inv_pos.mpr (hn x)), inv_inv,
      smul_smul, mul_inv_cancel₀ (hn x).ne', one_smul]
  · intro x
    apply Subtype.ext
    change ‖(gauge x.val)⁻¹ • x.val‖⁻¹ • ((gauge x.val)⁻¹ • x.val) = x.val
    rw [norm_smul, h₂, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hg x)), inv_inv,
      smul_smul, mul_inv_cancel₀ (hg x).ne', one_smul]
  · exact (((continuous_norm.comp continuous_subtype_val).inv₀ (fun x => (hn x).ne')).smul
      continuous_subtype_val).subtype_mk _
  · exact (((gauge_cont.comp continuous_subtype_val).inv₀ (fun x => (hg x).ne')).smul
      continuous_subtype_val).subtype_mk _

structure Good (B A : Finset (Fin n)) (k : ℕ) (S P : Finset (Finset (Fin n))) : Prop where
  pure : ∀ F ∈ S, F.card = 3
  vertices : S.biUnion id = B ∪ A
  topology : Nonempty (realization S ≃ₜ roundSphere)
  size : S.card = 2 * k + 8
  active_subset : P ⊆ S
  active_size : P.card = 3
  degrees : ∀ x ∈ A, 3 ≤ (incident S x).card ∧
    ((incident S x).card = 3 → ∀ G ∈ P, x ∈ G)

lemma fresh {B A : Finset (Fin n)} {k : ℕ} {S P : Finset (Finset (Fin n))}
    (h : Good B A k S P) {v : Fin n} (hvB : v ∉ B) (hvA : v ∉ A) : ∀ G ∈ S, v ∉ G := by
  intro G hG hvG
  have hh : v ∈ S.biUnion id := mem_biUnion.mpr ⟨G, hG, hvG⟩
  rw [h.vertices] at hh
  exact (mem_union.mp hh).elim hvB hvA

lemma good_step {B A : Finset (Fin n)} {k : ℕ} {S P : Finset (Finset (Fin n))}
    (h : Good B A k S P) {F : Finset (Fin n)} (hF : F ∈ P) {v : Fin n}
    (hvB : v ∉ B) (hvA : v ∉ A) :
    Good B (insert v A) (k+1) (step S F v) (patch F v) ∧
      ∀ x ∈ insert v A, (incident (step S F v) x).card = 3 ↔ x = v := by
  have hf := h.active_subset hF
  have hv := fresh h hvB hvA
  have hc := h.pure F hf
  have hei : (incident (step S F v) v).card = 3 := by
    rw [incident_new hv, patch_card (hv F hf), hc]
  have hgt (x : Fin n) (hx : x ∈ A) : 3 < (incident (step S F v) x).card := by
    rw [incident_step hv hf hc (fun he => hvA (he ▸ hx))]
    obtain ⟨hl, hh⟩ := h.degrees x hx
    by_cases he : (incident S x).card = 3
    · simp [he, hh he F hF]
    · split_ifs <;> omega
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro G hG
      rcases mem_union.mp hG with hG | hG
      · exact h.pure G (mem_of_mem_erase hG)
      · rw [patch_pure (hv F hf) hG, hc]
    · rw [step_vertices hf (by omega), h.vertices]
      ext x
      simp only [mem_insert, mem_union]
      tauto
    · obtain ⟨e⟩ := h.topology
      exact ⟨(step_homeo h.pure hf hv).symm.trans e⟩
    · rw [step_card hv hf hc, h.size]
      omega
    · exact subset_union_right
    · rw [patch_card (hv F hf), hc]
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨hei.ge, fun _ _ hG => patch_mem_v hG⟩
      · have hh := hgt x hx
        exact ⟨by omega, fun he => (hh.ne' he).elim⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [hei]
    · have hh := hgt x hx
      have hn : x ≠ v := fun he => hvA (he ▸ hx)
      simp [hh.ne', hn]

set_option maxHeartbeats 1200000 in
lemma many (e : Fin 3 × Bool ↪ Fin n) (k : ℕ) (A : Finset (Fin n))
    (hk : A.card = k) (hd : Disjoint (seeds e) A) :
    ∃ f : Fin (k.factorial * 3^k) → Finset (Finset (Fin n)),
      Function.Injective f ∧ ∀ i, ∃ P, Good (seeds e) A k (f i) P := by
  classical
  induction k generalizing A with
  | zero =>
    have hA := card_eq_zero.mp hk
    subst A
    refine ⟨fun _ => oct e, fun i j _ => Fin.ext (by have hi := i.isLt; have hj := j.isLt; norm_num at hi hj; omega), fun _ => ?_⟩
    have hc := oct_card e
    obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq (s := oct e) (n := 3) (by omega)
    refine ⟨P, ?_⟩
    refine ⟨?_, by simp [oct_vertices], ⟨(octHomeo e).trans diamondRound⟩, by simpa using hc,
      hP, hPc, by simp⟩
    intro G hG
    obtain ⟨σ, _, rfl⟩ := mem_image.mp hG
    exact face_card e σ
  | succ k ih =>
    let B := seeds e
    have cutA (v : A) : (A.erase v.val).card = k := by
      have := card_erase_add_one v.property
      omega
    have prev (v : A) := ih (A.erase v.val) (cutA v)
      (hd.mono_right (erase_subset _ _))
    choose f hf hgood using prev
    choose P hP using hgood
    let T := Σ v : A, Fin (k.factorial * 3^k) × Fin 3
    let E : T ≃ Fin ((k+1).factorial * 3^(k+1)) :=
      Fintype.equivFinOfCardEq (by
        dsimp [T]
        rw [Fintype.card_sigma]
        simp [hk, Nat.factorial_succ, pow_succ, mul_assoc, mul_comm, mul_left_comm])
    let chooseFace (v : A) (i : Fin (k.factorial * 3^k)) : Fin 3 ≃ P v i :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, (hP v i).active_size])).symm
    let out (a : T) := step (f a.1 a.2.1) (chooseFace a.1 a.2.1 a.2.2).val a.1.val
    have vB (v : A) : v.val ∉ B := fun h => disjoint_left.mp hd h v.property
    have advance (a : T) :
        Good B A (k+1) (out a) (patch (chooseFace a.1 a.2.1 a.2.2).val a.1.val) ∧
        ∀ x ∈ A, (incident (out a) x).card = 3 ↔ x = a.1.val := by
      have hh := good_step (hP a.1 a.2.1) (chooseFace a.1 a.2.1 a.2.2).property
        (vB a.1) (notMem_erase _ _)
      rwa [insert_erase a.1.property] at hh
    refine ⟨out ∘ E.symm, ?_, fun i => ⟨_, (advance (E.symm i)).1⟩⟩
    apply Function.Injective.comp _ E.symm.injective
    intro a b hab
    have hv : a.1 = b.1 := by
      apply Subtype.ext
      apply (advance b).2 a.1.val a.1.property |>.mp
      rw [← hab]
      exact ((advance a).2 _ a.1.property).mpr rfl
    obtain ⟨v,i,j⟩ := a
    obtain ⟨w,i',j'⟩ := b
    change v = w at hv
    subst w
    have recov (i : Fin (k.factorial * 3^k)) (j : Fin 3) :=
      step_recover (fresh (hP v i) (vB v) (notMem_erase _ _))
        ((hP v i).active_subset (chooseFace v i j).property)
        ((hP v i).pure _ ((hP v i).active_subset (chooseFace v i j).property))
    have ra := recov i j
    have rb := recov i' j'
    change step (f v i) (chooseFace v i j).val v.val =
      step (f v i') (chooseFace v i' j').val v.val at hab
    rw [hab] at ra
    have hF := ra.1.symm.trans rb.1
    have hi : i = i' := hf v (ra.2.symm.trans (by rw [hF]; exact rb.2))
    subst i'
    have hj : j = j' := (chooseFace v i).injective (Subtype.ext hF)
    subst j'
    rfl

lemma lower (k : ℕ) : k.factorial * 3^k ≤ s 2 (k+6) (2*k+8) := by
  classical
  let e : Fin 3 × Bool ↪ Fin (k+6) :=
    ((Fintype.equivOfCardEq (by decide) : Fin 3 × Bool ≃ Fin 6).toEmbedding).trans
      ⟨Fin.castLE (by omega), fun a b h => Fin.ext (congrArg (fun z : Fin (k+6) => z.val) h)⟩
  let A := (seeds e)ᶜ
  have hc : (seeds e).card = 6 := by simp [seeds]
  have hk : A.card = k := by simp [A, card_compl, hc]
  have hd : Disjoint (seeds e) A := disjoint_compl_right
  obtain ⟨f, hf, hgood⟩ := many e k A hk hd
  have good (i : Fin (k.factorial * 3^k)) : IsSimplicialSphere 2 (f i) ∧ (f i).card = 2*k+8 := by
    obtain ⟨P, hP⟩ := hgood i
    refine ⟨⟨hP.pure, ?_, hP.topology⟩, hP.size⟩
    intro v
    have hh : v ∈ (f i).biUnion id := by rw [hP.vertices]; simp [A]
    exact mem_biUnion.mp hh
  unfold s
  simpa using Nat.card_le_card_of_injective (fun i => (⟨f i, good i⟩ :
    {S // IsSimplicialSphere 2 S ∧ S.card = 2*k+8}))
    (fun _ _ h => hf (congrArg Subtype.val h))

noncomputable def ratio (k : ℕ) : ℝ :=
  ((k.factorial : ℝ) * 3^k) / ((k : ℝ) + 6)^(k+4)

lemma ratio_pos (k : ℕ) : 0 < ratio k := by
  unfold ratio
  have := Nat.factorial_pos k
  positivity

lemma ratio_grows (k : ℕ) (hk : 100 ≤ k) :
    (101/100 : ℝ) * ratio k ≤ ratio (k+1) := by
  let x : ℝ := (k : ℝ) + 6
  let L : ℝ := (k.factorial : ℝ) * 3^k
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : 0 < x+1 := by positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb : (x+1)^(k+4) ≤ (11/4 : ℝ) * x^(k+4) := by
    have hc : (1 + 1/x : ℝ)^(k+4) ≤ 11/4 := calc
      (1 + 1/x : ℝ)^(k+4) ≤ (Real.exp (1/x))^(k+4) :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (1/x)) _
      _ = Real.exp (↑(k+4) * (1/x)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_iff₀ hx, one_mul]
        dsimp [x]
        push_cast
        linarith
      _ ≤ 11/4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have he : x+1 = (1 + 1/x) * x := by field_simp
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have he : ratio (k+1) = (L * (3*((k : ℝ)+1))) / ((x+1)^(k+4) * (x+1)) := by
    unfold ratio
    rw [Nat.factorial_succ]
    push_cast
    have hpow : k + 1 + 4 = k + 4 + 1 := by omega
    rw [hpow, pow_succ (3 : ℝ) k, pow_succ ((k : ℝ) + 1 + 6) (k+4)]
    dsimp [L, x]
    congr 1 <;> ring
  change (101/100 : ℝ) * (L / x^(k+4)) ≤ ratio (k+1)
  rw [he, ← mul_div_assoc, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
  calc
    (101/100 * L) * ((x+1)^(k+4) * (x+1)) ≤
        (101/100 * L) * ((11/4 * x^(k+4)) * (x+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hx'.le) (by positivity)
    _ = L * x^(k+4) * (101/100 * (11/4) * (x+1)) := by ring
    _ ≤ L * x^(k+4) * (3*((k : ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [x]
      linarith
    _ = (L * (3*((k : ℝ)+1))) * x^(k+4) := by ring

lemma ratio_unbounded (C : ℝ) : ∃ k, C < ratio k := by
  let r := ratio 100 / 100
  have hr : 0 < r := div_pos (ratio_pos _) (by norm_num)
  have h (j : ℕ) : ratio 100 + (j : ℝ) * r ≤ ratio (100+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hg := ratio_grows (100+j) (by omega)
      have hh : ratio 100 ≤ ratio (100+j) := by
        have hn : 0 ≤ (j : ℝ) * r := by positivity
        linarith
      rw [show 100 + (j+1) = (100+j)+1 by omega]
      push_cast
      dsimp [r] at *
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (C/r)
  have hh := (div_lt_iff₀ hr).mp hj
  exact ⟨100+j, by linarith [h j, ratio_pos 100]⟩

end Mo463360

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463360.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 2 (by decide)
  obtain ⟨k, hk⟩ := Mo463360.ratio_unbounded C
  have hl : ((k.factorial : ℝ) * 3^k) ≤ (s 2 (k+6) (2*k+8) : ℝ) := by
    exact_mod_cast Mo463360.lower k
  have hu := hl.trans (hC (k+6) (2*k+8))
  have he : ((2*k+8 : ℕ) : ℝ) / (2 : ℝ) = ((k+4 : ℕ) : ℝ) := by
    push_cast
    ring
  norm_num only [Nat.cast_ofNat] at hu
  rw [he, Real.rpow_natCast] at hu
  push_cast at hu
  have hp : (0 : ℝ) < ((k : ℝ)+6)^(k+4) := by positivity
  exact (not_lt_of_ge ((div_le_iff₀ hp).mpr hu)) hk
