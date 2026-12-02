import OMAStatements.S_mo_448407

open OMA.S_mo_448407

namespace OMA.Mo448407

private theorem crossing_mono {S T : Finset Pt} (h : S ⊆ T) {z : Pt} :
    crossing S z → crossing T z := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hx⟩
  exact ⟨a, h ha, b, h hb, c, h hc, d, h hd, hx⟩

private theorem general_mono {S T : Finset Pt} (h : S ⊆ T) (hg : general T) : general S :=
  fun a ha b hb c hc => hg a (h ha) b (h hb) c (h hc)

private theorem coordinates (k : ℕ) : spectrum k ↔ ∃ n ≤ 4 * k, coordinateTest n k := by
  classical
  constructor
  · rintro ⟨S, Z, hk, hg, hz⟩
    have hw (z : Z) := (hz z).mp z.property
    choose a ha b hb c hc d hd hcross using hw
    let T : Finset Pt := Finset.univ.biUnion fun z : Z => {a z, b z, c z, d z}
    have hT : T ⊆ S := by
      intro x hx
      obtain ⟨z, _, hx⟩ := Finset.mem_biUnion.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [ha z, hb z, hc z, hd z]
    have hcard : T.card ≤ 4 * k := by
      calc
        _ ≤ ∑ z : Z, ({a z, b z, c z, d z} : Finset Pt).card := Finset.card_biUnion_le
        _ ≤ ∑ _z : Z, 4 := Finset.sum_le_sum fun z _ => by
          calc
            _ ≤ ({b z, c z, d z} : Finset Pt).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c z, d z} : Finset Pt).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({d z} : Finset Pt).card + 1 + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
            _ = 4 := by simp
        _ = 4 * k := by simp [hk, Nat.mul_comm]
    have hTZ (z : Pt) : z ∈ Z ↔ crossing T z := by
      constructor
      · intro hz'
        let i : Z := ⟨z, hz'⟩
        have hmem {x : Pt} (hx : x ∈ ({a i, b i, c i, d i} : Finset Pt)) : x ∈ T :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
        exact ⟨a i, hmem (by simp), b i, hmem (by simp), c i, hmem (by simp),
          d i, hmem (by simp), hcross i⟩
      · exact fun h => (hz z).mpr (crossing_mono hT h)
    let p : Fin T.card ≃ T := (Finset.equivFinOfCardEq rfl).symm
    let q : Fin k ≃ Z := (Finset.equivFinOfCardEq hk).symm
    have hp (x : Pt) : (∃ i, (p i).val = x) ↔ x ∈ T :=
      ⟨fun ⟨i, hi⟩ => hi ▸ (p i).property, fun hx => ⟨p.symm ⟨x, hx⟩, by simp⟩⟩
    have hq (x : Pt) : (∃ i, (q i).val = x) ↔ x ∈ Z :=
      ⟨fun ⟨i, hi⟩ => hi ▸ (q i).property, fun hx => ⟨q.symm ⟨x, hx⟩, by simp⟩⟩
    refine ⟨T.card, hcard, (↑) ∘ p, (↑) ∘ q, Subtype.val_injective.comp q.injective,
      fun i j l => hg _ (hT (p i).property) _ (hT (p j).property) _ (hT (p l).property), ?_⟩
    intro z
    change (∃ i, (q i).val = z) ↔ _
    rw [hq, hTZ]
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, d, hd, h⟩
      obtain ⟨i, rfl⟩ := (hp a).mpr ha
      obtain ⟨j, rfl⟩ := (hp b).mpr hb
      obtain ⟨l, rfl⟩ := (hp c).mpr hc
      obtain ⟨m, rfl⟩ := (hp d).mpr hd
      exact ⟨i, j, l, m, h⟩
    · rintro ⟨i, j, l, m, h⟩
      exact ⟨p i, (p i).property, p j, (p j).property, p l, (p l).property,
        p m, (p m).property, h⟩
  · rintro ⟨n, _, p, q, hq, hg, hz⟩
    let S := Finset.univ.image p
    let Z := Finset.univ.image q
    have hS (x : Pt) : x ∈ S ↔ ∃ i, p i = x := by simp [S]
    have hZ (x : Pt) : x ∈ Z ↔ ∃ i, q i = x := by simp [Z]
    refine ⟨S, Z, by simp [Z, Finset.card_image_of_injective _ hq], ?_, ?_⟩
    · intro a ha b hb c hc
      obtain ⟨i, rfl⟩ := (hS a).mp ha
      obtain ⟨j, rfl⟩ := (hS b).mp hb
      obtain ⟨l, rfl⟩ := (hS c).mp hc
      exact hg i j l
    · intro z
      rw [hZ, hz]
      constructor
      · rintro ⟨i, j, l, m, h⟩
        exact ⟨p i, (hS _).mpr ⟨i, rfl⟩, p j, (hS _).mpr ⟨j, rfl⟩,
          p l, (hS _).mpr ⟨l, rfl⟩, p m, (hS _).mpr ⟨m, rfl⟩, h⟩
      · rintro ⟨a, ha, b, hb, c, hc, d, hd, h⟩
        obtain ⟨i, rfl⟩ := (hS a).mp ha
        obtain ⟨j, rfl⟩ := (hS b).mp hb
        obtain ⟨l, rfl⟩ := (hS c).mp hc
        obtain ⟨m, rfl⟩ := (hS d).mp hd
        exact ⟨i, j, l, m, h⟩

private theorem orient_cycle (a b c : Pt) : orient b c a = orient a b c := by
  unfold orient; ring

private theorem orient_swap (a b c : Pt) : orient a c b = -orient a b c := by
  unfold orient; ring

private theorem orient_mix (a b c d : Pt) (t : ℝ) :
    orient a b (mix c d t) = (1 - t) * orient a b c + t * orient a b d := by
  simp only [orient, mix]; ring

private theorem orient_line {a b z : Pt} (h : inside z a b) : orient a b z = 0 := by
  obtain ⟨t, _, _, rfl⟩ := h
  rw [orient_mix]
  simp only [orient]
  ring

private theorem inside_reverse {a b z : Pt} (h : inside z a b) : inside z b a := by
  obtain ⟨t, ht, ht', rfl⟩ := h
  refine ⟨1 - t, by linarith, by linarith, ?_⟩
  apply Prod.ext <;> simp only [mix] <;> ring

private theorem orient_relation (a b c d : Pt) :
    orient a b c - orient a b d + orient a c d - orient b c d = 0 := by
  unfold orient; ring

private theorem signs_of_mix {x y t : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : 0 < t) (ht' : t < 1) (h : (1 - t) * x + t * y = 0) :
    (0 < x) ≠ (0 < y) := by
  intro he
  have h1 : 0 < 1 - t := sub_pos.mpr ht'
  rcases hx.lt_or_gt with hx' | hx'
  · have hy' : y < 0 := lt_of_le_of_ne (le_of_not_gt fun hy' => hx'.not_gt (he.mpr hy')) hy
    linarith [mul_neg_of_pos_of_neg h1 hx', mul_neg_of_pos_of_neg ht hy']
  · linarith [mul_pos h1 hx', mul_pos ht (he.mp hx')]

private theorem div_bounds {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (0 < x) ≠ (0 < y)) : 0 < x / (x - y) ∧ x / (x - y) < 1 := by
  rcases hx.lt_or_gt with hx' | hx'
  · have hy' : 0 < y := by
      by_contra hn
      exact h (propext ⟨fun hg => (hx'.not_gt hg).elim, fun hg => (hn hg).elim⟩)
    have hd : x - y < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hx' hd, (div_lt_iff_of_neg hd).2 (by linarith)⟩
  · have hy' : y < 0 := by
      apply lt_of_le_of_ne _ hy
      exact le_of_not_gt fun hp => h (propext ⟨fun _ => hp, fun _ => hx'⟩)
    have hd : 0 < x - y := by linarith
    exact ⟨div_pos hx' hd, (div_lt_iff₀ hd).2 (by linarith)⟩

private def meets (a b c d : Pt) : Prop := ∃ z, inside z a b ∧ inside z c d

private theorem meets_iff {a b c d : Pt}
    (hA : orient a b c ≠ 0) (hB : orient a b d ≠ 0)
    (hC : orient a c d ≠ 0) (hD : orient b c d ≠ 0) :
    meets a b c d ↔
      ((0 < orient a b c) ≠ (0 < orient a b d)) ∧
      ((0 < orient a c d) ≠ (0 < orient b c d)) := by
  have cda := orient_cycle a c d
  have cdb := orient_cycle b c d
  constructor
  · rintro ⟨z, hz, hz'⟩
    have h₁ := orient_line hz
    have h₂ := orient_line hz'
    obtain ⟨t, ht, ht', he⟩ := hz
    obtain ⟨u, hu, hu', he'⟩ := hz'
    rw [he', orient_mix] at h₁
    rw [he, orient_mix, cda, cdb] at h₂
    exact ⟨signs_of_mix hA hB hu hu' h₁, signs_of_mix hC hD ht ht' h₂⟩
  · rintro ⟨h₁, h₂⟩
    let A := orient a b c
    let B := orient a b d
    let C := orient a c d
    let D := orient b c d
    have hr : -(A - B) = C - D := by linarith [orient_relation a b c d]
    have hden : C - D ≠ 0 := sub_ne_zero.mpr fun h => h₂ (show (0 < C) = (0 < D) by rw [h])
    obtain ⟨ht, ht'⟩ := div_bounds hC hD h₂
    obtain ⟨hu, hu'⟩ := div_bounds hA hB h₁
    refine ⟨mix a b (C / (C - D)), ⟨_, ht, ht', rfl⟩, _, hu, hu', ?_⟩
    change mix a b (C / (C - D)) = mix c d (A / (A - B))
    have he : A / (A - B) = -A / (C - D) := by rw [← hr, div_neg, neg_div, neg_neg]
    rw [he]
    apply Prod.ext <;> simp only [mix] <;> field_simp [hden] <;>
      dsimp [A, B, C, D] <;> unfold orient <;> ring

private theorem same_endpoint {a b c z : Pt} (h : inside z a b) (h' : inside z a c) :
    orient a c b = 0 := by
  have hz := orient_line h'
  obtain ⟨t, ht, _, rfl⟩ := h
  rw [orient_mix] at hz
  have hzero : orient a c a = 0 := by simp [orient]
  rw [hzero, mul_zero, zero_add] at hz
  exact (mul_eq_zero.mp hz).resolve_left ht.ne'

private theorem intersection_unique {a b c d z w : Pt} (ha : orient c d a ≠ 0)
    (hz : inside z a b) (hz' : inside z c d) (hw : inside w a b) (hw' : inside w c d) :
    z = w := by
  have hz₀ := orient_line hz'
  have hw₀ := orient_line hw'
  obtain ⟨t, _, _, rfl⟩ := hz
  obtain ⟨u, _, _, rfl⟩ := hw
  rw [orient_mix] at hz₀ hw₀
  have hs : orient c d a - orient c d b ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he] at hz₀
    apply ha
    linear_combination hz₀
  have hp : (t - u) * (orient c d a - orient c d b) = 0 := by
    linear_combination hw₀ - hz₀
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hs)
  rw [he]

private noncomputable def sign (x : ℝ) : Bool := decide (0 < x)

private theorem pos_neg {x : ℝ} (h : x ≠ 0) : (0 < -x) = ¬ (0 < x) := by
  apply propext
  rw [neg_pos]
  exact ⟨fun hn => hn.not_gt, fun hn => lt_of_le_of_ne (le_of_not_gt hn) h⟩

-- The alternating orientation relation excludes the sign patterns that would allow two pairings.
private theorem quartet {a b c d : Pt}
    (hA : orient a b c ≠ 0) (hB : orient a b d ≠ 0)
    (hC : orient a c d ≠ 0) (hD : orient b c d ≠ 0) :
    let P := meets a b c d
    let Q := meets a c b d
    let R := meets a d b c
    ((P ∨ Q ∨ R) ↔
      (sign (orient a b c) ^^ sign (orient a b d) ^^
        sign (orient a c d) ^^ sign (orient b c d)) = false) ∧
      (P → ¬ Q) ∧ (P → ¬ R) ∧ (Q → ¬ R) := by
  have hcb : orient c b d = -orient b c d := by
    rw [← orient_cycle c b d, orient_swap b c d]
  have hdb : orient d b c = orient b c d := (orient_cycle d b c).symm
  have hp := meets_iff hA hB hC hD
  have hq := @meets_iff a c b d (by simpa [orient_swap a b c] using hA) hC hB (by simpa [hcb] using hD)
  have hr := @meets_iff a d b c (by simpa [orient_swap a b d] using hB)
    (by simpa [orient_swap a c d] using hC) hA (by simpa [hdb] using hD)
  rw [orient_swap a b c, hcb, pos_neg hA, pos_neg hD] at hq
  rw [orient_swap a b d, orient_swap a c d, hdb, pos_neg hB, pos_neg hC] at hr
  dsimp only
  rw [hp, hq, hr]
  have rel := orient_relation a b c d
  by_cases a₀ : 0 < orient a b c <;> by_cases b₀ : 0 < orient a b d <;>
    by_cases c₀ : 0 < orient a c d <;> by_cases d₀ : 0 < orient b c d <;>
      simp [sign, a₀, b₀, c₀, d₀] <;> linarith

private theorem crossing_quad_iff {a b c d z : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossing {a, b, c, d} z ↔
      (inside z a b ∧ inside z c d) ∨ (inside z a c ∧ inside z b d) ∨
        (inside z a d ∧ inside z b c) := by
  classical
  constructor
  · rintro ⟨u, hu, v, hv, w, hw, x, hx, huv, huw, hux, hvw, hvx, hwx, huz, hwz⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw hx
    grind [inside_reverse]
  · rintro (h | h | h)
    · exact ⟨a, by simp, b, by simp, c, by simp, d, by simp, hab, hac, had, hbc, hbd, hcd,
        h.1, h.2⟩
    · exact ⟨a, by simp, c, by simp, b, by simp, d, by simp, hac, hab, had, hbc.symm, hcd, hbd,
        h.1, h.2⟩
    · exact ⟨a, by simp, d, by simp, b, by simp, c, by simp, had, hab, hac, hbd.symm, hcd.symm, hbc,
        h.1, h.2⟩

private theorem card_quad {a b c d : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset Pt).card = 4 := by
  classical
  simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

private theorem support_of_crossing {S : Finset Pt} {z : Pt} (hz : crossing S z) :
    ∃ U ⊆ S, U.card = 4 ∧ crossing U z := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, h₁, h₂⟩ := hz
  refine ⟨{a, b, c, d}, ?_, card_quad hab hac had hbc hbd hcd,
    (crossing_quad_iff hab hac had hbc hbd hcd).2 (Or.inl ⟨h₁, h₂⟩)⟩
  simp [Finset.insert_subset_iff, ha, hb, hc, hd]

private theorem crossing_quad_unique {U : Finset Pt} {z w : Pt}
    (hg : general U) (hc : U.card = 4) (hz : crossing U z) (hw : crossing U w) : z = w := by
  classical
  obtain ⟨a, ha, b, hb, c, hc', d, hd, hab, hac, had, hbc, hbd, hcd, h₁, h₂⟩ := hz
  have hs : ({a, b, c, d} : Finset Pt) ⊆ U := by simp [Finset.insert_subset_iff, ha, hb, hc', hd]
  have he := Finset.eq_of_subset_of_card_le hs (by rw [hc, card_quad hab hac had hbc hbd hcd])
  have hA := hg a ha b hb c hc' hab hac hbc
  have hB := hg a ha b hb d hd hab had hbd
  have hC := hg a ha c hc' d hd hac had hcd
  have hD := hg b hb c hc' d hd hbc hbd hcd
  obtain ⟨_, hpq, hpr, _⟩ := quartet hA hB hC hD
  rw [← he, crossing_quad_iff hab hac had hbc hbd hcd] at hw
  rcases hw with (⟨hw₁, hw₂⟩ | ⟨hw₁, hw₂⟩ | ⟨hw₁, hw₂⟩)
  · exact intersection_unique (by rwa [orient_cycle]) h₁ h₂ hw₁ hw₂
  · exact (hpq ⟨z, h₁, h₂⟩ ⟨w, hw₁, hw₂⟩).elim
  · exact (hpr ⟨z, h₁, h₂⟩ ⟨w, hw₁, hw₂⟩).elim

private def edge (z : Pt) (E : Finset Pt) : Prop := by
  classical
  exact ∃ a b, a ≠ b ∧ inside z a b ∧ E = {a, b}

private theorem edge_card {z : Pt} {E : Finset Pt} (h : edge z E) : E.card = 2 := by
  classical
  obtain ⟨a, b, hab, _, rfl⟩ := h
  simp [Finset.card_insert_of_notMem, hab]

private theorem edge_at_endpoint {z x : Pt} {E : Finset Pt} (h : edge z E) (hx : x ∈ E) :
    ∃ y, x ≠ y ∧ inside z x y ∧ E = {x, y} := by
  classical
  obtain ⟨a, b, hab, hz, rfl⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab, hz, rfl⟩
  · exact ⟨a, hab.symm, inside_reverse hz, Finset.pair_comm _ _⟩

private theorem edge_disjoint {S E F : Finset Pt} {z : Pt} (hg : general S)
    (hE : E ⊆ S) (hF : F ⊆ S) (he : edge z E) (hf : edge z F) (hne : E ≠ F) :
    Disjoint E F := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨a, hxa, hza, rfl⟩ := edge_at_endpoint he hx
  obtain ⟨b, hxb, hzb, rfl⟩ := edge_at_endpoint hf hx'
  have hab : a ≠ b := fun heq => hne (by rw [heq])
  exact (hg x (hE hx) b (hF (by simp)) a (hE (by simp)) hxb hxa hab.symm)
    (same_endpoint hza hzb)

private theorem support_edges {U : Finset Pt} {z : Pt} (hc : U.card = 4) (hz : crossing U z) :
    ∃ E F, edge z E ∧ edge z F ∧ Disjoint E F ∧ U = E ∪ F := by
  classical
  obtain ⟨a, ha, b, hb, c, hc', d, hd, hab, hac, had, hbc, hbd, hcd, h₁, h₂⟩ := hz
  have hs : ({a, b, c, d} : Finset Pt) ⊆ U := by simp [Finset.insert_subset_iff, ha, hb, hc', hd]
  have he := Finset.eq_of_subset_of_card_le hs (by rw [hc, card_quad hab hac had hbc hbd hcd])
  refine ⟨{a, b}, {c, d}, ⟨a, b, hab, h₁, rfl⟩, ⟨c, d, hcd, h₂, rfl⟩, ?_, ?_⟩
  · simp [Finset.disjoint_left, hac, had, hbc, hbd]
  · rw [← he]
    ext x
    simp [or_left_comm]

private theorem crossing_of_edges {S E F : Finset Pt} {z : Pt}
    (hE : E ⊆ S) (hF : F ⊆ S) (he : edge z E) (hf : edge z F) (hd : Disjoint E F) :
    crossing S z := by
  classical
  obtain ⟨a, b, hab, h₁, rfl⟩ := he
  obtain ⟨c, d, hcd, h₂, rfl⟩ := hf
  have heq {x y : Pt} (hx : x ∈ ({a,b} : Finset Pt)) (hy : y ∈ ({c,d} : Finset Pt)) :
      x ≠ y := fun h => Finset.disjoint_left.mp hd hx (h ▸ hy)
  exact ⟨a, hE (by simp), b, hE (by simp), c, hF (by simp), d, hF (by simp), hab,
    heq (by simp) (by simp), heq (by simp) (by simp), heq (by simp) (by simp),
    heq (by simp) (by simp), hcd, h₁, h₂⟩

private theorem triple_edges {S U V : Finset Pt} {z : Pt} (hg : general S)
    (hU : U ⊆ S) (hV : V ⊆ S) (hUc : U.card = 4) (hVc : V.card = 4)
    (hu : crossing U z) (hv : crossing V z) (hne : U ≠ V) :
    ∃ E F G, E ⊆ S ∧ F ⊆ S ∧ G ⊆ S ∧ edge z E ∧ edge z F ∧ edge z G ∧
      Disjoint E F ∧ Disjoint E G ∧ Disjoint F G := by
  classical
  obtain ⟨E, F, he, hf, hef, rfl⟩ := support_edges hUc hu
  obtain ⟨G, H, hg', hh, hgh, rfl⟩ := support_edges hVc hv
  have hE := Finset.subset_union_left.trans hU
  have hF := Finset.subset_union_right.trans hU
  have hG := Finset.subset_union_left.trans hV
  have hH := Finset.subset_union_right.trans hV
  have hn : G ≠ H := by
    rintro rfl
    have hz : G.card = 0 := Finset.card_eq_zero.mpr (by simpa using hgh)
    have hc := edge_card hg'
    omega
  have hnew : (G ≠ E ∧ G ≠ F) ∨ (H ≠ E ∧ H ≠ F) := by
    by_cases hge : G = E
    · by_cases hhf : H = F
      · exact (hne (by rw [hge, hhf])).elim
      · exact Or.inr ⟨fun h => hn (hge.trans h.symm), hhf⟩
    · by_cases hgf : G = F
      · by_cases hhe : H = E
        · exact (hne (by rw [hgf, hhe, Finset.union_comm])).elim
        · exact Or.inr ⟨hhe, fun h => hn (hgf.trans h.symm)⟩
      · exact Or.inl ⟨hge, hgf⟩
  rcases hnew with ⟨hge, hgf⟩ | ⟨hhe, hhf⟩
  · exact ⟨E, F, G, hE, hF, hG, he, hf, hg', hef,
      edge_disjoint hg hE hG he hg' hge.symm, edge_disjoint hg hF hG hf hg' hgf.symm⟩
  · exact ⟨E, F, H, hE, hF, hH, he, hf, hh, hef,
      edge_disjoint hg hE hH he hh hhe.symm, edge_disjoint hg hF hH hf hh hhf.symm⟩

private theorem six_of_triple {S E F G : Finset Pt} {z : Pt}
    (hE : E ⊆ S) (hF : F ⊆ S) (hG : G ⊆ S)
    (he : edge z E) (hf : edge z F) (hg : edge z G)
    (hef : Disjoint E F) (heg : Disjoint E G) (hfg : Disjoint F G) : 6 ≤ S.card := by
  classical
  have hsub : E ∪ F ∪ G ⊆ S := Finset.union_subset (Finset.union_subset hE hF) hG
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨heg, hfg⟩),
    Finset.card_union_of_disjoint hef, edge_card he, edge_card hf, edge_card hg] at hcard

private noncomputable def flag (U : Finset Pt) : Bool := by
  classical
  exact decide (∃ z, crossing U z)

private theorem flag_true {U : Finset Pt} : flag U = true ↔ ∃ z, crossing U z := by
  classical
  simp [flag]

private theorem quartet_flag {a b c d : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hA : orient a b c ≠ 0) (hB : orient a b d ≠ 0)
    (hC : orient a c d ≠ 0) (hD : orient b c d ≠ 0) :
    flag {a, b, c, d} = !(sign (orient a b c) ^^ sign (orient a b d) ^^
      sign (orient a c d) ^^ sign (orient b c d)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [flag_true, Bool.not_eq_true', ← (quartet hA hB hC hD).1]
  simp only [crossing_quad_iff hab hac had hbc hbd hcd, exists_or, meets]

-- Every orientation sign of a triple occurs in two of the five quadruples.
private theorem parity_five : ∀ a b c d e f g h i j : Bool,
    (!(g ^^ h ^^ i ^^ j) ^^ !(d ^^ e ^^ f ^^ j) ^^ !(b ^^ c ^^ f ^^ i) ^^
      !(a ^^ c ^^ e ^^ h) ^^ !(a ^^ b ^^ d ^^ g)) = true := by decide

private def indicator (b : Bool) : ℕ := if b = true then 1 else 0

private theorem one_of_five : ∀ a b c d e : Bool,
    (a ^^ b ^^ c ^^ d ^^ e) = true → indicator a + indicator b + indicator c +
      indicator d + indicator e ≤ 2 →
        indicator a + indicator b + indicator c + indicator d + indicator e = 1 := by decide

-- With five vertices, different crossed quadruples have different crossing locations.
private theorem five {S Z : Finset Pt} (hs : S.card = 5) (hg : general S) (hZ : Z.card ≤ 2)
    (hsites : ∀ z, crossing S z → z ∈ Z) : ∃ z, crossing S z ∧ ∀ w, crossing S w → w = z := by
  classical
  let p : Fin 5 ≃ S := (Finset.equivFinOfCardEq hs).symm
  let v : Fin 5 → Pt := (↑) ∘ p
  have hv : Function.Injective v := Subtype.val_injective.comp p.injective
  have hmem (i) : v i ∈ S := (p i).property
  have hsurj {x : Pt} (hx : x ∈ S) : ∃ i, v i = x := ⟨p.symm ⟨x, hx⟩, by simp [v]⟩
  let drop (i : Fin 5) := S.erase (v i)
  have hdrop (i) : drop i ⊆ S := Finset.erase_subset _ _
  have hcard (i) : (drop i).card = 4 := by
    change (S.erase (v i)).card = 4
    rw [Finset.card_erase_of_mem (hmem i), hs]
  have hinj : Function.Injective drop := by
    intro i j he
    apply hv
    by_contra hn
    have hi : v i ∈ drop j := Finset.mem_erase.mpr ⟨hn, hmem i⟩
    rw [← he] at hi
    exact Finset.notMem_erase _ _ hi
  have henum (i a b c d : Fin 5) (h : ∀ j, j ≠ i ↔ j = a ∨ j = b ∨ j = c ∨ j = d) :
      drop i = {v a, v b, v c, v d} := by
    ext x
    simp only [drop, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hx⟩
      obtain ⟨j, rfl⟩ := hsurj hx
      simpa only [hv.eq_iff] using (h j).mp (fun he => hn (congrArg v he))
    · rintro (rfl | rfl | rfl | rfl)
      all_goals exact ⟨fun he => (h _).2 (by simp) (hv he), hmem _⟩
  let s (i j k : Fin 5) := sign (orient (v i) (v j) (v k))
  let B (i : Fin 5) := flag (drop i)
  have hor (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      orient (v i) (v j) (v k) ≠ 0 :=
    hg _ (hmem i) _ (hmem j) _ (hmem k) (hv.ne hij) (hv.ne hik) (hv.ne hjk)
  have hB (i a b c d : Fin 5) (h : ∀ j, j ≠ i ↔ j = a ∨ j = b ∨ j = c ∨ j = d)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      B i = !(s a b c ^^ s a b d ^^ s a c d ^^ s b c d) := by
    change flag (drop i) = _
    rw [henum i a b c d h]
    exact quartet_flag (hv.ne hab) (hv.ne hac) (hv.ne had) (hv.ne hbc) (hv.ne hbd) (hv.ne hcd)
      (hor a b c hab hac hbc) (hor a b d hab had hbd) (hor a c d hac had hcd) (hor b c d hbc hbd hcd)
  have hodd : (B 0 ^^ B 1 ^^ B 2 ^^ B 3 ^^ B 4) = true := by
    rw [hB 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hB 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hB 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hB 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hB 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact parity_five (s 0 1 2) (s 0 1 3) (s 0 1 4) (s 0 2 3) (s 0 2 4)
      (s 0 3 4) (s 1 2 3) (s 1 2 4) (s 1 3 4) (s 2 3 4)
  let K := Finset.univ.filter fun i : Fin 5 => B i = true
  have hchoice (i : K) : ∃ z, crossing (drop i) z :=
    flag_true.mp (Finset.mem_filter.mp i.property).2
  choose q hq using hchoice
  have hqinj : Function.Injective q := by
    intro i j he
    by_contra hn
    have hne : drop i ≠ drop j := fun he' => hn (Subtype.ext (hinj he'))
    have hj : crossing (drop j) (q i) := he ▸ hq j
    obtain ⟨E, F, G, hE, hF, hG, he, hf, hg', hef, heg, hfg⟩ :=
      triple_edges hg (hdrop i) (hdrop j) (hcard i) (hcard j) (hq i) hj hne
    have h6 := six_of_triple hE hF hG he hf hg' hef heg hfg
    omega
  let qZ (i : K) : Z := ⟨q i, hsites _ (crossing_mono (hdrop i) (hq i))⟩
  have hle : K.card ≤ 2 := by
    have h := Fintype.card_le_of_injective qZ (fun _ _ he => hqinj (congrArg Subtype.val he))
    exact (by simpa using h : K.card ≤ Z.card).trans hZ
  have hsum : K.card = indicator (B 0) + indicator (B 1) + indicator (B 2) +
      indicator (B 3) + indicator (B 4) := by
    simp only [K, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, indicator]
    change indicator (B 0) + (indicator (B 1) + (indicator (B 2) +
      (indicator (B 3) + indicator (B 4)))) = _
    simp only [indicator]
    omega
  have hone : K.card = 1 := by
    rw [hsum] at hle ⊢
    exact one_of_five _ _ _ _ _ hodd hle
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
  have hiK : i ∈ K := by simp [hi]
  have hz := hq ⟨i, hiK⟩
  refine ⟨q ⟨i, hiK⟩, crossing_mono (hdrop i) hz, ?_⟩
  intro w hw
  obtain ⟨U, hU, hUc, hwU⟩ := support_of_crossing hw
  have hr : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hU, fun h => by rw [h, hs] at hUc; omega⟩
  obtain ⟨x, hx, hUx⟩ := Finset.ssubset_iff_exists_subset_erase.mp hr
  obtain ⟨j, rfl⟩ := hsurj hx
  have hUw : crossing (drop j) w := crossing_mono hUx hwU
  have hjK : j ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, flag_true.mpr ⟨w, hUw⟩⟩
  have hji : j = i := by simpa [hi] using hjK
  subst j
  exact crossing_quad_unique (general_mono (hdrop i) hg) (hcard i) hUw hz

private theorem at_two_sites {Z : Finset Pt} {u z w : Pt} (hZ : Z.card ≤ 2)
    (hu : u ∈ Z) (hz : z ∈ Z) (hw : w ∈ Z) (hne : z ≠ w) : u = z ∨ u = w := by
  classical
  by_contra hn
  have huz : u ≠ z := fun h => hn (Or.inl h)
  have huw : u ≠ w := fun h => hn (Or.inr h)
  have hs : ({u, z, w} : Finset Pt) ⊆ Z := by simp [Finset.insert_subset_iff, hu, hz, hw]
  have hc := Finset.card_le_card hs
  simp [Finset.card_insert_of_notMem, huz, huw, hne] at hc
  omega

-- Three concurrent edges leave a crossing at the same point after any vertex is erased.
private theorem crossing_erase_of_triple {S E F G : Finset Pt} {z y : Pt}
    (hE : E ⊆ S) (hF : F ⊆ S) (hG : G ⊆ S)
    (he : edge z E) (hf : edge z F) (hg : edge z G)
    (hef : Disjoint E F) (heg : Disjoint E G) (hfg : Disjoint F G) :
    crossing (S.erase y) z := by
  classical
  have hs {T : Finset Pt} (hT : T ⊆ S) (hy : y ∉ T) : T ⊆ S.erase y :=
    fun _ hi => Finset.mem_erase.mpr ⟨fun h => hy (h ▸ hi), hT hi⟩
  by_cases hyE : y ∈ E
  · exact crossing_of_edges (hs hF (Finset.disjoint_left.mp hef hyE))
      (hs hG (Finset.disjoint_left.mp heg hyE)) hf hg hfg
  · by_cases hyF : y ∈ F
    · exact crossing_of_edges (hs hE hyE) (hs hG (Finset.disjoint_left.mp hfg hyF)) he hg heg
    · exact crossing_of_edges (hs hE hyE) (hs hF hyF) he hf hef

private theorem six {S Z : Finset Pt} (hs : S.card = 6) (hg : general S) (hZ : Z.card ≤ 2)
    (hsites : ∀ z, crossing S z → z ∈ Z) {z w : Pt} (hz : crossing S z) (hw : crossing S w) :
    z = w := by
  classical
  by_contra hn
  have hfive {x : Pt} (hx : x ∈ S) :
      ∃ u, crossing (S.erase x) u ∧ ∀ v, crossing (S.erase x) v → v = u := by
    have hsub := Finset.erase_subset x S
    exact five (by rw [Finset.card_erase_of_mem hx, hs]) (general_mono hsub hg) hZ
      (fun u hu => hsites u (crossing_mono hsub hu))
  obtain ⟨T, hT, hTc, hzT⟩ := support_of_crossing hz
  obtain ⟨U, hU, hUc, hwU⟩ := support_of_crossing hw
  have hcommon : ∃ x ∈ T, x ∈ U := by
    by_contra! h
    have hcard := Finset.card_le_card (Finset.union_subset hT hU)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr h), hTc, hUc, hs] at hcard
    omega
  -- Erasing a common vertex removes both chosen quadruples but leaves a crossing.
  obtain ⟨x, hxT, hxU⟩ := hcommon
  obtain ⟨u, hu, _⟩ := hfive (hT hxT)
  obtain ⟨V, hVx, hVc, huV⟩ := support_of_crossing hu
  have hV := hVx.trans (Finset.erase_subset x S)
  have hxV : x ∉ V := fun hx => Finset.notMem_erase _ _ (hVx hx)
  have huZ := hsites u (crossing_mono hV huV)
  have htriple : ∃ E F G, E ⊆ S ∧ F ⊆ S ∧ G ⊆ S ∧ edge u E ∧ edge u F ∧ edge u G ∧
      Disjoint E F ∧ Disjoint E G ∧ Disjoint F G := by
    rcases at_two_sites hZ huZ (hsites z hz) (hsites w hw) hn with he | he
    · exact triple_edges hg hT hV hTc hVc (he ▸ hzT) huV (fun h => hxV (h ▸ hxT))
    · exact triple_edges hg hU hV hUc hVc (he ▸ hwU) huV (fun h => hxV (h ▸ hxU))
  obtain ⟨E, F, G, hE, hF, hG, he, hf, hg', hef, heg, hfg⟩ := htriple
  have hall {A : Finset Pt} {v : Pt} (hA : A ⊆ S) (hAc : A.card = 4) (hvA : crossing A v) : v = u := by
    have hproper : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨hA, fun h => by rw [h, hs] at hAc; omega⟩
    obtain ⟨y, hy, hAy⟩ := Finset.ssubset_iff_exists_subset_erase.mp hproper
    obtain ⟨p, _, hp⟩ := hfive hy
    exact (hp v (crossing_mono hAy hvA)).trans
      (hp u (crossing_erase_of_triple hE hF hG he hf hg' hef heg hfg)).symm
  exact hn ((hall hT hTc hzT).trans (hall hU hUc hwU).symm)

-- On seven or more vertices, any two single-vertex deletions share a five-point subset.
private theorem unique_site {S Z : Finset Pt} (hg : general S) (hZ : Z.card ≤ 2)
    (hsites : ∀ z, crossing S z → z ∈ Z) {z w : Pt} (hz : crossing S z) (hw : crossing S w) :
    z = w := by
  classical
  revert hg hsites z w
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro hg hsites z w hz hw
  by_cases hsmall : S.card ≤ 4
  · obtain ⟨U, hU, hUc, _⟩ := support_of_crossing hz
    have hc := Finset.card_le_card hU
    exact crossing_quad_unique hg (by omega) hz hw
  by_cases h5 : S.card = 5
  · obtain ⟨u, _, hu⟩ := five h5 hg hZ hsites
    exact (hu z hz).trans (hu w hw).symm
  by_cases h6 : S.card = 6
  · exact six h6 hg hZ hsites hz hw
  obtain ⟨T, hT, hTc, hzT⟩ := support_of_crossing hz
  obtain ⟨U, hU, hUc, hwU⟩ := support_of_crossing hw
  have hproper {A : Finset Pt} (hA : A ⊆ S) (hAc : A.card = 4) : A ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hA, fun h => by rw [h] at hAc; omega⟩
  obtain ⟨x, hx, hTx⟩ := Finset.ssubset_iff_exists_subset_erase.mp (hproper hT hTc)
  obtain ⟨y, hy, hUy⟩ := Finset.ssubset_iff_exists_subset_erase.mp (hproper hU hUc)
  have hcard : 5 ≤ ((S.erase x).erase y).card := by
    by_cases hym : y ∈ S.erase x
    · rw [Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hx]
      omega
    · rw [Finset.erase_eq_of_notMem hym, Finset.card_erase_of_mem hx]
      omega
  obtain ⟨V, hV, hVc⟩ := Finset.exists_subset_card_eq hcard
  have hVx : V ⊆ S.erase x := hV.trans (Finset.erase_subset _ _)
  have hVy : V ⊆ S.erase y := fun v hv => by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hV hv)
    exact Finset.mem_erase.mpr ⟨hne, (Finset.erase_subset _ _) hm⟩
  have hVsub := hVx.trans (Finset.erase_subset x S)
  obtain ⟨v, hv, _⟩ := five hVc (general_mono hVsub hg) hZ
    (fun v hv => hsites v (crossing_mono hVsub hv))
  have hzv {a : Pt} (ha : a ∈ S) {u : Pt} (hu : crossing (S.erase a) u)
      (hva : V ⊆ S.erase a) : u = v :=
    ih _ (Finset.erase_ssubset ha) (general_mono (Finset.erase_subset a S) hg)
      (fun u hu => hsites u (crossing_mono (Finset.erase_subset a S) hu))
      hu (crossing_mono hva hv)
  exact (hzv hx (crossing_mono hTx hzT) hVx).trans (hzv hy (crossing_mono hUy hwU) hVy).symm

private theorem no_two : ¬ spectrum 2 := by
  classical
  rintro ⟨S, Z, hZ, hg, hz⟩
  have hsites (z : Pt) (h : crossing S z) : z ∈ Z := (hz z).mpr h
  have hcard : Z.card ≤ 1 := Finset.card_le_one.mpr fun z hz' w hw' =>
    unique_site hg hZ.le hsites ((hz z).mp hz') ((hz w).mp hw')
  omega

end OMA.Mo448407

theorem OMA.solution : type_of% @OMA.S_mo_448407.main := by
  exact ⟨OMA.Mo448407.coordinates, OMA.Mo448407.no_two⟩
