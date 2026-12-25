import OMAReductions.R_mo_265770_R1

-- Credit: @GusEllerm

/-!
Proof of `mo-265770.R1.H2`:
Simultaneous `st`-ordering for any decreasing chain `G 0 ≥ G 1 ≥ ... ≥ G (n - 1)` of
cut-vertex-free finite simple graphs.

We prove the stronger statement for connected `G 0` with prescribed distinct endpoints `s, t`
(`ord s` minimum, `ord t` maximum) by triple induction on `(n, Fintype.card V, edgeCount (G 1))`:
- For `n = 1` (single 2-connected graph), delete `t`; if `G \ {t}` is 2-connected, recurse on
  `G \ {t}` with `(s, w)` for a neighbor `w ≠ s` of `t`; otherwise split at a cut-vertex `c`
  of `G \ {t}` into `L ∪ {t}` and `K ∪ {c, t}` (adding virtual edge `c-t`) and splice `K`
  immediately after `c`.
- For `n ≥ 2`, if `G 1` has no edges we reduce to `n = 1`; if `G 1` is connected we drop `G 0`;
  otherwise we pick a nontrivial connected component `C` of `G 1` (`2 ≤ |C| < |V|`), recurse on
  `C` (smaller `n`) and on each connected component `K` of `G 0 \ C` (contracting `C` to either
  one vertex `v_C` or two adjacent vertices `α, β`), and splice the resulting orderings together.
-/

namespace OMA.P_mo_265770_R1_H2

open SimpleGraph

/- Basic order and graph definitions -/

private def CutVertexFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Reachable u v → G.Reachable u w →
    ∀ (huv : v ≠ u) (huw : w ≠ u),
      (G.induce {x : V | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩

private def ValidOrder {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ord : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ u : V,
    ((∃ v : V, G.Reachable u v ∧ ord v < ord u) → ∃ v : V, G.Adj u v ∧ ord v < ord u) ∧
    ((∃ v : V, G.Reachable u v ∧ ord u < ord v) → ∃ v : V, G.Adj u v ∧ ord u < ord v)

private def ValidFn {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ u : V,
    ((∃ v : V, G.Reachable u v ∧ f v < f u) → ∃ v : V, G.Adj u v ∧ f v < f u) ∧
    ((∃ v : V, G.Reachable u v ∧ f u < f v) → ∃ v : V, G.Adj u v ∧ f u < f v)

private lemma equiv_of_inj_nat {V : Type*} [Fintype V] (f : V → ℕ) (hf : Function.Injective f) :
    ∃ ord : V ≃ Fin (Fintype.card V), ∀ u v : V, ord u < ord v ↔ f u < f v := by
  classical
  let S : Finset ℕ := Finset.univ.image f
  have hcard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let eS : Fin (Fintype.card V) ≃o S := S.orderIsoOfFin hcard
  let eV : V ≃ S := Equiv.ofBijective
    (fun v => ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩)
    ⟨fun u v h => hf (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by
       obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
       exact ⟨v, rfl⟩⟩
  refine ⟨eV.trans eS.toEquiv.symm, fun u v => ?_⟩
  have hlt : eS.toEquiv.symm (eV u) < eS.toEquiv.symm (eV v) ↔ eV u < eV v := by
    simp [eS.symm.lt_iff_lt]
  exact hlt

private lemma pair_lt_iff {M a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M) :
    a₁ * M + b₁ < a₂ * M + b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) := by
  constructor
  · intro h
    by_cases ha : a₁ < a₂
    · exact Or.inl ha
    · right
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        have hgt : a₂ + 1 ≤ a₁ := by omega
        have hmul : (a₂ + 1) * M ≤ a₁ * M := Nat.mul_le_mul_right M hgt
        have hdist : (a₂ + 1) * M = a₂ * M + M := Nat.add_one_mul a₂ M
        omega
      subst ha_eq
      exact ⟨rfl, by omega⟩
  · rintro (ha | ⟨rfl, hb⟩)
    · have hle : (a₁ + 1) * M ≤ a₂ * M := Nat.mul_le_mul_right M ha
      have hdist : (a₁ + 1) * M = a₁ * M + M := Nat.add_one_mul a₁ M
      omega
    · omega

private lemma pair_inj {M a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (h : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : ¬ (a₁ * M + b₁ < a₂ * M + b₂) := by omega
  have h2 : ¬ (a₂ * M + b₂ < a₁ * M + b₁) := by omega
  rw [pair_lt_iff hb₁ hb₂] at h1
  rw [pair_lt_iff hb₂ hb₁] at h2
  omega

private lemma validOrder_of_validFn {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V → ℕ} {ord : V ≃ Fin (Fintype.card V)}
    (hord : ∀ u v, ord u < ord v ↔ f u < f v) (hf : ValidFn G f) :
    ValidOrder G ord := by
  intro u
  constructor
  · rintro ⟨v, hrv, hlt⟩
    obtain ⟨w, hadj, hw⟩ := (hf u).1 ⟨v, hrv, (hord v u).mp hlt⟩
    exact ⟨w, hadj, (hord w u).mpr hw⟩
  · rintro ⟨v, hrv, hlt⟩
    obtain ⟨w, hadj, hw⟩ := (hf u).2 ⟨v, hrv, (hord u v).mp hlt⟩
    exact ⟨w, hadj, (hord u w).mpr hw⟩

private lemma validOrder_le_of_same_comp {V : Type*} [Fintype V] {G₀ G₁ : SimpleGraph V}
    (hle : G₁ ≤ G₀) (hconn : G₁.Connected) {ord : V ≃ Fin (Fintype.card V)}
    (h1 : ValidOrder G₁ ord) : ValidOrder G₀ ord := by
  intro u
  constructor
  · rintro ⟨v, _, hlt⟩
    obtain ⟨w, hadj, hw⟩ := (h1 u).1 ⟨v, hconn u v, hlt⟩
    exact ⟨w, hle hadj, hw⟩
  · rintro ⟨v, _, hlt⟩
    obtain ⟨w, hadj, hw⟩ := (h1 u).2 ⟨v, hconn u v, hlt⟩
    exact ⟨w, hle hadj, hw⟩

/- Walk and induced-subgraph reachability helpers -/

private lemma reachable_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} (h : (G.induce S).Reachable u v) : G.Reachable u.1 v.1 := by
  rcases h with ⟨p⟩
  exact ⟨p.map (SimpleGraph.Embedding.induce S).toHom⟩

private lemma walk_first_exit {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a : V, ∃ ha : a ∈ S, ∃ b : V, b ∉ S ∧ G.Adj a b ∧
      (G.induce S).Reachable ⟨u, hu⟩ ⟨a, ha⟩ := by
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨a, ha, b, hb, hab, hr⟩ := ih hy hv
      have hstep : (G.induce S).Adj ⟨x, hu⟩ ⟨y, hy⟩ := hxy
      exact ⟨a, ha, b, hb, hab, hstep.reachable.trans hr⟩
    · exact ⟨x, hu, y, hy, hxy, Reachable.refl _⟩

private lemma walk_lift_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hS : ∀ x ∈ p.support, x ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy q ih =>
    have hy : y ∈ S := hS y (by simp)
    have hq : ∀ w ∈ q.support, w ∈ S := fun w hw => hS w (by simp [hw])
    have hstep : (G.induce S).Adj ⟨x, hu⟩ ⟨y, hy⟩ := hxy
    exact hstep.reachable.trans (ih hq hy hv)

private lemma induce_reachable_mono {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) {u v : S} (h : (G.induce S).Reachable u v) :
    (G.induce T).Reachable ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩ := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy q ih =>
    have hstep : (G.induce T).Adj ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩ := hxy
    exact hstep.reachable.trans ih

private lemma cutVertexFree_induce_union_comp {V : Type*} {G : SimpleGraph V}
    (hcf : CutVertexFree G) {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) :
    CutVertexFree (G.induce S) := by
  have hreach_closed : ∀ x ∈ S, ∀ y, G.Reachable x y → y ∈ S := by
    intro x hx y ⟨p⟩
    induction p with
    | nil => exact hx
    | @cons a b c hab _ ih => exact ih (hclosed a hx b hab)
  intro u v w huv huw hvu hwu
  have huvG : G.Reachable u.1 v.1 := reachable_of_induce huv
  have huwG : G.Reachable u.1 w.1 := reachable_of_induce huw
  have hvu' : v.1 ≠ u.1 := fun h => hvu (Subtype.ext h)
  have hwu' : w.1 ≠ u.1 := fun h => hwu (Subtype.ext h)
  rcases hcf u.1 v.1 w.1 huvG huwG hvu' hwu' with ⟨p⟩
  -- Every vertex of `p` is reachable from `v.1 ∈ S` in `G`, hence in `S`
  have hstep : ∀ (a b : {x : V | x ≠ u.1}) (q : (G.induce {x : V | x ≠ u.1}).Walk a b)
      (ha : a.1 ∈ S) (hb : b.1 ∈ S),
      ((G.induce S).induce {x : S | x ≠ u}).Reachable
        ⟨⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
        ⟨⟨b.1, hb⟩, fun h => b.2 (congrArg Subtype.val h)⟩ := by
    intro a b q ha hb
    induction q with
    | nil => exact Reachable.refl _
    | @cons x y z hxy r ih =>
      have hyS : y.1 ∈ S := hclosed x.1 ha y.1 hxy
      have hadj : ((G.induce S).induce {t : S | t ≠ u}).Adj
          ⟨⟨x.1, ha⟩, fun h => x.2 (congrArg Subtype.val h)⟩
          ⟨⟨y.1, hyS⟩, fun h => y.2 (congrArg Subtype.val h)⟩ := hxy
      exact hadj.reachable.trans (ih hyS hb)
  exact hstep ⟨v.1, hvu'⟩ ⟨w.1, hwu'⟩ p v.2 w.2

private def addIsolatedGraph {V W : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ W) :=
  SimpleGraph.fromRel (fun a b : V ⊕ W =>
    match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | _, _ => False)

private lemma cutVertexFree_add_isolated {V W : Type*} {G : SimpleGraph V}
    (hcf : CutVertexFree G) :
    CutVertexFree (addIsolatedGraph (W := W) G) := by
  set H : SimpleGraph (V ⊕ W) := addIsolatedGraph (W := W) G
  have hadj_iff : ∀ a b : V ⊕ W, H.Adj a b ↔
      ∃ x y : V, a = Sum.inl x ∧ b = Sum.inl y ∧ G.Adj x y := by
    intro a b
    simp only [H, addIsolatedGraph, SimpleGraph.fromRel_adj]
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        constructor
        · rintro ⟨_, h | h⟩
          · exact ⟨x, y, rfl, rfl, h⟩
          · exact ⟨x, y, rfl, rfl, h.symm⟩
        · rintro ⟨x', y', hx, hy, h⟩
          cases Sum.inl.inj hx; cases Sum.inl.inj hy
          exact ⟨fun he => G.ne_of_adj h (Sum.inl.inj he), Or.inl h⟩
      | inr _ => simp
    | inr _ => simp
  have hreach_inl : ∀ {x y : V}, H.Reachable (Sum.inl x) (Sum.inl y) → G.Reachable x y := by
    intro x y ⟨p⟩
    have aux : ∀ {a b : V ⊕ W} (q : H.Walk a b),
        ∀ x : V, a = Sum.inl x → ∃ y : V, b = Sum.inl y ∧ G.Reachable x y := by
      intro a b q
      induction q with
      | nil => intro x hx; exact ⟨x, hx, Reachable.refl _⟩
      | @cons a₁ a₂ a₃ h12 r ih =>
        intro x hx
        obtain ⟨x₁, x₂, ha₁, ha₂, hG⟩ := (hadj_iff a₁ a₂).mp h12
        rw [hx] at ha₁
        injection ha₁ with hxx
        subst hxx
        obtain ⟨y, hy, hr⟩ := ih x₂ ha₂
        exact ⟨y, hy, hG.reachable.trans hr⟩
    obtain ⟨y', hy', hr⟩ := aux p x rfl
    injection hy' with hyy
    rwa [hyy]
  have hreach_inr : ∀ {w : W} {b : V ⊕ W}, H.Reachable (Sum.inr w) b → b = Sum.inr w := by
    intro w b ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ b₁ _ h1 _ =>
      obtain ⟨_, _, hne, _, _⟩ := (hadj_iff _ _).mp h1
      exact absurd hne (by simp)
  intro u v w huv huw hvu hwu
  cases u with
  | inr wu =>
    exact absurd (hreach_inr huv) hvu
  | inl xu =>
    have hv_ex : ∃ xv : V, v = Sum.inl xv := by
      cases v with
      | inl xv => exact ⟨xv, rfl⟩
      | inr wv => exact absurd (hreach_inr huv.symm) (by simp)
    have hw_ex : ∃ xw : V, w = Sum.inl xw := by
      cases w with
      | inl xw => exact ⟨xw, rfl⟩
      | inr ww => exact absurd (hreach_inr huw.symm) (by simp)
    obtain ⟨xv, rfl⟩ := hv_ex
    obtain ⟨xw, rfl⟩ := hw_ex
    have hvu' : xv ≠ xu := fun h => hvu (congrArg Sum.inl h)
    have hwu' : xw ≠ xu := fun h => hwu (congrArg Sum.inl h)
    rcases hcf xu xv xw (hreach_inl huv) (hreach_inl huw) hvu' hwu' with ⟨p⟩
    have hlift_p : ∀ (a b : {x : V | x ≠ xu}) (q : (G.induce {x : V | x ≠ xu}).Walk a b),
        (H.induce {x : V ⊕ W | x ≠ Sum.inl xu}).Reachable
          ⟨Sum.inl a.1, fun h => a.2 (Sum.inl.inj h)⟩
          ⟨Sum.inl b.1, fun h => b.2 (Sum.inl.inj h)⟩ := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons a₁ b₁ c₁ hab _ ih =>
        have hstep : (H.induce {x : V ⊕ W | x ≠ Sum.inl xu}).Adj
            ⟨Sum.inl a₁.1, fun h => a₁.2 (Sum.inl.inj h)⟩
            ⟨Sum.inl b₁.1, fun h => b₁.2 (Sum.inl.inj h)⟩ := by
          rw [SimpleGraph.induce_adj, hadj_iff]
          exact ⟨a₁.1, b₁.1, rfl, rfl, hab⟩
        exact hstep.reachable.trans ih
    exact hlift_p ⟨xv, hvu'⟩ ⟨xw, hwu'⟩ p

/- Base case `n = 1`: single 2-connected graph with prescribed endpoints `s ≠ t` -/

private lemma exists_neighbor_ne_of_cutVertexFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcf : CutVertexFree G)
    (hcard : 3 ≤ Fintype.card V) {s t : V} (hst : s ≠ t) :
    ∃ w : V, w ≠ s ∧ w ≠ t ∧ G.Adj t w := by
  classical
  have hv_ex : ∃ v : V, v ≠ s ∧ v ≠ t := by
    by_contra hall
    have hsub : (Finset.univ : Finset V) ⊆ {s, t} := by
      intro x _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      exact hall ⟨x, fun hs => hnot (Or.inl hs), fun ht => hnot (Or.inr ht)⟩
    have hle : Fintype.card V ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    omega
  obtain ⟨v, hvs, hvt⟩ := hv_ex
  have hts : t ≠ s := hst.symm
  rcases hcf s v t (hconn s v) (hconn s t) hvs hts with ⟨p⟩
  obtain ⟨⟨a, has⟩, haS, ⟨b, hbs⟩, hbS, hab, _⟩ :=
    walk_first_exit (S := {x : {y : V | y ≠ s} | x.1 ≠ t}) p hvt (by simp)
  have hbt : b = t := by
    by_contra hne
    exact hbS hne
  subst hbt
  exact ⟨a, has, haS, hab.symm⟩

private lemma single_st_order :
    ∀ m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = m →
      ∀ (G : SimpleGraph V), G.Connected → CutVertexFree G →
      ∀ (s t : V), s ≠ t →
        ∃ ord : V ≃ Fin (Fintype.card V),
          ValidOrder G ord ∧ (∀ v : V, ord s ≤ ord v) ∧ (∀ v : V, ord v ≤ ord t) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ hcard G hconn hcf s t hst
    classical
    by_cases hle2 : Fintype.card V ≤ 2
    · -- `|V| = 2`: `V = {s, t}`, order `s ↦ 0, t ↦ 1`
      have hall : ∀ v : V, v = s ∨ v = t := by
        intro v
        by_contra hnot
        have h3 : ({s, t, v} : Finset V).card = 3 := by
          have hvs : v ≠ s := fun h => hnot (Or.inl h)
          have hvt : v ≠ t := fun h => hnot (Or.inr h)
          rw [Finset.card_insert_of_notMem, Finset.card_pair hvt.symm]
          simp [hst, hvs.symm]
        have hle := Finset.card_le_univ ({s, t, v} : Finset V)
        omega
      let f : V → ℕ := fun v => if v = s then 0 else 1
      have hfinj : Function.Injective f := by
        intro u v huv
        rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl <;>
          simp [f, hst.symm] at huv ⊢
      obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
      have hadj_st : G.Adj s t := by
        rcases hconn s t with ⟨p⟩
        cases p with
        | nil => exact absurd rfl hst
        | @cons _ y _ hsy _ =>
          rcases hall y with rfl | rfl
          · exact absurd rfl (G.ne_of_adj hsy)
          · exact hsy
      refine ⟨ord, validOrder_of_validFn hord ?_, ?_, ?_⟩
      · intro u
        rcases hall u with rfl | rfl
        · constructor
          · rintro ⟨v, _, hlt⟩
            rcases hall v with rfl | rfl <;> simp [f, hst.symm] at hlt
          · intro _
            exact ⟨t, hadj_st, by simp [f, hst.symm]⟩
        · constructor
          · intro _
            exact ⟨s, hadj_st.symm, by simp [f, hst.symm]⟩
          · rintro ⟨v, _, hlt⟩
            rcases hall v with rfl | rfl <;> simp [f, hst.symm] at hlt
      · intro v
        by_cases hvs : v = s
        · subst hvs; exact le_rfl
        · exact le_of_lt ((hord s v).mpr (by simp [f, hvs]))
      · intro v
        by_cases hvt : v = t
        · subst hvt; exact le_rfl
        · have hvs : v = s := (hall v).resolve_right hvt
          rw [hvs]
          exact le_of_lt ((hord s t).mpr (by simp [f, hst.symm]))
    · -- `|V| ≥ 3`: consider `G' = G \ {t}`
      have hge3 : 3 ≤ Fintype.card V := by omega
      let V' := {x : V // x ≠ t}
      let G' : SimpleGraph V' := G.induce {x : V | x ≠ t}
      have hG'_conn : G'.Connected := by
        have hne : Nonempty V' := ⟨⟨s, hst⟩⟩
        exact ⟨fun u v => hcf t u.1 v.1 (hconn t u.1) (hconn t v.1) u.2 v.2⟩
      by_cases hG'_cf : CutVertexFree G'
      · -- Case 1: `G \ {t}` is 2-connected!
        obtain ⟨w, hws, hwt, hadj_tw⟩ := exists_neighbor_ne_of_cutVertexFree hconn hcf hge3 hst
        have hcard' : Fintype.card V' < m := by
          rw [← hcard]
          have h1 : Fintype.card V' + 1 = Fintype.card V := by
            have hcomp : Fintype.card {x : V // ¬ x = t} = Fintype.card V - Fintype.card {x : V // x = t} :=
              Fintype.card_subtype_compl (fun x : V => x = t)
            have hsing : Fintype.card {x : V // x = t} = 1 := Fintype.card_unique
            have hdef : Fintype.card V' = Fintype.card {x : V // ¬ x = t} := rfl
            omega
          omega
        obtain ⟨ord', hval', hs_min', hw_max'⟩ :=
          ih (Fintype.card V') hcard' V' rfl G' hG'_conn hG'_cf ⟨s, hst⟩ ⟨w, hwt⟩
            (fun h => hws (congrArg Subtype.val h).symm)
        let f : V → ℕ := fun v =>
          if hv : v = t then Fintype.card V' else (ord' ⟨v, hv⟩).val
        have hfinj : Function.Injective f := by
          intro u v huv
          by_cases hu : u = t <;> by_cases hv : v = t
          · exact hu.trans hv.symm
          · simp only [f, hu, hv, ↓reduceDIte] at huv
            exact absurd huv (ne_of_gt (ord' ⟨v, hv⟩).isLt)
          · simp only [f, hu, hv, ↓reduceDIte] at huv
            exact absurd huv (ne_of_lt (ord' ⟨u, hu⟩).isLt)
          · simp only [f, hu, hv, ↓reduceDIte] at huv
            have heq : ord' ⟨u, hu⟩ = ord' ⟨v, hv⟩ := Fin.ext huv
            exact congrArg Subtype.val (ord'.injective heq)
        obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
        refine ⟨ord, validOrder_of_validFn hord ?_, ?_, ?_⟩
        · intro u
          by_cases hu : u = t
          · rw [hu]
            constructor
            · intro _
              exact ⟨w, hadj_tw, by simp [f, hwt, (ord' ⟨w, hwt⟩).isLt]⟩
            · rintro ⟨v, _, hlt⟩
              by_cases hv : v = t
              · rw [hv] at hlt; exact absurd hlt (lt_irrefl _)
              · simp only [f, hv, ↓reduceDIte] at hlt
                exact absurd hlt (not_lt.mpr (le_of_lt (ord' ⟨v, hv⟩).isLt))
          · constructor
            · rintro ⟨v, _, hlt⟩
              have hv : v ≠ t := by
                intro hvt
                rw [hvt] at hlt
                simp only [f, hu, ↓reduceDIte] at hlt
                exact absurd hlt (not_lt.mpr (le_of_lt (ord' ⟨u, hu⟩).isLt))
              have hlt' : ord' ⟨v, hv⟩ < ord' ⟨u, hu⟩ := by
                simp only [f, hu, hv, ↓reduceDIte] at hlt
                exact hlt
              obtain ⟨z, hadj', hzlt⟩ := (hval' ⟨u, hu⟩).1 ⟨⟨v, hv⟩, hG'_conn _ _, hlt'⟩
              exact ⟨z.1, hadj', by simp [f, hu, z.2]; exact hzlt⟩
            · intro _
              by_cases huw : u = w
              · rw [huw]
                exact ⟨t, hadj_tw.symm, by simp [f, hwt, (ord' ⟨w, hwt⟩).isLt]⟩
              · have hlt' : ord' ⟨u, hu⟩ < ord' ⟨w, hwt⟩ :=
                  lt_of_le_of_ne (hw_max' ⟨u, hu⟩) (fun h => huw (congrArg Subtype.val (ord'.injective h)))
                obtain ⟨z, hadj', hzlt⟩ := (hval' ⟨u, hu⟩).2 ⟨⟨w, hwt⟩, hG'_conn _ _, hlt'⟩
                exact ⟨z.1, hadj', by simp [f, hu, z.2]; exact hzlt⟩
        · intro v
          by_cases hvs : v = s
          · rw [hvs]
          · refine le_of_lt ((hord s v).mpr ?_)
            by_cases hvt : v = t
            · rw [hvt]; simp [f, hst, (ord' ⟨s, hst⟩).isLt]
            · simp only [f, hst, hvt, ↓reduceDIte]
              exact lt_of_le_of_ne (hs_min' ⟨v, hvt⟩)
                (fun h => hvs (congrArg Subtype.val (ord'.injective (Fin.ext h))).symm)
        · intro v
          by_cases hvt : v = t
          · subst hvt; exact le_rfl
          · exact le_of_lt ((hord v t).mpr (by simp [f, hvt, (ord' ⟨v, hvt⟩).isLt]))
      · -- Case 2: `G' = G \ {t}` has a cut-vertex `c`!
        unfold CutVertexFree at hG'_cf
        push Not at hG'_cf
        obtain ⟨c, v₁, v₂, _, _, hv₁c, hv₂c, hnot_reach⟩ := hG'_cf
        let G'' : SimpleGraph {x : V' // x ≠ c} := G'.induce {x : V' | x ≠ c}
        -- Pick a vertex `v₀` in `G''` whose component `K` does NOT contain `s`
        have hv₀_ex : ∃ v₀ : {x : V' // x ≠ c},
            ∀ hs_ne : (⟨s, hst⟩ : V') ≠ c, ¬ G''.Reachable v₀ ⟨⟨s, hst⟩, hs_ne⟩ := by
          by_cases hsc : (⟨s, hst⟩ : V') = c
          · exact ⟨⟨v₁, hv₁c⟩, fun hne => absurd hsc hne⟩
          · by_cases hr1 : G''.Reachable ⟨v₁, hv₁c⟩ ⟨⟨s, hst⟩, hsc⟩
            · refine ⟨⟨v₂, hv₂c⟩, fun _ hr2 => hnot_reach (hr1.trans hr2.symm)⟩
            · exact ⟨⟨v₁, hv₁c⟩, fun _ hr1' => hr1 hr1'⟩
        obtain ⟨v₀, hv₀_not_s⟩ := hv₀_ex
        let K : Set V := {x : V | ∃ (hxt : x ≠ t) (hxc : (⟨x, hxt⟩ : V') ≠ c),
          G''.Reachable v₀ ⟨⟨x, hxt⟩, hxc⟩}
        let L : Set V := {x : V | x ≠ t ∧ x ∉ K}
        have hv₀_mem_K : v₀.1.1 ∈ K := ⟨v₀.1.2, v₀.2, Reachable.refl _⟩
        have hs_not_K : s ∉ K := by
          rintro ⟨hxt, hxc, hr⟩
          exact hv₀_not_s hxc hr
        have hs_mem_L : s ∈ L := ⟨hst, hs_not_K⟩
        have hc_not_K : c.1 ∉ K := by
          rintro ⟨_, hxc, _⟩
          exact hxc (Subtype.ext rfl)
        have hc_mem_L : c.1 ∈ L := ⟨c.2, hc_not_K⟩
        have hK_ne_t : ∀ x ∈ K, x ≠ t := fun x ⟨hxt, _, _⟩ => hxt
        have hK_ne_c : ∀ x ∈ K, x ≠ c.1 := fun x ⟨_, hxc, _⟩ h => hxc (Subtype.ext h)
        -- There is a vertex `w₀ ∈ L \ {c}` (since `G''` has at least 2 components)
        have hw₀_ex : ∃ w₀ : V, w₀ ∈ L ∧ w₀ ≠ c.1 := by
          by_cases hr1 : G''.Reachable v₀ ⟨v₁, hv₁c⟩
          · refine ⟨v₂.1, ⟨v₂.2, ?_⟩, fun h => hv₂c (Subtype.ext h)⟩
            rintro ⟨_, _, hr2⟩
            exact hnot_reach (hr1.symm.trans hr2)
          · refine ⟨v₁.1, ⟨v₁.2, ?_⟩, fun h => hv₁c (Subtype.ext h)⟩
            rintro ⟨_, _, hr1'⟩
            exact hr1 hr1'
        obtain ⟨w₀, hw₀_L, hw₀_ne_c⟩ := hw₀_ex
        -- No `G`-edge between `K` and `L \ {c}`
        have hno_edge_KL : ∀ x ∈ K, ∀ y ∈ L, y ≠ c.1 → ¬ G.Adj x y := by
          intro x ⟨hxt, hxc, hrx⟩ y ⟨hyt, hyK⟩ hyc hadj
          have hadj'' : G''.Adj ⟨⟨x, hxt⟩, hxc⟩ ⟨⟨y, hyt⟩, fun h => hyc (congrArg Subtype.val h)⟩ :=
            hadj
          exact hyK ⟨hyt, fun h => hyc (congrArg Subtype.val h), hrx.trans hadj''.reachable⟩
        -- `K` has a real `G`-neighbor of `c.1` and a real `G`-neighbor of `t`
        have hK_adj_c : ∃ x ∈ K, G.Adj c.1 x := by
          rcases hG'_conn v₀.1 c with ⟨p⟩
          obtain ⟨a, ha, b, hb, hab, _⟩ :=
            walk_first_exit (S := {z : V' | z.1 ∈ K}) p hv₀_mem_K hc_not_K
          have hbc : b = c := by
            by_contra hne
            exact hno_edge_KL a.1 ha b.1 ⟨b.2, hb⟩ (fun h => hne (Subtype.ext h)) hab
          subst hbc
          exact ⟨a.1, ha, hab.symm⟩
        have hK_adj_t : ∃ x ∈ K, G.Adj t x := by
          rcases hcf c.1 v₀.1.1 t (hconn _ _) (hconn _ _) (hK_ne_c _ hv₀_mem_K) c.2.symm with ⟨p⟩
          obtain ⟨a, ha, b, hb, hab, _⟩ :=
            walk_first_exit (S := {z : {y : V | y ≠ c.1} | z.1 ∈ K}) p hv₀_mem_K (fun h => hK_ne_t t h rfl)
          have hbt : b.1 = t := by
            by_contra hne
            exact hno_edge_KL a.1 ha b.1 ⟨hne, hb⟩ b.2 hab
          refine ⟨a.1, ha, ?_⟩
          have hab' : G.Adj b.1 a.1 := hab.symm
          rwa [hbt] at hab'
        -- Build `V_L = {x : V // x ∈ L ∨ x = t}` and `V_K = {x : V // x ∈ K ∨ x = c.1 ∨ x = t}`
        let VL := {x : V // x ∈ L ∨ x = t}
        let VK := {x : V // x ∈ K ∨ x = c.1 ∨ x = t}
        let addCT : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(c.1, t)}
        have haddCT_adj : ∀ u v : V, addCT.Adj u v ↔
            G.Adj u v ∨ (u = c.1 ∧ v = t) ∨ (u = t ∧ v = c.1) := by
          intro u v
          simp only [addCT, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
            Sym2.eq_iff, ne_eq]
          constructor
          · rintro (h | ⟨h1 | h2, _⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
          · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl h
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, c.2⟩
            · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, c.2.symm⟩
        let G_L : SimpleGraph VL := addCT.induce {x : V | x ∈ L ∨ x = t}
        let G_K : SimpleGraph VK := addCT.induce {x : V | x ∈ K ∨ x = c.1 ∨ x = t}
        -- Card bounds: `|VL| < m` and `|VK| < m`
        have hcardL : Fintype.card VL < m := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective fun hsurj => by
            obtain ⟨⟨x, hx⟩, hxv⟩ := hsurj v₀.1.1
            dsimp only at hxv
            rcases hx with ⟨_, hxK⟩ | hxt
            · exact hxK (hxv.symm ▸ hv₀_mem_K)
            · exact v₀.1.2 (hxv.symm.trans hxt)
        have hcardK : Fintype.card VK < m := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective fun hsurj => by
            obtain ⟨⟨x, hx⟩, hxv⟩ := hsurj w₀
            dsimp only at hxv
            rcases hx with hxK | hxc | hxt
            · exact hw₀_L.2 (hxv ▸ hxK)
            · exact hw₀_ne_c (hxv.symm.trans hxc)
            · exact hw₀_L.1 (hxv.symm.trans hxt)
        -- `G_L` is connected and cut-vertex-free
        have hGL_adj_ct : G_L.Adj ⟨c.1, Or.inl hc_mem_L⟩ ⟨t, Or.inr rfl⟩ := by
          rw [SimpleGraph.induce_adj, haddCT_adj]
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        have hL_reach_c : ∀ x : V, (hx : x ∈ L) →
            (G_L.induce {z : VL | z.1 ≠ t}).Reachable ⟨⟨x, Or.inl hx⟩, hx.1⟩ ⟨⟨c.1, Or.inl hc_mem_L⟩, c.2⟩ := by
          intro x hx
          by_cases hxc : x = c.1
          · subst hxc; exact Reachable.refl _
          · rcases hG'_conn ⟨x, hx.1⟩ c with ⟨p⟩
            obtain ⟨a, ha, b, hb, hab, hr⟩ :=
              walk_first_exit (S := {z : V' | z.1 ≠ c.1}) p hxc (by simp)
            have hbc : b = c := by
              by_contra hne; exact hb (fun h => hne (Subtype.ext h))
            -- Every vertex along `hr` stays in `L` because `x ∈ L \ {c}` and no edge connects `L \ {c}` to `K`
            have hlift : ∀ (u v : {z : V' | z.1 ≠ c.1}),
                (G'.induce {z : V' | z.1 ≠ c.1}).Reachable u v → (huL : u.1.1 ∈ L) →
                ∃ hvL : v.1.1 ∈ L,
                  (G_L.induce {z : VL | z.1 ≠ t}).Reachable
                    ⟨⟨u.1.1, Or.inl huL⟩, u.1.2⟩ ⟨⟨v.1.1, Or.inl hvL⟩, v.1.2⟩ := by
              intro u v ⟨q⟩ huL
              induction q with
              | nil => exact ⟨huL, Reachable.refl _⟩
              | @cons x₁ x₂ x₃ h12 _ ih =>
                have hx₂L : x₂.1.1 ∈ L := by
                  refine ⟨x₂.1.2, fun hx₂K => hno_edge_KL x₂.1.1 hx₂K x₁.1.1 huL x₁.2 (h12.symm)⟩
                obtain ⟨hvL, hrest⟩ := ih hx₂L
                have hstep : (G_L.induce {z : VL | z.1 ≠ t}).Adj
                    ⟨⟨x₁.1.1, Or.inl huL⟩, x₁.1.2⟩ ⟨⟨x₂.1.1, Or.inl hx₂L⟩, x₂.1.2⟩ := by
                  rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                  exact Or.inl h12
                exact ⟨hvL, hstep.reachable.trans hrest⟩
            obtain ⟨haL, hreach_a⟩ := hlift ⟨⟨x, hx.1⟩, hxc⟩ ⟨a, ha⟩ hr hx
            have hstep_c : (G_L.induce {z : VL | z.1 ≠ t}).Adj
                ⟨⟨a.1, Or.inl haL⟩, a.2⟩ ⟨⟨c.1, Or.inl hc_mem_L⟩, c.2⟩ := by
              rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
              rw [hbc] at hab
              exact Or.inl hab
            exact hreach_a.trans hstep_c.reachable
        have hGL_conn : G_L.Connected := by
          have hne : Nonempty VL := ⟨⟨t, Or.inr rfl⟩⟩
          refine ⟨fun u v => ?_⟩
          have hreach_t : ∀ z : VL, G_L.Reachable z ⟨t, Or.inr rfl⟩ := by
            intro ⟨z, hz⟩
            rcases hz with hzL | rfl
            · exact (reachable_of_induce (hL_reach_c z hzL)).trans hGL_adj_ct.reachable
            · exact Reachable.refl _
          exact (hreach_t u).trans (hreach_t v).symm
        have hGL_cf : CutVertexFree G_L := by
          intro u v w _ _ hvu hwu
          by_cases hut : u.1 = t
          · -- Deleting `t` leaves `L`, which is connected to `c`
            have hvL : v.1 ∈ L := v.2.resolve_right (fun h => hvu (Subtype.ext (h.trans hut.symm)))
            have hwL : w.1 ∈ L := w.2.resolve_right (fun h => hwu (Subtype.ext (h.trans hut.symm)))
            have hsub : {z : VL | z.1 ≠ t} ⊆ {z : VL | z ≠ u} := fun z hz hzu =>
              hz (by rw [hzu, hut])
            have hr1 := induce_reachable_mono hsub (hL_reach_c v.1 hvL)
            have hr2 := induce_reachable_mono hsub (hL_reach_c w.1 hwL)
            exact hr1.trans hr2.symm
          · by_cases huc : u.1 = c.1
            · -- Deleting `c`: every `x ∈ L \ {c}` reaches `t` in `G_L \ {c}`
              have hreach_t_noc : ∀ z : VL, (hzu : z ≠ u) →
                  (G_L.induce {y : VL | y ≠ u}).Reachable ⟨z, hzu⟩
                    ⟨⟨t, Or.inr rfl⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := by
                intro z hzu
                by_cases hzt : z.1 = t
                · have hzeq : z = ⟨t, Or.inr rfl⟩ := Subtype.ext hzt
                  subst hzeq; exact Reachable.refl _
                · have hzL : z.1 ∈ L := z.2.resolve_right hzt
                  have hzc : z.1 ≠ c.1 := fun h => hzu (Subtype.ext (h.trans huc.symm))
                  rcases hcf c.1 z.1 t (hconn _ _) (hconn _ _) hzc c.2.symm with ⟨p⟩
                  obtain ⟨a, ha, b, hb, hab, hr⟩ :=
                    walk_first_exit (S := {y : {x : V | x ≠ c.1} | y.1 ≠ t}) p hzt (by simp)
                  have hbt : b.1 = t := by
                    by_contra hne; exact hb hne
                  -- All vertices along `hr` lie in `L \ {c}`
                  have hlift : ∀ (x₁ x₂ : {y : {x : V | x ≠ c.1} | y.1 ≠ t}),
                      ((G.induce {x : V | x ≠ c.1}).induce {y : {x : V | x ≠ c.1} | y.1 ≠ t}).Reachable x₁ x₂ →
                      (hx₁L : x₁.1.1 ∈ L) →
                      ∃ hx₂L : x₂.1.1 ∈ L,
                        (G_L.induce {y : VL | y ≠ u}).Reachable
                          ⟨⟨x₁.1.1, Or.inl hx₁L⟩, fun h => x₁.1.2 ((congrArg Subtype.val h).trans huc)⟩
                          ⟨⟨x₂.1.1, Or.inl hx₂L⟩, fun h => x₂.1.2 ((congrArg Subtype.val h).trans huc)⟩ := by
                    intro x₁ x₂ ⟨q⟩ hx₁L
                    induction q with
                    | nil => exact ⟨hx₁L, Reachable.refl _⟩
                    | @cons y₁ y₂ y₃ h12 _ ih =>
                      have hy₂L : y₂.1.1 ∈ L :=
                        ⟨y₂.2, fun hy₂K => hno_edge_KL y₂.1.1 hy₂K y₁.1.1 hx₁L y₁.1.2 (h12.symm)⟩
                      obtain ⟨hx₂L, hrest⟩ := ih hy₂L
                      have hstep : (G_L.induce {y : VL | y ≠ u}).Adj
                          ⟨⟨y₁.1.1, Or.inl hx₁L⟩, fun h => y₁.1.2 ((congrArg Subtype.val h).trans huc)⟩
                          ⟨⟨y₂.1.1, Or.inl hy₂L⟩, fun h => y₂.1.2 ((congrArg Subtype.val h).trans huc)⟩ := by
                        rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                        exact Or.inl h12
                      exact ⟨hx₂L, hstep.reachable.trans hrest⟩
                  obtain ⟨haL, hreach_a⟩ := hlift ⟨⟨z.1, hzc⟩, hzt⟩ ⟨a, ha⟩ hr hzL
                  have hstep_t : (G_L.induce {y : VL | y ≠ u}).Adj
                      ⟨⟨a.1, Or.inl haL⟩, fun h => a.2 ((congrArg Subtype.val h).trans huc)⟩
                      ⟨⟨t, Or.inr rfl⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := by
                    rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                    have hab' : G.Adj a.1 b.1 := hab
                    rw [hbt] at hab'
                    exact Or.inl hab'
                  exact hreach_a.trans hstep_t.reachable
              exact (hreach_t_noc v hvu).trans (hreach_t_noc w hwu).symm
            · -- Deleting `u ∈ L \ {c}`: `c` and `t` are adjacent in `G_L \ {u}`, and every `z ∈ VL \ {u}` reaches `{c, t}`
              have hct_nou : (G_L.induce {y : VL | y ≠ u}).Adj
                  ⟨⟨c.1, Or.inl hc_mem_L⟩, fun h => huc (congrArg Subtype.val h).symm⟩
                  ⟨⟨t, Or.inr rfl⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := hGL_adj_ct
              have hreach_t_nou : ∀ z : VL, (hzu : z ≠ u) →
                  (G_L.induce {y : VL | y ≠ u}).Reachable ⟨z, hzu⟩
                    ⟨⟨t, Or.inr rfl⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := by
                intro z hzu
                by_cases hzt : z.1 = t
                · have hzeq : z = ⟨t, Or.inr rfl⟩ := Subtype.ext hzt
                  subst hzeq; exact Reachable.refl _
                · by_cases hzc : z.1 = c.1
                  · have hzeq : z = ⟨c.1, Or.inl hc_mem_L⟩ := Subtype.ext hzc
                    subst hzeq; exact hct_nou.reachable
                  · have hzL : z.1 ∈ L := z.2.resolve_right hzt
                    have hzu' : z.1 ≠ u.1 := fun h => hzu (Subtype.ext h)
                    have htu' : t ≠ u.1 := fun h => hut h.symm
                    rcases hcf u.1 z.1 t (hconn _ _) (hconn _ _) hzu' htu' with ⟨p⟩
                    obtain ⟨a, ha, b, hb, hab, hr⟩ :=
                      walk_first_exit (S := {y : {x : V | x ≠ u.1} | y.1 ≠ c.1 ∧ y.1 ≠ t}) p
                        ⟨hzc, hzt⟩ (by simp)
                    have hlift : ∀ (x₁ x₂ : {y : {x : V | x ≠ u.1} | y.1 ≠ c.1 ∧ y.1 ≠ t}),
                        ((G.induce {x : V | x ≠ u.1}).induce {y : {x : V | x ≠ u.1} | y.1 ≠ c.1 ∧ y.1 ≠ t}).Reachable x₁ x₂ →
                        (hx₁L : x₁.1.1 ∈ L) →
                        ∃ hx₂L : x₂.1.1 ∈ L,
                          (G_L.induce {y : VL | y ≠ u}).Reachable
                            ⟨⟨x₁.1.1, Or.inl hx₁L⟩, fun h => x₁.1.2 (congrArg Subtype.val h)⟩
                            ⟨⟨x₂.1.1, Or.inl hx₂L⟩, fun h => x₂.1.2 (congrArg Subtype.val h)⟩ := by
                      intro x₁ x₂ ⟨q⟩ hx₁L
                      induction q with
                      | nil => exact ⟨hx₁L, Reachable.refl _⟩
                      | @cons y₁ y₂ y₃ h12 _ ih =>
                        have hy₂L : y₂.1.1 ∈ L :=
                          ⟨y₂.2.2, fun hy₂K => hno_edge_KL y₂.1.1 hy₂K y₁.1.1 hx₁L y₁.2.1 (h12.symm)⟩
                        obtain ⟨hx₂L, hrest⟩ := ih hy₂L
                        have hstep : (G_L.induce {y : VL | y ≠ u}).Adj
                            ⟨⟨y₁.1.1, Or.inl hx₁L⟩, fun h => y₁.1.2 (congrArg Subtype.val h)⟩
                            ⟨⟨y₂.1.1, Or.inl hy₂L⟩, fun h => y₂.1.2 (congrArg Subtype.val h)⟩ := by
                          rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                          exact Or.inl h12
                        exact ⟨hx₂L, hstep.reachable.trans hrest⟩
                    obtain ⟨haL, hreach_a⟩ := hlift ⟨⟨z.1, hzu'⟩, ⟨hzc, hzt⟩⟩ ⟨a, ha⟩ hr hzL
                    have hb_ct : b.1 = c.1 ∨ b.1 = t := by
                      by_contra hnot
                      push Not at hnot
                      exact hb hnot
                    rcases hb_ct with hbc | hbt
                    · have hstep_c : (G_L.induce {y : VL | y ≠ u}).Adj
                          ⟨⟨a.1, Or.inl haL⟩, fun h => a.2 (congrArg Subtype.val h)⟩
                          ⟨⟨c.1, Or.inl hc_mem_L⟩, fun h => huc (congrArg Subtype.val h).symm⟩ := by
                        rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                        have hab' : G.Adj a.1 b.1 := hab
                        rw [hbc] at hab'
                        exact Or.inl hab'
                      exact hreach_a.trans (hstep_c.reachable.trans hct_nou.reachable)
                    · have hstep_t : (G_L.induce {y : VL | y ≠ u}).Adj
                          ⟨⟨a.1, Or.inl haL⟩, fun h => a.2 (congrArg Subtype.val h)⟩
                          ⟨⟨t, Or.inr rfl⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := by
                        rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                        have hab' : G.Adj a.1 b.1 := hab
                        rw [hbt] at hab'
                        exact Or.inl hab'
                      exact hreach_a.trans hstep_t.reachable
              exact (hreach_t_nou v hvu).trans (hreach_t_nou w hwu).symm
        -- `G_K` is connected and cut-vertex-free
        have hGK_adj_ct : G_K.Adj ⟨c.1, Or.inr (Or.inl rfl)⟩ ⟨t, Or.inr (Or.inr rfl)⟩ := by
          rw [SimpleGraph.induce_adj, haddCT_adj]
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        have hK_conn : ∀ x y : V, (hx : x ∈ K) → (hy : y ∈ K) →
            (G_K.induce {z : VK | z.1 ∈ K}).Reachable ⟨⟨x, Or.inl hx⟩, hx⟩ ⟨⟨y, Or.inl hy⟩, hy⟩ := by
          intro x y hx hy
          obtain ⟨hxt, hxc, hrx⟩ := hx
          obtain ⟨hyt, hyc, hry⟩ := hy
          have hlift : ∀ (a b : {z : V' // z ≠ c}),
              G''.Reachable a b → (haK : a.1.1 ∈ K) → (hbK : b.1.1 ∈ K) →
              (G_K.induce {z : VK | z.1 ∈ K}).Reachable
                ⟨⟨a.1.1, Or.inl haK⟩, haK⟩ ⟨⟨b.1.1, Or.inl hbK⟩, hbK⟩ := by
            intro a b ⟨q⟩ haK hbK
            induction q with
            | nil => exact Reachable.refl _
            | @cons x₁ x₂ x₃ h12 _ ih =>
              have hr1 : G''.Reachable v₀ x₁ := by
                obtain ⟨_, _, hr1'⟩ := haK
                exact hr1'
              have hx₂K : x₂.1.1 ∈ K := ⟨x₂.1.2, x₂.2, hr1.trans (SimpleGraph.Adj.reachable h12)⟩
              have hstep : (G_K.induce {z : VK | z.1 ∈ K}).Adj
                  ⟨⟨x₁.1.1, Or.inl haK⟩, haK⟩ ⟨⟨x₂.1.1, Or.inl hx₂K⟩, hx₂K⟩ := by
                rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                exact Or.inl h12
              exact hstep.reachable.trans (ih hx₂K hbK)
          exact hlift ⟨⟨x, hxt⟩, hxc⟩ ⟨⟨y, hyt⟩, hyc⟩ (hrx.symm.trans hry) ⟨hxt, hxc, hrx⟩ ⟨hyt, hyc, hry⟩
        have hGK_conn : G_K.Connected := by
          have hne : Nonempty VK := ⟨⟨t, Or.inr (Or.inr rfl)⟩⟩
          obtain ⟨xc, hxcK, hadj_cx⟩ := hK_adj_c
          have hreach_c : ∀ z : VK, G_K.Reachable z ⟨c.1, Or.inr (Or.inl rfl)⟩ := by
            intro ⟨z, hz⟩
            rcases hz with hzK | rfl | rfl
            · have hr1 := reachable_of_induce (hK_conn z xc hzK hxcK)
              have hadj1 : G_K.Adj ⟨xc, Or.inl hxcK⟩ ⟨c.1, Or.inr (Or.inl rfl)⟩ := by
                rw [SimpleGraph.induce_adj, haddCT_adj]
                exact Or.inl (hadj_cx.symm)
              exact hr1.trans hadj1.reachable
            · exact Reachable.refl _
            · exact hGK_adj_ct.symm.reachable
          exact ⟨fun u v => (hreach_c u).trans (hreach_c v).symm⟩
        have hGK_cf : CutVertexFree G_K := by
          intro u v w _ _ hvu hwu
          by_cases hut : u.1 = t
          · -- Deleting `t` leaves `K ∪ {c}`, connected via `hK_adj_c` and `hK_conn`
            obtain ⟨xc, hxcK, hadj_cx⟩ := hK_adj_c
            have hsub : {z : VK | z.1 ∈ K} ⊆ {z : VK | z ≠ u} := fun z hz hzu =>
              hK_ne_t z.1 hz (by rw [hzu, hut])
            have hreach_c : ∀ z : VK, (hzu : z ≠ u) →
                (G_K.induce {y : VK | y ≠ u}).Reachable ⟨z, hzu⟩
                  ⟨⟨c.1, Or.inr (Or.inl rfl)⟩, fun h => c.2 ((congrArg Subtype.val h).trans hut)⟩ := by
              intro z hzu
              rcases z.2 with hzK | hzc | hzt
              · have hr1 := induce_reachable_mono hsub (hK_conn z.1 xc hzK hxcK)
                have hstep : (G_K.induce {y : VK | y ≠ u}).Adj
                    ⟨⟨xc, Or.inl hxcK⟩, hsub hxcK⟩
                    ⟨⟨c.1, Or.inr (Or.inl rfl)⟩, fun h => c.2 ((congrArg Subtype.val h).trans hut)⟩ := by
                  rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                  exact Or.inl (hadj_cx.symm)
                exact hr1.trans hstep.reachable
              · have hzeq : z = ⟨c.1, Or.inr (Or.inl rfl)⟩ := Subtype.ext hzc
                subst hzeq; exact Reachable.refl _
              · exact absurd (Subtype.ext (hzt.trans hut.symm)) hzu
            exact (hreach_c v hvu).trans (hreach_c w hwu).symm
          · by_cases huc : u.1 = c.1
            · -- Deleting `c` leaves `K ∪ {t}`, connected via `hK_adj_t` and `hK_conn`
              obtain ⟨xt, hxtK, hadj_tx⟩ := hK_adj_t
              have hsub : {z : VK | z.1 ∈ K} ⊆ {z : VK | z ≠ u} := fun z hz hzu =>
                hK_ne_c z.1 hz (by rw [hzu, huc])
              have hreach_t : ∀ z : VK, (hzu : z ≠ u) →
                  (G_K.induce {y : VK | y ≠ u}).Reachable ⟨z, hzu⟩
                    ⟨⟨t, Or.inr (Or.inr rfl)⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := by
                intro z hzu
                rcases z.2 with hzK | hzc | hzt
                · have hr1 := induce_reachable_mono hsub (hK_conn z.1 xt hzK hxtK)
                  have hstep : (G_K.induce {y : VK | y ≠ u}).Adj
                      ⟨⟨xt, Or.inl hxtK⟩, hsub hxtK⟩
                      ⟨⟨t, Or.inr (Or.inr rfl)⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := by
                    rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                    exact Or.inl (hadj_tx.symm)
                  exact hr1.trans hstep.reachable
                · exact absurd (Subtype.ext (hzc.trans huc.symm)) hzu
                · have hzeq : z = ⟨t, Or.inr (Or.inr rfl)⟩ := Subtype.ext hzt
                  subst hzeq; exact Reachable.refl _
              exact (hreach_t v hvu).trans (hreach_t w hwu).symm
            · -- Deleting `u ∈ K`: `c - t` is an edge, and every `z ∈ K \ {u}` reaches `{c, t}`
              have hct_nou : (G_K.induce {y : VK | y ≠ u}).Adj
                  ⟨⟨c.1, Or.inr (Or.inl rfl)⟩, fun h => huc (congrArg Subtype.val h).symm⟩
                  ⟨⟨t, Or.inr (Or.inr rfl)⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := hGK_adj_ct
              have hreach_t_nou : ∀ z : VK, (hzu : z ≠ u) →
                  (G_K.induce {y : VK | y ≠ u}).Reachable ⟨z, hzu⟩
                    ⟨⟨t, Or.inr (Or.inr rfl)⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := by
                intro z hzu
                rcases z.2 with hzK | hzc | hzt
                · have hzu' : z.1 ≠ u.1 := fun h => hzu (Subtype.ext h)
                  have htu' : t ≠ u.1 := fun h => hut h.symm
                  rcases hcf u.1 z.1 t (hconn _ _) (hconn _ _) hzu' htu' with ⟨p⟩
                  obtain ⟨a, ha, b, hb, hab, hr⟩ :=
                    walk_first_exit (S := {y : {x : V | x ≠ u.1} | y.1 ∈ K}) p hzK
                      (fun h => hK_ne_t t h rfl)
                  have hlift : ∀ (x₁ x₂ : {y : {x : V | x ≠ u.1} | y.1 ∈ K}),
                      ((G.induce {x : V | x ≠ u.1}).induce {y : {x : V | x ≠ u.1} | y.1 ∈ K}).Reachable x₁ x₂ →
                      (G_K.induce {y : VK | y ≠ u}).Reachable
                        ⟨⟨x₁.1.1, Or.inl x₁.2⟩, fun h => x₁.1.2 (congrArg Subtype.val h)⟩
                        ⟨⟨x₂.1.1, Or.inl x₂.2⟩, fun h => x₂.1.2 (congrArg Subtype.val h)⟩ := by
                    intro x₁ x₂ ⟨q⟩
                    induction q with
                    | nil => exact Reachable.refl _
                    | @cons y₁ y₂ y₃ h12 _ ih =>
                      have hstep : (G_K.induce {y : VK | y ≠ u}).Adj
                          ⟨⟨y₁.1.1, Or.inl y₁.2⟩, fun h => y₁.1.2 (congrArg Subtype.val h)⟩
                          ⟨⟨y₂.1.1, Or.inl y₂.2⟩, fun h => y₂.1.2 (congrArg Subtype.val h)⟩ := by
                        rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                        exact Or.inl h12
                      exact hstep.reachable.trans ih
                  have hreach_a := hlift ⟨⟨z.1, hzu'⟩, hzK⟩ ⟨a, ha⟩ hr
                  have hb_ct : b.1 = c.1 ∨ b.1 = t := by
                    by_contra hnot
                    push Not at hnot
                    exact hno_edge_KL a.1 ha b.1 ⟨hnot.2, hb⟩ hnot.1 hab
                  rcases hb_ct with hbc | hbt
                  · have hstep_c : (G_K.induce {y : VK | y ≠ u}).Adj
                        ⟨⟨a.1, Or.inl ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
                        ⟨⟨c.1, Or.inr (Or.inl rfl)⟩, fun h => huc (congrArg Subtype.val h).symm⟩ := by
                      rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                      have hab' : G.Adj a.1 b.1 := hab
                      rw [hbc] at hab'
                      exact Or.inl hab'
                    exact hreach_a.trans (hstep_c.reachable.trans hct_nou.reachable)
                  · have hstep_t : (G_K.induce {y : VK | y ≠ u}).Adj
                        ⟨⟨a.1, Or.inl ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
                        ⟨⟨t, Or.inr (Or.inr rfl)⟩, fun h => hut (congrArg Subtype.val h).symm⟩ := by
                      rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, haddCT_adj]
                      have hab' : G.Adj a.1 b.1 := hab
                      rw [hbt] at hab'
                      exact Or.inl hab'
                    exact hreach_a.trans hstep_t.reachable
                · have hzeq : z = ⟨c.1, Or.inr (Or.inl rfl)⟩ := Subtype.ext hzc
                  subst hzeq; exact hct_nou.reachable
                · have hzeq : z = ⟨t, Or.inr (Or.inr rfl)⟩ := Subtype.ext hzt
                  subst hzeq; exact Reachable.refl _
              exact (hreach_t_nou v hvu).trans (hreach_t_nou w hwu).symm
        -- Apply IH to `G_L` with `(s, t)` and to `G_K` with `(c, t)`
        obtain ⟨ordL, hvalL, hs_minL, ht_maxL⟩ :=
          ih (Fintype.card VL) hcardL VL rfl G_L hGL_conn hGL_cf
            ⟨s, Or.inl hs_mem_L⟩ ⟨t, Or.inr rfl⟩ (fun h => hst (congrArg Subtype.val h))
        obtain ⟨ordK, hvalK, hc_minK, ht_maxK⟩ :=
          ih (Fintype.card VK) hcardK VK rfl G_K hGK_conn hGK_cf
            ⟨c.1, Or.inr (Or.inl rfl)⟩ ⟨t, Or.inr (Or.inr rfl)⟩
            (fun h => c.2 (congrArg Subtype.val h))
        -- Splice `K` immediately after `c`: `x ∈ VL ↦ (ordL x) * M`, `x ∈ K ↦ (ordL c) * M + (ordK x + 1)`
        let M : ℕ := Fintype.card VK + 1
        let f : V → ℕ := fun x =>
          if hxK : x ∈ K then
            (ordL ⟨c.1, Or.inl hc_mem_L⟩).val * M + ((ordK ⟨x, Or.inl hxK⟩).val + 1)
          else
            (ordL ⟨x, by
              by_cases hxt : x = t
              · exact Or.inr hxt
              · exact Or.inl ⟨hxt, hxK⟩⟩).val * M + 0
        have hM_pos : 0 < M := Nat.succ_pos _
        have hK_lt_M : ∀ x (hxK : x ∈ K), (ordK ⟨x, Or.inl hxK⟩).val + 1 < M :=
          fun x hxK => Nat.succ_lt_succ (ordK ⟨x, Or.inl hxK⟩).isLt
        have hfinj : Function.Injective f := by
          intro x y hxy
          by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
          · simp only [f, hx, hy, ↓reduceDIte] at hxy
            have ⟨_, hb⟩ := pair_inj (hK_lt_M x hx) (hK_lt_M y hy) hxy
            exact congrArg Subtype.val (ordK.injective (Fin.ext (Nat.succ.inj hb)))
          · simp only [f, hx, hy, ↓reduceDIte] at hxy
            have ⟨_, hb⟩ := pair_inj (hK_lt_M x hx) hM_pos hxy
            omega
          · simp only [f, hx, hy, ↓reduceDIte] at hxy
            have ⟨_, hb⟩ := pair_inj hM_pos (hK_lt_M y hy) hxy
            omega
          · simp only [f, hx, hy, ↓reduceDIte] at hxy
            have ⟨ha, _⟩ := pair_inj hM_pos hM_pos hxy
            exact congrArg Subtype.val (ordL.injective (Fin.ext ha))
        have hfc_lt_t : (ordL ⟨c.1, Or.inl hc_mem_L⟩).val < (ordL ⟨t, Or.inr rfl⟩).val :=
          lt_of_le_of_ne (ht_maxL ⟨c.1, Or.inl hc_mem_L⟩)
            (fun h => c.2 (congrArg Subtype.val (ordL.injective (Fin.ext h))))
        have hf_c_lt_K : ∀ x ∈ K, f c.1 < f x := by
          intro x hxK
          simp only [f, hc_not_K, hxK, ↓reduceDIte]
          rw [pair_lt_iff hM_pos (hK_lt_M x hxK)]
          exact Or.inr ⟨rfl, Nat.succ_pos _⟩
        have hf_K_lt_t : ∀ x ∈ K, f x < f t := by
          intro x hxK
          have ht_not_K : t ∉ K := fun h => hK_ne_t t h rfl
          simp only [f, hxK, ht_not_K, ↓reduceDIte]
          rw [pair_lt_iff (hK_lt_M x hxK) hM_pos]
          exact Or.inl hfc_lt_t
        have hf_VL_lt : ∀ x y (hx : x ∉ K) (hy : y ∉ K),
            let xL : VL := ⟨x, if h : x = t then Or.inr h else Or.inl ⟨h, hx⟩⟩
            let yL : VL := ⟨y, if h : y = t then Or.inr h else Or.inl ⟨h, hy⟩⟩
            ordL xL < ordL yL → f x < f y := by
          intro x y hx hy xL yL hlt
          simp only [f, hx, hy, ↓reduceDIte]
          rw [pair_lt_iff hM_pos hM_pos]
          exact Or.inl hlt
        obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
        refine ⟨ord, validOrder_of_validFn hord ?_, ?_, ?_⟩
        · intro u
          by_cases huK : u ∈ K
          · -- `u ∈ K`: use `hvalK`!
            have hlt_c : ordK ⟨c.1, Or.inr (Or.inl rfl)⟩ < ordK ⟨u, Or.inl huK⟩ :=
              lt_of_le_of_ne (hc_minK ⟨u, Or.inl huK⟩)
                (fun h => hK_ne_c u huK (congrArg Subtype.val (ordK.injective h)).symm)
            have hlt_t : ordK ⟨u, Or.inl huK⟩ < ordK ⟨t, Or.inr (Or.inr rfl)⟩ :=
              lt_of_le_of_ne (ht_maxK ⟨u, Or.inl huK⟩)
                (fun h => hK_ne_t u huK (congrArg Subtype.val (ordK.injective h)))
            constructor
            · intro _
              obtain ⟨z, hadj, hzlt⟩ := (hvalK ⟨u, Or.inl huK⟩).1 ⟨_, hGK_conn _ _, hlt_c⟩
              have hadjG : G.Adj u z.1 := by
                rw [SimpleGraph.induce_adj, haddCT_adj] at hadj
                rcases hadj with h | ⟨huc, _⟩ | ⟨hut, _⟩
                · exact h
                · exact absurd huc (hK_ne_c u huK)
                · exact absurd hut (hK_ne_t u huK)
              rcases z.2 with hzK | hzc | hzt
              · refine ⟨z.1, hadjG, ?_⟩
                simp only [f, huK, hzK, ↓reduceDIte]
                rw [pair_lt_iff (hK_lt_M z.1 hzK) (hK_lt_M u huK)]
                exact Or.inr ⟨rfl, Nat.succ_lt_succ hzlt⟩
              · rw [hzc] at hadjG
                exact ⟨c.1, hadjG, hf_c_lt_K u huK⟩
              · have hzeq : z = ⟨t, Or.inr (Or.inr rfl)⟩ := Subtype.ext hzt
                rw [hzeq] at hzlt
                exact absurd (lt_trans hlt_t hzlt) (lt_irrefl _)
            · intro _
              obtain ⟨z, hadj, hzlt⟩ := (hvalK ⟨u, Or.inl huK⟩).2 ⟨_, hGK_conn _ _, hlt_t⟩
              have hadjG : G.Adj u z.1 := by
                rw [SimpleGraph.induce_adj, haddCT_adj] at hadj
                rcases hadj with h | ⟨huc, _⟩ | ⟨hut, _⟩
                · exact h
                · exact absurd huc (hK_ne_c u huK)
                · exact absurd hut (hK_ne_t u huK)
              rcases z.2 with hzK | hzc | hzt
              · refine ⟨z.1, hadjG, ?_⟩
                simp only [f, huK, hzK, ↓reduceDIte]
                rw [pair_lt_iff (hK_lt_M u huK) (hK_lt_M z.1 hzK)]
                exact Or.inr ⟨rfl, Nat.succ_lt_succ hzlt⟩
              · have hzeq : z = ⟨c.1, Or.inr (Or.inl rfl)⟩ := Subtype.ext hzc
                rw [hzeq] at hzlt
                exact absurd (lt_trans hzlt hlt_c) (lt_irrefl _)
              · rw [hzt] at hadjG
                exact ⟨t, hadjG, hf_K_lt_t u huK⟩
          · -- `u ∈ VL = L ∪ {t}`
            by_cases hut : u = t
            · rw [hut]
              constructor
              · intro _
                obtain ⟨xt, hxtK, hadj_tx⟩ := hK_adj_t
                exact ⟨xt, hadj_tx, hf_K_lt_t xt hxtK⟩
              · rintro ⟨v, _, hlt⟩
                by_cases hvK : v ∈ K
                · exact absurd (lt_trans hlt (hf_K_lt_t v hvK)) (lt_irrefl _)
                · have ht_not_K : t ∉ K := fun h => hK_ne_t t h rfl
                  simp only [f, ht_not_K, hvK, ↓reduceDIte] at hlt
                  rw [pair_lt_iff hM_pos hM_pos] at hlt
                  rcases hlt with h1 | ⟨_, h2⟩
                  · exact absurd h1 (not_lt.mpr (ht_maxL _))
                  · exact absurd h2 (lt_irrefl _)
            · by_cases huc : u = c.1
              · subst huc
                constructor
                · rintro ⟨v, _, hlt⟩
                  have hvL_lt : ordL ⟨s, Or.inl hs_mem_L⟩ < ordL ⟨c.1, Or.inl hc_mem_L⟩ := by
                    by_cases hvs : c.1 = s
                    · -- Impossible because `s` is min of `f`
                      exfalso
                      by_cases hvK : v ∈ K
                      · exact absurd (lt_trans hlt (hf_c_lt_K v hvK)) (lt_irrefl _)
                      · simp only [f, hc_not_K, hvK, ↓reduceDIte] at hlt
                        rw [pair_lt_iff hM_pos hM_pos] at hlt
                        rcases hlt with h1 | ⟨_, h2⟩
                        · have hle := hs_minL ⟨v, by
                            by_cases hvt : v = t
                            · exact Or.inr hvt
                            · exact Or.inl ⟨hvt, hvK⟩⟩
                          have hcs_eq : (⟨c.1, Or.inl hc_mem_L⟩ : VL) = ⟨s, Or.inl hs_mem_L⟩ := Subtype.ext hvs
                          rw [hcs_eq] at h1
                          exact absurd h1 (not_lt.mpr hle)
                        · exact absurd h2 (lt_irrefl _)
                    · exact lt_of_le_of_ne (hs_minL ⟨c.1, Or.inl hc_mem_L⟩)
                        (fun h => hvs (congrArg Subtype.val (ordL.injective h)).symm)
                  obtain ⟨z, hadj, hzlt⟩ := (hvalL ⟨c.1, Or.inl hc_mem_L⟩).1 ⟨_, hGL_conn _ _, hvL_lt⟩
                  have hzt : z.1 ≠ t := by
                    intro hzt
                    have hzeq : z = ⟨t, Or.inr rfl⟩ := Subtype.ext hzt
                    rw [hzeq] at hzlt
                    exact absurd (lt_trans hfc_lt_t hzlt) (lt_irrefl _)
                  have hadjG : G.Adj c.1 z.1 := by
                    rw [SimpleGraph.induce_adj, haddCT_adj] at hadj
                    rcases hadj with h | ⟨_, hz⟩ | ⟨hct, _⟩
                    · exact h
                    · exact absurd hz hzt
                    · exact absurd hct c.2
                  have hz_not_K : z.1 ∉ K := (z.2.resolve_right hzt).2
                  exact ⟨z.1, hadjG, hf_VL_lt z.1 c.1 hz_not_K hc_not_K hzlt⟩
                · intro _
                  obtain ⟨xc, hxcK, hadj_cx⟩ := hK_adj_c
                  exact ⟨xc, hadj_cx, hf_c_lt_K xc hxcK⟩
              · -- `u ∈ L \ {c}`: use `hvalL`, and neither `u = c` nor `u = t` so `G_L`-edges are real `G`-edges!
                let uL : VL := ⟨u, Or.inl ⟨hut, huK⟩⟩
                constructor
                · rintro ⟨v, _, hlt⟩
                  have hs_lt_u : ordL ⟨s, Or.inl hs_mem_L⟩ < ordL uL := by
                    by_cases hus : u = s
                    · exfalso
                      by_cases hvK : v ∈ K
                      · simp only [f, huK, hvK, ↓reduceDIte] at hlt
                        rw [pair_lt_iff (hK_lt_M v hvK) hM_pos] at hlt
                        rcases hlt with h1 | ⟨_, h2⟩
                        · have hle := hs_minL ⟨c.1, Or.inl hc_mem_L⟩
                          have hus_eq : (⟨u, by
                              by_cases hxt : u = t
                              · exact Or.inr hxt
                              · exact Or.inl ⟨hxt, huK⟩⟩ : VL) = ⟨s, Or.inl hs_mem_L⟩ := Subtype.ext hus
                          rw [hus_eq] at h1
                          exact absurd h1 (not_lt.mpr hle)
                        · omega
                      · simp only [f, huK, hvK, ↓reduceDIte] at hlt
                        rw [pair_lt_iff hM_pos hM_pos] at hlt
                        rcases hlt with h1 | ⟨_, h2⟩
                        · have hle := hs_minL ⟨v, by
                            by_cases hvt : v = t
                            · exact Or.inr hvt
                            · exact Or.inl ⟨hvt, hvK⟩⟩
                          have hus_eq : (⟨u, by
                              by_cases hxt : u = t
                              · exact Or.inr hxt
                              · exact Or.inl ⟨hxt, huK⟩⟩ : VL) = ⟨s, Or.inl hs_mem_L⟩ := Subtype.ext hus
                          rw [hus_eq] at h1
                          exact absurd h1 (not_lt.mpr hle)
                        · exact absurd h2 (lt_irrefl _)
                    · exact lt_of_le_of_ne (hs_minL uL)
                        (fun h => hus (congrArg Subtype.val (ordL.injective h)).symm)
                  obtain ⟨z, hadj, hzlt⟩ := (hvalL uL).1 ⟨_, hGL_conn _ _, hs_lt_u⟩
                  have hadjG : G.Adj u z.1 := by
                    rw [SimpleGraph.induce_adj, haddCT_adj] at hadj
                    rcases hadj with h | ⟨h1, _⟩ | ⟨h2, _⟩
                    · exact h
                    · exact absurd h1 huc
                    · exact absurd h2 hut
                  have hz_not_K : z.1 ∉ K := by
                    rcases z.2 with ⟨_, hzK⟩ | hzt
                    · exact hzK
                    · rw [hzt]; exact fun h => hK_ne_t t h rfl
                  exact ⟨z.1, hadjG, hf_VL_lt z.1 u hz_not_K huK hzlt⟩
                · intro _
                  have hu_lt_t : ordL uL < ordL ⟨t, Or.inr rfl⟩ :=
                    lt_of_le_of_ne (ht_maxL uL) (fun h => hut (congrArg Subtype.val (ordL.injective h)))
                  obtain ⟨z, hadj, hzlt⟩ := (hvalL uL).2 ⟨_, hGL_conn _ _, hu_lt_t⟩
                  have hadjG : G.Adj u z.1 := by
                    rw [SimpleGraph.induce_adj, haddCT_adj] at hadj
                    rcases hadj with h | ⟨h1, _⟩ | ⟨h2, _⟩
                    · exact h
                    · exact absurd h1 huc
                    · exact absurd h2 hut
                  have hz_not_K : z.1 ∉ K := by
                    rcases z.2 with ⟨_, hzK⟩ | hzt
                    · exact hzK
                    · rw [hzt]; exact fun h => hK_ne_t t h rfl
                  exact ⟨z.1, hadjG, hf_VL_lt u z.1 huK hz_not_K hzlt⟩
        · -- `s` is min
          intro v
          by_cases hvs : v = s
          · subst hvs; exact le_rfl
          · refine le_of_lt ((hord s v).mpr ?_)
            by_cases hvK : v ∈ K
            · simp only [f, hs_not_K, hvK, ↓reduceDIte]
              rw [pair_lt_iff hM_pos (hK_lt_M v hvK)]
              by_cases hsc : s = c.1
              · right
                refine ⟨?_, Nat.succ_pos _⟩
                congr 2; exact Subtype.ext hsc
              · left
                exact lt_of_le_of_ne (hs_minL ⟨c.1, Or.inl hc_mem_L⟩)
                  (fun h => hsc (congrArg Subtype.val (ordL.injective (Fin.ext h))))
            · have hlt : ordL ⟨s, Or.inl hs_mem_L⟩ < ordL ⟨v, by
                by_cases hvt : v = t
                · exact Or.inr hvt
                · exact Or.inl ⟨hvt, hvK⟩⟩ :=
                lt_of_le_of_ne (hs_minL _)
                  (fun h => hvs (congrArg Subtype.val (ordL.injective h)).symm)
              exact hf_VL_lt s v hs_not_K hvK hlt
        · -- `t` is max
          intro v
          by_cases hvt : v = t
          · subst hvt; exact le_rfl
          · refine le_of_lt ((hord v t).mpr ?_)
            by_cases hvK : v ∈ K
            · exact hf_K_lt_t v hvK
            · have ht_not_K : t ∉ K := fun h => hK_ne_t t h rfl
              have hlt : ordL ⟨v, Or.inl ⟨hvt, hvK⟩⟩ < ordL ⟨t, Or.inr rfl⟩ :=
                lt_of_le_of_ne (ht_maxL _)
                  (fun h => hvt (congrArg Subtype.val (ordL.injective h)))
              exact hf_VL_lt v t hvK ht_not_K hlt

/- Edge count helper for the inner induction measure -/

private noncomputable def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V => G.Adj p.1 p.2).card

/- Contraction graph definitions and adjacency characterizations -/

private def contractOneH0 {V : Type*} (G0 : SimpleGraph V) (C Kset : Set V) :
    SimpleGraph (Kset ⊕ Unit) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | Sum.inl x, Sum.inl y => G0.Adj x.1 y.1
    | Sum.inl x, Sum.inr () => ∃ c ∈ C, G0.Adj x.1 c
    | Sum.inr (), Sum.inl y => ∃ c ∈ C, G0.Adj y.1 c
    | Sum.inr (), Sum.inr () => False

private def contractOneHd {V : Type*} (Gd : SimpleGraph V) (Kset : Set V) :
    SimpleGraph (Kset ⊕ Unit) :=
  addIsolatedGraph (W := Unit) (Gd.induce Kset)

private def contractTwoH0 {V : Type*} (G0 : SimpleGraph V) (C Kset : Set V) (p : V) :
    SimpleGraph (Kset ⊕ Bool) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | Sum.inl x, Sum.inl y => G0.Adj x.1 y.1
    | Sum.inl x, Sum.inr false => G0.Adj x.1 p
    | Sum.inr false, Sum.inl y => G0.Adj y.1 p
    | Sum.inl x, Sum.inr true => ∃ c ∈ C, c ≠ p ∧ G0.Adj x.1 c
    | Sum.inr true, Sum.inl y => ∃ c ∈ C, c ≠ p ∧ G0.Adj y.1 c
    | Sum.inr b₁, Sum.inr b₂ => b₁ ≠ b₂

private def contractTwoHd {V : Type*} (Gd : SimpleGraph V) (Kset : Set V) :
    SimpleGraph (Kset ⊕ Bool) :=
  addIsolatedGraph (W := Bool) (Gd.induce Kset)

private lemma contractOneH0_adj {V : Type*} {G0 : SimpleGraph V} {C Kset : Set V}
    (a b : Kset ⊕ Unit) :
    (contractOneH0 G0 C Kset).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G0.Adj x.1 y.1
      | Sum.inl x, Sum.inr () => ∃ c ∈ C, G0.Adj x.1 c
      | Sum.inr (), Sum.inl y => ∃ c ∈ C, G0.Adj y.1 c
      | Sum.inr (), Sum.inr () => False := by
  simp only [contractOneH0, SimpleGraph.fromRel_adj]
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      constructor
      · rintro ⟨_, h | h⟩; exact h; exact h.symm
      · intro h; exact ⟨fun he => G0.ne_of_adj h (congrArg Subtype.val (Sum.inl.inj he)), Or.inl h⟩
    | inr u => cases u; simp
  | inr u =>
    cases u
    cases b with
    | inl y => simp
    | inr v => cases v; simp

private lemma contractOneHd_adj {V : Type*} {Gd : SimpleGraph V} {Kset : Set V}
    (a b : Kset ⊕ Unit) :
    (contractOneHd Gd Kset).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => Gd.Adj x.1 y.1
      | _, _ => False := by
  simp only [contractOneHd, addIsolatedGraph, SimpleGraph.fromRel_adj, SimpleGraph.induce_adj]
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      constructor
      · rintro ⟨_, h | h⟩; exact h; exact h.symm
      · intro h; exact ⟨fun he => Gd.ne_of_adj h (congrArg Subtype.val (Sum.inl.inj he)), Or.inl h⟩
    | inr u => cases u; simp
  | inr u =>
    cases u
    cases b with
    | inl y => simp
    | inr v => cases v; simp

private lemma contractTwoH0_adj {V : Type*} {G0 : SimpleGraph V} {C Kset : Set V} {p : V}
    (a b : Kset ⊕ Bool) :
    (contractTwoH0 G0 C Kset p).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G0.Adj x.1 y.1
      | Sum.inl x, Sum.inr false => G0.Adj x.1 p
      | Sum.inr false, Sum.inl y => G0.Adj y.1 p
      | Sum.inl x, Sum.inr true => ∃ c ∈ C, c ≠ p ∧ G0.Adj x.1 c
      | Sum.inr true, Sum.inl y => ∃ c ∈ C, c ≠ p ∧ G0.Adj y.1 c
      | Sum.inr b₁, Sum.inr b₂ => b₁ ≠ b₂ := by
  simp only [contractTwoH0, SimpleGraph.fromRel_adj]
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      constructor
      · rintro ⟨_, h | h⟩; exact h; exact h.symm
      · intro h; exact ⟨fun he => G0.ne_of_adj h (congrArg Subtype.val (Sum.inl.inj he)), Or.inl h⟩
    | inr bb => cases bb <;> simp
  | inr ba =>
    cases b with
    | inl y => cases ba <;> simp
    | inr bb => cases ba <;> cases bb <;> simp

private lemma contractTwoHd_adj {V : Type*} {Gd : SimpleGraph V} {Kset : Set V}
    (a b : Kset ⊕ Bool) :
    (contractTwoHd Gd Kset).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => Gd.Adj x.1 y.1
      | _, _ => False := by
  simp only [contractTwoHd, addIsolatedGraph, SimpleGraph.fromRel_adj, SimpleGraph.induce_adj]
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      constructor
      · rintro ⟨_, h | h⟩; exact h; exact h.symm
      · intro h; exact ⟨fun he => Gd.ne_of_adj h (congrArg Subtype.val (Sum.inl.inj he)), Or.inl h⟩
    | inr _ => simp
  | inr _ =>
    cases b <;> simp

/- Validity transfer helpers -/

private lemma transfer_d_aux {V : Type*} {Gd : SimpleGraph V} {S : Set V}
    (f : V → ℕ) (fS : S → ℕ)
    (hclosed : ∀ x ∈ S, ∀ y, Gd.Adj x y → y ∈ S)
    (hpres : ∀ x y : S, f x.1 < f y.1 ↔ fS x < fS y)
    (hval : ValidFn (Gd.induce S) fS)
    (u : V) (hu : u ∈ S) :
    ((∃ v : V, Gd.Reachable u v ∧ f v < f u) → ∃ v : V, Gd.Adj u v ∧ f v < f u) ∧
    ((∃ v : V, Gd.Reachable u v ∧ f u < f v) → ∃ v : V, Gd.Adj u v ∧ f u < f v) := by
  have hreachS : ∀ v : V, Gd.Reachable u v →
      ∃ hv : v ∈ S, (Gd.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro v ⟨pw⟩
    have aux : ∀ {a b : V} (q : Gd.Walk a b), (ha : a ∈ S) →
        ∃ hb : b ∈ S, (Gd.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha; exact ⟨ha, Reachable.refl _⟩
      | @cons x₁ x₂ x₃ h12 _ ih =>
        intro hx₁
        have hx₂ : x₂ ∈ S := hclosed x₁ hx₁ x₂ h12
        obtain ⟨hb, hr⟩ := ih hx₂
        have hstep : (Gd.induce S).Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := h12
        exact ⟨hb, hstep.reachable.trans hr⟩
    exact aux pw hu
  constructor
  · rintro ⟨v, hrv, hlt⟩
    obtain ⟨hv, hrvS⟩ := hreachS v hrv
    obtain ⟨w, hadj, hwlt⟩ := (hval ⟨u, hu⟩).1 ⟨⟨v, hv⟩, hrvS, (hpres ⟨v, hv⟩ ⟨u, hu⟩).mp hlt⟩
    exact ⟨w.1, hadj, (hpres w ⟨u, hu⟩).mpr hwlt⟩
  · rintro ⟨v, hrv, hlt⟩
    obtain ⟨hv, hrvS⟩ := hreachS v hrv
    obtain ⟨w, hadj, hwlt⟩ := (hval ⟨u, hu⟩).2 ⟨⟨v, hv⟩, hrvS, (hpres ⟨u, hu⟩ ⟨v, hv⟩).mp hlt⟩
    exact ⟨w.1, hadj, (hpres ⟨u, hu⟩ w).mpr hwlt⟩

private lemma valid_Kd_of_one_aux {V : Type*} [Fintype V] {Gd : SimpleGraph V} {Kset : Set V}
    [Fintype Kset]
    (ordK : (Kset ⊕ Unit) ≃ Fin (Fintype.card (Kset ⊕ Unit)))
    (hval : ValidOrder (contractOneHd Gd Kset) ordK) :
    ValidFn (Gd.induce Kset) (fun x : Kset => (ordK (Sum.inl x)).val) := by
  intro x
  have hlift : ∀ y : Kset, (Gd.induce Kset).Reachable x y →
      (contractOneHd Gd Kset).Reachable (Sum.inl x) (Sum.inl y) := by
    intro y ⟨pw⟩
    induction pw with
    | nil => exact Reachable.refl _
    | @cons x₁ x₂ x₃ h12 _ ih =>
      have hstep : (contractOneHd Gd Kset).Adj (Sum.inl x₁) (Sum.inl x₂) :=
        (contractOneHd_adj _ _).mpr h12
      exact hstep.reachable.trans ih
  constructor
  · rintro ⟨y, hry, hlt⟩
    obtain ⟨z, hadj, hzlt⟩ := (hval (Sum.inl x)).1 ⟨Sum.inl y, hlift y hry, hlt⟩
    cases z with
    | inr _ => exact False.elim ((contractOneHd_adj _ _).mp hadj)
    | inl zK => exact ⟨zK, (contractOneHd_adj _ _).mp hadj, hzlt⟩
  · rintro ⟨y, hry, hlt⟩
    obtain ⟨z, hadj, hzlt⟩ := (hval (Sum.inl x)).2 ⟨Sum.inl y, hlift y hry, hlt⟩
    cases z with
    | inr _ => exact False.elim ((contractOneHd_adj _ _).mp hadj)
    | inl zK => exact ⟨zK, (contractOneHd_adj _ _).mp hadj, hzlt⟩

/- Contraction setup lemmas -/

private lemma contractOne_setup {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : Fin (n + 2) → SimpleGraph V)
    (hmono : ∀ i j : Fin (n + 2), i ≤ j → G j ≤ G i)
    (hcf : ∀ d : Fin (n + 2), CutVertexFree (G d))
    (hconn0 : (G 0).Connected)
    (C : Set V) [Fintype C] (u₀ : V) (hu₀C : u₀ ∈ C) (hC_card_ge2 : 2 ≤ Fintype.card C)
    (Kset : Set V) [Fintype Kset]
    (hK_disj_C : ∀ x ∈ Kset, x ∉ C)
    (hK_int_conn0 : ((G 0).induce Kset).Connected)
    (hK_no_edge_out : ∀ x ∈ Kset, ∀ y, y ∉ C → y ∉ Kset → ¬ (G 0).Adj x y)
    (hK_closed_d : ∀ (d : Fin (n + 1)), ∀ x ∈ Kset, ∀ y, (G d.succ).Adj x y → y ∈ Kset)
    (hK_att : ∃ c ∈ C, ∃ x ∈ Kset, (G 0).Adj c x) :
    let H : Fin (n + 2) → SimpleGraph (Kset ⊕ Unit) :=
      Fin.cases (contractOneH0 (G 0) C Kset) (fun d => contractOneHd (G d.succ) Kset)
    (∀ i j : Fin (n + 2), i ≤ j → H j ≤ H i) ∧
    (H 0).Connected ∧
    (∀ d : Fin (n + 2), CutVertexFree (H d)) ∧
    Fintype.card (Kset ⊕ Unit) < Fintype.card V := by
  classical
  let H0 := contractOneH0 (G 0) C Kset
  let Hd : Fin (n + 1) → SimpleGraph (Kset ⊕ Unit) := fun d => contractOneHd (G d.succ) Kset
  let H : Fin (n + 2) → SimpleGraph (Kset ⊕ Unit) := Fin.cases H0 Hd
  have hmonoH : ∀ i j : Fin (n + 2), i ≤ j → H j ≤ H i := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => intro _ a b hab; exact hab
      | succ j' =>
        intro _ a b hab
        change H0.Adj a b
        change (Hd j').Adj a b at hab
        rw [contractOneH0_adj]
        rw [contractOneHd_adj] at hab
        cases a with
        | inl x =>
          cases b with
          | inl y => exact hmono 0 j'.succ (Fin.zero_le _) hab
          | inr _ => exact False.elim hab
        | inr _ => exact False.elim hab
    | succ i' =>
      cases j using Fin.cases with
      | zero => intro hij; exact absurd hij (by simp)
      | succ j' =>
        intro hij a b hab
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        change (Hd i').Adj a b
        change (Hd j').Adj a b at hab
        rw [contractOneHd_adj] at hab ⊢
        cases a with
        | inl x =>
          cases b with
          | inl y => exact hmono i'.succ j'.succ (Fin.succ_le_succ_iff.mpr hij') hab
          | inr _ => exact False.elim hab
        | inr _ => exact False.elim hab
  have hK_int_conn : ∀ x y : Kset,
      (H0.induce {z : Kset ⊕ Unit | z ≠ Sum.inr ()}).Reachable
        ⟨Sum.inl x, by simp⟩ ⟨Sum.inl y, by simp⟩ := by
    intro x y
    rcases hK_int_conn0 x y with ⟨pw⟩
    induction pw with
    | nil => exact Reachable.refl _
    | @cons x₁ x₂ x₃ h12 _ ih =>
      have hstep : (H0.induce {z : Kset ⊕ Unit | z ≠ Sum.inr ()}).Adj
          ⟨Sum.inl x₁, by simp⟩ ⟨Sum.inl x₂, by simp⟩ := by
        rw [SimpleGraph.induce_adj, contractOneH0_adj]; exact h12
      exact hstep.reachable.trans ih
  have hH0_conn : H0.Connected := by
    have hne : Nonempty (Kset ⊕ Unit) := ⟨Sum.inr ()⟩
    obtain ⟨c, hcC, x₀, hx₀, hadj_cx⟩ := hK_att
    have hreach_v : ∀ z : Kset ⊕ Unit, H0.Reachable z (Sum.inr ()) := by
      intro z
      cases z with
      | inr u => cases u; exact Reachable.refl _
      | inl x =>
        have hr := reachable_of_induce (hK_int_conn x ⟨x₀, hx₀⟩)
        have hstep : H0.Adj (Sum.inl ⟨x₀, hx₀⟩) (Sum.inr ()) :=
          (contractOneH0_adj _ _).mpr ⟨c, hcC, hadj_cx.symm⟩
        exact hr.trans hstep.reachable
    exact ⟨fun a b => (hreach_v a).trans (hreach_v b).symm⟩
  have hcfH : ∀ d : Fin (n + 2), CutVertexFree (H d) := by
    intro d
    refine Fin.cases ?_ (fun d' => ?_) d
    · intro u v w _ _ hvu hwu
      cases u with
      | inr uu =>
        cases uu
        cases v with
        | inr uv => cases uv; exact absurd rfl hvu
        | inl xv =>
          cases w with
          | inr uw => cases uw; exact absurd rfl hwu
          | inl xw => exact hK_int_conn xv xw
      | inl xu =>
        have hreach_v : ∀ z : Kset ⊕ Unit, (hzu : z ≠ Sum.inl xu) →
            (H0.induce {y : Kset ⊕ Unit | y ≠ Sum.inl xu}).Reachable
              ⟨z, hzu⟩ ⟨Sum.inr (), by simp⟩ := by
          intro z hzu
          cases z with
          | inr uz => cases uz; exact Reachable.refl _
          | inl xz =>
            have hne : xz.1 ≠ xu.1 := fun h => hzu (congrArg Sum.inl (Subtype.ext h))
            have hu₀_ne : u₀ ≠ xu.1 := fun h => hK_disj_C xu.1 xu.2 (h ▸ hu₀C)
            rcases hcf 0 xu.1 xz.1 u₀ (hconn0 _ _) (hconn0 _ _) hne hu₀_ne with ⟨p⟩
            obtain ⟨a, ha, b, hb, hab, hr⟩ :=
              walk_first_exit (S := {y : {x : V | x ≠ xu.1} | y.1 ∈ Kset}) p xz.2
                (fun h => hK_disj_C u₀ h hu₀C)
            have hbC : b.1 ∈ C := by
              by_contra hbnotC
              exact hK_no_edge_out a.1 ha b.1 hbnotC hb hab
            have hlift : ∀ (x₁ x₂ : {y : {x : V | x ≠ xu.1} | y.1 ∈ Kset}),
                (((G 0).induce {x : V | x ≠ xu.1}).induce
                  {y : {x : V | x ≠ xu.1} | y.1 ∈ Kset}).Reachable x₁ x₂ →
                (H0.induce {y : Kset ⊕ Unit | y ≠ Sum.inl xu}).Reachable
                  ⟨Sum.inl ⟨x₁.1.1, x₁.2⟩, fun h => x₁.1.2 (congrArg Subtype.val (Sum.inl.inj h))⟩
                  ⟨Sum.inl ⟨x₂.1.1, x₂.2⟩, fun h => x₂.1.2 (congrArg Subtype.val (Sum.inl.inj h))⟩ := by
              intro x₁ x₂ ⟨q⟩
              induction q with
              | nil => exact Reachable.refl _
              | @cons y₁ y₂ y₃ h12 _ ih =>
                have hstep : (H0.induce {y : Kset ⊕ Unit | y ≠ Sum.inl xu}).Adj
                    ⟨Sum.inl ⟨y₁.1.1, y₁.2⟩, fun h => y₁.1.2 (congrArg Subtype.val (Sum.inl.inj h))⟩
                    ⟨Sum.inl ⟨y₂.1.1, y₂.2⟩, fun h => y₂.1.2 (congrArg Subtype.val (Sum.inl.inj h))⟩ := by
                  rw [SimpleGraph.induce_adj, contractOneH0_adj]; exact h12
                exact hstep.reachable.trans ih
            have hreach_a := hlift ⟨⟨xz.1, hne⟩, xz.2⟩ ⟨a, ha⟩ hr
            have hstep_v : (H0.induce {y : Kset ⊕ Unit | y ≠ Sum.inl xu}).Adj
                ⟨Sum.inl ⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val (Sum.inl.inj h))⟩
                ⟨Sum.inr (), by simp⟩ := by
              rw [SimpleGraph.induce_adj, contractOneH0_adj]; exact ⟨b.1, hbC, hab⟩
            exact hreach_a.trans hstep_v.reachable
        exact (hreach_v v hvu).trans (hreach_v w hwu).symm
    · exact cutVertexFree_add_isolated (W := Unit)
        (cutVertexFree_induce_union_comp (hcf d'.succ) (hK_closed_d d'))
  have hcardH : Fintype.card (Kset ⊕ Unit) < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_unit]
    have hdisj_card : Fintype.card Kset + Fintype.card C ≤ Fintype.card V := by
      let g : Kset ⊕ C → V := Sum.elim Subtype.val Subtype.val
      have hginj : Function.Injective g := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · dsimp only [g, Sum.elim_inl, Sum.elim_inr] at h
          exact absurd (h.symm ▸ b.2) (hK_disj_C a.1 a.2)
        · dsimp only [g, Sum.elim_inl, Sum.elim_inr] at h
          exact absurd (h ▸ a.2) (hK_disj_C b.1 b.2)
        · exact congrArg Sum.inr (Subtype.ext h)
      simpa [Fintype.card_sum] using Fintype.card_le_of_injective g hginj
    omega
  exact ⟨hmonoH, hH0_conn, hcfH, hcardH⟩

private lemma contractTwo_setup {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : Fin (n + 2) → SimpleGraph V)
    (hmono : ∀ i j : Fin (n + 2), i ≤ j → G j ≤ G i)
    (hcf : ∀ d : Fin (n + 2), CutVertexFree (G d))
    (hconn0 : (G 0).Connected)
    (C : Set V) [Fintype C] (u₀ v₀ : V) (hu₀C : u₀ ∈ C) (hadj₀ : (G 1).Adj u₀ v₀)
    (hC_card_ge2 : 2 ≤ Fintype.card C)
    (Kset : Set V) [Fintype Kset]
    (hK_disj_C : ∀ x ∈ Kset, x ∉ C)
    (hK_int_conn0 : ((G 0).induce Kset).Connected)
    (hK_no_edge_out : ∀ x ∈ Kset, ∀ y, y ∉ C → y ∉ Kset → ¬ (G 0).Adj x y)
    (hK_closed_d : ∀ (d : Fin (n + 1)), ∀ x ∈ Kset, ∀ y, (G d.succ).Adj x y → y ∈ Kset)
    (p : V) (hpC : p ∈ C) (xp : V) (hxpK : xp ∈ Kset) (hadj_px : (G 0).Adj p xp)
    (q : V) (hqC : q ∈ C) (hqp : q ≠ p) (xq : V) (hxqK : xq ∈ Kset) (hadj_qx : (G 0).Adj q xq) :
    let H : Fin (n + 2) → SimpleGraph (Kset ⊕ Bool) :=
      Fin.cases (contractTwoH0 (G 0) C Kset p) (fun d => contractTwoHd (G d.succ) Kset)
    (∀ i j : Fin (n + 2), i ≤ j → H j ≤ H i) ∧
    (H 0).Connected ∧
    (∀ d : Fin (n + 2), CutVertexFree (H d)) ∧
    Fintype.card (Kset ⊕ Bool) ≤ Fintype.card V ∧
    edgeCount (H 1) < edgeCount (G 1) := by
  classical
  let H0 := contractTwoH0 (G 0) C Kset p
  let Hd : Fin (n + 1) → SimpleGraph (Kset ⊕ Bool) := fun d => contractTwoHd (G d.succ) Kset
  let H : Fin (n + 2) → SimpleGraph (Kset ⊕ Bool) := Fin.cases H0 Hd
  have hmonoH : ∀ i j : Fin (n + 2), i ≤ j → H j ≤ H i := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => intro _ a b hab; exact hab
      | succ j' =>
        intro _ a b hab
        change H0.Adj a b
        change (Hd j').Adj a b at hab
        rw [contractTwoH0_adj]
        rw [contractTwoHd_adj] at hab
        cases a with
        | inl x =>
          cases b with
          | inl y => exact hmono 0 j'.succ (Fin.zero_le _) hab
          | inr _ => exact False.elim hab
        | inr _ => exact False.elim hab
    | succ i' =>
      cases j using Fin.cases with
      | zero => intro hij; exact absurd hij (by simp)
      | succ j' =>
        intro hij a b hab
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        change (Hd i').Adj a b
        change (Hd j').Adj a b at hab
        rw [contractTwoHd_adj] at hab ⊢
        cases a with
        | inl x =>
          cases b with
          | inl y => exact hmono i'.succ j'.succ (Fin.succ_le_succ_iff.mpr hij') hab
          | inr _ => exact False.elim hab
        | inr _ => exact False.elim hab
  have hK_int_conn : ∀ x y : Kset,
      (H0.induce {z : Kset ⊕ Bool | z ≠ Sum.inr false ∧ z ≠ Sum.inr true}).Reachable
        ⟨Sum.inl x, by simp⟩ ⟨Sum.inl y, by simp⟩ := by
    intro x y
    rcases hK_int_conn0 x y with ⟨pw⟩
    induction pw with
    | nil => exact Reachable.refl _
    | @cons x₁ x₂ x₃ h12 _ ih =>
      have hstep : (H0.induce {z : Kset ⊕ Bool | z ≠ Sum.inr false ∧ z ≠ Sum.inr true}).Adj
          ⟨Sum.inl x₁, by simp⟩ ⟨Sum.inl x₂, by simp⟩ := by
        rw [SimpleGraph.induce_adj, contractTwoH0_adj]; exact h12
      exact hstep.reachable.trans ih
  have hαβ : H0.Adj (Sum.inr false) (Sum.inr true) := (contractTwoH0_adj _ _).mpr (by simp)
  have hH0_conn : H0.Connected := by
    have hne : Nonempty (Kset ⊕ Bool) := ⟨Sum.inr false⟩
    have hreach_α : ∀ z : Kset ⊕ Bool, H0.Reachable z (Sum.inr false) := by
      intro z
      cases z with
      | inr b =>
        cases b
        · exact Reachable.refl _
        · exact hαβ.symm.reachable
      | inl x =>
        have hr := reachable_of_induce (hK_int_conn x ⟨xp, hxpK⟩)
        have hstep : H0.Adj (Sum.inl ⟨xp, hxpK⟩) (Sum.inr false) :=
          (contractTwoH0_adj _ _).mpr hadj_px.symm
        exact hr.trans hstep.reachable
    exact ⟨fun a b => (hreach_α a).trans (hreach_α b).symm⟩
  have hcfH : ∀ d : Fin (n + 2), CutVertexFree (H d) := by
    intro d
    refine Fin.cases ?_ (fun d' => ?_) d
    · intro u v w _ _ hvu hwu
      cases u with
      | inr bu =>
        cases bu
        · have hsub : {z : Kset ⊕ Bool | z ≠ Sum.inr false ∧ z ≠ Sum.inr true} ⊆
              {z : Kset ⊕ Bool | z ≠ Sum.inr false} := fun _ h => h.1
          have hreach_β : ∀ z : Kset ⊕ Bool, (hz : z ≠ Sum.inr false) →
              (H0.induce {y | y ≠ Sum.inr false}).Reachable
                ⟨z, hz⟩ ⟨Sum.inr true, by simp⟩ := by
            intro z hz
            cases z with
            | inr bz =>
              cases bz
              · exact absurd rfl hz
              · exact Reachable.refl _
            | inl xz =>
              have hr := induce_reachable_mono hsub (hK_int_conn xz ⟨xq, hxqK⟩)
              have hstep : (H0.induce {y | y ≠ Sum.inr false}).Adj
                  ⟨Sum.inl ⟨xq, hxqK⟩, by simp⟩ ⟨Sum.inr true, by simp⟩ := by
                rw [SimpleGraph.induce_adj, contractTwoH0_adj]; exact ⟨q, hqC, hqp, hadj_qx.symm⟩
              exact hr.trans hstep.reachable
          exact (hreach_β v hvu).trans (hreach_β w hwu).symm
        · have hsub : {z : Kset ⊕ Bool | z ≠ Sum.inr false ∧ z ≠ Sum.inr true} ⊆
              {z : Kset ⊕ Bool | z ≠ Sum.inr true} := fun _ h => h.2
          have hreach_α : ∀ z : Kset ⊕ Bool, (hz : z ≠ Sum.inr true) →
              (H0.induce {y | y ≠ Sum.inr true}).Reachable
                ⟨z, hz⟩ ⟨Sum.inr false, by simp⟩ := by
            intro z hz
            cases z with
            | inr bz =>
              cases bz
              · exact Reachable.refl _
              · exact absurd rfl hz
            | inl xz =>
              have hr := induce_reachable_mono hsub (hK_int_conn xz ⟨xp, hxpK⟩)
              have hstep : (H0.induce {y | y ≠ Sum.inr true}).Adj
                  ⟨Sum.inl ⟨xp, hxpK⟩, by simp⟩ ⟨Sum.inr false, by simp⟩ := by
                rw [SimpleGraph.induce_adj, contractTwoH0_adj]; exact hadj_px.symm
              exact hr.trans hstep.reachable
          exact (hreach_α v hvu).trans (hreach_α w hwu).symm
      | inl xu =>
        have hαβ_nou : (H0.induce {y : Kset ⊕ Bool | y ≠ Sum.inl xu}).Adj
            ⟨Sum.inr false, by simp⟩ ⟨Sum.inr true, by simp⟩ := hαβ
        have hreach_α : ∀ z : Kset ⊕ Bool, (hzu : z ≠ Sum.inl xu) →
            (H0.induce {y : Kset ⊕ Bool | y ≠ Sum.inl xu}).Reachable
              ⟨z, hzu⟩ ⟨Sum.inr false, by simp⟩ := by
          intro z hzu
          cases z with
          | inr bz =>
            cases bz
            · exact Reachable.refl _
            · exact hαβ_nou.symm.reachable
          | inl xz =>
            have hne : xz.1 ≠ xu.1 := fun h => hzu (congrArg Sum.inl (Subtype.ext h))
            have hp_ne : p ≠ xu.1 := fun h => hK_disj_C xu.1 xu.2 (h ▸ hpC)
            rcases hcf 0 xu.1 xz.1 p (hconn0 _ _) (hconn0 _ _) hne hp_ne with ⟨pw⟩
            obtain ⟨a, ha, b, hb, hab, hr⟩ :=
              walk_first_exit (S := {y : {x : V | x ≠ xu.1} | y.1 ∈ Kset}) pw xz.2
                (fun h => hK_disj_C p h hpC)
            have hbC : b.1 ∈ C := by
              by_contra hbnotC
              exact hK_no_edge_out a.1 ha b.1 hbnotC hb hab
            have hlift : ∀ (x₁ x₂ : {y : {x : V | x ≠ xu.1} | y.1 ∈ Kset}),
                (((G 0).induce {x : V | x ≠ xu.1}).induce
                  {y : {x : V | x ≠ xu.1} | y.1 ∈ Kset}).Reachable x₁ x₂ →
                (H0.induce {y : Kset ⊕ Bool | y ≠ Sum.inl xu}).Reachable
                  ⟨Sum.inl ⟨x₁.1.1, x₁.2⟩, fun h => x₁.1.2 (congrArg Subtype.val (Sum.inl.inj h))⟩
                  ⟨Sum.inl ⟨x₂.1.1, x₂.2⟩, fun h => x₂.1.2 (congrArg Subtype.val (Sum.inl.inj h))⟩ := by
              intro x₁ x₂ ⟨qq⟩
              induction qq with
              | nil => exact Reachable.refl _
              | @cons y₁ y₂ y₃ h12 _ ih =>
                have hstep : (H0.induce {y : Kset ⊕ Bool | y ≠ Sum.inl xu}).Adj
                    ⟨Sum.inl ⟨y₁.1.1, y₁.2⟩, fun h => y₁.1.2 (congrArg Subtype.val (Sum.inl.inj h))⟩
                    ⟨Sum.inl ⟨y₂.1.1, y₂.2⟩, fun h => y₂.1.2 (congrArg Subtype.val (Sum.inl.inj h))⟩ := by
                  rw [SimpleGraph.induce_adj, contractTwoH0_adj]; exact h12
                exact hstep.reachable.trans ih
            have hreach_a := hlift ⟨⟨xz.1, hne⟩, xz.2⟩ ⟨a, ha⟩ hr
            by_cases hbp : b.1 = p
            · have hstep_α : (H0.induce {y : Kset ⊕ Bool | y ≠ Sum.inl xu}).Adj
                  ⟨Sum.inl ⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val (Sum.inl.inj h))⟩
                  ⟨Sum.inr false, by simp⟩ := by
                rw [SimpleGraph.induce_adj, contractTwoH0_adj]
                have hab' : (G 0).Adj a.1 b.1 := hab
                rwa [hbp] at hab'
              exact hreach_a.trans hstep_α.reachable
            · have hstep_β : (H0.induce {y : Kset ⊕ Bool | y ≠ Sum.inl xu}).Adj
                  ⟨Sum.inl ⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val (Sum.inl.inj h))⟩
                  ⟨Sum.inr true, by simp⟩ := by
                rw [SimpleGraph.induce_adj, contractTwoH0_adj]; exact ⟨b.1, hbC, hbp, hab⟩
              exact hreach_a.trans (hstep_β.reachable.trans hαβ_nou.symm.reachable)
        exact (hreach_α v hvu).trans (hreach_α w hwu).symm
    · exact cutVertexFree_add_isolated (W := Bool)
        (cutVertexFree_induce_union_comp (hcf d'.succ) (hK_closed_d d'))
  have hcardH_le : Fintype.card (Kset ⊕ Bool) ≤ Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_bool]
    have hdisj_card : Fintype.card Kset + Fintype.card C ≤ Fintype.card V := by
      let g : Kset ⊕ C → V := Sum.elim Subtype.val Subtype.val
      have hginj : Function.Injective g := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · dsimp only [g, Sum.elim_inl, Sum.elim_inr] at h
          exact absurd (h.symm ▸ b.2) (hK_disj_C a.1 a.2)
        · dsimp only [g, Sum.elim_inl, Sum.elim_inr] at h
          exact absurd (h ▸ a.2) (hK_disj_C b.1 b.2)
        · exact congrArg Sum.inr (Subtype.ext h)
      simpa [Fintype.card_sum] using Fintype.card_le_of_injective g hginj
    omega
  have hedgeH_lt : edgeCount (H 1) < edgeCount (G 1) := by
    unfold edgeCount
    let E1 : Finset ((Kset ⊕ Bool) × (Kset ⊕ Bool)) :=
      (Finset.univ ×ˢ Finset.univ).filter fun pr => (H 1).Adj pr.1 pr.2
    let E2 : Finset (V × V) :=
      (Finset.univ ×ˢ Finset.univ).filter fun pr => (G 1).Adj pr.1 pr.2
    have hH1_adj : ∀ a b, (H 1).Adj a b ↔
        ∃ x y : Kset, a = Sum.inl x ∧ b = Sum.inl y ∧ (G 1).Adj x.1 y.1 := by
      intro a b
      have h1 : H 1 = contractTwoHd (G 1) Kset := rfl
      rw [h1, contractTwoHd_adj]
      cases a with
      | inl x =>
        cases b with
        | inl y =>
          constructor
          · intro h; exact ⟨x, y, rfl, rfl, h⟩
          · rintro ⟨x', y', hx, hy, h⟩
            cases Sum.inl.inj hx; cases Sum.inl.inj hy; exact h
        | inr _ => simp
      | inr _ => simp
    let fE : (Kset ⊕ Bool) × (Kset ⊕ Bool) → V × V := fun pr =>
      match pr.1, pr.2 with
      | Sum.inl x, Sum.inl y => (x.1, y.1)
      | _, _ => (u₀, u₀)
    have hmem : ∀ pr ∈ E1, fE pr ∈ E2.erase (u₀, v₀) := by
      intro pr hp
      have hadj := (Finset.mem_filter.mp hp).2
      obtain ⟨x, y, hp1, hp2, hxy⟩ := (hH1_adj pr.1 pr.2).mp hadj
      have hne : (x.1, y.1) ≠ (u₀, v₀) := fun h =>
        hK_disj_C x.1 x.2 ((Prod.mk.inj h).1 ▸ hu₀C)
      simp only [fE, hp1, hp2, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, E2]
      exact ⟨hne, hxy⟩
    have hinj : Set.InjOn fE (E1 : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨x₁, y₁, h11, h12, _⟩ := (hH1_adj p₁.1 p₁.2).mp (Finset.mem_filter.mp hp₁).2
      obtain ⟨x₂, y₂, h21, h22, _⟩ := (hH1_adj p₂.1 p₂.2).mp (Finset.mem_filter.mp hp₂).2
      simp only [fE, h11, h12, h21, h22, Prod.mk.injEq] at heq
      exact Prod.ext (h11.trans ((congrArg Sum.inl (Subtype.ext heq.1)).trans h21.symm))
        (h12.trans ((congrArg Sum.inl (Subtype.ext heq.2)).trans h22.symm))
    have hle : E1.card ≤ (E2.erase (u₀, v₀)).card := Finset.card_le_card_of_injOn fE hmem hinj
    have huv_mem : (u₀, v₀) ∈ E2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj₀⟩
    exact lt_of_le_of_lt hle (Finset.card_erase_lt_of_mem huv_mem)
  exact ⟨hmonoH, hH0_conn, hcfH, hcardH_le, hedgeH_lt⟩

/- Splicing helper: insert any family `S_comp` of components `K κ` into an ordered `C` -/

private lemma splice_into_C_aux {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : Fin (n + 2) → SimpleGraph V)
    (hmono : ∀ i j : Fin (n + 2), i ≤ j → G j ≤ G i)
    (C : Set V) [Fintype C]
    (hC_closed : ∀ d : Fin (n + 1), ∀ x ∈ C, ∀ y : V, (G d.succ).Adj x y → y ∈ C)
    (hC_conn1 : ((G 1).induce C).Connected)
    (G0rem : SimpleGraph {x : V // x ∉ C})
    (K : G0rem.ConnectedComponent → Set V) [∀ κ, Fintype (K κ)]
    (hK_def : ∀ κ x, x ∈ K κ ↔ ∃ hx : x ∉ C, G0rem.connectedComponentMk ⟨x, hx⟩ = κ)
    (hK_closed_d : ∀ (d : Fin (n + 1)) κ x, x ∈ K κ → ∀ y, (G d.succ).Adj x y → y ∈ K κ)
    (A : G0rem.ConnectedComponent → Set V)
    (hA_def : ∀ κ c, c ∈ A κ ↔ c ∈ C ∧ ∃ x ∈ K κ, (G 0).Adj c x)
    (hA_two : ∀ κ : G0rem.ConnectedComponent, ∀ c₀ : V, ∃ c ∈ A κ, c ≠ c₀)
    (sC tC : C)
    (ordC : C ≃ Fin (Fintype.card C))
    (hvalC : ∀ d : Fin (n + 1), ValidOrder ((G d.succ).induce C) ordC)
    (hvalC0 : ValidOrder ((G 0).induce C) ordC)
    (hs_minC : ∀ v : C, ordC sC ≤ ordC v)
    (ht_maxC : ∀ v : C, ordC v ≤ ordC tC)
    (p_att : G0rem.ConnectedComponent → C)
    (_hp_att_mem : ∀ κ, (p_att κ).1 ∈ A κ)
    (hp_att_min : ∀ κ (c : C), c.1 ∈ A κ → ordC (p_att κ) ≤ ordC c)
    (ordK : ∀ κ, (K κ ⊕ Bool) ≃ Fin (Fintype.card (K κ ⊕ Bool)))
    (hvalK0 : ∀ κ, ValidOrder (contractTwoH0 (G 0) C (K κ) (p_att κ).1) (ordK κ))
    (hconnK0 : ∀ κ, (contractTwoH0 (G 0) C (K κ) (p_att κ).1).Connected)
    (hvalKd : ∀ κ (d : Fin (n + 1)), ValidOrder (contractTwoHd (G d.succ) (K κ)) (ordK κ))
    (hα_min : ∀ κ v, ordK κ (Sum.inr false) ≤ ordK κ v)
    (hβ_max : ∀ κ v, ordK κ v ≤ ordK κ (Sum.inr true))
    (S_comp : Set G0rem.ConnectedComponent) :
    let B : Set V := {x : V | x ∈ C ∨ ∃ κ ∈ S_comp, x ∈ K κ}
    ∃ (M_B : ℕ) (fB : B → ℕ),
      Function.Injective fB ∧
      (∀ x : B, fB x < M_B) ∧
      (∀ x : B, fB ⟨sC.1, Or.inl sC.2⟩ ≤ fB x) ∧
      (∀ x : B, fB x ≤ fB ⟨tC.1, Or.inl tC.2⟩) ∧
      (∀ x : B, x.1 ≠ sC.1 → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB y < fB x) ∧
      (∀ x : B, x.1 ≠ tC.1 → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB x < fB y) ∧
      (∀ d : Fin (n + 1), ValidFn ((G d.succ).induce B) fB) := by
  classical
  let idxK : G0rem.ConnectedComponent ≃ Fin (Fintype.card G0rem.ConnectedComponent) :=
    Fintype.equivFin _
  let M2 : ℕ := Fintype.card V + 3
  let M1 : ℕ := Fintype.card G0rem.ConnectedComponent + 1
  let M_B : ℕ := (Fintype.card C + 1) * M1 * M2
  let B : Set V := {x : V | x ∈ C ∨ ∃ κ ∈ S_comp, x ∈ K κ}
  have hK_lt_M2 : ∀ κ (x : K κ), (ordK κ (Sum.inl x)).val < M2 := by
    intro κ x
    have hle : Fintype.card (K κ ⊕ Bool) ≤ Fintype.card V + 2 := by
      rw [Fintype.card_sum, Fintype.card_bool]
      have hsub : Fintype.card (K κ) ≤ Fintype.card V :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      omega
    exact lt_of_lt_of_le (ordK κ (Sum.inl x)).isLt (by omega)
  have hM2_pos : 0 < M2 := by omega
  have hM1_pos : 0 < M1 := by omega
  let fB : B → ℕ := fun x =>
    if hxC : x.1 ∈ C then
      ((ordC ⟨x.1, hxC⟩).val * M1 + 0) * M2 + 0
    else
      let κ := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      ((ordC (p_att κ)).val * M1 + ((idxK κ).val + 1)) * M2 +
        (ordK κ (Sum.inl ⟨x.1, (hK_def κ x.1).mpr ⟨hxC, rfl⟩⟩)).val
  have hfB_lt_MB : ∀ x : B, fB x < M_B := by
    intro x
    by_cases hxC : x.1 ∈ C
    · simp only [fB, hxC, ↓reduceDIte, M_B]
      have h1 : (ordC ⟨x.1, hxC⟩).val * M1 + 0 < (Fintype.card C + 1) * M1 := by
        have hlt := (ordC ⟨x.1, hxC⟩).isLt
        have hle : ((ordC ⟨x.1, hxC⟩).val + 1) * M1 ≤ (Fintype.card C + 1) * M1 :=
          Nat.mul_le_mul_right M1 (by omega)
        have hd := Nat.add_one_mul (ordC ⟨x.1, hxC⟩).val M1
        omega
      have h2 : ((ordC ⟨x.1, hxC⟩).val * M1 + 0 + 1) * M2 ≤ (Fintype.card C + 1) * M1 * M2 :=
        Nat.mul_le_mul_right M2 h1
      have hd := Nat.add_one_mul ((ordC ⟨x.1, hxC⟩).val * M1 + 0) M2
      omega
    · simp only [fB, hxC, ↓reduceDIte, M_B]
      set κ := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      have hidx : (idxK κ).val + 1 < M1 := Nat.succ_lt_succ (idxK κ).isLt
      have hp_lt : (ordC (p_att κ)).val < Fintype.card C := (ordC (p_att κ)).isLt
      have h1 : (ordC (p_att κ)).val * M1 + ((idxK κ).val + 1) < (Fintype.card C + 1) * M1 := by
        have hle : ((ordC (p_att κ)).val + 1) * M1 ≤ (Fintype.card C + 1) * M1 :=
          Nat.mul_le_mul_right M1 (by omega)
        have hd := Nat.add_one_mul (ordC (p_att κ)).val M1
        omega
      have h2 : ((ordC (p_att κ)).val * M1 + ((idxK κ).val + 1) + 1) * M2 ≤
          (Fintype.card C + 1) * M1 * M2 :=
        Nat.mul_le_mul_right M2 h1
      have hd := Nat.add_one_mul ((ordC (p_att κ)).val * M1 + ((idxK κ).val + 1)) M2
      have h3 := hK_lt_M2 κ ⟨x.1, (hK_def κ x.1).mpr ⟨hxC, rfl⟩⟩
      calc ((ordC (p_att κ)).val * M1 + ((idxK κ).val + 1)) * M2 +
            (ordK κ (Sum.inl ⟨x.1, (hK_def κ x.1).mpr ⟨hxC, rfl⟩⟩)).val
          < ((ordC (p_att κ)).val * M1 + ((idxK κ).val + 1)) * M2 + M2 := Nat.add_lt_add_left h3 _
        _ = ((ordC (p_att κ)).val * M1 + ((idxK κ).val + 1) + 1) * M2 := hd.symm
        _ ≤ (Fintype.card C + 1) * M1 * M2 := h2
  have hordK_inj_val : ∀ {κ₁ κ₂ : G0rem.ConnectedComponent} (h : κ₁ = κ₂)
      (a : K κ₁) (b : K κ₂),
      (ordK κ₁ (Sum.inl a)).val = (ordK κ₂ (Sum.inl b)).val → a.1 = b.1 := by
    rintro κ₁ _ rfl a b heq
    exact congrArg Subtype.val (Sum.inl.inj ((ordK κ₁).injective (Fin.ext heq)))
  have hordK_val_eq : ∀ {κ₁ κ₂ : G0rem.ConnectedComponent} (h : κ₁ = κ₂) (z : V)
      (h1 : z ∈ K κ₁) (h2 : z ∈ K κ₂),
      (ordK κ₁ (Sum.inl ⟨z, h1⟩)).val = (ordK κ₂ (Sum.inl ⟨z, h2⟩)).val := by
    rintro κ₁ _ rfl z h1 h2; rfl
  have hfB_inj : Function.Injective fB := by
    intro x y hxy
    by_cases hxC : x.1 ∈ C <;> by_cases hyC : y.1 ∈ C
    · simp only [fB, hxC, hyC, ↓reduceDIte] at hxy
      have ⟨h1, _⟩ := pair_inj hM2_pos hM2_pos hxy
      have ⟨h2, _⟩ := pair_inj hM1_pos hM1_pos h1
      exact Subtype.ext (congrArg (Subtype.val : C → V) (ordC.injective (Fin.ext h2)))
    · simp only [fB, hxC, hyC, ↓reduceDIte] at hxy
      set κy := G0rem.connectedComponentMk ⟨y.1, hyC⟩
      have ⟨h1, _⟩ := pair_inj hM2_pos (hK_lt_M2 κy ⟨y.1, (hK_def κy y.1).mpr ⟨hyC, rfl⟩⟩) hxy
      have ⟨_, h2⟩ := pair_inj hM1_pos (Nat.succ_lt_succ (idxK κy).isLt) h1
      omega
    · simp only [fB, hxC, hyC, ↓reduceDIte] at hxy
      set κx := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      have ⟨h1, _⟩ := pair_inj (hK_lt_M2 κx ⟨x.1, (hK_def κx x.1).mpr ⟨hxC, rfl⟩⟩) hM2_pos hxy
      have ⟨_, h2⟩ := pair_inj (Nat.succ_lt_succ (idxK κx).isLt) hM1_pos h1
      omega
    · simp only [fB, hxC, hyC, ↓reduceDIte] at hxy
      set κx := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      set κy := G0rem.connectedComponentMk ⟨y.1, hyC⟩
      have ⟨h1, hb⟩ := pair_inj (hK_lt_M2 κx ⟨x.1, (hK_def κx x.1).mpr ⟨hxC, rfl⟩⟩)
        (hK_lt_M2 κy ⟨y.1, (hK_def κy y.1).mpr ⟨hyC, rfl⟩⟩) hxy
      have ⟨_, hidx⟩ := pair_inj (Nat.succ_lt_succ (idxK κx).isLt) (Nat.succ_lt_succ (idxK κy).isLt) h1
      have hκ : κx = κy := idxK.injective (Fin.ext (Nat.succ.inj hidx))
      exact Subtype.ext (hordK_inj_val hκ ⟨x.1, (hK_def κx x.1).mpr ⟨hxC, rfl⟩⟩
        ⟨y.1, (hK_def κy y.1).mpr ⟨hyC, rfl⟩⟩ hb)
  have hfB_C_lt : ∀ (a b : C), ordC a < ordC b →
      fB ⟨a.1, Or.inl a.2⟩ < fB ⟨b.1, Or.inl b.2⟩ := by
    intro a b hlt
    simp only [fB, a.2, b.2, ↓reduceDIte]
    rw [pair_lt_iff hM2_pos hM2_pos, pair_lt_iff hM1_pos hM1_pos]
    exact Or.inl (Or.inl hlt)
  have hfB_p_lt_K : ∀ (x : B) (hxC : x.1 ∉ C),
      let κ := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      fB ⟨(p_att κ).1, Or.inl (p_att κ).2⟩ < fB x := by
    intro x hxC κ
    simp only [fB, (p_att κ).2, hxC, ↓reduceDIte]
    rw [pair_lt_iff hM2_pos (hK_lt_M2 κ ⟨x.1, (hK_def κ x.1).mpr ⟨hxC, rfl⟩⟩),
      pair_lt_iff hM1_pos (Nat.succ_lt_succ (idxK κ).isLt)]
    exact Or.inl (Or.inr ⟨rfl, Nat.succ_pos _⟩)
  have hfB_K_lt_gtp : ∀ (x : B) (hxC : x.1 ∉ C) (c : C),
      let κ := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      ordC (p_att κ) < ordC c → fB x < fB ⟨c.1, Or.inl c.2⟩ := by
    intro x hxC c κ hlt
    simp only [fB, hxC, c.2, ↓reduceDIte]
    rw [pair_lt_iff (hK_lt_M2 κ ⟨x.1, (hK_def κ x.1).mpr ⟨hxC, rfl⟩⟩) hM2_pos,
      pair_lt_iff (Nat.succ_lt_succ (idxK κ).isLt) hM1_pos]
    exact Or.inl (Or.inl hlt)
  have hfB_same_K : ∀ (κ : G0rem.ConnectedComponent) (x y : B)
      (hxC : x.1 ∉ C) (hyC : y.1 ∉ C)
      (hκx : G0rem.connectedComponentMk ⟨x.1, hxC⟩ = κ)
      (hκy : G0rem.connectedComponentMk ⟨y.1, hyC⟩ = κ)
      (hxK : x.1 ∈ K κ) (hyK : y.1 ∈ K κ),
      fB x < fB y ↔ ordK κ (Sum.inl ⟨x.1, hxK⟩) < ordK κ (Sum.inl ⟨y.1, hyK⟩) := by
    intro κ x y hxC hyC hκx hκy hxK hyK
    simp only [fB, hxC, hyC, ↓reduceDIte]
    rw [pair_lt_iff (hK_lt_M2 _ _) (hK_lt_M2 _ _)]
    have hmid : (ordC (p_att (G0rem.connectedComponentMk ⟨x.1, hxC⟩))).val * M1 +
        ((idxK (G0rem.connectedComponentMk ⟨x.1, hxC⟩)).val + 1) =
        (ordC (p_att (G0rem.connectedComponentMk ⟨y.1, hyC⟩))).val * M1 +
        ((idxK (G0rem.connectedComponentMk ⟨y.1, hyC⟩)).val + 1) := by
      rw [hκx, hκy]
    have hvx := hordK_val_eq hκx x.1 ((hK_def _ x.1).mpr ⟨hxC, rfl⟩) hxK
    have hvy := hordK_val_eq hκy y.1 ((hK_def _ y.1).mpr ⟨hyC, rfl⟩) hyK
    rw [Fin.lt_def, ← hvx, ← hvy]
    omega
  have hp_lt_tC : ∀ κ, ordC (p_att κ) < ordC tC := by
    intro κ
    obtain ⟨q, hqA, hqp⟩ := hA_two κ (p_att κ).1
    have hqC : q ∈ C := ((hA_def κ q).mp hqA).1
    have hle1 : ordC (p_att κ) ≤ ordC ⟨q, hqC⟩ := hp_att_min κ ⟨q, hqC⟩ hqA
    have hlt1 : ordC (p_att κ) < ordC ⟨q, hqC⟩ :=
      lt_of_le_of_ne hle1 (fun h => hqp (congrArg Subtype.val (ordC.injective h)).symm)
    exact lt_of_lt_of_le hlt1 (ht_maxC ⟨q, hqC⟩)
  have hC_conn0 : ((G 0).induce C).Connected :=
    hC_conn1.mono (fun (a b : C) (h : ((G 1).induce C).Adj a b) => hmono 0 1 (Fin.zero_le _) h)
  refine ⟨M_B, fB, hfB_inj, hfB_lt_MB, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hxC : x.1 ∈ C
    · by_cases hxs : x.1 = sC.1
      · have : x = ⟨sC.1, Or.inl sC.2⟩ := Subtype.ext hxs; rw [this]
      · exact le_of_lt (hfB_C_lt sC ⟨x.1, hxC⟩
          (lt_of_le_of_ne (hs_minC ⟨x.1, hxC⟩)
            (fun h => hxs (congrArg Subtype.val (ordC.injective h)).symm)))
    · set κ := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      have h1 : fB ⟨sC.1, Or.inl sC.2⟩ ≤ fB ⟨(p_att κ).1, Or.inl (p_att κ).2⟩ := by
        by_cases hsp : sC = p_att κ
        · rw [hsp]
        · exact le_of_lt (hfB_C_lt sC (p_att κ)
            (lt_of_le_of_ne (hs_minC (p_att κ)) (fun h => hsp (ordC.injective h))))
      exact le_trans h1 (le_of_lt (hfB_p_lt_K x hxC))
  · intro x
    by_cases hxC : x.1 ∈ C
    · by_cases hxt : x.1 = tC.1
      · have : x = ⟨tC.1, Or.inl tC.2⟩ := Subtype.ext hxt; rw [this]
      · exact le_of_lt (hfB_C_lt ⟨x.1, hxC⟩ tC
          (lt_of_le_of_ne (ht_maxC ⟨x.1, hxC⟩)
            (fun h => hxt (congrArg Subtype.val (ordC.injective h)))))
    · exact le_of_lt (hfB_K_lt_gtp x hxC tC (hp_lt_tC _))
  · intro x hxs
    by_cases hxC : x.1 ∈ C
    · have hlt : ordC sC < ordC ⟨x.1, hxC⟩ :=
        lt_of_le_of_ne (hs_minC ⟨x.1, hxC⟩)
          (fun h => hxs (congrArg Subtype.val (ordC.injective h)).symm)
      obtain ⟨y, hadj, hylt⟩ := (hvalC0 ⟨x.1, hxC⟩).1 ⟨sC, hC_conn0 _ _, hlt⟩
      exact ⟨⟨y.1, Or.inl y.2⟩, hadj, hfB_C_lt y ⟨x.1, hxC⟩ hylt⟩
    · set κ := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      have hxK : x.1 ∈ K κ := (hK_def κ x.1).mpr ⟨hxC, rfl⟩
      have hκS : κ ∈ S_comp := by
        rcases x.2 with hxC' | ⟨κ', hκ', hxK'⟩
        · exact absurd hxC' hxC
        · obtain ⟨_, hκ_eq⟩ := (hK_def κ' x.1).mp hxK'
          have : κ = κ' := hκ_eq
          exact this ▸ hκ'
      have hlt_α : ordK κ (Sum.inr false) < ordK κ (Sum.inl ⟨x.1, hxK⟩) :=
        lt_of_le_of_ne (hα_min κ _) (fun h => by have := (ordK κ).injective h; simp at this)
      obtain ⟨y, hadj, hylt⟩ := (hvalK0 κ (Sum.inl ⟨x.1, hxK⟩)).1 ⟨Sum.inr false, hconnK0 κ _ _, hlt_α⟩
      cases y with
      | inl yK =>
        have hyB : yK.1 ∈ B := Or.inr ⟨κ, hκS, yK.2⟩
        obtain ⟨hyC, hκy⟩ := (hK_def κ yK.1).mp yK.2
        exact ⟨⟨yK.1, hyB⟩, (contractTwoH0_adj _ _).mp hadj,
          (hfB_same_K κ ⟨yK.1, hyB⟩ x hyC hxC hκy rfl yK.2 hxK).mpr hylt⟩
      | inr byb =>
        cases byb
        · exact ⟨⟨(p_att κ).1, Or.inl (p_att κ).2⟩, (contractTwoH0_adj _ _).mp hadj, hfB_p_lt_K x hxC⟩
        · exact absurd (lt_of_lt_of_le hylt (hβ_max κ _)) (lt_irrefl _)
  · intro x hxt
    by_cases hxC : x.1 ∈ C
    · have hlt : ordC ⟨x.1, hxC⟩ < ordC tC :=
        lt_of_le_of_ne (ht_maxC ⟨x.1, hxC⟩)
          (fun h => hxt (congrArg Subtype.val (ordC.injective h)))
      obtain ⟨y, hadj, hylt⟩ := (hvalC0 ⟨x.1, hxC⟩).2 ⟨tC, hC_conn0 _ _, hlt⟩
      exact ⟨⟨y.1, Or.inl y.2⟩, hadj, hfB_C_lt ⟨x.1, hxC⟩ y hylt⟩
    · set κ := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      have hxK : x.1 ∈ K κ := (hK_def κ x.1).mpr ⟨hxC, rfl⟩
      have hκS : κ ∈ S_comp := by
        rcases x.2 with hxC' | ⟨κ', hκ', hxK'⟩
        · exact absurd hxC' hxC
        · obtain ⟨_, hκ_eq⟩ := (hK_def κ' x.1).mp hxK'
          have : κ = κ' := hκ_eq
          exact this ▸ hκ'
      have hlt_β : ordK κ (Sum.inl ⟨x.1, hxK⟩) < ordK κ (Sum.inr true) :=
        lt_of_le_of_ne (hβ_max κ _) (fun h => by have := (ordK κ).injective h; simp at this)
      obtain ⟨y, hadj, hylt⟩ := (hvalK0 κ (Sum.inl ⟨x.1, hxK⟩)).2 ⟨Sum.inr true, hconnK0 κ _ _, hlt_β⟩
      cases y with
      | inl yK =>
        have hyB : yK.1 ∈ B := Or.inr ⟨κ, hκS, yK.2⟩
        obtain ⟨hyC, hκy⟩ := (hK_def κ yK.1).mp yK.2
        exact ⟨⟨yK.1, hyB⟩, (contractTwoH0_adj _ _).mp hadj,
          (hfB_same_K κ x ⟨yK.1, hyB⟩ hxC hyC rfl hκy hxK yK.2).mpr hylt⟩
      | inr byb =>
        cases byb
        · exact absurd (lt_of_le_of_lt (hα_min κ _) hylt) (lt_irrefl _)
        · obtain ⟨c, hcC, hcp, hadj_xc⟩ := (contractTwoH0_adj _ _).mp hadj
          have hcA : c ∈ A κ := (hA_def κ c).mpr ⟨hcC, x.1, hxK, hadj_xc.symm⟩
          have hlt_c : ordC (p_att κ) < ordC ⟨c, hcC⟩ :=
            lt_of_le_of_ne (hp_att_min κ ⟨c, hcC⟩ hcA)
              (fun h => hcp (congrArg Subtype.val (ordC.injective h)).symm)
          exact ⟨⟨c, Or.inl hcC⟩, hadj_xc, hfB_K_lt_gtp x hxC ⟨c, hcC⟩ hlt_c⟩
  · intro d x
    by_cases hxC : x.1 ∈ C
    · have hreachC : ∀ y : B, ((G d.succ).induce B).Reachable x y →
          ∃ hyC : y.1 ∈ C, ((G d.succ).induce C).Reachable ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ := by
        intro y ⟨pw⟩
        have aux : ∀ (a b : B) (q : ((G d.succ).induce B).Walk a b),
            (ha : a.1 ∈ C) → ∃ hb : b.1 ∈ C,
              ((G d.succ).induce C).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro ha; exact ⟨ha, Reachable.refl _⟩
          | @cons x₁ x₂ x₃ h12 _ ih =>
            intro hx₁
            have hx₂ : x₂.1 ∈ C := hC_closed d x₁.1 hx₁ x₂.1 h12
            obtain ⟨hb, hr⟩ := ih hx₂
            have hstep : ((G d.succ).induce C).Adj ⟨x₁.1, hx₁⟩ ⟨x₂.1, hx₂⟩ := h12
            exact ⟨hb, hstep.reachable.trans hr⟩
        exact aux x y pw hxC
      constructor
      · rintro ⟨y, hry, hlt⟩
        obtain ⟨hyC, hryC⟩ := hreachC y hry
        have hltC : ordC ⟨y.1, hyC⟩ < ordC ⟨x.1, hxC⟩ := by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · have : x = y := Subtype.ext (congrArg (Subtype.val : C → V) (ordC.injective heq))
            rw [this] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hfB_C_lt ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ hgt)
        obtain ⟨z, hadj, hzlt⟩ := (hvalC d ⟨x.1, hxC⟩).1 ⟨⟨y.1, hyC⟩, hryC, hltC⟩
        exact ⟨⟨z.1, Or.inl z.2⟩, hadj, hfB_C_lt z ⟨x.1, hxC⟩ hzlt⟩
      · rintro ⟨y, hry, hlt⟩
        obtain ⟨hyC, hryC⟩ := hreachC y hry
        have hltC : ordC ⟨x.1, hxC⟩ < ordC ⟨y.1, hyC⟩ := by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · have : y = x := Subtype.ext (congrArg (Subtype.val : C → V) (ordC.injective heq))
            rw [this] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hfB_C_lt ⟨y.1, hyC⟩ ⟨x.1, hxC⟩ hgt)
        obtain ⟨z, hadj, hzlt⟩ := (hvalC d ⟨x.1, hxC⟩).2 ⟨⟨y.1, hyC⟩, hryC, hltC⟩
        exact ⟨⟨z.1, Or.inl z.2⟩, hadj, hfB_C_lt ⟨x.1, hxC⟩ z hzlt⟩
    · set κ := G0rem.connectedComponentMk ⟨x.1, hxC⟩
      have hxK : x.1 ∈ K κ := (hK_def κ x.1).mpr ⟨hxC, rfl⟩
      have hκS : κ ∈ S_comp := by
        rcases x.2 with hxC' | ⟨κ', hκ', hxK'⟩
        · exact absurd hxC' hxC
        · obtain ⟨_, hκ_eq⟩ := (hK_def κ' x.1).mp hxK'
          have : κ = κ' := hκ_eq
          exact this ▸ hκ'
      have hreachK : ∀ y : B, ((G d.succ).induce B).Reachable x y →
          ∃ hyK : y.1 ∈ K κ,
            (contractTwoHd (G d.succ) (K κ)).Reachable (Sum.inl ⟨x.1, hxK⟩) (Sum.inl ⟨y.1, hyK⟩) := by
        intro y ⟨pw⟩
        have aux : ∀ (a b : B) (q : ((G d.succ).induce B).Walk a b),
            (ha : a.1 ∈ K κ) → ∃ hb : b.1 ∈ K κ,
              (contractTwoHd (G d.succ) (K κ)).Reachable (Sum.inl ⟨a.1, ha⟩) (Sum.inl ⟨b.1, hb⟩) := by
          intro a b q
          induction q with
          | nil => intro ha; exact ⟨ha, Reachable.refl _⟩
          | @cons x₁ x₂ x₃ h12 _ ih =>
            intro hx₁
            have hx₂ : x₂.1 ∈ K κ := hK_closed_d d κ x₁.1 hx₁ x₂.1 h12
            obtain ⟨hb, hr⟩ := ih hx₂
            have hstep : (contractTwoHd (G d.succ) (K κ)).Adj (Sum.inl ⟨x₁.1, hx₁⟩) (Sum.inl ⟨x₂.1, hx₂⟩) :=
              (contractTwoHd_adj _ _).mpr h12
            exact ⟨hb, hstep.reachable.trans hr⟩
        exact aux x y pw hxK
      constructor
      · rintro ⟨y, hry, hlt⟩
        obtain ⟨hyK, hryK⟩ := hreachK y hry
        obtain ⟨hyC, hκy⟩ := (hK_def κ y.1).mp hyK
        have hltK := (hfB_same_K κ y x hyC hxC hκy rfl hyK hxK).mp hlt
        obtain ⟨z, hadj, hzlt⟩ := (hvalKd κ d (Sum.inl ⟨x.1, hxK⟩)).1 ⟨_, hryK, hltK⟩
        cases z with
        | inr _ => exact False.elim ((contractTwoHd_adj _ _).mp hadj)
        | inl zK =>
          have hzB : zK.1 ∈ B := Or.inr ⟨κ, hκS, zK.2⟩
          obtain ⟨hzC, hκz⟩ := (hK_def κ zK.1).mp zK.2
          exact ⟨⟨zK.1, hzB⟩, (contractTwoHd_adj _ _).mp hadj,
            (hfB_same_K κ ⟨zK.1, hzB⟩ x hzC hxC hκz rfl zK.2 hxK).mpr hzlt⟩
      · rintro ⟨y, hry, hlt⟩
        obtain ⟨hyK, hryK⟩ := hreachK y hry
        obtain ⟨hyC, hκy⟩ := (hK_def κ y.1).mp hyK
        have hltK := (hfB_same_K κ x y hxC hyC rfl hκy hxK hyK).mp hlt
        obtain ⟨z, hadj, hzlt⟩ := (hvalKd κ d (Sum.inl ⟨x.1, hxK⟩)).2 ⟨_, hryK, hltK⟩
        cases z with
        | inr _ => exact False.elim ((contractTwoHd_adj _ _).mp hadj)
        | inl zK =>
          have hzB : zK.1 ∈ B := Or.inr ⟨κ, hκS, zK.2⟩
          obtain ⟨hzC, hκz⟩ := (hK_def κ zK.1).mp zK.2
          exact ⟨⟨zK.1, hzB⟩, (contractTwoHd_adj _ _).mp hadj,
            (hfB_same_K κ x ⟨zK.1, hzB⟩ hxC hzC rfl hκz hxK zK.2).mpr hzlt⟩

/- Block combination helpers for Cases B, C, D, E -/

private lemma combine_B_K_aux {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : Fin (n + 2) → SimpleGraph V) (C Kset B : Set V) [Fintype Kset]
    (hC_sub_B : ∀ c ∈ C, c ∈ B) (hB_iff : ∀ x, x ∈ B ↔ x ∉ Kset)
    (hK_closed : ∀ d : Fin (n + 1), ∀ x ∈ Kset, ∀ y, (G d.succ).Adj x y → y ∈ Kset)
    (hB_closed : ∀ d : Fin (n + 1), ∀ x ∈ B, ∀ y, (G d.succ).Adj x y → y ∈ B)
    (s w xw t : V) (hsB : s ∈ B) (hwB : w ∈ B) (hxwK : xw ∈ Kset) (htK : t ∈ Kset)
    (hadj_wx : (G 0).Adj w xw)
    (M_B : ℕ) (fB : B → ℕ)
    (hfB_inj : Function.Injective fB) (hfB_lt : ∀ x : B, fB x < M_B)
    (hs_minB : ∀ x : B, fB ⟨s, hsB⟩ ≤ fB x)
    (hdnB : ∀ x : B, x.1 ≠ s → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB y < fB x)
    (hupB : ∀ x : B, x.1 ≠ w → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB x < fB y)
    (hvalBd : ∀ d : Fin (n + 1), ValidFn ((G d.succ).induce B) fB)
    (ordKt : (Kset ⊕ Unit) ≃ Fin (Fintype.card (Kset ⊕ Unit)))
    (hvalKt0 : ValidOrder (contractOneH0 (G 0) C Kset) ordKt)
    (hconnKt0 : (contractOneH0 (G 0) C Kset).Connected)
    (hvalKtd : ∀ d : Fin (n + 1), ValidOrder (contractOneHd (G d.succ) Kset) ordKt)
    (hα_minKt : ∀ v, ordKt (Sum.inr ()) ≤ ordKt v)
    (ht_maxKt : ∀ v, ordKt v ≤ ordKt (Sum.inl ⟨t, htK⟩)) :
    ∃ ord : V ≃ Fin (Fintype.card V),
      (∀ d : Fin (n + 2), ValidOrder (G d) ord) ∧
      (∀ v : V, ord s ≤ ord v) ∧ (∀ v : V, ord v ≤ ord t) := by
  classical
  let f : V → ℕ := fun x =>
    if hxK : x ∈ Kset then M_B + (ordKt (Sum.inl ⟨x, hxK⟩)).val
    else fB ⟨x, (hB_iff x).mpr hxK⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ Kset <;> by_cases hy : y ∈ Kset
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (Sum.inl.inj (ordKt.injective (Fin.ext (Nat.add_left_cancel hxy))))
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have := hfB_lt ⟨y, (hB_iff y).mpr hy⟩; omega
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have := hfB_lt ⟨x, (hB_iff x).mpr hx⟩; omega
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (hfB_inj hxy)
  have hf_B_lt_K : ∀ x (hx : x ∉ Kset) y (hy : y ∈ Kset), f x < f y := by
    intro x hx y hy
    simp only [f, hx, hy, ↓reduceDIte]
    have := hfB_lt ⟨x, (hB_iff x).mpr hx⟩; omega
  obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
  refine ⟨ord, fun d => validOrder_of_validFn hord ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun d' => ?_) d
    · intro u
      by_cases huK : u ∈ Kset
      · have hα_lt : ordKt (Sum.inr ()) < ordKt (Sum.inl ⟨u, huK⟩) :=
          lt_of_le_of_ne (hα_minKt _) (fun h => by have := ordKt.injective h; simp at this)
        constructor
        · intro _
          obtain ⟨z, hadj, hzlt⟩ := (hvalKt0 (Sum.inl ⟨u, huK⟩)).1 ⟨Sum.inr (), hconnKt0 _ _, hα_lt⟩
          cases z with
          | inl zK =>
            exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, by simp [f, huK, zK.2]; exact hzlt⟩
          | inr _ =>
            obtain ⟨c, hcC, hadj_uc⟩ := (contractOneH0_adj _ _).mp hadj
            exact ⟨c, hadj_uc, hf_B_lt_K c ((hB_iff c).mp (hC_sub_B c hcC)) u huK⟩
        · rintro ⟨v, _, hlt⟩
          have hut : u ≠ t := by
            intro h
            rw [h] at hlt
            by_cases hvK : v ∈ Kset
            · simp only [f, htK, hvK, ↓reduceDIte] at hlt
              exact absurd (Nat.lt_of_add_lt_add_left hlt) (not_lt.mpr (ht_maxKt (Sum.inl ⟨v, hvK⟩)))
            · exact lt_asymm hlt (hf_B_lt_K v hvK t htK)
          have hu_lt_t : ordKt (Sum.inl ⟨u, huK⟩) < ordKt (Sum.inl ⟨t, htK⟩) :=
            lt_of_le_of_ne (ht_maxKt _) (fun h => hut (congrArg Subtype.val (Sum.inl.inj (ordKt.injective h))))
          obtain ⟨z, hadj, hzlt⟩ := (hvalKt0 (Sum.inl ⟨u, huK⟩)).2 ⟨Sum.inl ⟨t, htK⟩, hconnKt0 _ _, hu_lt_t⟩
          cases z with
          | inl zK =>
            exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, by simp [f, huK, zK.2]; exact hzlt⟩
          | inr _ => exact absurd (lt_of_le_of_lt (hα_minKt _) hzlt) (lt_irrefl _)
      · have huB : u ∈ B := (hB_iff u).mpr huK
        constructor
        · rintro ⟨v, _, hlt⟩
          have hus : u ≠ s := by
            intro h
            rw [h] at hlt
            have hsnotK : s ∉ Kset := (hB_iff s).mp hsB
            by_cases hvK : v ∈ Kset
            · exact lt_asymm hlt (hf_B_lt_K s hsnotK v hvK)
            · simp only [f, hsnotK, hvK, ↓reduceDIte] at hlt
              exact absurd hlt (not_lt.mpr (hs_minB ⟨v, (hB_iff v).mpr hvK⟩))
          obtain ⟨y, hadj, hylt⟩ := hdnB ⟨u, huB⟩ hus
          exact ⟨y.1, hadj, by simp [f, huK, (hB_iff y.1).mp y.2]; exact hylt⟩
        · intro _
          by_cases huw : u = w
          · rw [huw]
            exact ⟨xw, hadj_wx, hf_B_lt_K w ((hB_iff w).mp hwB) xw hxwK⟩
          · obtain ⟨y, hadj, hylt⟩ := hupB ⟨u, huB⟩ huw
            exact ⟨y.1, hadj, by simp [f, huK, (hB_iff y.1).mp y.2]; exact hylt⟩
    · intro u
      by_cases huK : u ∈ Kset
      · exact transfer_d_aux f (fun x => (ordKt (Sum.inl x)).val)
          (hK_closed d') (fun a b => by simp [f, a.2, b.2])
          (valid_Kd_of_one_aux ordKt (hvalKtd d')) u huK
      · exact transfer_d_aux f fB (hB_closed d')
          (fun a b => by simp [f, (hB_iff a.1).mp a.2, (hB_iff b.1).mp b.2])
          (hvalBd d') u ((hB_iff u).mpr huK)
  · intro v
    by_cases hvs : v = s
    · subst hvs; exact le_rfl
    · refine le_of_lt ((hord s v).mpr ?_)
      have hsnotK : s ∉ Kset := (hB_iff s).mp hsB
      by_cases hvK : v ∈ Kset
      · exact hf_B_lt_K s hsnotK v hvK
      · simp only [f, hsnotK, hvK, ↓reduceDIte]
        exact lt_of_le_of_ne (hs_minB ⟨v, (hB_iff v).mpr hvK⟩)
          (fun h => hvs (congrArg Subtype.val (hfB_inj h)).symm)
  · intro v
    by_cases hvt : v = t
    · subst hvt; exact le_rfl
    · refine le_of_lt ((hord v t).mpr ?_)
      by_cases hvK : v ∈ Kset
      · simp only [f, hvK, htK, ↓reduceDIte]
        have hlt : ordKt (Sum.inl ⟨v, hvK⟩) < ordKt (Sum.inl ⟨t, htK⟩) :=
          lt_of_le_of_ne (ht_maxKt _) (fun h => hvt (congrArg Subtype.val (Sum.inl.inj (ordKt.injective h))))
        exact Nat.add_lt_add_left hlt M_B
      · exact hf_B_lt_K v hvK t htK

private lemma combine_K_B_aux {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : Fin (n + 2) → SimpleGraph V) (C Kset B : Set V) [Fintype Kset]
    (hC_sub_B : ∀ c ∈ C, c ∈ B) (hB_iff : ∀ x, x ∈ B ↔ x ∉ Kset)
    (hK_closed : ∀ d : Fin (n + 1), ∀ x ∈ Kset, ∀ y, (G d.succ).Adj x y → y ∈ Kset)
    (hB_closed : ∀ d : Fin (n + 1), ∀ x ∈ B, ∀ y, (G d.succ).Adj x y → y ∈ B)
    (s xw w t : V) (hsK : s ∈ Kset) (hxwK : xw ∈ Kset) (hwB : w ∈ B) (htB : t ∈ B)
    (hadj_wx : (G 0).Adj w xw)
    (fB : B → ℕ)
    (hfB_inj : Function.Injective fB)
    (ht_maxB : ∀ x : B, fB x ≤ fB ⟨t, htB⟩)
    (hdnB : ∀ x : B, x.1 ≠ w → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB y < fB x)
    (hupB : ∀ x : B, x.1 ≠ t → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB x < fB y)
    (hvalBd : ∀ d : Fin (n + 1), ValidFn ((G d.succ).induce B) fB)
    (ordKs : (Kset ⊕ Unit) ≃ Fin (Fintype.card (Kset ⊕ Unit)))
    (hvalKs0 : ValidOrder (contractOneH0 (G 0) C Kset) ordKs)
    (hconnKs0 : (contractOneH0 (G 0) C Kset).Connected)
    (hvalKsd : ∀ d : Fin (n + 1), ValidOrder (contractOneHd (G d.succ) Kset) ordKs)
    (hs_minKs : ∀ v, ordKs (Sum.inl ⟨s, hsK⟩) ≤ ordKs v)
    (hβ_maxKs : ∀ v, ordKs v ≤ ordKs (Sum.inr ())) :
    ∃ ord : V ≃ Fin (Fintype.card V),
      (∀ d : Fin (n + 2), ValidOrder (G d) ord) ∧
      (∀ v : V, ord s ≤ ord v) ∧ (∀ v : V, ord v ≤ ord t) := by
  classical
  let M_K : ℕ := Fintype.card (Kset ⊕ Unit)
  let f : V → ℕ := fun x =>
    if hxK : x ∈ Kset then (ordKs (Sum.inl ⟨x, hxK⟩)).val
    else M_K + fB ⟨x, (hB_iff x).mpr hxK⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ Kset <;> by_cases hy : y ∈ Kset
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (Sum.inl.inj (ordKs.injective (Fin.ext hxy)))
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have := (ordKs (Sum.inl ⟨x, hx⟩)).isLt; omega
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have := (ordKs (Sum.inl ⟨y, hy⟩)).isLt; omega
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (hfB_inj (Nat.add_left_cancel hxy))
  have hf_K_lt_B : ∀ x (hx : x ∈ Kset) y (hy : y ∉ Kset), f x < f y := by
    intro x hx y hy
    simp only [f, hx, hy, ↓reduceDIte]
    have := (ordKs (Sum.inl ⟨x, hx⟩)).isLt; omega
  obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
  refine ⟨ord, fun d => validOrder_of_validFn hord ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun d' => ?_) d
    · intro u
      by_cases huK : u ∈ Kset
      · have hβ_gt : ordKs (Sum.inl ⟨u, huK⟩) < ordKs (Sum.inr ()) :=
          lt_of_le_of_ne (hβ_maxKs _) (fun h => by have := ordKs.injective h; simp at this)
        constructor
        · rintro ⟨v, _, hlt⟩
          have hus : u ≠ s := by
            intro h
            rw [h] at hlt
            by_cases hvK : v ∈ Kset
            · simp only [f, hsK, hvK, ↓reduceDIte] at hlt
              exact absurd hlt (not_lt.mpr (hs_minKs (Sum.inl ⟨v, hvK⟩)))
            · exact lt_asymm hlt (hf_K_lt_B s hsK v hvK)
          have hs_lt_u : ordKs (Sum.inl ⟨s, hsK⟩) < ordKs (Sum.inl ⟨u, huK⟩) :=
            lt_of_le_of_ne (hs_minKs _) (fun h => hus (congrArg Subtype.val (Sum.inl.inj (ordKs.injective h))).symm)
          obtain ⟨z, hadj, hzlt⟩ := (hvalKs0 (Sum.inl ⟨u, huK⟩)).1 ⟨Sum.inl ⟨s, hsK⟩, hconnKs0 _ _, hs_lt_u⟩
          cases z with
          | inl zK =>
            exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, by simp [f, huK, zK.2]; exact hzlt⟩
          | inr _ => exact absurd (lt_of_lt_of_le hzlt (hβ_maxKs _)) (lt_irrefl _)
        · intro _
          obtain ⟨z, hadj, hzlt⟩ := (hvalKs0 (Sum.inl ⟨u, huK⟩)).2 ⟨Sum.inr (), hconnKs0 _ _, hβ_gt⟩
          cases z with
          | inl zK =>
            exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, by simp [f, huK, zK.2]; exact hzlt⟩
          | inr _ =>
            obtain ⟨c, hcC, hadj_uc⟩ := (contractOneH0_adj _ _).mp hadj
            exact ⟨c, hadj_uc, hf_K_lt_B u huK c ((hB_iff c).mp (hC_sub_B c hcC))⟩
      · have huB : u ∈ B := (hB_iff u).mpr huK
        constructor
        · intro _
          by_cases huw : u = w
          · rw [huw]
            exact ⟨xw, hadj_wx, hf_K_lt_B xw hxwK w ((hB_iff w).mp hwB)⟩
          · obtain ⟨y, hadj, hylt⟩ := hdnB ⟨u, huB⟩ huw
            exact ⟨y.1, hadj, by simp [f, huK, (hB_iff y.1).mp y.2]; exact hylt⟩
        · rintro ⟨v, _, hlt⟩
          have hut : u ≠ t := by
            intro h
            rw [h] at hlt
            have htnotK : t ∉ Kset := (hB_iff t).mp htB
            by_cases hvK : v ∈ Kset
            · exact lt_asymm hlt (hf_K_lt_B v hvK t htnotK)
            · simp only [f, htnotK, hvK, ↓reduceDIte] at hlt
              exact absurd (Nat.lt_of_add_lt_add_left hlt) (not_lt.mpr (ht_maxB ⟨v, (hB_iff v).mpr hvK⟩))
          obtain ⟨y, hadj, hylt⟩ := hupB ⟨u, huB⟩ hut
          exact ⟨y.1, hadj, by simp [f, huK, (hB_iff y.1).mp y.2]; exact hylt⟩
    · intro u
      by_cases huK : u ∈ Kset
      · exact transfer_d_aux f (fun x => (ordKs (Sum.inl x)).val)
          (hK_closed d') (fun a b => by simp [f, a.2, b.2])
          (valid_Kd_of_one_aux ordKs (hvalKsd d')) u huK
      · exact transfer_d_aux f fB (hB_closed d')
          (fun a b => by simp [f, (hB_iff a.1).mp a.2, (hB_iff b.1).mp b.2])
          (hvalBd d') u ((hB_iff u).mpr huK)
  · intro v
    by_cases hvs : v = s
    · subst hvs; exact le_rfl
    · refine le_of_lt ((hord s v).mpr ?_)
      by_cases hvK : v ∈ Kset
      · simp only [f, hsK, hvK, ↓reduceDIte]
        exact lt_of_le_of_ne (hs_minKs _)
          (fun h => hvs (congrArg Subtype.val (Sum.inl.inj (ordKs.injective (Fin.ext h)))).symm)
      · exact hf_K_lt_B s hsK v hvK
  · intro v
    by_cases hvt : v = t
    · subst hvt; exact le_rfl
    · refine le_of_lt ((hord v t).mpr ?_)
      have htnotK : t ∉ Kset := (hB_iff t).mp htB
      by_cases hvK : v ∈ Kset
      · exact hf_K_lt_B v hvK t htnotK
      · simp only [f, hvK, htnotK, ↓reduceDIte]
        have hlt : fB ⟨v, (hB_iff v).mpr hvK⟩ < fB ⟨t, htB⟩ :=
          lt_of_le_of_ne (ht_maxB ⟨v, (hB_iff v).mpr hvK⟩)
            (fun h => hvt (congrArg Subtype.val (hfB_inj h)))
        exact Nat.add_lt_add_left hlt M_K

private lemma combine_K_B_K_aux {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : Fin (n + 2) → SimpleGraph V) (C Ks Kt B : Set V) [Fintype Ks] [Fintype Kt]
    (hC_sub_B : ∀ c ∈ C, c ∈ B) (hdisj_st : ∀ x, x ∈ Ks → x ∉ Kt)
    (hB_iff : ∀ x, x ∈ B ↔ x ∉ Ks ∧ x ∉ Kt)
    (hKs_closed : ∀ d : Fin (n + 1), ∀ x ∈ Ks, ∀ y, (G d.succ).Adj x y → y ∈ Ks)
    (hKt_closed : ∀ d : Fin (n + 1), ∀ x ∈ Kt, ∀ y, (G d.succ).Adj x y → y ∈ Kt)
    (hB_closed : ∀ d : Fin (n + 1), ∀ x ∈ B, ∀ y, (G d.succ).Adj x y → y ∈ B)
    (s x₁ w₁ w₂ x₂ t : V)
    (hsK : s ∈ Ks) (hx₁K : x₁ ∈ Ks) (hw₁B : w₁ ∈ B) (hw₂B : w₂ ∈ B) (hx₂K : x₂ ∈ Kt) (htK : t ∈ Kt)
    (hadj_w₁x₁ : (G 0).Adj w₁ x₁) (hadj_w₂x₂ : (G 0).Adj w₂ x₂)
    (M_B : ℕ) (fB : B → ℕ)
    (hfB_inj : Function.Injective fB) (hfB_lt : ∀ x : B, fB x < M_B)
    (hdnB : ∀ x : B, x.1 ≠ w₁ → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB y < fB x)
    (hupB : ∀ x : B, x.1 ≠ w₂ → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB x < fB y)
    (hvalBd : ∀ d : Fin (n + 1), ValidFn ((G d.succ).induce B) fB)
    (ordKs : (Ks ⊕ Unit) ≃ Fin (Fintype.card (Ks ⊕ Unit)))
    (hvalKs0 : ValidOrder (contractOneH0 (G 0) C Ks) ordKs)
    (hconnKs0 : (contractOneH0 (G 0) C Ks).Connected)
    (hvalKsd : ∀ d : Fin (n + 1), ValidOrder (contractOneHd (G d.succ) Ks) ordKs)
    (hs_minKs : ∀ v, ordKs (Sum.inl ⟨s, hsK⟩) ≤ ordKs v)
    (hβ_maxKs : ∀ v, ordKs v ≤ ordKs (Sum.inr ()))
    (ordKt : (Kt ⊕ Unit) ≃ Fin (Fintype.card (Kt ⊕ Unit)))
    (hvalKt0 : ValidOrder (contractOneH0 (G 0) C Kt) ordKt)
    (hconnKt0 : (contractOneH0 (G 0) C Kt).Connected)
    (hvalKtd : ∀ d : Fin (n + 1), ValidOrder (contractOneHd (G d.succ) Kt) ordKt)
    (hα_minKt : ∀ v, ordKt (Sum.inr ()) ≤ ordKt v)
    (ht_maxKt : ∀ v, ordKt v ≤ ordKt (Sum.inl ⟨t, htK⟩)) :
    ∃ ord : V ≃ Fin (Fintype.card V),
      (∀ d : Fin (n + 2), ValidOrder (G d) ord) ∧
      (∀ v : V, ord s ≤ ord v) ∧ (∀ v : V, ord v ≤ ord t) := by
  classical
  let M_K : ℕ := Fintype.card (Ks ⊕ Unit)
  let f : V → ℕ := fun x =>
    if hxKs : x ∈ Ks then (ordKs (Sum.inl ⟨x, hxKs⟩)).val
    else if hxKt : x ∈ Kt then M_K + M_B + (ordKt (Sum.inl ⟨x, hxKt⟩)).val
    else M_K + fB ⟨x, (hB_iff x).mpr ⟨hxKs, hxKt⟩⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_cases hxs : x ∈ Ks <;> by_cases hys : y ∈ Ks
    · simp only [f, hxs, hys, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (Sum.inl.inj (ordKs.injective (Fin.ext hxy)))
    · by_cases hyt : y ∈ Kt <;>
        (simp only [f, hxs, hys, hyt, ↓reduceDIte] at hxy; have := (ordKs (Sum.inl ⟨x, hxs⟩)).isLt; omega)
    · by_cases hxt : x ∈ Kt <;>
        (simp only [f, hxs, hys, hxt, ↓reduceDIte] at hxy; have := (ordKs (Sum.inl ⟨y, hys⟩)).isLt; omega)
    · by_cases hxt : x ∈ Kt <;> by_cases hyt : y ∈ Kt
      · simp only [f, hxs, hys, hxt, hyt, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (Sum.inl.inj (ordKt.injective (Fin.ext (Nat.add_left_cancel hxy))))
      · simp only [f, hxs, hys, hxt, hyt, ↓reduceDIte] at hxy
        have := hfB_lt ⟨y, (hB_iff y).mpr ⟨hys, hyt⟩⟩; omega
      · simp only [f, hxs, hys, hxt, hyt, ↓reduceDIte] at hxy
        have := hfB_lt ⟨x, (hB_iff x).mpr ⟨hxs, hxt⟩⟩; omega
      · simp only [f, hxs, hys, hxt, hyt, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (hfB_inj (Nat.add_left_cancel hxy))
  have hf_Ks_lt_B : ∀ x (hx : x ∈ Ks) y (hy : y ∈ B), f x < f y := by
    intro x hx y hy
    have ⟨hy1, hy2⟩ := (hB_iff y).mp hy
    simp only [f, hx, hy1, hy2, ↓reduceDIte]
    have := (ordKs (Sum.inl ⟨x, hx⟩)).isLt; omega
  have hf_B_lt_Kt : ∀ x (hx : x ∈ B) y (hy : y ∈ Kt), f x < f y := by
    intro x hx y hy
    have ⟨hx1, hx2⟩ := (hB_iff x).mp hx
    have hy1 : y ∉ Ks := fun h => hdisj_st y h hy
    simp only [f, hx1, hx2, hy1, hy, ↓reduceDIte]
    have := hfB_lt ⟨x, hx⟩; omega
  have hf_Ks_lt_Kt : ∀ x (hx : x ∈ Ks) y (hy : y ∈ Kt), f x < f y := by
    intro x hx y hy
    have hy1 : y ∉ Ks := fun h => hdisj_st y h hy
    simp only [f, hx, hy1, hy, ↓reduceDIte]
    have := (ordKs (Sum.inl ⟨x, hx⟩)).isLt; omega
  obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
  refine ⟨ord, fun d => validOrder_of_validFn hord ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun d' => ?_) d
    · intro u
      by_cases huKs : u ∈ Ks
      · have hβ_gt : ordKs (Sum.inl ⟨u, huKs⟩) < ordKs (Sum.inr ()) :=
          lt_of_le_of_ne (hβ_maxKs _) (fun h => by have := ordKs.injective h; simp at this)
        constructor
        · rintro ⟨v, _, hlt⟩
          have hus : u ≠ s := by
            intro h
            rw [h] at hlt
            by_cases hvKs : v ∈ Ks
            · simp only [f, hsK, hvKs, ↓reduceDIte] at hlt
              exact absurd hlt (not_lt.mpr (hs_minKs (Sum.inl ⟨v, hvKs⟩)))
            · by_cases hvKt : v ∈ Kt
              · exact lt_asymm hlt (hf_Ks_lt_Kt s hsK v hvKt)
              · exact lt_asymm hlt (hf_Ks_lt_B s hsK v ((hB_iff v).mpr ⟨hvKs, hvKt⟩))
          have hs_lt_u : ordKs (Sum.inl ⟨s, hsK⟩) < ordKs (Sum.inl ⟨u, huKs⟩) :=
            lt_of_le_of_ne (hs_minKs _) (fun h => hus (congrArg Subtype.val (Sum.inl.inj (ordKs.injective h))).symm)
          obtain ⟨z, hadj, hzlt⟩ := (hvalKs0 (Sum.inl ⟨u, huKs⟩)).1 ⟨Sum.inl ⟨s, hsK⟩, hconnKs0 _ _, hs_lt_u⟩
          cases z with
          | inl zK =>
            exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, by simp [f, huKs, zK.2]; exact hzlt⟩
          | inr _ => exact absurd (lt_of_lt_of_le hzlt (hβ_maxKs _)) (lt_irrefl _)
        · intro _
          obtain ⟨z, hadj, hzlt⟩ := (hvalKs0 (Sum.inl ⟨u, huKs⟩)).2 ⟨Sum.inr (), hconnKs0 _ _, hβ_gt⟩
          cases z with
          | inl zK =>
            exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, by simp [f, huKs, zK.2]; exact hzlt⟩
          | inr _ =>
            obtain ⟨c, hcC, hadj_uc⟩ := (contractOneH0_adj _ _).mp hadj
            exact ⟨c, hadj_uc, hf_Ks_lt_B u huKs c (hC_sub_B c hcC)⟩
      · by_cases huKt : u ∈ Kt
        · have hα_lt : ordKt (Sum.inr ()) < ordKt (Sum.inl ⟨u, huKt⟩) :=
            lt_of_le_of_ne (hα_minKt _) (fun h => by have := ordKt.injective h; simp at this)
          constructor
          · intro _
            obtain ⟨z, hadj, hzlt⟩ := (hvalKt0 (Sum.inl ⟨u, huKt⟩)).1 ⟨Sum.inr (), hconnKt0 _ _, hα_lt⟩
            cases z with
            | inl zK =>
              have hz1 : zK.1 ∉ Ks := fun h => hdisj_st zK.1 h zK.2
              exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, by simp [f, huKs, huKt, hz1, zK.2]; exact hzlt⟩
            | inr _ =>
              obtain ⟨c, hcC, hadj_uc⟩ := (contractOneH0_adj _ _).mp hadj
              exact ⟨c, hadj_uc, hf_B_lt_Kt c (hC_sub_B c hcC) u huKt⟩
          · rintro ⟨v, _, hlt⟩
            have hut : u ≠ t := by
              intro h
              rw [h] at hlt
              by_cases hvKt : v ∈ Kt
              · have hv1 : v ∉ Ks := fun h => hdisj_st v h hvKt
                have ht1 : t ∉ Ks := fun h => hdisj_st t h htK
                simp only [f, ht1, htK, hv1, hvKt, ↓reduceDIte] at hlt
                exact absurd (Nat.lt_of_add_lt_add_left hlt) (not_lt.mpr (ht_maxKt (Sum.inl ⟨v, hvKt⟩)))
              · by_cases hvKs : v ∈ Ks
                · exact lt_asymm hlt (hf_Ks_lt_Kt v hvKs t htK)
                · exact lt_asymm hlt (hf_B_lt_Kt v ((hB_iff v).mpr ⟨hvKs, hvKt⟩) t htK)
            have hu_lt_t : ordKt (Sum.inl ⟨u, huKt⟩) < ordKt (Sum.inl ⟨t, htK⟩) :=
              lt_of_le_of_ne (ht_maxKt _) (fun h => hut (congrArg Subtype.val (Sum.inl.inj (ordKt.injective h))))
            obtain ⟨z, hadj, hzlt⟩ := (hvalKt0 (Sum.inl ⟨u, huKt⟩)).2 ⟨Sum.inl ⟨t, htK⟩, hconnKt0 _ _, hu_lt_t⟩
            cases z with
            | inl zK =>
              have hz1 : zK.1 ∉ Ks := fun h => hdisj_st zK.1 h zK.2
              exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, by simp [f, huKs, huKt, hz1, zK.2]; exact hzlt⟩
            | inr _ => exact absurd (lt_of_le_of_lt (hα_minKt _) hzlt) (lt_irrefl _)
        · have huB : u ∈ B := (hB_iff u).mpr ⟨huKs, huKt⟩
          constructor
          · intro _
            by_cases huw : u = w₁
            · rw [huw]
              exact ⟨x₁, hadj_w₁x₁, hf_Ks_lt_B x₁ hx₁K w₁ hw₁B⟩
            · obtain ⟨y, hadj, hylt⟩ := hdnB ⟨u, huB⟩ huw
              have ⟨hy1, hy2⟩ := (hB_iff y.1).mp y.2
              exact ⟨y.1, hadj, by simp [f, huKs, huKt, hy1, hy2]; exact hylt⟩
          · intro _
            by_cases huw : u = w₂
            · rw [huw]
              exact ⟨x₂, hadj_w₂x₂, hf_B_lt_Kt w₂ hw₂B x₂ hx₂K⟩
            · obtain ⟨y, hadj, hylt⟩ := hupB ⟨u, huB⟩ huw
              have ⟨hy1, hy2⟩ := (hB_iff y.1).mp y.2
              exact ⟨y.1, hadj, by simp [f, huKs, huKt, hy1, hy2]; exact hylt⟩
    · intro u
      by_cases huKs : u ∈ Ks
      · exact transfer_d_aux f (fun x => (ordKs (Sum.inl x)).val)
          (hKs_closed d') (fun a b => by simp [f, a.2, b.2])
          (valid_Kd_of_one_aux ordKs (hvalKsd d')) u huKs
      · by_cases huKt : u ∈ Kt
        · exact transfer_d_aux f (fun x => (ordKt (Sum.inl x)).val)
            (hKt_closed d') (fun a b => by
              have ha1 : a.1 ∉ Ks := fun h => hdisj_st a.1 h a.2
              have hb1 : b.1 ∉ Ks := fun h => hdisj_st b.1 h b.2
              simp [f, ha1, hb1, a.2, b.2])
            (valid_Kd_of_one_aux ordKt (hvalKtd d')) u huKt
        · exact transfer_d_aux f fB (hB_closed d') (fun a b => by
            have ⟨ha1, ha2⟩ := (hB_iff a.1).mp a.2
            have ⟨hb1, hb2⟩ := (hB_iff b.1).mp b.2
            simp [f, ha1, ha2, hb1, hb2])
            (hvalBd d') u ((hB_iff u).mpr ⟨huKs, huKt⟩)
  · intro v
    by_cases hvs : v = s
    · subst hvs; exact le_rfl
    · refine le_of_lt ((hord s v).mpr ?_)
      by_cases hvKs : v ∈ Ks
      · simp only [f, hsK, hvKs, ↓reduceDIte]
        exact lt_of_le_of_ne (hs_minKs _)
          (fun h => hvs (congrArg Subtype.val (Sum.inl.inj (ordKs.injective (Fin.ext h)))).symm)
      · by_cases hvKt : v ∈ Kt
        · exact hf_Ks_lt_Kt s hsK v hvKt
        · exact hf_Ks_lt_B s hsK v ((hB_iff v).mpr ⟨hvKs, hvKt⟩)
  · intro v
    by_cases hvt : v = t
    · subst hvt; exact le_rfl
    · refine le_of_lt ((hord v t).mpr ?_)
      by_cases hvKt : v ∈ Kt
      · have hv1 : v ∉ Ks := fun h => hdisj_st v h hvKt
        have ht1 : t ∉ Ks := fun h => hdisj_st t h htK
        simp only [f, hv1, hvKt, ht1, htK, ↓reduceDIte]
        have hlt : ordKt (Sum.inl ⟨v, hvKt⟩) < ordKt (Sum.inl ⟨t, htK⟩) :=
          lt_of_le_of_ne (ht_maxKt _) (fun h => hvt (congrArg Subtype.val (Sum.inl.inj (ordKt.injective h))))
        exact Nat.add_lt_add_left hlt (M_K + M_B)
      · by_cases hvKs : v ∈ Ks
        · exact hf_Ks_lt_Kt v hvKs t htK
        · exact hf_B_lt_Kt v ((hB_iff v).mpr ⟨hvKs, hvKt⟩) t htK

private lemma substitute_B_in_K_aux {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : Fin (n + 2) → SimpleGraph V) (C Ks B : Set V) [Fintype Ks]
    (hC_sub_B : ∀ c ∈ C, c ∈ B) (hB_iff : ∀ x, x ∈ B ↔ x ∉ Ks)
    (hKs_closed : ∀ d : Fin (n + 1), ∀ x ∈ Ks, ∀ y, (G d.succ).Adj x y → y ∈ Ks)
    (hB_closed : ∀ d : Fin (n + 1), ∀ x ∈ B, ∀ y, (G d.succ).Adj x y → y ∈ B)
    (s t : V) (hsK : s ∈ Ks) (htK : t ∈ Ks)
    (ordK : (Ks ⊕ Unit) ≃ Fin (Fintype.card (Ks ⊕ Unit)))
    (hvalK0 : ValidOrder (contractOneH0 (G 0) C Ks) ordK)
    (hconnK0 : (contractOneH0 (G 0) C Ks).Connected)
    (hvalKd : ∀ d : Fin (n + 1), ValidOrder (contractOneHd (G d.succ) Ks) ordK)
    (hs_minK : ∀ v, ordK (Sum.inl ⟨s, hsK⟩) ≤ ordK v)
    (ht_maxK : ∀ v, ordK v ≤ ordK (Sum.inl ⟨t, htK⟩))
    (w₁ w₂ : C) (y₁ y₂ : Ks)
    (hadj_w₁y₁ : (G 0).Adj w₁.1 y₁.1) (hy₁_lt : ordK (Sum.inl y₁) < ordK (Sum.inr ()))
    (hadj_w₂y₂ : (G 0).Adj w₂.1 y₂.1) (hy₂_gt : ordK (Sum.inr ()) < ordK (Sum.inl y₂))
    (M_B : ℕ) (fB : B → ℕ)
    (hfB_inj : Function.Injective fB) (hfB_lt : ∀ x : B, fB x < M_B)
    (hdnB : ∀ x : B, x.1 ≠ w₁.1 → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB y < fB x)
    (hupB : ∀ x : B, x.1 ≠ w₂.1 → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB x < fB y)
    (hvalBd : ∀ d : Fin (n + 1), ValidFn ((G d.succ).induce B) fB) :
    ∃ ord : V ≃ Fin (Fintype.card V),
      (∀ d : Fin (n + 2), ValidOrder (G d) ord) ∧
      (∀ v : V, ord s ≤ ord v) ∧ (∀ v : V, ord v ≤ ord t) := by
  classical
  have hvC_gt_s : ordK (Sum.inl ⟨s, hsK⟩) < ordK (Sum.inr ()) :=
    lt_of_le_of_ne (hs_minK _) (fun h => by have := ordK.injective h; simp at this)
  have hvC_lt_t : ordK (Sum.inr ()) < ordK (Sum.inl ⟨t, htK⟩) :=
    lt_of_le_of_ne (ht_maxK _) (fun h => by have := ordK.injective h; simp at this)
  let M : ℕ := M_B + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let f : V → ℕ := fun x =>
    if hxK : x ∈ Ks then (ordK (Sum.inl ⟨x, hxK⟩)).val * M + 0
    else (ordK (Sum.inr ())).val * M + (fB ⟨x, (hB_iff x).mpr hxK⟩ + 1)
  have hfB_lt_M : ∀ x : B, fB x + 1 < M := fun x => Nat.succ_lt_succ (hfB_lt x)
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ Ks <;> by_cases hy : y ∈ Ks
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have ⟨ha, _⟩ := pair_inj hM_pos hM_pos hxy
      exact congrArg Subtype.val (Sum.inl.inj (ordK.injective (Fin.ext ha)))
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have ⟨_, hb⟩ := pair_inj hM_pos (hfB_lt_M _) hxy; omega
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have ⟨_, hb⟩ := pair_inj (hfB_lt_M _) hM_pos hxy; omega
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have ⟨_, hb⟩ := pair_inj (hfB_lt_M _) (hfB_lt_M _) hxy
      exact congrArg Subtype.val (hfB_inj (Nat.succ.inj hb))
  have hf_K_lt_B : ∀ (x : Ks) (y : B), ordK (Sum.inl x) < ordK (Sum.inr ()) → f x.1 < f y.1 := by
    intro x y hlt
    simp only [f, x.2, (hB_iff y.1).mp y.2, ↓reduceDIte]
    rw [pair_lt_iff hM_pos (hfB_lt_M _)]
    exact Or.inl hlt
  have hf_B_lt_K : ∀ (y : B) (x : Ks), ordK (Sum.inr ()) < ordK (Sum.inl x) → f y.1 < f x.1 := by
    intro y x hlt
    simp only [f, x.2, (hB_iff y.1).mp y.2, ↓reduceDIte]
    rw [pair_lt_iff (hfB_lt_M _) hM_pos]
    exact Or.inl hlt
  have hf_KK : ∀ (x y : Ks), f x.1 < f y.1 ↔ ordK (Sum.inl x) < ordK (Sum.inl y) := by
    intro x y
    simp only [f, x.2, y.2, ↓reduceDIte]
    rw [pair_lt_iff hM_pos hM_pos]
    simp
  have hf_BB : ∀ (x y : B), f x.1 < f y.1 ↔ fB x < fB y := by
    intro x y
    simp only [f, (hB_iff x.1).mp x.2, (hB_iff y.1).mp y.2, ↓reduceDIte]
    rw [pair_lt_iff (hfB_lt_M _) (hfB_lt_M _)]
    simp
  obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
  refine ⟨ord, fun d => validOrder_of_validFn hord ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun d' => ?_) d
    · intro u
      by_cases huK : u ∈ Ks
      · constructor
        · rintro ⟨v, _, hlt⟩
          have hus : u ≠ s := by
            intro h
            rw [h] at hlt
            by_cases hvK : v ∈ Ks
            · exact absurd ((hf_KK ⟨v, hvK⟩ ⟨s, hsK⟩).mp hlt) (not_lt.mpr (hs_minK _))
            · exact lt_asymm hlt (hf_K_lt_B ⟨s, hsK⟩ ⟨v, (hB_iff v).mpr hvK⟩ hvC_gt_s)
          have hs_lt : ordK (Sum.inl ⟨s, hsK⟩) < ordK (Sum.inl ⟨u, huK⟩) :=
            lt_of_le_of_ne (hs_minK _) (fun h => hus (congrArg Subtype.val (Sum.inl.inj (ordK.injective h))).symm)
          obtain ⟨z, hadj, hzlt⟩ := (hvalK0 (Sum.inl ⟨u, huK⟩)).1 ⟨Sum.inl ⟨s, hsK⟩, hconnK0 _ _, hs_lt⟩
          cases z with
          | inl zK =>
            exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, (hf_KK zK ⟨u, huK⟩).mpr hzlt⟩
          | inr _ =>
            obtain ⟨c, hcC, hadj_uc⟩ := (contractOneH0_adj _ _).mp hadj
            exact ⟨c, hadj_uc, hf_B_lt_K ⟨c, hC_sub_B c hcC⟩ ⟨u, huK⟩ hzlt⟩
        · rintro ⟨v, _, hlt⟩
          have hut : u ≠ t := by
            intro h
            rw [h] at hlt
            by_cases hvK : v ∈ Ks
            · exact absurd ((hf_KK ⟨t, htK⟩ ⟨v, hvK⟩).mp hlt) (not_lt.mpr (ht_maxK _))
            · exact lt_asymm hlt (hf_B_lt_K ⟨v, (hB_iff v).mpr hvK⟩ ⟨t, htK⟩ hvC_lt_t)
          have hu_lt : ordK (Sum.inl ⟨u, huK⟩) < ordK (Sum.inl ⟨t, htK⟩) :=
            lt_of_le_of_ne (ht_maxK _) (fun h => hut (congrArg Subtype.val (Sum.inl.inj (ordK.injective h))))
          obtain ⟨z, hadj, hzlt⟩ := (hvalK0 (Sum.inl ⟨u, huK⟩)).2 ⟨Sum.inl ⟨t, htK⟩, hconnK0 _ _, hu_lt⟩
          cases z with
          | inl zK =>
            exact ⟨zK.1, (contractOneH0_adj _ _).mp hadj, (hf_KK ⟨u, huK⟩ zK).mpr hzlt⟩
          | inr _ =>
            obtain ⟨c, hcC, hadj_uc⟩ := (contractOneH0_adj _ _).mp hadj
            exact ⟨c, hadj_uc, hf_K_lt_B ⟨u, huK⟩ ⟨c, hC_sub_B c hcC⟩ hzlt⟩
      · have huB : u ∈ B := (hB_iff u).mpr huK
        constructor
        · intro _
          by_cases huw : u = w₁.1
          · subst huw
            exact ⟨y₁.1, hadj_w₁y₁, hf_K_lt_B y₁ ⟨w₁.1, hC_sub_B w₁.1 w₁.2⟩ hy₁_lt⟩
          · obtain ⟨y, hadj, hylt⟩ := hdnB ⟨u, huB⟩ huw
            exact ⟨y.1, hadj, (hf_BB y ⟨u, huB⟩).mpr hylt⟩
        · intro _
          by_cases huw : u = w₂.1
          · subst huw
            exact ⟨y₂.1, hadj_w₂y₂, hf_B_lt_K ⟨w₂.1, hC_sub_B w₂.1 w₂.2⟩ y₂ hy₂_gt⟩
          · obtain ⟨y, hadj, hylt⟩ := hupB ⟨u, huB⟩ huw
            exact ⟨y.1, hadj, (hf_BB ⟨u, huB⟩ y).mpr hylt⟩
    · intro u
      by_cases huK : u ∈ Ks
      · exact transfer_d_aux f (fun x => (ordK (Sum.inl x)).val)
          (hKs_closed d') (fun a b => hf_KK a b)
          (valid_Kd_of_one_aux ordK (hvalKd d')) u huK
      · exact transfer_d_aux f fB (hB_closed d') (fun a b => hf_BB a b)
          (hvalBd d') u ((hB_iff u).mpr huK)
  · intro v
    by_cases hvs : v = s
    · subst hvs; exact le_rfl
    · refine le_of_lt ((hord s v).mpr ?_)
      by_cases hvK : v ∈ Ks
      · exact (hf_KK ⟨s, hsK⟩ ⟨v, hvK⟩).mpr (lt_of_le_of_ne (hs_minK _)
          (fun h => hvs (congrArg Subtype.val (Sum.inl.inj (ordK.injective h))).symm))
      · exact hf_K_lt_B ⟨s, hsK⟩ ⟨v, (hB_iff v).mpr hvK⟩ hvC_gt_s
  · intro v
    by_cases hvt : v = t
    · subst hvt; exact le_rfl
    · refine le_of_lt ((hord v t).mpr ?_)
      by_cases hvK : v ∈ Ks
      · exact (hf_KK ⟨v, hvK⟩ ⟨t, htK⟩).mpr (lt_of_le_of_ne (ht_maxK _)
          (fun h => hvt (congrArg Subtype.val (Sum.inl.inj (ordK.injective h)))))
      · exact hf_B_lt_K ⟨v, (hB_iff v).mpr hvK⟩ ⟨t, htK⟩ hvC_lt_t

/- Main inductive theorem: connected `G 0` with prescribed `s ≠ t` -/

private lemma chain_st_order_connected :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Fin (n + 1) → SimpleGraph V),
      (∀ i j : Fin (n + 1), i ≤ j → G j ≤ G i) →
      (∀ d : Fin (n + 1), CutVertexFree (G d)) →
      (G 0).Connected →
      ∀ (s t : V), s ≠ t →
        ∃ ord : V ≃ Fin (Fintype.card V),
          (∀ d : Fin (n + 1), ValidOrder (G d) ord) ∧
          (∀ v : V, ord s ≤ ord v) ∧ (∀ v : V, ord v ≤ ord t) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ hcf hconn s t hst
    obtain ⟨ord, hval, hs, ht⟩ := single_st_order (Fintype.card V) V rfl (G 0) hconn (hcf 0) s t hst
    exact ⟨ord, fun d => by fin_cases d; exact hval, hs, ht⟩
  | succ n ih_n =>
    have hmain : ∀ m : ℕ, ∀ e : ℕ,
        ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = m →
        ∀ (G : Fin (n + 2) → SimpleGraph V),
          edgeCount (G 1) = e →
          (∀ i j : Fin (n + 2), i ≤ j → G j ≤ G i) →
          (∀ d : Fin (n + 2), CutVertexFree (G d)) →
          (G 0).Connected →
          ∀ (s t : V), s ≠ t →
            ∃ ord : V ≃ Fin (Fintype.card V),
              (∀ d : Fin (n + 2), ValidOrder (G d) ord) ∧
              (∀ v : V, ord s ≤ ord v) ∧ (∀ v : V, ord v ≤ ord t) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih_m =>
        intro e
        induction e using Nat.strong_induction_on with
        | h e ih_e =>
          intro V _ _ hcardV G hedgeG hmono hcf hconn0 s t hst
          classical
          -- Case 0a: `G 1` has no edges -> reduce to `single_st_order (G 0)`
          by_cases hno_edge : ∀ u v : V, ¬ (G 1).Adj u v
          · obtain ⟨ord, hval0, hs, ht⟩ :=
              single_st_order (Fintype.card V) V rfl (G 0) hconn0 (hcf 0) s t hst
            refine ⟨ord, fun d => ?_, hs, ht⟩
            refine Fin.cases hval0 (fun d' => ?_) d
            intro u
            have hno_d : ∀ x y : V, ¬ (G d'.succ).Adj x y := fun x y hadj =>
              hno_edge x y (hmono 1 d'.succ (Nat.succ_le_succ (Nat.zero_le _)) hadj)
            have hreach_eq : ∀ x y : V, (G d'.succ).Reachable x y → x = y := by
              intro x y ⟨p⟩
              cases p with
              | nil => rfl
              | @cons _ _ _ hadj _ => exact absurd hadj (hno_d _ _)
            constructor
            · rintro ⟨v, hrv, hlt⟩; rw [hreach_eq u v hrv] at hlt; exact absurd hlt (lt_irrefl _)
            · rintro ⟨v, hrv, hlt⟩; rw [hreach_eq u v hrv] at hlt; exact absurd hlt (lt_irrefl _)
          -- Case 0b: `G 1` is connected on all of `V` -> drop `G 0` and apply `ih_n`
          by_cases hconn1 : (G 1).Connected
          · let G' : Fin (n + 1) → SimpleGraph V := fun i => G i.succ
            have hmono' : ∀ i j : Fin (n + 1), i ≤ j → G' j ≤ G' i :=
              fun i j hij => hmono i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)
            have hcf' : ∀ d : Fin (n + 1), CutVertexFree (G' d) := fun d => hcf d.succ
            obtain ⟨ord, hval', hs, ht⟩ := ih_n V G' hmono' hcf' hconn1 s t hst
            refine ⟨ord, fun d => ?_, hs, ht⟩
            refine Fin.cases ?_ (fun d' => hval' d') d
            exact validOrder_le_of_same_comp (hmono 0 1 (Fin.zero_le _)) hconn1 (hval' 0)
          -- Case 1: `G 1` has a nontrivial proper connected component `C` (`2 ≤ |C| < |V|`)
          push Not at hno_edge
          obtain ⟨u₀, v₀, hadj₀⟩ := hno_edge
          let C : Set V := {x : V | (G 1).Reachable u₀ x}
          have hu₀C : u₀ ∈ C := Reachable.refl _
          have hv₀C : v₀ ∈ C := hadj₀.reachable
          have hu₀_ne_v₀ : u₀ ≠ v₀ := (G 1).ne_of_adj hadj₀
          have hC_closed : ∀ d : Fin (n + 1), ∀ x ∈ C, ∀ y : V, (G d.succ).Adj x y → y ∈ C := by
            intro d x hx y hadj
            exact hx.trans (hmono 1 d.succ (Nat.succ_le_succ (Nat.zero_le _)) hadj).reachable
          have hC_conn1 : ((G 1).induce C).Connected := by
            have hne : Nonempty C := ⟨⟨u₀, hu₀C⟩⟩
            refine ⟨fun a b => ?_⟩
            rcases a.2.symm.trans b.2 with ⟨p⟩
            exact walk_lift_induce p (fun z hz => a.2.trans ⟨p.takeUntil z hz⟩) a.2 b.2
          have hC_card_ge2 : 2 ≤ Fintype.card C := by
            have h2 : ({⟨u₀, hu₀C⟩, ⟨v₀, hv₀C⟩} : Finset C).card = 2 :=
              Finset.card_pair (fun h => hu₀_ne_v₀ (congrArg Subtype.val h))
            have hle := Finset.card_le_univ ({⟨u₀, hu₀C⟩, ⟨v₀, hv₀C⟩} : Finset C)
            omega
          let Rem := {x : V // x ∉ C}
          let G0rem : SimpleGraph Rem := (G 0).induce {x : V | x ∉ C}
          let K (κ : G0rem.ConnectedComponent) : Set V :=
            {x : V | ∃ hx : x ∉ C, G0rem.connectedComponentMk ⟨x, hx⟩ = κ}
          let A (κ : G0rem.ConnectedComponent) : Set V :=
            {c : V | c ∈ C ∧ ∃ x ∈ K κ, (G 0).Adj c x}
          have hK_disj_C : ∀ κ x, x ∈ K κ → x ∉ C := fun κ x ⟨hx, _⟩ => hx
          have hK_nonempty : ∀ κ : G0rem.ConnectedComponent, (K κ).Nonempty := by
            intro κ; obtain ⟨⟨x, hx⟩, rfl⟩ := κ.exists_rep; exact ⟨x, hx, rfl⟩
          have hK_no_edge_out : ∀ κ x, x ∈ K κ → ∀ y, y ∉ C → y ∉ K κ → ¬ (G 0).Adj x y := by
            intro κ x ⟨hx, hκx⟩ y hyC hyK hadj
            have hadj_rem : G0rem.Adj ⟨x, hx⟩ ⟨y, hyC⟩ := hadj
            exact hyK ⟨hyC, (ConnectedComponent.eq.mpr hadj_rem.symm.reachable).trans hκx⟩
          have hK_closed_d : ∀ (d : Fin (n + 1)) κ x, x ∈ K κ → ∀ y, (G d.succ).Adj x y → y ∈ K κ := by
            intro d κ x hxK y hadj
            have hyC : y ∉ C := fun hyC => hK_disj_C κ x hxK (hC_closed d y hyC x hadj.symm)
            have hadj0 : (G 0).Adj x y := hmono 0 d.succ (Fin.zero_le _) hadj
            by_contra hyK; exact hK_no_edge_out κ x hxK y hyC hyK hadj0
          have hK_int_conn0 : ∀ κ, ((G 0).induce (K κ)).Connected := by
            intro κ
            obtain ⟨x₀, hx₀⟩ := hK_nonempty κ
            have hne : Nonempty (K κ) := ⟨⟨x₀, hx₀⟩⟩
            refine ⟨fun x y => ?_⟩
            rcases ConnectedComponent.eq.mp (x.2.2.trans y.2.2.symm) with ⟨pw⟩
            have hlift : ∀ (a b : Rem) (q : G0rem.Walk a b) (ha : a.1 ∈ K κ) (hb : b.1 ∈ K κ),
                ((G 0).induce (K κ)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
              intro a b q
              induction q with
              | nil => intro _ _; exact Reachable.refl _
              | @cons x₁ x₂ x₃ h12 _ ih =>
                intro hx₁ hx₃
                have hx₂ : x₂.1 ∈ K κ :=
                  ⟨x₂.2, (ConnectedComponent.eq.mpr h12.symm.reachable).trans hx₁.2⟩
                have hstep : ((G 0).induce (K κ)).Adj ⟨x₁.1, hx₁⟩ ⟨x₂.1, hx₂⟩ := h12
                exact hstep.reachable.trans (ih hx₂ hx₃)
            exact hlift ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ pw x.2 y.2
          have hA_two : ∀ κ : G0rem.ConnectedComponent, ∀ c₀ : V, ∃ c ∈ A κ, c ≠ c₀ := by
            intro κ c₀
            obtain ⟨x₀, hx₀⟩ := hK_nonempty κ
            have hc₁_ex : ∃ c₁ : V, c₁ ∈ C ∧ c₁ ≠ c₀ := by
              by_cases h0 : u₀ = c₀
              · exact ⟨v₀, hv₀C, fun h => hu₀_ne_v₀ (h0.trans h.symm)⟩
              · exact ⟨u₀, hu₀C, h0⟩
            obtain ⟨c₁, hc₁C, hc₁_ne⟩ := hc₁_ex
            by_cases hc₀_in_K : c₀ ∈ K κ
            · rcases hconn0 x₀ c₁ with ⟨p⟩
              obtain ⟨a, ha, b, hb, hab, _⟩ :=
                walk_first_exit (S := K κ) p hx₀ (fun h => hK_disj_C κ c₁ h hc₁C)
              have hbC : b ∈ C := by
                by_contra hbnotC; exact hK_no_edge_out κ a ha b hbnotC hb hab
              exact ⟨b, ⟨hbC, a, ha, hab.symm⟩, fun h => hK_disj_C κ b (h ▸ hc₀_in_K) hbC⟩
            · have hx₀_ne : x₀ ≠ c₀ := fun h => hc₀_in_K (h ▸ hx₀)
              rcases hcf 0 c₀ x₀ c₁ (hconn0 _ _) (hconn0 _ _) hx₀_ne hc₁_ne with ⟨p⟩
              obtain ⟨a, ha, b, hb, hab, _⟩ :=
                walk_first_exit (S := {z : {y : V | y ≠ c₀} | z.1 ∈ K κ}) p hx₀
                  (fun h => hK_disj_C κ c₁ h hc₁C)
              have hbC : b.1 ∈ C := by
                by_contra hbnotC; exact hK_no_edge_out κ a.1 ha b.1 hbnotC hb hab
              exact ⟨b.1, ⟨hbC, a.1, ha, hab.symm⟩, b.2⟩
          -- Helper 1: Order `C` via `ih_n`
          have order_C : ∀ (sC tC : C), sC ≠ tC →
              ∃ ordC : C ≃ Fin (Fintype.card C),
                (∀ d : Fin (n + 1), ValidOrder ((G d.succ).induce C) ordC) ∧
                ValidOrder ((G 0).induce C) ordC ∧
                (∀ v : C, ordC sC ≤ ordC v) ∧ (∀ v : C, ordC v ≤ ordC tC) := by
            intro sC tC hstC
            let GC : Fin (n + 1) → SimpleGraph C := fun d => (G d.succ).induce C
            have hmonoC : ∀ i j : Fin (n + 1), i ≤ j → GC j ≤ GC i :=
              fun i j hij a b hab => hmono i.succ j.succ (Fin.succ_le_succ_iff.mpr hij) hab
            have hcfC : ∀ d : Fin (n + 1), CutVertexFree (GC d) :=
              fun d => cutVertexFree_induce_union_comp (hcf d.succ) (hC_closed d)
            obtain ⟨ordC, hvalC, hsC, htC⟩ := ih_n C GC hmonoC hcfC hC_conn1 sC tC hstC
            have hvalC0 : ValidOrder ((G 0).induce C) ordC :=
              validOrder_le_of_same_comp
                (fun (a b : C) (hab : ((G 1).induce C).Adj a b) => hmono 0 1 (Fin.zero_le _) hab)
                hC_conn1 (hvalC 0)
            exact ⟨ordC, hvalC, hvalC0, hsC, htC⟩
          -- Helper 2: 1-vertex contraction `K κ ⊕ Unit` via `ih_m`
          have order_K_one : ∀ (κ : G0rem.ConnectedComponent) (s' t' : K κ ⊕ Unit), s' ≠ t' →
              ∃ ordK : (K κ ⊕ Unit) ≃ Fin (Fintype.card (K κ ⊕ Unit)),
                ValidOrder (contractOneH0 (G 0) C (K κ)) ordK ∧
                (contractOneH0 (G 0) C (K κ)).Connected ∧
                (∀ d : Fin (n + 1), ValidOrder (contractOneHd (G d.succ) (K κ)) ordK) ∧
                (∀ v, ordK s' ≤ ordK v) ∧ (∀ v, ordK v ≤ ordK t') := by
            intro κ s' t' hst'
            obtain ⟨c, ⟨hcC, x₀, hx₀, hadj_cx⟩, _⟩ := hA_two κ u₀
            obtain ⟨hmonoH, hH0_conn, hcfH, hcardH⟩ :=
              contractOne_setup G hmono hcf hconn0 C u₀ hu₀C hC_card_ge2 (K κ)
                (hK_disj_C κ) (hK_int_conn0 κ) (hK_no_edge_out κ) (fun d => hK_closed_d d κ)
                ⟨c, hcC, x₀, hx₀, hadj_cx⟩
            let H : Fin (n + 2) → SimpleGraph (K κ ⊕ Unit) :=
              Fin.cases (contractOneH0 (G 0) C (K κ)) (fun d => contractOneHd (G d.succ) (K κ))
            obtain ⟨ordK, hvalK, hsK, htK⟩ :=
              ih_m (Fintype.card (K κ ⊕ Unit)) (hcardV ▸ hcardH) (edgeCount (H 1)) (K κ ⊕ Unit) rfl
                H rfl hmonoH hcfH hH0_conn s' t' hst'
            exact ⟨ordK, hvalK 0, hH0_conn, fun d => hvalK d.succ, hsK, htK⟩
          -- Helper 3: 2-vertex contraction `K κ ⊕ Bool` via `ih_m` or `ih_e`
          have order_K_two : ∀ (κ : G0rem.ConnectedComponent) (p : V), p ∈ A κ →
              ∃ ordK : (K κ ⊕ Bool) ≃ Fin (Fintype.card (K κ ⊕ Bool)),
                ValidOrder (contractTwoH0 (G 0) C (K κ) p) ordK ∧
                (contractTwoH0 (G 0) C (K κ) p).Connected ∧
                (∀ d : Fin (n + 1), ValidOrder (contractTwoHd (G d.succ) (K κ)) ordK) ∧
                (∀ v, ordK (Sum.inr false) ≤ ordK v) ∧ (∀ v, ordK v ≤ ordK (Sum.inr true)) := by
            intro κ p ⟨hpC, xp, hxpK, hadj_px⟩
            obtain ⟨q, ⟨hqC, xq, hxqK, hadj_qx⟩, hqp⟩ := hA_two κ p
            obtain ⟨hmonoH, hH0_conn, hcfH, hcardH_le, hedgeH_lt⟩ :=
              contractTwo_setup G hmono hcf hconn0 C u₀ v₀ hu₀C hadj₀ hC_card_ge2 (K κ)
                (hK_disj_C κ) (hK_int_conn0 κ) (hK_no_edge_out κ) (fun d => hK_closed_d d κ)
                p hpC xp hxpK hadj_px q hqC hqp xq hxqK hadj_qx
            let H : Fin (n + 2) → SimpleGraph (K κ ⊕ Bool) :=
              Fin.cases (contractTwoH0 (G 0) C (K κ) p) (fun d => contractTwoHd (G d.succ) (K κ))
            by_cases hcardH_lt : Fintype.card (K κ ⊕ Bool) < m
            · obtain ⟨ordK, hvalK, hsK, htK⟩ :=
                ih_m (Fintype.card (K κ ⊕ Bool)) hcardH_lt (edgeCount (H 1)) (K κ ⊕ Bool) rfl H rfl
                  hmonoH hcfH hH0_conn (Sum.inr false) (Sum.inr true) (by simp)
              exact ⟨ordK, hvalK 0, hH0_conn, fun d => hvalK d.succ, hsK, htK⟩
            · have hcardH_eq : Fintype.card (K κ ⊕ Bool) = m := by omega
              obtain ⟨ordK, hvalK, hsK, htK⟩ :=
                ih_e (edgeCount (H 1)) (hedgeG ▸ hedgeH_lt) (K κ ⊕ Bool) hcardH_eq H rfl
                  hmonoH hcfH hH0_conn (Sum.inr false) (Sum.inr true) (by simp)
              exact ⟨ordK, hvalK 0, hH0_conn, fun d => hvalK d.succ, hsK, htK⟩
          -- Helper 4: Splice any `S_comp` into `C`
          have splice_into_C : ∀ (sC tC : C), sC ≠ tC →
              ∀ (S_comp : Set G0rem.ConnectedComponent),
              let B : Set V := {x : V | x ∈ C ∨ ∃ κ ∈ S_comp, x ∈ K κ}
              ∃ (M_B : ℕ) (fB : B → ℕ),
                Function.Injective fB ∧
                (∀ x : B, fB x < M_B) ∧
                (∀ x : B, fB ⟨sC.1, Or.inl sC.2⟩ ≤ fB x) ∧
                (∀ x : B, fB x ≤ fB ⟨tC.1, Or.inl tC.2⟩) ∧
                (∀ x : B, x.1 ≠ sC.1 → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB y < fB x) ∧
                (∀ x : B, x.1 ≠ tC.1 → ∃ y : B, (G 0).Adj x.1 y.1 ∧ fB x < fB y) ∧
                (∀ d : Fin (n + 1), ValidFn ((G d.succ).induce B) fB) := by
            intro sC tC hsC_ne S_comp
            obtain ⟨ordC, hvalC, hvalC0, hs_minC, ht_maxC⟩ := order_C sC tC hsC_ne
            have hp_att_ex : ∀ κ : G0rem.ConnectedComponent,
                ∃ p : C, p.1 ∈ A κ ∧ ∀ c : C, c.1 ∈ A κ → ordC p ≤ ordC c := by
              intro κ
              let Afin : Finset C := Finset.univ.filter fun c : C => c.1 ∈ A κ
              have hAne : Afin.Nonempty := by
                obtain ⟨c, hcA, _⟩ := hA_two κ u₀
                exact ⟨⟨c, hcA.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA⟩⟩
              obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image Afin ordC hAne
              exact ⟨p, (Finset.mem_filter.mp hp_mem).2,
                fun c hcA => hp_min c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA⟩)⟩
            choose p_att hp_att_mem hp_att_min using hp_att_ex
            choose ordK hvalK0 hconnK0 hvalKd hα_min hβ_max using fun κ =>
              order_K_two κ (p_att κ).1 (hp_att_mem κ)
            exact splice_into_C_aux G hmono C hC_closed hC_conn1 G0rem K (fun _ _ => Iff.rfl)
              hK_closed_d A (fun _ _ => Iff.rfl) hA_two sC tC ordC hvalC hvalC0 hs_minC ht_maxC
              p_att hp_att_mem hp_att_min ordK hvalK0 hconnK0 hvalKd hα_min hβ_max S_comp
          -- Dispatch the 5 cases on `s, t`
          by_cases hsC : s ∈ C <;> by_cases htC : t ∈ C
          · -- CASE A: `s ∈ C` and `t ∈ C`
            obtain ⟨_, fB, hfB_inj, _, hs_minB, ht_maxB, hdnB, hupB, hvalBd⟩ :=
              splice_into_C ⟨s, hsC⟩ ⟨t, htC⟩ (fun h => hst (congrArg Subtype.val h)) Set.univ
            have hallB : ∀ x : V, x ∈ {x : V | x ∈ C ∨ ∃ κ ∈ (Set.univ : Set _), x ∈ K κ} := by
              intro x
              by_cases hxC : x ∈ C
              · exact Or.inl hxC
              · exact Or.inr ⟨G0rem.connectedComponentMk ⟨x, hxC⟩, trivial, ⟨hxC, rfl⟩⟩
            let f : V → ℕ := fun x => fB ⟨x, hallB x⟩
            have hfinj : Function.Injective f := fun x y h => congrArg Subtype.val (hfB_inj h)
            obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
            refine ⟨ord, fun d => validOrder_of_validFn hord ?_, ?_, ?_⟩
            · refine Fin.cases ?_ (fun d' => ?_) d
              · intro u
                constructor
                · rintro ⟨v, _, hlt⟩
                  have hus : u ≠ s := fun h => by
                    subst h; exact absurd hlt (not_lt.mpr (hs_minB ⟨v, hallB v⟩))
                  obtain ⟨y, hadj, hylt⟩ := hdnB ⟨u, hallB u⟩ hus
                  exact ⟨y.1, hadj, hylt⟩
                · rintro ⟨v, _, hlt⟩
                  have hut : u ≠ t := fun h => by
                    subst h; exact absurd hlt (not_lt.mpr (ht_maxB ⟨v, hallB v⟩))
                  obtain ⟨y, hadj, hylt⟩ := hupB ⟨u, hallB u⟩ hut
                  exact ⟨y.1, hadj, hylt⟩
              · intro u
                exact transfer_d_aux f fB (fun _ _ y _ => hallB y) (fun _ _ => Iff.rfl) (hvalBd d') u (hallB u)
            · intro v
              by_cases hvs : v = s
              · subst hvs; exact le_rfl
              · exact le_of_lt ((hord s v).mpr (lt_of_le_of_ne (hs_minB ⟨v, hallB v⟩)
                  (fun h => hvs (hfinj h).symm)))
            · intro v
              by_cases hvt : v = t
              · subst hvt; exact le_rfl
              · exact le_of_lt ((hord v t).mpr (lt_of_le_of_ne (ht_maxB ⟨v, hallB v⟩)
                  (fun h => hvt (hfinj h))))
          · -- CASE B: `s ∈ C` and `t ∉ C` (`t ∈ K κt`)
            let κt := G0rem.connectedComponentMk ⟨t, htC⟩
            have htK : t ∈ K κt := ⟨htC, rfl⟩
            obtain ⟨w, ⟨hwC, xw, hxwK, hadj_wx⟩, hws⟩ := hA_two κt s
            let S_comp : Set G0rem.ConnectedComponent := {κ | κ ≠ κt}
            let B : Set V := {x : V | x ∈ C ∨ ∃ κ ∈ S_comp, x ∈ K κ}
            obtain ⟨M_B, fB, hfB_inj, hfB_lt, hs_minB, _, hdnB, hupB, hvalBd⟩ :=
              splice_into_C ⟨s, hsC⟩ ⟨w, hwC⟩ (fun h => hws (congrArg Subtype.val h).symm) S_comp
            obtain ⟨ordKt, hvalKt0, hconnKt0, hvalKtd, hα_minKt, ht_maxKt⟩ :=
              order_K_one κt (Sum.inr ()) (Sum.inl ⟨t, htK⟩) (by simp)
            have hB_iff : ∀ x : V, x ∈ B ↔ x ∉ K κt := by
              intro x; constructor
              · rintro (hxC | ⟨κ, hκne, hxK⟩) hxKt
                · exact hK_disj_C κt x hxKt hxC
                · exact hκne (hxK.2.symm.trans hxKt.2)
              · intro hxnot
                by_cases hxC : x ∈ C
                · exact Or.inl hxC
                · exact Or.inr ⟨G0rem.connectedComponentMk ⟨x, hxC⟩, fun heq => hxnot ⟨hxC, heq⟩, ⟨hxC, rfl⟩⟩
            have hB_closed : ∀ d : Fin (n + 1), ∀ x ∈ B, ∀ y, (G d.succ).Adj x y → y ∈ B := by
              intro d x hxB y hadj; rw [hB_iff] at hxB ⊢
              exact fun hyK => hxB (hK_closed_d d κt y hyK x hadj.symm)
            exact combine_B_K_aux G C (K κt) B (fun _ => Or.inl) hB_iff (fun d => hK_closed_d d κt)
              hB_closed s w xw t (Or.inl hsC) (Or.inl hwC) hxwK htK hadj_wx M_B fB hfB_inj hfB_lt
              hs_minB hdnB hupB hvalBd ordKt hvalKt0 hconnKt0 hvalKtd hα_minKt ht_maxKt
          · -- CASE C: `s ∉ C` (`s ∈ K κs`) and `t ∈ C`
            let κs := G0rem.connectedComponentMk ⟨s, hsC⟩
            have hsK : s ∈ K κs := ⟨hsC, rfl⟩
            obtain ⟨w, ⟨hwC, xw, hxwK, hadj_wx⟩, hwt⟩ := hA_two κs t
            let S_comp : Set G0rem.ConnectedComponent := {κ | κ ≠ κs}
            let B : Set V := {x : V | x ∈ C ∨ ∃ κ ∈ S_comp, x ∈ K κ}
            obtain ⟨_, fB, hfB_inj, _, _, ht_maxB, hdnB, hupB, hvalBd⟩ :=
              splice_into_C ⟨w, hwC⟩ ⟨t, htC⟩ (fun h => hwt (congrArg Subtype.val h)) S_comp
            obtain ⟨ordKs, hvalKs0, hconnKs0, hvalKsd, hs_minKs, hβ_maxKs⟩ :=
              order_K_one κs (Sum.inl ⟨s, hsK⟩) (Sum.inr ()) (by simp)
            have hB_iff : ∀ x : V, x ∈ B ↔ x ∉ K κs := by
              intro x; constructor
              · rintro (hxC | ⟨κ, hκne, hxK⟩) hxKs
                · exact hK_disj_C κs x hxKs hxC
                · exact hκne (hxK.2.symm.trans hxKs.2)
              · intro hxnot
                by_cases hxC : x ∈ C
                · exact Or.inl hxC
                · exact Or.inr ⟨G0rem.connectedComponentMk ⟨x, hxC⟩, fun heq => hxnot ⟨hxC, heq⟩, ⟨hxC, rfl⟩⟩
            have hB_closed : ∀ d : Fin (n + 1), ∀ x ∈ B, ∀ y, (G d.succ).Adj x y → y ∈ B := by
              intro d x hxB y hadj; rw [hB_iff] at hxB ⊢
              exact fun hyK => hxB (hK_closed_d d κs y hyK x hadj.symm)
            exact combine_K_B_aux G C (K κs) B (fun _ => Or.inl) hB_iff (fun d => hK_closed_d d κs)
              hB_closed s xw w t hsK hxwK (Or.inl hwC) (Or.inl htC) hadj_wx fB hfB_inj ht_maxB
              hdnB hupB hvalBd ordKs hvalKs0 hconnKs0 hvalKsd hs_minKs hβ_maxKs
          · -- `s ∉ C` and `t ∉ C`
            let κs := G0rem.connectedComponentMk ⟨s, hsC⟩
            let κt := G0rem.connectedComponentMk ⟨t, htC⟩
            have hsK : s ∈ K κs := ⟨hsC, rfl⟩
            have htK : t ∈ K κt := ⟨htC, rfl⟩
            by_cases hκ_eq : κs = κt
            · -- CASE E: `s` and `t` in the SAME component `κs`
              have htKs : t ∈ K κs := hκ_eq ▸ htK
              obtain ⟨ordK, hvalK0, hconnK0, hvalKd, hs_minK, ht_maxK⟩ :=
                order_K_one κs (Sum.inl ⟨s, hsK⟩) (Sum.inl ⟨t, htKs⟩)
                  (fun h => hst (congrArg Subtype.val (Sum.inl.inj h)))
              have hvC_gt_s : ordK (Sum.inl ⟨s, hsK⟩) < ordK (Sum.inr ()) :=
                lt_of_le_of_ne (hs_minK _) (fun h => by have := ordK.injective h; simp at this)
              have hvC_lt_t : ordK (Sum.inr ()) < ordK (Sum.inl ⟨t, htKs⟩) :=
                lt_of_le_of_ne (ht_maxK _) (fun h => by have := ordK.injective h; simp at this)
              obtain ⟨z₁, hadj₁, hz₁_lt⟩ := (hvalK0 (Sum.inr ())).1 ⟨Sum.inl ⟨s, hsK⟩, hconnK0 _ _, hvC_gt_s⟩
              obtain ⟨z₂, hadj₂, hz₂_gt⟩ := (hvalK0 (Sum.inr ())).2 ⟨Sum.inl ⟨t, htKs⟩, hconnK0 _ _, hvC_lt_t⟩
              have hz₁_ex : ∃ x₁ : K κs, z₁ = Sum.inl x₁ ∧ ∃ c₁ ∈ C, (G 0).Adj x₁.1 c₁ := by
                cases z₁ with
                | inr u => cases u; exact False.elim ((contractOneH0_adj _ _).mp hadj₁)
                | inl x₁ => exact ⟨x₁, rfl, (contractOneH0_adj _ _).mp hadj₁⟩
              have hz₂_ex : ∃ x₂ : K κs, z₂ = Sum.inl x₂ ∧ ∃ c₂ ∈ C, (G 0).Adj x₂.1 c₂ := by
                cases z₂ with
                | inr u => cases u; exact False.elim ((contractOneH0_adj _ _).mp hadj₂)
                | inl x₂ => exact ⟨x₂, rfl, (contractOneH0_adj _ _).mp hadj₂⟩
              obtain ⟨x₁, rfl, c₁, hc₁C, hadj_x₁c₁⟩ := hz₁_ex
              obtain ⟨x₂, rfl, c₂, hc₂C, hadj_x₂c₂⟩ := hz₂_ex
              have hw₁₂_ex : ∃ (w₁ w₂ : C), w₁ ≠ w₂ ∧
                  (∃ y₁ : K κs, (G 0).Adj w₁.1 y₁.1 ∧ ordK (Sum.inl y₁) < ordK (Sum.inr ())) ∧
                  (∃ y₂ : K κs, (G 0).Adj w₂.1 y₂.1 ∧ ordK (Sum.inr ()) < ordK (Sum.inl y₂)) := by
                by_cases hc_eq : c₁ = c₂
                · obtain ⟨c', ⟨hc'C, y', hy'K, hadj_c'y'⟩, hc'_ne⟩ := hA_two κs c₁
                  rcases lt_or_gt_of_ne (fun h => by
                    have := ordK.injective h; simp at this :
                    ordK (Sum.inl ⟨y', hy'K⟩) ≠ ordK (Sum.inr ())) with hy_lt | hy_gt
                  · exact ⟨⟨c', hc'C⟩, ⟨c₂, hc₂C⟩, fun h => hc'_ne ((congrArg Subtype.val h).trans hc_eq.symm),
                      ⟨⟨y', hy'K⟩, hadj_c'y', hy_lt⟩, ⟨x₂, hadj_x₂c₂.symm, hz₂_gt⟩⟩
                  · exact ⟨⟨c₁, hc₁C⟩, ⟨c', hc'C⟩, fun h => hc'_ne (congrArg Subtype.val h).symm,
                      ⟨x₁, hadj_x₁c₁.symm, hz₁_lt⟩, ⟨⟨y', hy'K⟩, hadj_c'y', hy_gt⟩⟩
                · exact ⟨⟨c₁, hc₁C⟩, ⟨c₂, hc₂C⟩, fun h => hc_eq (congrArg Subtype.val h),
                    ⟨x₁, hadj_x₁c₁.symm, hz₁_lt⟩, ⟨x₂, hadj_x₂c₂.symm, hz₂_gt⟩⟩
              obtain ⟨w₁, w₂, hw₁₂_ne, ⟨y₁, hadj_w₁y₁, hy₁_lt⟩, ⟨y₂, hadj_w₂y₂, hy₂_gt⟩⟩ := hw₁₂_ex
              let S_comp : Set G0rem.ConnectedComponent := {κ | κ ≠ κs}
              let B : Set V := {x : V | x ∈ C ∨ ∃ κ ∈ S_comp, x ∈ K κ}
              obtain ⟨M_B, fB, hfB_inj, hfB_lt, _, _, hdnB, hupB, hvalBd⟩ :=
                splice_into_C w₁ w₂ hw₁₂_ne S_comp
              have hB_iff : ∀ x : V, x ∈ B ↔ x ∉ K κs := by
                intro x; constructor
                · rintro (hxC | ⟨κ, hκne, hxK⟩) hxKs
                  · exact hK_disj_C κs x hxKs hxC
                  · exact hκne (hxK.2.symm.trans hxKs.2)
                · intro hxnot
                  by_cases hxC : x ∈ C
                  · exact Or.inl hxC
                  · exact Or.inr ⟨G0rem.connectedComponentMk ⟨x, hxC⟩, fun heq => hxnot ⟨hxC, heq⟩, ⟨hxC, rfl⟩⟩
              have hB_closed : ∀ d : Fin (n + 1), ∀ x ∈ B, ∀ y, (G d.succ).Adj x y → y ∈ B := by
                intro d x hxB y hadj; rw [hB_iff] at hxB ⊢
                exact fun hyK => hxB (hK_closed_d d κs y hyK x hadj.symm)
              exact substitute_B_in_K_aux G C (K κs) B (fun _ => Or.inl) hB_iff
                (fun d => hK_closed_d d κs) hB_closed s t hsK htKs ordK hvalK0 hconnK0 hvalKd
                hs_minK ht_maxK w₁ w₂ y₁ y₂ hadj_w₁y₁ hy₁_lt hadj_w₂y₂ hy₂_gt M_B fB hfB_inj hfB_lt
                hdnB hupB hvalBd
            · -- CASE D: `s ∈ K κs` and `t ∈ K κt` with `κs ≠ κt`
              obtain ⟨w₁, ⟨hw₁C, x₁, hx₁K, hadj_w₁x₁⟩, _⟩ := hA_two κs u₀
              obtain ⟨w₂, ⟨hw₂C, x₂, hx₂K, hadj_w₂x₂⟩, hw₂_ne⟩ := hA_two κt w₁
              let S_comp : Set G0rem.ConnectedComponent := {κ | κ ≠ κs ∧ κ ≠ κt}
              let B : Set V := {x : V | x ∈ C ∨ ∃ κ ∈ S_comp, x ∈ K κ}
              obtain ⟨M_B, fB, hfB_inj, hfB_lt, _, _, hdnB, hupB, hvalBd⟩ :=
                splice_into_C ⟨w₁, hw₁C⟩ ⟨w₂, hw₂C⟩ (fun h => hw₂_ne (congrArg Subtype.val h).symm) S_comp
              obtain ⟨ordKs, hvalKs0, hconnKs0, hvalKsd, hs_minKs, hβ_maxKs⟩ :=
                order_K_one κs (Sum.inl ⟨s, hsK⟩) (Sum.inr ()) (by simp)
              obtain ⟨ordKt, hvalKt0, hconnKt0, hvalKtd, hα_minKt, ht_maxKt⟩ :=
                order_K_one κt (Sum.inr ()) (Sum.inl ⟨t, htK⟩) (by simp)
              have hdisj_st : ∀ x, x ∈ K κs → x ∉ K κt := fun x hxs hxt => hκ_eq (hxs.2.symm.trans hxt.2)
              have hB_iff : ∀ x : V, x ∈ B ↔ x ∉ K κs ∧ x ∉ K κt := by
                intro x; constructor
                · rintro (hxC | ⟨κ, ⟨h1, h2⟩, hxK⟩)
                  · exact ⟨fun h => hK_disj_C κs x h hxC, fun h => hK_disj_C κt x h hxC⟩
                  · exact ⟨fun h => h1 (hxK.2.symm.trans h.2), fun h => h2 (hxK.2.symm.trans h.2)⟩
                · rintro ⟨h1, h2⟩
                  by_cases hxC : x ∈ C
                  · exact Or.inl hxC
                  · exact Or.inr ⟨G0rem.connectedComponentMk ⟨x, hxC⟩,
                      ⟨fun heq => h1 ⟨hxC, heq⟩, fun heq => h2 ⟨hxC, heq⟩⟩, ⟨hxC, rfl⟩⟩
              have hB_closed : ∀ d : Fin (n + 1), ∀ x ∈ B, ∀ y, (G d.succ).Adj x y → y ∈ B := by
                intro d x hxB y hadj; rw [hB_iff] at hxB ⊢
                exact ⟨fun h => hxB.1 (hK_closed_d d κs y h x hadj.symm),
                  fun h => hxB.2 (hK_closed_d d κt y h x hadj.symm)⟩
              exact combine_K_B_K_aux G C (K κs) (K κt) B (fun _ => Or.inl) hdisj_st hB_iff
                (fun d => hK_closed_d d κs) (fun d => hK_closed_d d κt) hB_closed
                s x₁ w₁ w₂ x₂ t hsK hx₁K (Or.inl hw₁C) (Or.inl hw₂C) hx₂K htK hadj_w₁x₁ hadj_w₂x₂
                M_B fB hfB_inj hfB_lt hdnB hupB hvalBd
                ordKs hvalKs0 hconnKs0 hvalKsd hs_minKs hβ_maxKs
                ordKt hvalKt0 hconnKt0 hvalKtd hα_minKt ht_maxKt
    exact fun V _ _ G hmono hcf hconn0 s t hst =>
      hmain (Fintype.card V) (edgeCount (G 1)) V rfl G rfl hmono hcf hconn0 s t hst

end OMA.P_mo_265770_R1_H2

open SimpleGraph
open OMA.P_mo_265770_R1_H2 in
theorem OMA.solution : OMA.R_mo_265770_R1.H2 := by
  intro V _ _ n G hmono hcf
  classical
  cases n with
  | zero =>
    exact ⟨Fintype.equivFin V, fun d => Fin.elim0 d⟩
  | succ n =>
    -- Order each connected component of `G 0` independently and concatenate!
    let comp (κ : (G 0).ConnectedComponent) : Set V := {x : V | (G 0).connectedComponentMk x = κ}
    have hcomp_closed : ∀ (d : Fin (n + 1)) (κ : (G 0).ConnectedComponent) (x : V),
        x ∈ comp κ → ∀ y : V, (G d).Adj x y → y ∈ comp κ := by
      intro d κ x hx y hadj
      have hadj0 : (G 0).Adj x y := hmono 0 d (Fin.zero_le _) hadj
      exact (ConnectedComponent.eq.mpr hadj0.symm.reachable).trans hx
    have hcomp_ord : ∀ κ : (G 0).ConnectedComponent,
        ∃ ordκ : comp κ ≃ Fin (Fintype.card (comp κ)),
          ∀ d : Fin (n + 1), ValidOrder ((G d).induce (comp κ)) ordκ := by
      intro κ
      by_cases hle1 : Fintype.card (comp κ) ≤ 1
      · refine ⟨Fintype.equivFin _, fun d u => ?_⟩
        have hall : ∀ v : comp κ, v = u := fun v => by
          by_contra hne
          have h2 : ({u, v} : Finset (comp κ)).card = 2 := Finset.card_pair (Ne.symm hne)
          have hle := Finset.card_le_univ ({u, v} : Finset (comp κ))
          omega
        constructor
        · rintro ⟨v, _, hlt⟩; rw [hall v] at hlt; exact absurd hlt (lt_irrefl _)
        · rintro ⟨v, _, hlt⟩; rw [hall v] at hlt; exact absurd hlt (lt_irrefl _)
      · have hge2 : 2 ≤ Fintype.card (comp κ) := by omega
        obtain ⟨s, t, hst⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (comp κ))
        let Gκ : Fin (n + 1) → SimpleGraph (comp κ) := fun d => (G d).induce (comp κ)
        have hmonoκ : ∀ i j : Fin (n + 1), i ≤ j → Gκ j ≤ Gκ i :=
          fun i j hij a b hab => hmono i j hij hab
        have hcfκ : ∀ d : Fin (n + 1), CutVertexFree (Gκ d) :=
          fun d => cutVertexFree_induce_union_comp (hcf d) (hcomp_closed d κ)
        have hconnκ : (Gκ 0).Connected := by
          have hne : Nonempty (comp κ) := ⟨s⟩
          refine ⟨fun a b => ?_⟩
          rcases ConnectedComponent.eq.mp (a.2.trans b.2.symm) with ⟨pw⟩
          exact walk_lift_induce pw (fun z hz => by
            have hrz : (G 0).Reachable a.1 z := ⟨pw.takeUntil z hz⟩
            exact (ConnectedComponent.eq.mpr hrz.symm).trans a.2) a.2 b.2
        obtain ⟨ordκ, hvalκ, _, _⟩ := chain_st_order_connected n (comp κ) Gκ hmonoκ hcfκ hconnκ s t hst
        exact ⟨ordκ, hvalκ⟩
    choose ordκ hvalκ using hcomp_ord
    let idxC : (G 0).ConnectedComponent ≃ Fin (Fintype.card (G 0).ConnectedComponent) :=
      Fintype.equivFin _
    let M : ℕ := Fintype.card V + 1
    let f : V → ℕ := fun x =>
      let κ := (G 0).connectedComponentMk x
      (idxC κ).val * M + (ordκ κ ⟨x, rfl⟩).val
    have hltM : ∀ x : V, (ordκ ((G 0).connectedComponentMk x) ⟨x, rfl⟩).val < M := by
      intro x
      have hle : Fintype.card (comp ((G 0).connectedComponentMk x)) ≤ Fintype.card V :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      exact lt_of_lt_of_le (ordκ _ _).isLt (by omega)
    have hordκ_val_eq : ∀ {κ₁ κ₂ : (G 0).ConnectedComponent} (h : κ₁ = κ₂) (z : V)
        (h1 : z ∈ comp κ₁) (h2 : z ∈ comp κ₂),
        (ordκ κ₁ ⟨z, h1⟩).val = (ordκ κ₂ ⟨z, h2⟩).val := by
      rintro κ₁ _ rfl z h1 h2; rfl
    have hfinj : Function.Injective f := by
      intro x y hxy
      have ⟨h1, h2⟩ := pair_inj (hltM x) (hltM y) hxy
      have hκ : (G 0).connectedComponentMk x = (G 0).connectedComponentMk y :=
        idxC.injective (Fin.ext h1)
      have hval : (ordκ ((G 0).connectedComponentMk y) ⟨x, hκ⟩).val =
          (ordκ ((G 0).connectedComponentMk y) ⟨y, rfl⟩).val :=
        (hordκ_val_eq hκ x rfl hκ).symm.trans h2
      have hsub : (⟨x, hκ⟩ : comp ((G 0).connectedComponentMk y)) = ⟨y, rfl⟩ :=
        (ordκ ((G 0).connectedComponentMk y)).injective (Fin.ext hval)
      exact congrArg Subtype.val hsub
    obtain ⟨ord, hord⟩ := equiv_of_inj_nat f hfinj
    refine ⟨ord, fun d u => ?_⟩
    set κ := (G 0).connectedComponentMk u
    have hreach_comp : ∀ v : V, (G d).Reachable u v →
        ∃ hv : v ∈ comp κ, ((G d).induce (comp κ)).Reachable ⟨u, rfl⟩ ⟨v, hv⟩ := by
      intro v ⟨pw⟩
      have aux : ∀ {a b : V} (q : (G d).Walk a b), (ha : a ∈ comp κ) →
          ∃ hb : b ∈ comp κ, ((G d).induce (comp κ)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha; exact ⟨ha, Reachable.refl _⟩
        | @cons x₁ x₂ x₃ h12 _ ih =>
          intro hx₁
          have hx₂ : x₂ ∈ comp κ := hcomp_closed d κ x₁ hx₁ x₂ h12
          obtain ⟨hb, hr⟩ := ih hx₂
          have hstep : ((G d).induce (comp κ)).Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := h12
          exact ⟨hb, hstep.reachable.trans hr⟩
      exact aux pw rfl
    have hsame_comp_lt : ∀ (a b : comp κ), f a.1 < f b.1 ↔ ordκ κ a < ordκ κ b := by
      intro a b
      simp only [f]
      rw [pair_lt_iff (hltM a.1) (hltM b.1)]
      have hca : (G 0).connectedComponentMk a.1 = κ := a.2
      have hcb : (G 0).connectedComponentMk b.1 = κ := b.2
      have hva := hordκ_val_eq hca a.1 rfl a.2
      have hvb := hordκ_val_eq hcb b.1 rfl b.2
      have hidx : idxC ((G 0).connectedComponentMk a.1) = idxC ((G 0).connectedComponentMk b.1) := by
        rw [hca, hcb]
      rw [hidx, Fin.lt_def, ← hva, ← hvb]
      omega
    constructor
    · rintro ⟨v, hrv, hlt⟩
      obtain ⟨hv, hrvκ⟩ := hreach_comp v hrv
      have hltκ : ordκ κ ⟨v, hv⟩ < ordκ κ ⟨u, rfl⟩ :=
        (hsame_comp_lt ⟨v, hv⟩ ⟨u, rfl⟩).mp ((hord v u).mp hlt)
      obtain ⟨w, hadj, hwlt⟩ := (hvalκ κ d ⟨u, rfl⟩).1 ⟨⟨v, hv⟩, hrvκ, hltκ⟩
      exact ⟨w.1, hadj, (hord w.1 u).mpr ((hsame_comp_lt w ⟨u, rfl⟩).mpr hwlt)⟩
    · rintro ⟨v, hrv, hlt⟩
      obtain ⟨hv, hrvκ⟩ := hreach_comp v hrv
      have hltκ : ordκ κ ⟨u, rfl⟩ < ordκ κ ⟨v, hv⟩ :=
        (hsame_comp_lt ⟨u, rfl⟩ ⟨v, hv⟩).mp ((hord u v).mp hlt)
      obtain ⟨w, hadj, hwlt⟩ := (hvalκ κ d ⟨u, rfl⟩).2 ⟨⟨v, hv⟩, hrvκ, hltκ⟩
      exact ⟨w.1, hadj, (hord u w.1).mpr ((hsame_comp_lt ⟨u, rfl⟩ w).mpr hwlt)⟩
