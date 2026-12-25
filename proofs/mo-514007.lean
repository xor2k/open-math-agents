import OMAStatements.S_mo_514007

/-!
# Proof: the tree coding of hereditarily countable sets

Source: https://mathoverflow.net/questions/514007
Credit: @Kay0k1
-/

open OMA.S_mo_514007

private def sub (T : Set (List ℕ)) (σ : List ℕ) : Set (List ℕ) := {ρ | σ ++ ρ ∈ T}

private lemma sub_nil (T : Set (List ℕ)) : sub T [] = T := by ext; simp [sub]

private lemma child_sub (T : Set (List ℕ)) (σ : List ℕ) (a : ℕ) :
    child (sub T σ) a = sub T (σ ++ [a]) := by
  ext; simp [sub, child]

private lemma sub_wf {T : Set (List ℕ)} (h : IsWfTree T) {σ : List ℕ} (hσ : σ ∈ T) :
    IsWfTree (sub T σ) := by
  obtain ⟨_, hpre, hnb⟩ := h
  refine ⟨by simpa [sub] using hσ, ?_, ?_⟩
  · intro τ a ha
    simp only [sub, Set.mem_ofPred_eq, ← List.append_assoc] at ha ⊢
    exact hpre _ _ ha
  · rintro ⟨f, hf⟩
    apply hnb
    let g : ℕ → ℕ := fun n => if h : n < σ.length then σ[n] else f (n - σ.length)
    refine ⟨g, fun n => ?_⟩
    have hg : (List.range (σ.length + n)).map g = σ ++ (List.range n).map f := by
      rw [List.range_add, List.map_append, List.map_map]
      congr 1
      · apply List.ext_getElem (by simp)
        intro i h1 h2
        simp [g, h2]
      · apply List.map_congr_left
        intro i _
        simp [g]
    have big : ∀ k, (List.range (n + k)).map g ∈ T → (List.range n).map g ∈ T := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hk
        rw [← add_assoc, List.range_succ, List.map_append] at hk
        exact ih (hpre _ _ hk)
    refine big σ.length ?_
    rw [add_comm, hg]
    exact hf n

private def Sm (S T : Set (List ℕ)) : Prop := IsWfTree T ∧ ∃ a, [a] ∈ T ∧ S = child T a

private lemma rel_wf : WellFounded Sm := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  choose hw a ha he using hf
  have key : ∀ n, f n = sub (f 0) ((List.range n).map a) := by
    intro n
    induction n with
    | zero => simp [sub_nil]
    | succ n ih =>
      rw [he n, List.range_succ, List.map_append, List.map_singleton, ← child_sub, ← ih]
  refine (hw 0).2.2 ⟨a, fun n => ?_⟩
  cases n with
  | zero => simpa using (hw 0).1
  | succ n =>
    have := ha n
    rw [key n] at this
    simpa [sub, List.range_succ] using this

private noncomputable def code : Set (List ℕ) → ZFSet.{0} :=
  rel_wf.fix fun T ih =>
    ZFSet.range (fun a : {a : ℕ // IsWfTree T ∧ [a] ∈ T} =>
      ih (child T a.1) ⟨a.2.1, a.1, a.2.2, rfl⟩)

private lemma code_eq (T : Set (List ℕ)) :
    code T = ZFSet.range (fun a : {a : ℕ // IsWfTree T ∧ [a] ∈ T} => code (child T a.1)) := by
  conv_lhs => rw [code, WellFounded.fix_eq]
  rfl

private lemma code_coding : IsCoding code := by
  intro T hT y
  rw [code_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a, _, ha⟩, h⟩; exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, hT, ha⟩, h⟩

private lemma child_wf {T : Set (List ℕ)} (h : IsWfTree T) {a : ℕ} (ha : [a] ∈ T) :
    IsWfTree (child T a) := by
  have := sub_wf h ha
  have e : child T a = sub T [a] := by
    conv_lhs => rw [← sub_nil T]
    rw [child_sub, List.nil_append]
  rwa [e]

private lemma unique (v w : Set (List ℕ) → ZFSet.{0}) (hv : IsCoding v) (hw : IsCoding w) :
    ∀ T, IsWfTree T → v T = w T := by
  intro T
  induction T using rel_wf.induction with
  | _ T ih =>
    intro hT
    ext y
    rw [hv T hT, hw T hT]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    rw [ih (child T a) ⟨hT, a, ha, rfl⟩ (child_wf hT ha)]

private lemma mem_sub (v : Set (List ℕ) → ZFSet.{0}) (hv : IsCoding v) {T : Set (List ℕ)}
    (hT : IsWfTree T) {σ : List ℕ} (hσ : σ ∈ T) (y : ZFSet.{0}) :
    y ∈ v (sub T σ) ↔ ∃ a, σ ++ [a] ∈ T ∧ v (sub T (σ ++ [a])) = y := by
  rw [hv _ (sub_wf hT hσ)]
  refine exists_congr fun a => ?_
  rw [child_sub]
  rfl

private lemma surj (v : Set (List ℕ) → ZFSet.{0}) (hv : IsCoding v) (x : ZFSet.{0}) :
    HereditarilyCountable x → ∃ T, IsWfTree T ∧ v T = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    have hc : {z : ZFSet.{0} | z ∈ x}.Countable := hx x .refl
    by_cases hne : {z : ZFSet.{0} | z ∈ x}.Nonempty
    · obtain ⟨e, he⟩ := hc.exists_eq_range hne
      have hmem : ∀ n, e n ∈ x := by
        intro n
        have : e n ∈ Set.range e := ⟨n, rfl⟩
        rw [← he] at this
        exact this
      have hsub : ∀ n, ∃ T, IsWfTree T ∧ v T = e n := fun n =>
        ih (e n) (hmem n) fun y hy => hx y (hy.tail (hmem n))
      choose S hS hSv using hsub
      let T : Set (List ℕ) := {σ | σ = [] ∨ ∃ n ρ, σ = n :: ρ ∧ ρ ∈ S n}
      have hcons : ∀ n ρ, n :: ρ ∈ T ↔ ρ ∈ S n := by
        intro n ρ
        constructor
        · rintro (h | ⟨m, τ, h, hτ⟩)
          · exact absurd h (by simp)
          · obtain ⟨rfl, rfl⟩ := List.cons.inj h
            exact hτ
        · intro h; exact Or.inr ⟨n, ρ, rfl, h⟩
      have hT : IsWfTree T := by
        refine ⟨Or.inl rfl, ?_, ?_⟩
        · intro σ a h
          cases σ with
          | nil => exact Or.inl rfl
          | cons n σ =>
            rw [List.cons_append, hcons] at h
            exact (hcons n σ).2 ((hS n).2.1 _ _ h)
        · rintro ⟨f, hf⟩
          refine (hS (f 0)).2.2 ⟨fun n => f (n + 1), fun n => ?_⟩
          have := hf (n + 1)
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, hcons] at this
          exact this
      have hchild : ∀ n, child T n = S n := by
        intro n; ext ρ; exact hcons n ρ
      have hsing : ∀ n, [n] ∈ T := fun n => (hcons n []).2 (hS n).1
      refine ⟨T, hT, ?_⟩
      ext y
      rw [hv T hT]
      constructor
      · rintro ⟨a, _, h⟩
        rw [hchild, hSv] at h
        exact h ▸ hmem a
      · intro hy
        have : y ∈ Set.range e := by rw [← he]; exact hy
        obtain ⟨n, hn⟩ := this
        exact ⟨n, hsing n, by rw [hchild, hSv, hn]⟩
    · let T : Set (List ℕ) := {[]}
      have hT : IsWfTree T := by
        refine ⟨rfl, ?_, ?_⟩
        · intro σ a h
          exact absurd (show σ ++ [a] = [] from h) (by simp)
        · rintro ⟨f, hf⟩
          have : (List.range 1).map f = [] := hf 1
          simp at this
      refine ⟨T, hT, ?_⟩
      ext y
      rw [hv T hT]
      constructor
      · rintro ⟨a, ha, _⟩
        exact absurd (show [a] = [] from ha) (by simp)
      · intro hy
        exact absurd ⟨y, hy⟩ hne

theorem OMA.solution : type_of% @OMA.S_mo_514007.main := by
  refine ⟨?_, ⟨code, code_coding⟩, unique, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨v, hv⟩
    have hnb : NoBranch ∅ := by
      rintro ⟨f, hf⟩
      exact hf 0
    have h := hv ∅ hnb
    have e : ∀ a, child ∅ a = ∅ := by intro a; ext; simp [child]
    simp only [e] at h
    have : v ∅ ∈ ZFSet.range (fun _ : ℕ => v ∅) := ZFSet.mem_range.2 ⟨0, rfl⟩
    rw [← h] at this
    exact ZFSet.mem_irrefl _ this
  · intro x
    refine ⟨surj v hv x, ?_⟩
    rintro ⟨T, hT, rfl⟩ y hy
    have rep : ∃ σ ∈ T, y = v (sub T σ) := by
      induction hy using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨[], hT.1, by rw [sub_nil]⟩
      | head h _ ih =>
        obtain ⟨σ, hσ, rfl⟩ := ih
        obtain ⟨a, ha, rfl⟩ := (mem_sub v hv hT hσ _).1 h
        exact ⟨_, ha, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := rep
    refine (Set.countable_range (fun a : ℕ => v (sub T (σ ++ [a])))).mono fun z hz => ?_
    obtain ⟨a, _, h⟩ := (mem_sub v hv hT hσ z).1 hz
    exact ⟨a, h⟩
  · intro T S hT hS
    constructor
    · intro h
      refine ⟨fun σ τ => σ ∈ T ∧ τ ∈ S ∧ v (sub T σ) = v (sub S τ),
        ⟨hT.1, hS.1, by rwa [sub_nil, sub_nil]⟩, ?_⟩
      rintro σ τ ⟨hσ, hτ, he⟩
      constructor
      · intro a ha
        have : v (sub T (σ ++ [a])) ∈ v (sub S τ) := by
          rw [← he]; exact (mem_sub v hv hT hσ _).2 ⟨a, ha, rfl⟩
        obtain ⟨b, hb, e⟩ := (mem_sub v hv hS hτ _).1 this
        exact ⟨b, hb, ha, hb, e.symm⟩
      · intro b hb
        have : v (sub S (τ ++ [b])) ∈ v (sub T σ) := by
          rw [he]; exact (mem_sub v hv hS hτ _).2 ⟨b, hb, rfl⟩
        obtain ⟨a, ha, e⟩ := (mem_sub v hv hT hσ _).1 this
        exact ⟨a, ha, ha, hb, e⟩
    · rintro ⟨R, h0, hR⟩
      have preT := hT.2.1
      have key : ∀ U, IsWfTree U → ∀ σ τ, σ ∈ T → τ ∈ S → U = sub T σ → R σ τ →
          v (sub T σ) = v (sub S τ) := by
        intro U
        induction U using rel_wf.induction with
        | _ U ih =>
          intro _ σ τ hσ hτ hU hr
          have step : ∀ a b, σ ++ [a] ∈ T → τ ++ [b] ∈ S → R (σ ++ [a]) (τ ++ [b]) →
              v (sub T (σ ++ [a])) = v (sub S (τ ++ [b])) := by
            intro a b ha hb hr'
            refine ih (sub T (σ ++ [a])) ?_ (sub_wf hT ha) _ _ ha hb rfl hr'
            subst hU
            refine ⟨sub_wf hT hσ, a, ?_, (child_sub _ _ _).symm⟩
            exact ha
          ext y
          rw [mem_sub v hv hT hσ, mem_sub v hv hS hτ]
          constructor
          · rintro ⟨a, ha, rfl⟩
            obtain ⟨b, hb, hr'⟩ := (hR σ τ hr).1 a ha
            exact ⟨b, hb, (step a b ha hb hr').symm⟩
          · rintro ⟨b, hb, rfl⟩
            obtain ⟨a, ha, hr'⟩ := (hR σ τ hr).2 b hb
            exact ⟨a, ha, step a b ha hb hr'⟩
      have := key _ (sub_wf hT hT.1) [] [] hT.1 hS.1 rfl h0
      rwa [sub_nil, sub_nil] at this
  · rintro A hA hcl x ⟨T, hTA, rfl⟩ y hy
    obtain ⟨a, ha, h⟩ := (hv T (hA T hTA) y).1 hy
    exact ⟨child T a, hcl T hTA a ha, h⟩
