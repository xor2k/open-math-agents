import OMAStatements.S_mo_415783

namespace OMA.S_mo_415783.Sol

private structure ClosedSubSys (I : DirectedPreorder) (S : ClosedContInvSystem I) where
  mem : ∀ i : I.Idx, (S.space i).Carrier → Prop
  closed : ∀ i, (S.space i).IsClosed (mem i)
  nonempty : ∀ i, ∃ x, mem i x
  map_mem : ∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
    mem j x → mem i (S.map hij x)

private instance instPreorderClosedSubSys (I : DirectedPreorder) (S : ClosedContInvSystem I) :
    Preorder (ClosedSubSys I S) where
  le A B := ∀ i x, B.mem i x → A.mem i x
  le_refl _ _ _ hx := hx
  le_trans _ _ _ h12 h23 i x hx := h12 i x (h23 i x hx)

private lemma exists_max_closedSubSys (I : DirectedPreorder) (S : ClosedContInvSystem I) :
    ∃ A : ClosedSubSys I S, IsMax A := by
  have hne : Nonempty (ClosedSubSys I S) :=
    ⟨{ mem := fun _ _ => True
       closed := fun i => (S.space i).closed_univ
       nonempty := fun i => let ⟨x⟩ := (S.space i).nonempty; ⟨x, trivial⟩
       map_mem := fun _ _ _ => trivial }⟩
  refine zorn_le_nonempty (α := ClosedSubSys I S) ?_
  intro c hc hcn
  let U : ClosedSubSys I S :=
    { mem := fun i x => ∀ A ∈ c, A.mem i x
      closed := fun i => by
        let F : ((S.space i).Carrier → Prop) → Prop := fun T => ∃ A ∈ c, T = A.mem i
        have hF : ∀ T, F T → (S.space i).IsClosed T := by
          rintro T ⟨A, _, rfl⟩
          exact A.closed i
        have hcl := (S.space i).closed_sInter F hF
        have heq : (fun x => ∀ T, F T → T x) = (fun x => ∀ A ∈ c, A.mem i x) := by
          funext x
          exact propext ⟨fun h A hA => h (A.mem i) ⟨A, hA, rfl⟩,
            fun h T ⟨A, hA, hT⟩ => hT ▸ h A hA⟩
        exact heq ▸ hcl
      nonempty := fun i => by
        let F : ((S.space i).Carrier → Prop) → Prop := fun T => ∃ A ∈ c, T = A.mem i
        obtain ⟨A_init, hA_init⟩ := hcn
        have hFne : ∃ T, F T := ⟨A_init.mem i, A_init, hA_init, rfl⟩
        have hF : ∀ T, F T → (S.space i).IsClosed T := by
          rintro T ⟨A, _, rfl⟩
          exact A.closed i
        obtain ⟨M, ⟨A₀, hA₀, rfl⟩, hmin⟩ := (S.space i).noetherian F hFne hF
        obtain ⟨x, hx⟩ := A₀.nonempty i
        refine ⟨x, fun A hA => ?_⟩
        rcases hc.total hA₀ hA with hle | hle
        · exact hmin (A.mem i) ⟨A, hA, rfl⟩ (fun y hy => hle i y hy) x hx
        · exact hle i x hx
      map_mem := fun hij x hx A hA => A.map_mem hij x (hx A hA) }
  exact ⟨U, fun A hA i x hx => hx A hA⟩

private lemma max_closedSubSys_surj {I : DirectedPreorder} {S : ClosedContInvSystem I}
    (A : ClosedSubSys I S) (hmax : IsMax A) :
    ∀ {i j : I.Idx} (hij : I.le i j) (y : (S.space i).Carrier),
      A.mem i y → ∃ x, A.mem j x ∧ S.map hij x = y := by
  let A' : ClosedSubSys I S :=
    { mem := fun i y => ∀ (k : I.Idx) (hik : I.le i k), ∃ x, A.mem k x ∧ S.map hik x = y
      closed := fun i => by
        let F : ((S.space i).Carrier → Prop) → Prop :=
          fun T => ∃ (k : I.Idx) (hik : I.le i k), T = fun y => ∃ x, A.mem k x ∧ S.map hik x = y
        have hF : ∀ T, F T → (S.space i).IsClosed T := by
          rintro T ⟨k, hik, rfl⟩
          exact S.map_closed hik (A.mem k) (A.closed k)
        have hcl := (S.space i).closed_sInter F hF
        have heq : (fun y => ∀ T, F T → T y) =
            (fun y => ∀ (k : I.Idx) (hik : I.le i k), ∃ x, A.mem k x ∧ S.map hik x = y) := by
          funext y
          exact propext ⟨fun h k hik => h _ ⟨k, hik, rfl⟩, fun h T ⟨k, hik, hT⟩ => hT ▸ h k hik⟩
        exact heq ▸ hcl
      nonempty := fun i => by
        let F : ((S.space i).Carrier → Prop) → Prop :=
          fun T => ∃ (k : I.Idx) (hik : I.le i k), T = fun y => ∃ x, A.mem k x ∧ S.map hik x = y
        have hFne : ∃ T, F T := ⟨_, i, I.le_refl i, rfl⟩
        have hF : ∀ T, F T → (S.space i).IsClosed T := by
          rintro T ⟨k, hik, rfl⟩
          exact S.map_closed hik (A.mem k) (A.closed k)
        obtain ⟨M, ⟨k₀, hik₀, rfl⟩, hmin⟩ := (S.space i).noetherian F hFne hF
        obtain ⟨x₀, hx₀⟩ := A.nonempty k₀
        refine ⟨S.map hik₀ x₀, fun k hik => ?_⟩
        obtain ⟨m, hk₀m, hkm⟩ := I.directed k₀ k
        have him : I.le i m := I.le_trans hik₀ hk₀m
        have hsub : ∀ y, (∃ z, A.mem m z ∧ S.map him z = y) →
            (∃ x, A.mem k₀ x ∧ S.map hik₀ x = y) := by
          rintro y ⟨z, hz, rfl⟩
          exact ⟨S.map hk₀m z, A.map_mem hk₀m z hz, S.map_comp hik₀ hk₀m z⟩
        have hm_min := hmin _ ⟨m, him, rfl⟩ hsub (S.map hik₀ x₀) ⟨x₀, hx₀, rfl⟩
        rcases hm_min with ⟨z, hz, hmz⟩
        refine ⟨S.map hkm z, A.map_mem hkm z hz, ?_⟩
        rw [S.map_comp hik hkm z]
        exact hmz
      map_mem := fun {i j} hij y hy k hik => by
        obtain ⟨m, hjm, hkm⟩ := I.directed j k
        obtain ⟨z, hz, rfl⟩ := hy m hjm
        refine ⟨S.map hkm z, A.map_mem hkm z hz, ?_⟩
        rw [S.map_comp hik hkm z, S.map_comp hij hjm z] }
  have hle : A ≤ A' := fun i y hy => by
    obtain ⟨x, hx, hxy⟩ := hy i (I.le_refl i)
    rw [S.map_refl] at hxy
    exact hxy ▸ hx
  have hge : A' ≤ A := hmax hle
  intro i j hij y hy
  exact hge i y hy j hij

private lemma max_closedSubSys_subsingleton {I : DirectedPreorder} {S : ClosedContInvSystem I}
    (A : ClosedSubSys I S) (hmax : IsMax A) :
    ∀ i x y, A.mem i x → A.mem i y → x = y := by
  intro i₀ x y hx hy
  let B : ClosedSubSys I S :=
    { mem := fun j z => A.mem j z ∧ ∀ h : I.le i₀ j, S.map h z = x
      closed := fun j => by
        let F : ((S.space j).Carrier → Prop) → Prop :=
          fun T => T = A.mem j ∨ ∃ h : I.le i₀ j, T = fun z => S.map h z = x
        have hF : ∀ T, F T → (S.space j).IsClosed T := by
          rintro T (rfl | ⟨h, rfl⟩)
          · exact A.closed j
          · exact S.map_continuous h _ ((S.space i₀).closed_singleton x)
        have hcl := (S.space j).closed_sInter F hF
        have heq : (fun z => ∀ T, F T → T z) =
            (fun z => A.mem j z ∧ ∀ h : I.le i₀ j, S.map h z = x) := by
          funext z
          exact propext ⟨fun h => ⟨h _ (Or.inl rfl), fun hij => h _ (Or.inr ⟨hij, rfl⟩)⟩,
            fun ⟨ha, hb⟩ T hT => by
              rcases hT with rfl | ⟨hij, rfl⟩
              · exact ha
              · exact hb hij⟩
        exact heq ▸ hcl
      nonempty := fun j => by
        by_cases h : I.le i₀ j
        · obtain ⟨z, hz, hzx⟩ := max_closedSubSys_surj A hmax h x hx
          exact ⟨z, hz, fun _ => hzx⟩
        · obtain ⟨z, hz⟩ := A.nonempty j
          exact ⟨z, hz, fun hij => absurd hij h⟩
      map_mem := fun {j m} hjm z ⟨hz, hmap⟩ =>
        ⟨A.map_mem hjm z hz, fun hij => by
          rw [S.map_comp hij hjm z]
          exact hmap _⟩ }
  have hle : A ≤ B := fun j z ⟨hz, _⟩ => hz
  have hge : B ≤ A := hmax hle
  have hBy := hge i₀ y hy
  have hmap := hBy.2 (I.le_refl i₀)
  rw [S.map_refl] at hmap
  exact hmap.symm

private lemma part1 (I : DirectedPreorder) (S : ClosedContInvSystem I) :
    (∃ A : ∀ i : I.Idx, (S.space i).Carrier → Prop,
      (∀ i, (S.space i).IsClosed (A i)) ∧
      (∀ i, ∃ x, A i x) ∧
      (∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
        A j x → A i (S.map hij x)) ∧
      (∀ {i j : I.Idx} (hij : I.le i j) (y : (S.space i).Carrier),
        A i y → ∃ x, A j x ∧ S.map hij x = y) ∧
      (∀ i x y, A i x → A i y → x = y)) ∧
    (∃ x : ∀ i : I.Idx, (S.space i).Carrier, IsCompatibleSection S x) := by
  obtain ⟨A, hmax⟩ := exists_max_closedSubSys I S
  have hsub := max_closedSubSys_subsingleton A hmax
  refine ⟨⟨A.mem, A.closed, A.nonempty, A.map_mem, max_closedSubSys_surj A hmax, hsub⟩, ?_⟩
  choose x hx using A.nonempty
  exact ⟨x, fun hij => hsub _ _ _ (A.map_mem hij (x _) (hx _)) (hx _)⟩

private lemma part2 (T : TannakianNeutralityData) (α : T.Obj → Prop) (hα : T.IsTannSubcat α)
    (ω : T.Fib α hα) (X : T.Obj) :
    ∃ ω' : T.Fib (T.adjoin α X) (T.adjoin_subcat α X hα),
      T.res hα (T.adjoin_subcat α X hα) (T.le_adjoin α X) ω' = ω := by
  let I := finGenPreorder T.Obj T.IsFinGen T.base T.base_fingen α
    (T.base_le α hα) (T.fingen_directed α hα)
  let S := T.ext_system α hα ω X
  obtain ⟨_, s, hs⟩ := part1 I S
  exact T.ext_glue α hα ω X s hs

private structure PartialFib (T : TannakianNeutralityData) where
  sub : T.Obj → Prop
  hsub : T.IsTannSubcat sub
  fib : T.Fib sub hsub

private instance instPreorderPartialFib (T : TannakianNeutralityData) :
    Preorder (PartialFib T) where
  le p q := ∃ h : (∀ x, p.sub x → q.sub x), T.res p.hsub q.hsub h q.fib = p.fib
  le_refl p := ⟨fun _ hx => hx, T.res_refl p.hsub p.fib⟩
  le_trans p q r hpq hqr := by
    rcases hpq with ⟨h1, e1⟩
    rcases hqr with ⟨h2, e2⟩
    refine ⟨fun x hx => h2 x (h1 x hx), ?_⟩
    rw [← T.res_comp p.hsub q.hsub r.hsub h1 h2 r.fib, e2, e1]

private lemma res_eq_of_sub_eq {T : TannakianNeutralityData}
    {α β : T.Obj → Prop} (hα : T.IsTannSubcat α) (hβ : T.IsTannSubcat β)
    (fα : T.Fib α hα) (fβ : T.Fib β hβ)
    (hab : ∀ x, α x → β x) (hba : ∀ x, β x → α x)
    (e : T.res hβ hα hba fα = fβ) :
    T.res hα hβ hab fβ = fα := by
  have h_eq : α = β := funext fun x => propext ⟨hab x, hba x⟩
  subst h_eq
  have h_pf : hβ = hα := Subsingleton.elim _ _
  subst h_pf
  rw [← e, T.res_refl, T.res_refl]

private lemma part3_ext (T : TannakianNeutralityData) (α : T.Obj → Prop) (hα : T.IsTannSubcat α)
    (ω : T.Fib α hα) :
    ∃ ω_top : T.Fib (fun _ => True) T.univ_subcat,
      T.res hα T.univ_subcat (fun _ _ => trivial) ω_top = ω := by
  let p₀ : PartialFib T := ⟨α, hα, ω⟩
  have hz := zorn_le_nonempty_Ici₀ p₀ (fun c _ hc_chain y hy => by
    have hneJ : Nonempty c := ⟨⟨y, hy⟩⟩
    have hsub_chain : ∀ j₁ j₂ : c,
        (∀ x, j₁.1.sub x → j₂.1.sub x) ∨ (∀ x, j₂.1.sub x → j₁.1.sub x) := by
      intro j₁ j₂
      rcases hc_chain.total j₁.2 j₂.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hres_chain : ∀ (j₁ j₂ : c) (h : ∀ x, j₁.1.sub x → j₂.1.sub x),
        T.res j₁.1.hsub j₂.1.hsub h j₂.1.fib = j₁.1.fib := by
      intro j₁ j₂ h
      rcases hc_chain.total j₁.2 j₂.2 with ⟨h', e'⟩ | ⟨h21, e21⟩
      · exact e'
      · exact res_eq_of_sub_eq j₁.1.hsub j₂.1.hsub j₁.1.fib j₂.1.fib h h21 e21
    obtain ⟨hU, ωU, hωU⟩ := T.chain_glue c hneJ (fun j => j.1.sub) (fun j => j.1.hsub)
      (fun j => j.1.fib) hsub_chain hres_chain
    let pU : PartialFib T := ⟨fun x => ∃ j : c, j.1.sub x, hU, ωU⟩
    have hleU : ∀ z ∈ c, z ≤ pU :=
      fun z hz => ⟨fun _ hx => ⟨⟨z, hz⟩, hx⟩, hωU ⟨z, hz⟩⟩
    exact ⟨pU, hleU⟩) p₀ (le_refl p₀)
  obtain ⟨m, hm₀, hm_max⟩ := hz
  have hall : ∀ X : T.Obj, m.sub X := by
    intro X
    obtain ⟨ω', hω'⟩ := part2 T m.sub m.hsub m.fib X
    let m' : PartialFib T := ⟨T.adjoin m.sub X, T.adjoin_subcat m.sub X m.hsub, ω'⟩
    have hmm' : m ≤ m' := ⟨T.le_adjoin m.sub X, hω'⟩
    obtain ⟨h_le, _⟩ := hm_max hmm'
    exact h_le X (T.mem_adjoin m.sub X)
  have h_univ : m.sub = (fun _ => True) := funext fun x => propext ⟨fun _ => trivial, fun _ => hall x⟩
  rcases m with ⟨sub, hsub, fib⟩
  dsimp at h_univ
  subst h_univ
  have h_pf : hsub = T.univ_subcat := Subsingleton.elim _ _
  subst h_pf
  rcases hm₀ with ⟨_, e₀⟩
  exact ⟨fib, e₀⟩

private lemma part3 (T : TannakianNeutralityData) :
    (∀ (α : T.Obj → Prop) (hα : T.IsTannSubcat α) (ω : T.Fib α hα),
      ∃ ω_top : T.Fib (fun _ => True) T.univ_subcat,
        T.res hα T.univ_subcat (fun _ _ => trivial) ω_top = ω) ∧
    Nonempty (T.Fib (fun _ => True) T.univ_subcat) := by
  refine ⟨part3_ext T, ?_⟩
  obtain ⟨ω₀⟩ := T.fingen_neutral T.base T.base_fingen
  obtain ⟨ω_top, _⟩ := part3_ext T T.base (T.fingen_subcat T.base T.base_fingen) ω₀
  exact ⟨ω_top⟩

private lemma part4 :
    ¬ ∃ x : ℕ → ℕ, (∀ n, n ≤ x n) ∧ ∀ {n m : ℕ}, n ≤ m → x m = x n := by
  rintro ⟨x, hle, hconst⟩
  have h1 : x (x 0 + 1) = x 0 := hconst (Nat.zero_le (x 0 + 1))
  have h2 : x 0 + 1 ≤ x (x 0 + 1) := hle (x 0 + 1)
  omega

end OMA.S_mo_415783.Sol

theorem OMA.solution : type_of% @OMA.S_mo_415783.main :=
  ⟨OMA.S_mo_415783.Sol.part1,
   OMA.S_mo_415783.Sol.part2,
   OMA.S_mo_415783.Sol.part3,
   OMA.S_mo_415783.Sol.part4⟩
