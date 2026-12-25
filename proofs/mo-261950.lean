import OMAStatements.S_mo_261950

namespace OMA.S_mo_261950

open CategoryTheory Simplicial Opposite

variable {G : Type} [AddCommGroup G]

lemma dC_add {p m : ℕ} (a b : (⦋p⦌ ⟶ ⦋m⦌) → G) : dC (a + b) = dC a + dC b := by
  funext τ
  simp only [dC, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma dC_sub {p m : ℕ} (a b : (⦋p⦌ ⟶ ⦋m⦌) → G) : dC (a - b) = dC a - dC b := by
  funext τ
  simp only [dC, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma dC_comp {p m m' : ℕ} (c : (⦋p⦌ ⟶ ⦋m⦌) → G) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    dC (fun σ => c (σ ≫ θ)) = fun τ => dC c (τ ≫ θ) := by
  funext τ
  simp only [dC, Category.assoc]

variable {Y : SSet.{0}}

lemma map_comp_apply' {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (y : Y.obj (op ⦋c⦌)) :
    Y.map (f ≫ g).op y = Y.map f.op (Y.map g.op y) := by
  rw [op_comp, Y.map_comp]
  rfl

lemma map_id_apply' {a : ℕ} (y : Y.obj (op ⦋a⦌)) : Y.map (𝟙 ⦋a⦌).op y = y := by
  rw [op_id, Y.map_id]
  rfl

lemma pull_map {p m m' : ℕ} (w : Y.obj (op ⦋p⦌) → G) (θ : ⦋m'⦌ ⟶ ⦋m⦌) (y : Y.obj (op ⦋m⦌)) :
    pull Y w (Y.map θ.op y) = fun σ => pull Y w y (σ ≫ θ) := by
  funext σ
  simp only [pull, map_comp_apply']

lemma dC_pull {p m : ℕ} (w : Y.obj (op ⦋p⦌) → G) (y : Y.obj (op ⦋m⦌)) :
    dC (pull Y w y) = pull Y (dY Y w) y := by
  funext τ
  simp only [dC, pull, dY, map_comp_apply']

variable {q : ℕ} {z : Y.obj (op ⦋q + 1⦌) → G}

def act {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : Tw Y z m) : Tw Y z m' :=
  ⟨(Y.map θ.op x.1.1, fun σ => x.1.2 (σ ≫ θ)), by
    change dC (fun σ => x.1.2 (σ ≫ θ)) = _
    rw [dC_comp, x.2, pull_map]⟩

lemma act_spec {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : Tw Y z m) : Act θ x (act θ x) :=
  ⟨rfl, fun _ => rfl⟩

lemma tw_ext {m : ℕ} {x x' : Tw Y z m} (h1 : x.1.1 = x'.1.1) (h2 : ∀ σ, x.1.2 σ = x'.1.2 σ) :
    x = x' :=
  Subtype.ext (Prod.ext h1 (funext h2))

/-- Prepend the vertex 0. -/
def cons0 {p m : ℕ} (σ : ⦋p⦌ ⟶ ⦋m⦌) : ⦋p + 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cons (α := fun _ => Fin (m + 1)) 0 (fun i => σ.toOrderHom i)
      monotone' := by
        intro a b hab
        induction a using Fin.cases with
        | zero => rw [Fin.cons_zero]; exact Fin.zero_le _
        | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd hab (by simp)
          | succ b =>
            rw [Fin.cons_succ, Fin.cons_succ]
            exact σ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab) }

lemma cons0_face_zero {p m : ℕ} (σ : ⦋p⦌ ⟶ ⦋m⦌) :
    SimplexCategory.δ 0 ≫ cons0 σ = σ := by
  apply SimplexCategory.Hom.ext
  ext a : 2
  change (cons0 σ).toOrderHom (Fin.succAbove 0 a) = σ.toOrderHom a
  rw [Fin.zero_succAbove]
  rfl

lemma cons0_face_succ {p m : ℕ} (σ : ⦋p + 1⦌ ⟶ ⦋m⦌) (i : Fin (p + 2)) :
    SimplexCategory.δ i.succ ≫ cons0 σ = cons0 (SimplexCategory.δ i ≫ σ) := by
  apply SimplexCategory.Hom.ext
  ext a : 2
  change (cons0 σ).toOrderHom (Fin.succAbove i.succ a) =
    (cons0 (SimplexCategory.δ i ≫ σ)).toOrderHom a
  induction a using Fin.cases with
  | zero =>
    rw [Fin.succ_succAbove_zero]
    rfl
  | succ a =>
    rw [Fin.succ_succAbove_succ]
    rfl

lemma homotopy {p m : ℕ} (w : (⦋p + 1⦌ ⟶ ⦋m⦌) → G) (h : dC w = 0) :
    dC (fun σ => w (cons0 σ)) = w := by
  funext σ
  have h1 := congrFun h (cons0 σ)
  simp only [dC, Pi.zero_apply] at h1
  rw [Fin.sum_univ_succ, cons0_face_zero] at h1
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, cons0_face_succ] at h1
  change ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • w (cons0 (SimplexCategory.δ i ≫ σ)) = w σ
  rw [← sub_eq_add_neg, sub_eq_zero] at h1
  exact h1.symm

lemma lift_exists (hz : dY Y z = 0) (m : ℕ) (y : Y.obj (op ⦋m⦌)) : ∃ x : Tw Y z m, x.1.1 = y := by
  have h : dC (pull Y z y) = 0 := by
    rw [dC_pull, hz]
    rfl
  exact ⟨⟨(y, fun σ => pull Y z y (cons0 σ)), homotopy _ h⟩, rfl⟩

lemma fibre_finite (hG : Finite G) (m : ℕ) (y : Y.obj (op ⦋m⦌)) :
    Finite {x : Tw Y z m // x.1.1 = y} := by
  have : Finite (⦋q⦌ ⟶ ⦋m⦌) :=
    Finite.of_injective (fun f => (f.toOrderHom : Fin (q + 1) → Fin (m + 1)))
      (fun a b h => SimplexCategory.Hom.ext a b (OrderHom.ext _ _ h))
  refine Finite.of_injective (fun x => x.1.1.2) (fun a b h => ?_)
  apply Subtype.ext
  exact tw_ext (a.2.trans b.2.symm) (congrFun h)

/-- Moore filling: a compatible horn of cocycles on the simplex has a cocycle filler. -/
lemma moore (m : ℕ) (i : Fin (m + 2)) (k : Fin (m + 2) → (⦋q⦌ ⟶ ⦋m⦌) → G)
    (hk : ∀ j, j ≠ i → dC (k j) = 0)
    (hc : ∀ a b, a ≠ i → b ≠ i → ∀ α β : ⦋q⦌ ⟶ ⦋m⦌,
      α ≫ SimplexCategory.δ a = β ≫ SimplexCategory.δ b → k a α = k b β) :
    ∃ g : (⦋q⦌ ⟶ ⦋m + 1⦌) → G, dC g = 0 ∧
      ∀ j, j ≠ i → ∀ α, g (α ≫ SimplexCategory.δ j) = k j α := by
  have step : ∀ (done : Fin (m + 2) → Prop) (j : Fin (m + 2)) (s : Fin (m + 1)),
      j ≠ i → (∀ a, done a → a ≠ i) →
      SimplexCategory.δ j ≫ SimplexCategory.σ s = 𝟙 ⦋m⦌ →
      (∀ l, done l → ∃ (l' : Fin (m + 2)) (t : ⦋m⦌ ⟶ ⦋m⦌),
        SimplexCategory.δ l ≫ SimplexCategory.σ s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l'
          ∧ done l') →
      (∃ g : (⦋q⦌ ⟶ ⦋m + 1⦌) → G, dC g = 0 ∧
        ∀ a, done a → ∀ α, g (α ≫ SimplexCategory.δ a) = k a α) →
      ∃ g : (⦋q⦌ ⟶ ⦋m + 1⦌) → G, dC g = 0 ∧
        ∀ a, (done a ∨ a = j) → ∀ α, g (α ≫ SimplexCategory.δ a) = k a α := by
    intro done j s hj hdone hsec hfac ⟨g, hg, hgk⟩
    set u : (⦋q⦌ ⟶ ⦋m⦌) → G := (fun σ => g (σ ≫ SimplexCategory.δ j)) - k j with hu
    have hu0 : dC u = 0 := by
      rw [hu, dC_sub, dC_comp, hg, hk j hj, sub_zero]
      rfl
    have huv : ∀ (σ β : ⦋q⦌ ⟶ ⦋m⦌) (a : Fin (m + 2)), done a →
        σ ≫ SimplexCategory.δ j = β ≫ SimplexCategory.δ a → u σ = 0 := by
      intro σ β a ha h
      simp only [hu, Pi.sub_apply]
      rw [h, hgk a ha, hc a j (hdone a ha) hj β σ h.symm, sub_self]
    refine ⟨g - fun σ => u (σ ≫ SimplexCategory.σ s), ?_, ?_⟩
    · rw [dC_sub, dC_comp, hg, hu0, zero_sub]
      funext τ
      simp
    · intro a ha α
      by_cases had : done a
      · obtain ⟨l', t, ht, hl'⟩ := hfac a had
        have : u ((α ≫ SimplexCategory.δ a) ≫ SimplexCategory.σ s) = 0 := by
          apply huv _ (α ≫ t) l' hl'
          simp only [Category.assoc, ht]
        simp only [Pi.sub_apply, this, sub_zero]
        exact hgk a had α
      · have haj : a = j := ha.resolve_left had
        subst haj
        have : (α ≫ SimplexCategory.δ a) ≫ SimplexCategory.σ s = α := by
          rw [Category.assoc, hsec, Category.comp_id]
        simp only [Pi.sub_apply, this, hu]
        abel
  have low : ∀ t : ℕ, t ≤ i.val → ∃ g : (⦋q⦌ ⟶ ⦋m + 1⦌) → G, dC g = 0 ∧
      ∀ a : Fin (m + 2), a.val < t → ∀ α, g (α ≫ SimplexCategory.δ a) = k a α := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, ?_, fun a ha => absurd ha (by omega)⟩
      funext τ
      simp [dC]
    | succ t ih =>
      intro ht
      have htm : t < m + 1 := by have := i.isLt; omega
      let s : Fin (m + 1) := ⟨t, htm⟩
      have hne : ∀ a : Fin (m + 2), a.val < t + 1 → a ≠ i := by
        intro a ha h
        rw [h] at ha
        omega
      obtain ⟨g, hg, hgk⟩ := step (fun a => a.val < t) s.castSucc s
        (hne _ (by simp [s])) (fun a ha => hne a (by omega))
        (SimplexCategory.δ_comp_σ_self)
        (by
          intro l hl
          have hls : l.val < s.val := hl
          have hlm : l.val < m + 1 := by omega
          let l0 : Fin (m + 1) := ⟨l.val, hlm⟩
          have hl0 : l = l0.castSucc := rfl
          have hs0 : s.val ≠ 0 := by omega
          have hm0 : m ≠ 0 := by have := s.isLt; omega
          obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          let s0 : Fin (m0 + 1) := ⟨s.val - 1, by have := s.isLt; omega⟩
          have hs1 : s = s0.succ := by
            apply Fin.ext
            simp [s0]
            omega
          let l1 : Fin (m0 + 2) := ⟨l.val, by have := s.isLt; omega⟩
          have hle : l1 ≤ s0.castSucc := by
            change l.val ≤ s.val - 1
            omega
          have hA : SimplexCategory.δ l ≫ SimplexCategory.σ s =
              SimplexCategory.σ s0 ≫ SimplexCategory.δ l1 := by
            rw [hs1]
            exact SimplexCategory.δ_comp_σ_of_le hle
          refine ⟨l, SimplexCategory.σ s0 ≫
            SimplexCategory.δ ⟨s.val - 1, by have := s.isLt; omega⟩, ?_, hl⟩
          rw [← Category.assoc, hA, Category.assoc, Category.assoc]
          congr 1
          have hC := SimplexCategory.δ_comp_δ (n := m0) (i := l1)
            (j := ⟨s.val - 1, by have := s.isLt; omega⟩) (by change l.val ≤ s.val - 1; omega)
          have e1 : (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin (m0 + 2)).succ = s.castSucc := by
            apply Fin.ext
            simp
            omega
          have e2 : l1.castSucc = l := Fin.ext rfl
          rw [e1, e2] at hC
          exact hC)
        (ih (by omega))
      refine ⟨g, hg, fun a ha => hgk a ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext h)
  have high : ∀ t : ℕ, t + i.val ≤ m + 1 → ∃ g : (⦋q⦌ ⟶ ⦋m + 1⦌) → G, dC g = 0 ∧
      ∀ a : Fin (m + 2), (a.val < i.val ∨ m + 2 ≤ a.val + t) →
        ∀ α, g (α ≫ SimplexCategory.δ a) = k a α := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨g, hg, hgk⟩ := low i.val le_rfl
      refine ⟨g, hg, fun a ha => hgk a ?_⟩
      have := a.isLt
      omega
    | succ t ih =>
      intro ht
      have htm : m - t < m + 1 := by omega
      let s : Fin (m + 1) := ⟨m - t, htm⟩
      have hne : ∀ a : Fin (m + 2), (a.val < i.val ∨ m + 2 ≤ a.val + (t + 1)) → a ≠ i := by
        intro a ha h
        rw [h] at ha
        omega
      obtain ⟨g, hg, hgk⟩ := step (fun a => a.val < i.val ∨ m + 2 ≤ a.val + t) s.succ s
        (hne _ (Or.inr (by simp [s]; omega))) (fun a ha => hne a (by omega))
        (SimplexCategory.δ_comp_σ_succ)
        (by
          intro l hl
          have hsv : s.val = m - t := rfl
          have hm0 : m ≠ 0 := by
            intro h0
            have := l.isLt
            omega
          obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hj : (s.succ : Fin (m0 + 1 + 2)).val = s.val + 1 := rfl
          rcases hl with hl | hl
          · -- a face below the missing one
            have hls : l.val < s.val := by omega
            let s0 : Fin (m0 + 1) := ⟨s.val - 1, by have := s.isLt; omega⟩
            have hs1 : s = s0.succ := by
              apply Fin.ext
              simp [s0]
              omega
            let l1 : Fin (m0 + 2) := ⟨l.val, by have := s.isLt; omega⟩
            have hle : l1 ≤ s0.castSucc := by
              change l.val ≤ s.val - 1
              omega
            have hA : SimplexCategory.δ l ≫ SimplexCategory.σ s =
                SimplexCategory.σ s0 ≫ SimplexCategory.δ l1 := by
              rw [hs1]
              exact SimplexCategory.δ_comp_σ_of_le hle
            refine ⟨l, SimplexCategory.σ s0 ≫ SimplexCategory.δ s, ?_, Or.inl hl⟩
            rw [← Category.assoc, hA, Category.assoc, Category.assoc]
            congr 1
            have hC := SimplexCategory.δ_comp_δ (n := m0) (i := l1) (j := s)
              (by change l.val ≤ s.val; omega)
            have e2 : l1.castSucc = l := Fin.ext rfl
            rw [e2] at hC
            exact hC
          · -- a face above the missing one
            have hls : s.val + 1 < l.val := by have := l.isLt; omega
            have hsm : s.val < m0 + 1 := by have := l.isLt; omega
            let s0 : Fin (m0 + 1) := ⟨s.val, hsm⟩
            have hs1 : s = s0.castSucc := Fin.ext rfl
            let l1 : Fin (m0 + 2) := ⟨l.val - 1, by have := l.isLt; omega⟩
            have hl1 : l = l1.succ := by
              apply Fin.ext
              simp [l1]
              omega
            have hgt : s0.castSucc < l1 := by
              change s.val < l.val - 1
              omega
            have hA : SimplexCategory.δ l ≫ SimplexCategory.σ s =
                SimplexCategory.σ s0 ≫ SimplexCategory.δ l1 := by
              rw [hs1, hl1]
              exact SimplexCategory.δ_comp_σ_of_gt hgt
            let s1 : Fin (m0 + 2) := ⟨s.val + 1, by omega⟩
            refine ⟨l, SimplexCategory.σ s0 ≫ SimplexCategory.δ s1, ?_, Or.inr hl⟩
            rw [← Category.assoc, hA, Category.assoc, Category.assoc]
            congr 1
            have hC := SimplexCategory.δ_comp_δ (n := m0) (i := s1) (j := l1)
              (by change s.val + 1 ≤ l.val - 1; omega)
            have e1 : l1.succ = l := hl1.symm
            have e2 : s1.castSucc = s.succ := Fin.ext rfl
            rw [e1, e2] at hC
            exact hC.symm)
        (ih (by omega))
      refine ⟨g, hg, fun a ha => hgk a ?_⟩
      have hsv : (s.succ : Fin (m + 2)).val = m - t + 1 := rfl
      rcases ha with h | h
      · exact Or.inl (Or.inl h)
      · by_cases h' : m + 2 ≤ a.val + t
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Fin.ext (by omega))
  obtain ⟨g, hg, hgk⟩ := high (m + 1 - i.val) (by have := i.isLt; omega)
  refine ⟨g, hg, fun j hj => hgk j ?_⟩
  have h1 : j.val ≠ i.val := fun h => hj (Fin.ext h)
  have := i.isLt
  omega

lemma horn_fill (hz : dY Y z = 0) (m : ℕ) (i : Fin (m + 2)) (y : Y.obj (op ⦋m + 1⦌))
    (h : ∀ j : Fin (m + 2), j ≠ i → Tw Y z m)
    (hy : ∀ j hj, (h j hj).1.1 = Y.map (SimplexCategory.δ j).op y)
    (hc : ∀ j hj k hk (p : ℕ) (α β : ⦋p⦌ ⟶ ⦋m⦌),
      α ≫ SimplexCategory.δ j = β ≫ SimplexCategory.δ k →
      ∀ x x' : Tw Y z p, Act α (h j hj) x → Act β (h k hk) x' → x = x') :
    ∃ x : Tw Y z (m + 1), x.1.1 = y ∧ ∀ j hj, Act (SimplexCategory.δ j) x (h j hj) := by
  obtain ⟨x0, hx0⟩ := lift_exists hz (m + 1) y
  let k : Fin (m + 2) → (⦋q⦌ ⟶ ⦋m⦌) → G := fun j σ =>
    if hj : j ≠ i then (h j hj).1.2 σ - x0.1.2 (σ ≫ SimplexCategory.δ j) else 0
  have hk : ∀ j (hj : j ≠ i), k j =
      (h j hj).1.2 - fun σ => x0.1.2 (σ ≫ SimplexCategory.δ j) := by
    intro j hj
    funext σ
    simp only [k, dif_pos hj, Pi.sub_apply]
  obtain ⟨g, hg, hgk⟩ := moore (q := q) (G := G) m i k
    (by
      intro j hj
      rw [hk j hj, dC_sub, dC_comp, (h j hj).2, x0.2, hx0, hy j hj, pull_map, sub_self])
    (by
      intro a b ha hb α β hab
      rw [hk a ha, hk b hb]
      have e := hc a ha b hb q α β hab _ _ (act_spec α (h a ha)) (act_spec β (h b hb))
      have e2 := congrArg (fun x : Tw Y z q => x.1.2 (𝟙 _)) e
      simp only [act, Category.id_comp] at e2
      simp only [Pi.sub_apply, e2, hab])
  refine ⟨⟨(y, x0.1.2 + g), ?_⟩, rfl, fun j hj => ⟨hy j hj, fun σ => ?_⟩⟩
  · change dC (x0.1.2 + g) = pull Y z y
    rw [dC_add, hg, add_zero, x0.2, hx0]
  · change (h j hj).1.2 σ = x0.1.2 (σ ≫ SimplexCategory.δ j) + g (σ ≫ SimplexCategory.δ j)
    rw [hgk j hj, hk j hj]
    simp

lemma factor {p m : ℕ} (hp : p < m + 1) (σ : ⦋p⦌ ⟶ ⦋m + 1⦌) :
    ∃ (j : Fin (m + 2)) (σ' : ⦋p⦌ ⟶ ⦋m⦌), σ = σ' ≫ SimplexCategory.δ j := by
  have : ¬ Function.Surjective (fun a : Fin (p + 1) => (σ.toOrderHom a : Fin (m + 2))) := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp at this
    omega
  simp only [Function.Surjective, not_forall, not_exists] at this
  obtain ⟨j, hj⟩ := this
  obtain ⟨σ', h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' σ j hj
  exact ⟨j, σ', h⟩

lemma boundary_fill (m : ℕ) (hm : q + 1 ≤ m) (y : Y.obj (op ⦋m + 1⦌))
    (h : Fin (m + 2) → Tw Y z m)
    (hy : ∀ j, (h j).1.1 = Y.map (SimplexCategory.δ j).op y)
    (hc : ∀ j k (p : ℕ) (α β : ⦋p⦌ ⟶ ⦋m⦌),
      α ≫ SimplexCategory.δ j = β ≫ SimplexCategory.δ k →
      ∀ x x' : Tw Y z p, Act α (h j) x → Act β (h k) x' → x = x') :
    ∃! x : Tw Y z (m + 1), x.1.1 = y ∧ ∀ j, Act (SimplexCategory.δ j) x (h j) := by
  have hf := fun σ : ⦋q⦌ ⟶ ⦋m + 1⦌ => factor (m := m) (by omega) σ
  choose J S hJS using hf
  let c : (⦋q⦌ ⟶ ⦋m + 1⦌) → G := fun σ => (h (J σ)).1.2 (S σ)
  have hface : ∀ j (α : ⦋q⦌ ⟶ ⦋m⦌), c (α ≫ SimplexCategory.δ j) = (h j).1.2 α := by
    intro j α
    have hab : S (α ≫ SimplexCategory.δ j) ≫ SimplexCategory.δ (J (α ≫ SimplexCategory.δ j)) =
        α ≫ SimplexCategory.δ j := (hJS _).symm
    have e := hc _ j q _ α hab _ _ (act_spec _ (h _)) (act_spec α (h j))
    have e2 := congrArg (fun x : Tw Y z q => x.1.2 (𝟙 _)) e
    simpa only [act, Category.id_comp] using e2
  have hdc : dC c = pull Y z y := by
    funext τ
    obtain ⟨j, τ', hτ⟩ := factor (p := q + 1) (m := m) (by omega) τ
    have h1 : dC (h j).1.2 τ' = pull Y z y (τ' ≫ SimplexCategory.δ j) := by
      rw [(h j).2, hy j, pull_map]
    rw [hτ, ← h1]
    simp only [dC]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Category.assoc, hface]
  refine ⟨⟨(y, c), hdc⟩, ⟨rfl, fun j => ⟨hy j, fun σ => (hface j σ).symm⟩⟩, ?_⟩
  rintro x ⟨hx1, hx2⟩
  refine tw_ext hx1 (fun σ => ?_)
  change x.1.2 σ = c σ
  conv_lhs => rw [hJS σ]
  exact ((hx2 (J σ)).2 (S σ)).symm

lemma section_iff :
    (∃ s : ∀ m, Y.obj (op ⦋m⦌) → Tw Y z m,
      (∀ m y, (s m y).1.1 = y) ∧
      ∀ (m m' : ℕ) (θ : ⦋m'⦌ ⟶ ⦋m⦌) y, Act θ (s m y) (s m' (Y.map θ.op y))) ↔
    ∃ w : Y.obj (op ⦋q⦌) → G, dY Y w = z := by
  constructor
  · rintro ⟨s, hs1, hs2⟩
    refine ⟨fun y => (s q y).1.2 (𝟙 _), ?_⟩
    funext y
    have h := congrFun (s (q + 1) y).2 (𝟙 _)
    rw [hs1] at h
    simp only [pull, map_id_apply', dC, Category.comp_id] at h
    rw [← h]
    simp only [dY]
    apply Finset.sum_congr rfl
    intro i _
    have := (hs2 (q + 1) q (SimplexCategory.δ i) y).2 (𝟙 _)
    rw [Category.id_comp] at this
    rw [this]
  · rintro ⟨w, hw⟩
    refine ⟨fun m y => ⟨(y, pull Y w y), by change dC (pull Y w y) = _; rw [dC_pull, hw]⟩,
      fun _ _ => rfl, fun m m' θ y => ⟨rfl, fun σ => ?_⟩⟩
    exact congrFun (pull_map w θ y) σ

lemma cohomologous (w : Y.obj (op ⦋q⦌) → G) :
    ∃ e : ∀ m, Tw Y z m ≃ Tw Y (z + dY Y w) m,
      (∀ m x, (e m x).1.1 = x.1.1) ∧
      ∀ (m m' : ℕ) (θ : ⦋m'⦌ ⟶ ⦋m⦌) x x', Act θ x x' → Act θ (e m x) (e m' x') := by
  have hp : ∀ m (y : Y.obj (op ⦋m⦌)),
      pull Y (z + dY Y w) y = pull Y z y + dC (pull Y w y) := by
    intro m y
    rw [dC_pull]
    rfl
  refine ⟨fun m =>
    { toFun := fun x => ⟨(x.1.1, x.1.2 + pull Y w x.1.1), by
        change dC (x.1.2 + pull Y w x.1.1) = pull Y (z + dY Y w) x.1.1
        rw [dC_add, x.2, hp]⟩
      invFun := fun x => ⟨(x.1.1, x.1.2 - pull Y w x.1.1), by
        change dC (x.1.2 - pull Y w x.1.1) = pull Y z x.1.1
        rw [dC_sub, x.2, hp, add_sub_cancel_right]⟩
      left_inv := fun x => tw_ext rfl (fun σ => by
        change x.1.2 σ + pull Y w x.1.1 σ - pull Y w x.1.1 σ = x.1.2 σ
        rw [add_sub_cancel_right])
      right_inv := fun x => tw_ext rfl (fun σ => by
        change x.1.2 σ - pull Y w x.1.1 σ + pull Y w x.1.1 σ = x.1.2 σ
        rw [sub_add_cancel]) },
    fun _ _ => rfl, ?_⟩
  intro m m' θ x x' hx
  refine ⟨hx.1, fun σ => ?_⟩
  change x'.1.2 σ + pull Y w x'.1.1 σ = x.1.2 (σ ≫ θ) + pull Y w x.1.1 (σ ≫ θ)
  rw [hx.2, hx.1, pull_map]

end OMA.S_mo_261950

theorem OMA.solution : type_of% @OMA.S_mo_261950.main := by
  intro G _ Y q z hz
  exact ⟨fun _ _ θ x => ⟨_, OMA.S_mo_261950.act_spec θ x⟩,
    OMA.S_mo_261950.lift_exists hz,
    OMA.S_mo_261950.fibre_finite,
    OMA.S_mo_261950.horn_fill hz,
    OMA.S_mo_261950.boundary_fill,
    OMA.S_mo_261950.section_iff,
    OMA.S_mo_261950.cohomologous⟩
