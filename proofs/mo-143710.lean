import OMAStatements.S_mo_143710
open OMA.S_mo_143710
open scoped BigOperators

namespace CoreProof
variable {V E : Type} [DecidableEq V] [DecidableEq E]

def joined (l r : E → V) (S : Finset V) (F : Finset E) : Prop :=
  S.Nonempty ∧ ∀ c : V → Prop, (∀ e ∈ F, c (l e) ↔ c (r e)) →
    ∀ x ∈ S, ∀ y ∈ S, c x ↔ c y

def valid (l r : E → V) (M S : Finset V) (D F : Finset E) : Prop :=
  M ⊆ S ∧ joined l r S F ∧
  (∀ e ∈ F, l e ∈ S ∧ r e ∈ S) ∧ (∀ e ∈ D, l e ∈ S ∨ r e ∈ S)

noncomputable def weight (l r : E → V) (M S : Finset V) (D F : Finset E) : ℤ := by
  classical
  exact if valid l r M S D F then (-1) ^ F.card else 0

noncomputable def raw (l r : E → V) (U M : Finset V) (D : Finset E) : ℤ :=
  ∑ S ∈ U.powerset, ∑ F ∈ D.powerset, weight l r M S D F

def redir (a b x : V) : V := if x = b then a else x

lemma halves {α : Type} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∈ s)
    (w : Finset α → ℤ) :
    (∑ t ∈ s.powerset, w t) =
      ∑ t ∈ (s.erase a).powerset, (w t + w (insert a t)) := by
  rw [← Finset.insert_erase ha, Finset.powerset_insert]
  rw [Finset.sum_union, Finset.sum_image, Finset.sum_add_distrib]
  · simp
  · intro x hx y hy he
    have hxa : a ∉ x := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.mp hx h)
    have hya : a ∉ y := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.mp hy h)
    have hh := congrArg (Finset.erase · a) he
    simpa [hxa, hya] using hh
  · simp only [Finset.disjoint_left, Finset.mem_powerset, Finset.mem_image, not_exists,
      not_and]
    intro x hx y hy he
    exact (Finset.notMem_erase a s) (hx (he ▸ Finset.mem_insert_self a y))

lemma joined_redir (l r : E → V) (S : Finset V) (F : Finset E) (e : E)
    (a b : V) (hl : l e = a) (hr : r e = b) (hb : b ∉ S) (ha : a ∈ S) :
    joined l r (insert b S) (insert e F) ↔
      joined (redir a b ∘ l) (redir a b ∘ r) S F := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    intro c hc x hx y hy
    have hh := h (c ∘ redir a b) ?_ x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    · simpa [Function.comp_def, redir, ne_of_mem_of_not_mem hx hb,
        ne_of_mem_of_not_mem hy hb] using hh
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [hl, hr, redir]
      · exact hc z hz
  · rintro ⟨_, h⟩
    refine ⟨⟨b, Finset.mem_insert_self _ _⟩, ?_⟩
    intro c hc x hx y hy
    have hab : c a ↔ c b := by simpa [hl, hr] using hc e (Finset.mem_insert_self _ _)
    have hred (z : V) : c (redir a b z) ↔ c z := by
      by_cases hz : z = b
      · simpa [redir, hz] using hab
      · simp [redir, hz]
    have hm (z) (hz : z ∈ insert b S) : redir a b z ∈ S := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa [redir] using ha
      · simpa [redir, ne_of_mem_of_not_mem hz hb] using hz
    exact (hred x).symm.trans ((h c (fun z hz =>
      (hred _).trans ((hc z (Finset.mem_insert_of_mem hz)).trans (hred _).symm))
      _ (hm x hx) _ (hm y hy)).trans (hred y))

lemma joined_redir_out (l r : E → V) (S : Finset V) (F : Finset E)
    (a b : V) (hb : b ∉ S) (ha : a ∉ S)
    (hs : ∀ e ∈ F, l e ∈ S ∧ r e ∈ S) :
    joined l r S F ↔ joined (redir a b ∘ l) (redir a b ∘ r) S F := by
  have hh (c : V → Prop) :
      (∀ e ∈ F, c (l e) ↔ c (r e)) ↔
      (∀ e ∈ F, c ((redir a b ∘ l) e) ↔ c ((redir a b ∘ r) e)) := by
    constructor <;> intro h e he <;>
      simpa [Function.comp_def, redir, ne_of_mem_of_not_mem (hs e he).1 hb,
        ne_of_mem_of_not_mem (hs e he).2 hb] using h e he
  simp only [joined, ← hh]

lemma redir_mem (a b x : V) (S : Finset V) (ha : a ∈ S) :
    redir a b x ∈ S ↔ x ∈ insert b S := by
  by_cases hx : x = b <;> simp [redir, hx, ha]

lemma redir_notmem (a b x : V) (S : Finset V) (ha : a ∉ S) (hb : b ∉ S) :
    redir a b x ∈ S ↔ x ∈ S := by
  by_cases hx : x = b <;> simp [redir, hx, ha, hb]

lemma image_sub (a b : V) (M S : Finset V) (ha : a ∈ S) :
    M.image (redir a b) ⊆ S ↔ M ⊆ insert b S := by
  rw [Finset.image_subset_iff]
  simp only [Finset.subset_iff, redir_mem _ _ _ _ ha]

lemma image_sub_out (a b : V) (M S : Finset V) (ha : a ∉ S) (hb : b ∉ S) :
    M.image (redir a b) ⊆ S ↔ M ⊆ S := by
  rw [Finset.image_subset_iff]
  simp only [Finset.subset_iff, redir_notmem _ _ _ _ ha hb]

lemma valid_in (l r : E → V) (M S : Finset V) (D F : Finset E) (e : E)
    (a b : V) (hl : l e = a) (hr : r e = b) (hb : b ∉ S) (ha : a ∈ S) :
    valid l r M (insert b S) (insert e D) (insert e F) ↔
      valid (redir a b ∘ l) (redir a b ∘ r) (M.image (redir a b)) S D F := by
  simp only [valid, image_sub _ _ _ _ ha, joined_redir l r S F e a b hl hr hb ha,
    Finset.forall_mem_insert, hl, hr, Finset.mem_insert_self, Finset.mem_insert_of_mem ha,
    and_self, true_and, true_or, or_true, Function.comp_apply, redir_mem _ _ _ _ ha]

lemma valid_out (l r : E → V) (M S : Finset V) (D F : Finset E)
    (a b : V) (hb : b ∉ S) (ha : a ∉ S) :
    valid l r M S D F ↔
      valid (redir a b ∘ l) (redir a b ∘ r) (M.image (redir a b)) S D F := by
  simp only [valid, image_sub_out _ _ _ _ ha hb, Function.comp_apply,
    redir_notmem _ _ _ _ ha hb]
  constructor <;> rintro ⟨hm, hj, hs, hd⟩
  · exact ⟨hm, (joined_redir_out l r S F a b hb ha hs).mp hj, hs, hd⟩
  · exact ⟨hm, (joined_redir_out l r S F a b hb ha hs).mpr hj, hs, hd⟩

lemma edge_eq (l r : E → V) (M S : Finset V) (D F : Finset E) (e : E) :
    weight l r M S (insert e D) F =
      if l e ∈ S ∨ r e ∈ S then weight l r M S D F else 0 := by
  classical
  have hh : valid l r M S (insert e D) F ↔ (l e ∈ S ∨ r e ∈ S) ∧ valid l r M S D F := by
    simp only [valid, Finset.forall_mem_insert]
    tauto
  by_cases h : l e ∈ S ∨ r e ∈ S <;> simp [weight, hh, h]

lemma edge_zero (l r : E → V) (M S : Finset V) (D F : Finset E) (e : E)
    (h : ¬ (l e ∈ S ∧ r e ∈ S)) :
    weight l r M S (insert e D) (insert e F) = 0 := by
  classical
  have hv : ¬ valid l r M S (insert e D) (insert e F) :=
    fun hv => h (hv.2.2.1 e (Finset.mem_insert_self _ _))
  simp [weight, hv]

lemma local_contract (l r : E → V) (M S : Finset V) (D F : Finset E) (e : E)
    (a b : V) (hl : l e = a) (hr : r e = b) (hab : a ≠ b) (hb : b ∉ S) (he : e ∉ F) :
    (weight l r M S (insert e D) F + weight l r M S (insert e D) (insert e F)) +
      (weight l r M (insert b S) (insert e D) F +
        weight l r M (insert b S) (insert e D) (insert e F)) =
      weight l r M S D F + weight l r M (insert b S) D F -
        weight (redir a b ∘ l) (redir a b ∘ r) (M.image (redir a b)) S D F := by
  classical
  rw [edge_eq, edge_eq l r M (insert b S), edge_zero l r M S D F e (by simp [hr, hb])]
  by_cases ha : a ∈ S
  · have hh := valid_in l r M S D F e a b hl hr hb ha
    rw [show weight l r M (insert b S) (insert e D) (insert e F) =
        -weight (redir a b ∘ l) (redir a b ∘ r) (M.image (redir a b)) S D F by
      simp only [weight, hh, Finset.card_insert_of_notMem he, pow_succ]
      split <;> ring]
    simp [hl, hr, ha, sub_eq_add_neg, add_assoc]
  · rw [edge_zero l r M (insert b S) D F e (by simp [hl, hab, ha])]
    have hh := valid_out l r M S D F a b hb ha
    have hw : weight l r M S D F =
        weight (redir a b ∘ l) (redir a b ∘ r) (M.image (redir a b)) S D F := by
      simp only [weight, hh]
    simp [hl, hr, ha, hb, ← hw]

lemma raw_contract (l r : E → V) (U M : Finset V) (D : Finset E) (e : E)
    (he : e ∈ D) (hb : r e ∈ U) (hne : l e ≠ r e) :
    raw l r U M D = raw l r U M (D.erase e) -
      raw (redir (l e) (r e) ∘ l) (redir (l e) (r e) ∘ r)
        (U.erase (r e)) (M.image (redir (l e) (r e))) (D.erase e) := by
  unfold raw
  rw [halves U (r e) hb, halves U (r e) hb]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hs : r e ∉ S := fun h =>
    (Finset.notMem_erase _ _) (Finset.mem_powerset.mp hS h)
  rw [halves D e he, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro F hF
  have hf : e ∉ F := fun h =>
    (Finset.notMem_erase _ _) (Finset.mem_powerset.mp hF h)
  have hh := local_contract l r M S (D.erase e) F e _ _ rfl rfl hne hs hf
  rw [Finset.insert_erase he] at hh
  linarith

lemma raw_loop (l r : E → V) (U M : Finset V) (D : Finset E) (e : E)
    (he : e ∈ D) (hh : l e = r e) : raw l r U M D = 0 := by
  classical
  unfold raw
  apply Finset.sum_eq_zero
  intro S hS
  rw [halves D e he]
  apply Finset.sum_eq_zero
  intro F hF
  have hf : e ∉ F := fun h =>
    (Finset.notMem_erase _ _) (Finset.mem_powerset.mp hF h)
  have hv : valid l r M S D F ↔ valid l r M S D (insert e F) := by
    have hx (c : V → Prop) :
        (∀ z ∈ insert e F, c (l z) ↔ c (r z)) ↔
        (∀ z ∈ F, c (l z) ↔ c (r z)) := by simp [hh]
    have hm (h : valid l r M S D F) : r e ∈ S := by
      simpa [hh] using h.2.2.2 e he
    have hj : joined l r S F ↔ joined l r S (insert e F) := by
      simp only [joined, hx]
    simp only [valid, ← hj, Finset.forall_mem_insert, hh, and_self]
    constructor
    · intro h
      exact ⟨h.1, h.2.1, ⟨hm (by simpa only [valid, hh] using h), h.2.2.1⟩, h.2.2.2⟩
    · exact fun h => ⟨h.1, h.2.1, h.2.2.1.2, h.2.2.2⟩
  simp only [weight, ← hv, Finset.card_insert_of_notMem hf, pow_succ]
  split <;> ring

lemma raw_swap (l r : E → V) (U M : Finset V) (D : Finset E) :
    raw l r U M D = raw r l U M D := by
  classical
  have hv (S : Finset V) (F : Finset E) :
      valid l r M S D F ↔ valid r l M S D F := by
    constructor <;> rintro ⟨hm, ⟨hn, hj⟩, hf, hd⟩ <;>
      exact ⟨hm, ⟨hn, fun c hc => hj c (fun e he => (hc e he).symm)⟩,
        fun e he => (hf e he).symm, fun e he => (hd e he).symm⟩
  simp only [raw, weight, hv]

lemma raw_leaf (l r : E → V) (U M : Finset V) (D : Finset E) (e : E)
    (he : e ∈ D) (hb : r e ∈ U) (hne : l e ≠ r e) (hm : M.Nonempty) (hbm : r e ∉ M)
    (hh : ∀ f ∈ D.erase e, l f ≠ r e ∧ r f ≠ r e) : raw l r U M D = 0 := by
  classical
  rw [raw_contract l r U M D e he hb hne, sub_eq_zero]
  let a := l e
  let b := r e
  have hM : M.image (redir a b) = M := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [redir, b, ne_of_mem_of_not_mem hy hbm] using hy
    · intro hx
      exact ⟨x, hx, by simp [redir, b, ne_of_mem_of_not_mem hx hbm]⟩
  change raw l r U M (D.erase e) =
    raw (redir a b ∘ l) (redir a b ∘ r) (U.erase b) (M.image (redir a b)) (D.erase e)
  rw [hM]
  unfold raw
  rw [halves U b hb]
  apply Finset.sum_congr rfl
  intro S hS
  have hz : (∑ F ∈ (D.erase e).powerset, weight l r M (insert b S) (D.erase e) F) = 0 := by
    apply Finset.sum_eq_zero
    intro F hF
    have hnv : ¬ valid l r M (insert b S) (D.erase e) F := by
      intro hv
      obtain ⟨x, hx⟩ := hm
      have hh' := hv.2.1.2 (· = b) (fun f hf => by
        obtain ⟨h1, h2⟩ := hh f (Finset.mem_powerset.mp hF hf)
        simp [b, h1, h2]) b (Finset.mem_insert_self _ _) x (hv.1 hx)
      exact hbm (by simpa only [hh'.mp rfl, b] using hx)
    simp [weight, hnv]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro F hF
  have hl (f) (hf : f ∈ D.erase e) : (redir a b ∘ l) f = l f := by
    simp [Function.comp_def, redir, b, (hh f hf).1]
  have hr (f) (hf : f ∈ D.erase e) : (redir a b ∘ r) f = r f := by
    simp [Function.comp_def, redir, b, (hh f hf).2]
  have hv : valid l r M S (D.erase e) F ↔
      valid (redir a b ∘ l) (redir a b ∘ r) M S (D.erase e) F := by
    have hF' := Finset.mem_powerset.mp hF
    have hc (c : V → Prop) :
        (∀ f ∈ F, c ((redir a b ∘ l) f) ↔ c ((redir a b ∘ r) f)) ↔
          (∀ f ∈ F, c (l f) ↔ c (r f)) := by
      constructor <;> intro h f hf <;>
        simpa only [hl f (hF' hf), hr f (hF' hf)] using h f hf
    have h₁ : (∀ f ∈ F, (redir a b ∘ l) f ∈ S ∧ (redir a b ∘ r) f ∈ S) ↔
        (∀ f ∈ F, l f ∈ S ∧ r f ∈ S) := by
      constructor <;> intro h f hf <;>
        simpa only [hl f (hF' hf), hr f (hF' hf)] using h f hf
    have h₂ : (∀ f ∈ D.erase e, (redir a b ∘ l) f ∈ S ∨ (redir a b ∘ r) f ∈ S) ↔
        (∀ f ∈ D.erase e, l f ∈ S ∨ r f ∈ S) := by
      constructor <;> intro h f hf <;> simpa only [hl f hf, hr f hf] using h f hf
    simp only [valid, joined, hc, h₁, h₂]
  simp only [weight, hv]

lemma disconnected_witness (l r : E → V) (U M S : Finset V) (D F : Finset E)
    (hs : S ⊆ U) (hf : F ⊆ D) (hv : valid l r M S D F)
    (hj : ¬ joined l r U D) :
    ∃ b ∈ U, b ∉ M ∧ ∀ f ∈ D, l f ≠ b ∧ r f ≠ b := by
  classical
  obtain ⟨v, hvS⟩ := hv.2.1.1
  have hU : U.Nonempty := ⟨v, hs hvS⟩
  simp only [joined, hU, true_and, not_forall] at hj
  obtain ⟨c, hc, x, hx, y, hy, hxy⟩ := hj
  have hconst (z) (hz : z ∈ S) : c z ↔ c v :=
    hv.2.1.2 c (fun f h => hc f (hf h)) z hz v hvS
  have hex : ∃ z ∈ U, ¬ (c z ↔ c v) := by
    by_cases h : c x ↔ c v
    · exact ⟨y, hy, fun h' => hxy (h.trans h'.symm)⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨b, hb, hbc⟩ := hex
  refine ⟨b, hb, fun h => hbc (hconst _ (hv.1 h)), ?_⟩
  intro f hfd
  have h₁ : c (l f) ↔ c v := by
    rcases hv.2.2.2 f hfd with h | h
    · exact hconst _ h
    · exact (hc f hfd).trans (hconst _ h)
  have h₂ := (hc f hfd).symm.trans h₁
  exact ⟨fun h => hbc (h ▸ h₁), fun h => hbc (h ▸ h₂)⟩

lemma raw_nonneg (l r : E → V) (U M : Finset V) (D : Finset E)
    (hm : M.Nonempty) (hj : joined l r U D)
    (hu : ∀ f ∈ D, l f ∈ U ∧ r f ∈ U) :
    0 ≤ (-1 : ℤ) ^ (U.card + 1) * raw l r U M D := by
  classical
  induction D using Finset.strongInductionOn generalizing l r U M with
  | _ D ih =>
    by_cases hD : D.Nonempty
    · obtain ⟨e, he⟩ := hD
      by_cases hne : l e = r e
      · rw [raw_loop l r U M D e he hne, mul_zero]
      have hsm := Finset.erase_ssubset he
      have hsub := Finset.erase_subset e D
      have ha := (hu e he).1
      have hb := (hu e he).2
      by_cases hd : joined l r U (D.erase e)
      · have hd0 := ih _ hsm l r U M hm hd (fun f hf => hu f (hsub hf))
        have hc := (joined_redir l r (U.erase (r e)) (D.erase e) e (l e) (r e)
          rfl rfl (Finset.notMem_erase _ _) (Finset.mem_erase.mpr ⟨hne, ha⟩)).mp (by
            simpa only [Finset.insert_erase hb, Finset.insert_erase he] using hj)
        have hmem (x) (hx : x ∈ U) : redir (l e) (r e) x ∈ U.erase (r e) := by
          by_cases h : x = r e <;> simp [redir, h, hne, ha, hx]
        have hc0 := ih _ hsm (redir (l e) (r e) ∘ l) (redir (l e) (r e) ∘ r)
          (U.erase (r e)) (M.image (redir (l e) (r e)))
          (hm.image (redir (l e) (r e))) hc
          (fun f hf => ⟨hmem _ (hu f (hsub hf)).1, hmem _ (hu f (hsub hf)).2⟩)
        have hcard : U.card = (U.erase (r e)).card + 1 := by
          have := Finset.card_erase_add_one hb
          omega
        have hsign : (-1 : ℤ) ^ (U.card + 1) = -((-1 : ℤ) ^ ((U.erase (r e)).card + 1)) := by
          rw [hcard, pow_succ]
          ring
        rw [raw_contract l r U M D e he hb hne, mul_sub]
        have hneg : 0 ≤ -((-1 : ℤ) ^ (U.card + 1) *
          raw (redir (l e) (r e) ∘ l) (redir (l e) (r e) ∘ r)
            (U.erase (r e)) (M.image (redir (l e) (r e))) (D.erase e)) := by
          rw [hsign, neg_mul, neg_neg]
          exact hc0
        linarith
      · by_cases hv : ∃ S ∈ U.powerset, ∃ F ∈ (D.erase e).powerset,
            valid l r M S (D.erase e) F
        · obtain ⟨S, hS, F, hF, hv⟩ := hv
          obtain ⟨b, hbU, hbM, hleaf⟩ := disconnected_witness l r U M S (D.erase e) F
            (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hF) hv hd
          have hh : l e = b ∨ r e = b := by
            by_contra hn
            push_neg at hn
            have hz := hj.2 (· = b) (fun f hf => by
              by_cases h : f = e
              · subst f
                simp [hn.1, hn.2]
              · obtain ⟨h1, h2⟩ := hleaf f (Finset.mem_erase.mpr ⟨h, hf⟩)
                simp [h1, h2]) (l e) ha b hbU
            exact hn.1 (hz.mpr rfl)
          rcases hh with h | h
          · subst b
            rw [raw_swap, raw_leaf r l U M D e he ha (Ne.symm hne) hm hbM
              (fun f hf => (hleaf f hf).symm), mul_zero]
          · subst b
            rw [raw_leaf l r U M D e he hb hne hm hbM hleaf, mul_zero]
        · have hz : raw l r U M (D.erase e) = 0 := by
            unfold raw
            apply Finset.sum_eq_zero
            intro S hS
            apply Finset.sum_eq_zero
            intro F hF
            exact if_neg (fun h => hv ⟨S, hS, F, hF, h⟩)
          have hc := (joined_redir l r (U.erase (r e)) (D.erase e) e (l e) (r e)
            rfl rfl (Finset.notMem_erase _ _) (Finset.mem_erase.mpr ⟨hne, ha⟩)).mp (by
              simpa only [Finset.insert_erase hb, Finset.insert_erase he] using hj)
          have hmem (x) (hx : x ∈ U) : redir (l e) (r e) x ∈ U.erase (r e) := by
            by_cases h : x = r e <;> simp [redir, h, hne, ha, hx]
          have hc0 := ih _ hsm (redir (l e) (r e) ∘ l) (redir (l e) (r e) ∘ r)
            (U.erase (r e)) (M.image (redir (l e) (r e)))
            (hm.image (redir (l e) (r e))) hc
            (fun f hf => ⟨hmem _ (hu f (hsub hf)).1, hmem _ (hu f (hsub hf)).2⟩)
          have hcard := Finset.card_erase_add_one hb
          have hsign : (-1 : ℤ) ^ (U.card + 1) =
              -((-1 : ℤ) ^ ((U.erase (r e)).card + 1)) := by
            rw [← hcard, pow_succ]
            ring
          simpa [raw_contract l r U M D e he hb hne, hz, hsign] using hc0
    · have hD0 := Finset.not_nonempty_iff_eq_empty.mp hD
      subst D
      obtain ⟨v, hv⟩ := hj.1
      have hU : U = {v} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => (hj.2 (· = v) (by simp) x hx v hv).mpr rfl,
          fun h => h.symm ▸ hv⟩
      rw [hU]
      simp only [Finset.card_singleton, show (1 + 1 : ℕ) = 2 by decide, neg_one_sq, one_mul]
      unfold raw
      apply Finset.sum_nonneg
      intro S hS
      simp only [Finset.powerset_empty, Finset.sum_singleton, weight, Finset.card_empty, pow_zero]
      split <;> norm_num

lemma constant_iff {W : Type} (G : SimpleGraph W) :
    G.Preconnected ↔
      ∀ c : W → Prop, (∀ x y, G.Adj x y → (c x ↔ c y)) → ∀ x y, c x ↔ c y := by
  constructor
  · intro h c hc x y
    obtain ⟨p⟩ := h x y
    induction p with
    | nil => rfl
    | cons h p ih => exact (hc _ _ h).trans ih
  · intro h x y
    exact (h (G.Reachable x) (fun u v huv => ⟨fun p => p.trans huv.reachable,
      fun p => p.trans huv.reachable.symm⟩) x y).mp ⟨.nil⟩

noncomputable def ends (e : Sym2 V) : V × V :=
  Classical.choose (Sym2.ind (f := fun z => ∃ p : V × V, s(p.1,p.2) = z)
    (fun x y => ⟨(x,y), rfl⟩) e)

lemma ends_eq (e : Sym2 V) : s((ends e).1,(ends e).2) = e :=
  Classical.choose_spec (Sym2.ind (f := fun z => ∃ p : V × V, s(p.1,p.2) = z)
    (fun x y => ⟨(x,y), rfl⟩) e)

variable [Fintype V] (G : SimpleGraph V)

noncomputable abbrev L (e : G.edgeSet) : V := (ends e.val).1
noncomputable abbrev R (e : G.edgeSet) : V := (ends e.val).2

lemma ends_adj (e : G.edgeSet) : G.Adj (L G e) (R G e) :=
  G.mem_edgeSet.mp ((ends_eq e.val).symm ▸ e.property)

noncomputable def cs (C : G.Subgraph) : Finset V := by
  classical
  exact C.verts.toFinset

noncomputable def cf (C : G.Subgraph) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => e.val ∈ C.edgeSet)

lemma mem_cs (C : G.Subgraph) (x : V) : x ∈ cs G C ↔ x ∈ C.verts := by
  classical
  simp [cs]

lemma mem_cf (C : G.Subgraph) (e : G.edgeSet) :
    e ∈ cf G C ↔ C.Adj (L G e) (R G e) := by
  classical
  simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, ← SimpleGraph.Subgraph.mem_edgeSet]
  exact (congrArg (· ∈ C.edgeSet) (ends_eq e.val)).symm.to_iff

lemma edge_orient (C : G.Subgraph) (x y : V) (h : G.Adj x y)
    (p : V → V → Prop) (hp : ∀ u v, p u v ↔ p v u)
    (hh : p (L G ⟨s(x,y), G.mem_edgeSet.mpr h⟩) (R G ⟨s(x,y), G.mem_edgeSet.mpr h⟩)) :
    p x y := by
  rcases Sym2.eq_iff.mp (ends_eq (s(x,y))) with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simpa only [L, R, hl, hr] using hh
  · exact (hp y x).mp (by simpa only [L, R, hl, hr] using hh)

open Classical in
lemma joined_top (hc : G.Connected) :
    joined (L G) (R G) (Finset.univ : Finset V) (Finset.univ : Finset G.edgeSet) := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  refine ⟨⟨v, Finset.mem_univ _⟩, ?_⟩
  intro c he x hx y hy
  refine (constant_iff G).mp hc.preconnected c (fun u v huv => ?_) x y
  exact edge_orient G ⊤ u v huv (fun a b => c a ↔ c b) (fun _ _ => iff_comm)
    (he _ (Finset.mem_univ _))

lemma joined_cf (C : G.Subgraph) :
    joined (L G) (R G) (cs G C) (cf G C) ↔ C.coe.Connected := by
  classical
  constructor
  · rintro ⟨⟨v, hv⟩, hj⟩
    letI : Nonempty C.verts := ⟨⟨v, (mem_cs G C v).mp hv⟩⟩
    refine ⟨(constant_iff C.coe).mpr ?_⟩
    intro c he x y
    let d (v : V) : Prop := ∃ h : v ∈ C.verts, c ⟨v,h⟩
    have hd (z : C.verts) : d z.val ↔ c z := ⟨fun ⟨h,hc⟩ => hc, fun hc => ⟨z.property,hc⟩⟩
    have hh := hj d (fun e ef => by
      have ha := (mem_cf G C e).mp ef
      exact (hd ⟨_, C.edge_vert ha⟩).trans
        ((he ⟨_, C.edge_vert ha⟩ ⟨_, C.edge_vert (C.symm.symm _ _ ha)⟩ ha).trans
          (hd ⟨_, C.edge_vert (C.symm.symm _ _ ha)⟩).symm))
      x.val ((mem_cs G C _).mpr x.property) y.val ((mem_cs G C _).mpr y.property)
    exact (hd x).symm.trans (hh.trans (hd y))
  · intro h
    obtain ⟨v⟩ := h.nonempty
    refine ⟨⟨v.val, (mem_cs G C _).mpr v.property⟩, ?_⟩
    intro c he x hx y hy
    refine (constant_iff C.coe).mp h.preconnected (fun x => c x.val) (fun u v huv => ?_)
      ⟨x, (mem_cs G C _).mp hx⟩ ⟨y, (mem_cs G C _).mp hy⟩
    have hg := C.adj_sub huv
    let e : G.edgeSet := ⟨s(u.val,v.val), G.mem_edgeSet.mpr hg⟩
    apply edge_orient G C u.val v.val hg (fun a b => c a ↔ c b) (fun _ _ => iff_comm)
    apply he
    simp [cf, e, SimpleGraph.Subgraph.mem_edgeSet.mpr huv]

open Classical in
lemma valid_cf (C : G.Subgraph) (M : Finset V) :
    valid (L G) (R G) M (cs G C) Finset.univ (cf G C) ↔
      IsCore C ∧ M ⊆ cs G C := by
  classical
  rw [valid, joined_cf]
  constructor
  · rintro ⟨hm, hc, _, hv⟩
    refine ⟨⟨hc, fun x y h => ?_⟩, hm⟩
    exact edge_orient G C x y h (fun a b => a ∈ C.verts ∨ b ∈ C.verts) (fun _ _ => or_comm)
      (by simpa only [mem_cs] using hv ⟨s(x,y), G.mem_edgeSet.mpr h⟩ (Finset.mem_univ _))
  · rintro ⟨⟨hc,hv⟩,hm⟩
    refine ⟨hm,hc,fun e he => ?_, fun e _ => ?_⟩
    · have h := (mem_cf G C e).mp he
      exact ⟨(mem_cs G C _).mpr (C.edge_vert h), (mem_cs G C _).mpr (C.edge_vert (C.symm.symm _ _ h))⟩
    · simpa only [mem_cs] using hv _ _ (ends_adj G e)

def mkSub (S : Finset V) (F : Finset G.edgeSet)
    (hs : ∀ e ∈ F, L G e ∈ S ∧ R G e ∈ S) : G.Subgraph where
  verts := S
  Adj x y := ∃ e ∈ F, e.val = s(x,y)
  adj_sub := by
    rintro x y ⟨e, he, hh⟩
    exact G.mem_edgeSet.mp (hh ▸ e.property)
  edge_vert := by
    rintro x y ⟨e, he, hh⟩
    rcases Sym2.eq_iff.mp ((ends_eq e.val).trans hh) with h | h
    · exact h.1 ▸ (hs e he).1
    · exact h.2 ▸ (hs e he).2
  symm := by
    constructor
    rintro x y ⟨e, he, hh⟩
    exact ⟨e, he, hh.trans Sym2.eq_swap⟩

lemma cs_mk (S : Finset V) (F : Finset G.edgeSet) (hs) :
    cs G (mkSub G S F hs) = S := by
  classical
  ext x
  exact mem_cs G _ x

lemma cf_mk (S : Finset V) (F : Finset G.edgeSet) (hs) :
    cf G (mkSub G S F hs) = F := by
  classical
  ext e
  rw [mem_cf]
  change (∃ f ∈ F, f.val = s((ends e.val).1,(ends e.val).2)) ↔ e ∈ F
  rw [ends_eq]
  exact ⟨fun ⟨f,hf,he⟩ => Subtype.ext he ▸ hf, fun h => ⟨e,h,rfl⟩⟩

lemma cs_card (C : G.Subgraph) : (cs G C).card = C.verts.ncard := by
  classical
  simpa only [cs, Set.coe_toFinset] using (Set.ncard_coe_finset (cs G C)).symm

lemma cf_card (C : G.Subgraph) : (cf G C).card = C.edgeSet.ncard := by
  classical
  have he : (cf G C).image Subtype.val = C.edgeSet.toFinset := by
    ext x
    simp only [cf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    exact ⟨fun ⟨e,h,he⟩ => he ▸ h, fun h => ⟨⟨x,C.edgeSet_subset h⟩,h,rfl⟩⟩
  have hn := Set.ncard_coe_finset (C.edgeSet.toFinset)
  rw [Set.coe_toFinset, ← he, Finset.card_image_of_injective _ Subtype.val_injective] at hn
  exact hn.symm

open Classical in
lemma raw_eq (M : Finset V) :
    raw (L G) (R G) Finset.univ M Finset.univ =
      ∑ C : G.Subgraph, if IsCore C ∧ M ⊆ cs G C then (-1 : ℤ) ^ C.edgeSet.ncard else 0 := by
  classical
  rw [raw, ← Finset.sum_product _ _ (fun p : Finset V × Finset G.edgeSet =>
    weight (L G) (R G) M p.1 Finset.univ p.2)]
  simp only [weight]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun C _ => (cs G C, cf G C))
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_powerset.mpr (Finset.subset_univ _)⟩,
      (valid_cf G C M).mpr hC⟩
  · intro C hc B hb he
    have hS : cs G C = cs G B := congrArg Prod.fst he
    have hF : cf G C = cf G B := congrArg Prod.snd he
    apply SimpleGraph.Subgraph.ext
    · ext x
      rw [← mem_cs G C, ← mem_cs G B, hS]
    · funext x y
      apply propext
      have hh : ∀ (T : G.Subgraph) (h : G.Adj x y),
          (⟨s(x,y), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∈ cf G T ↔ T.Adj x y := by
        intro T h
        simp [cf, SimpleGraph.Subgraph.mem_edgeSet]
      exact ⟨fun h => (hh B (C.adj_sub h)).mp (hF ▸ (hh C (C.adj_sub h)).mpr h),
        fun h => (hh C (B.adj_sub h)).mp (hF.symm ▸ (hh B (B.adj_sub h)).mpr h)⟩
  · rintro ⟨S,F⟩ h
    have hv := (Finset.mem_filter.mp h).2
    let C := mkSub G S F hv.2.2.1
    have hS : cs G C = S := cs_mk G S F _
    have hF : cf G C = F := cf_mk G S F _
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (valid_cf G C M).mp ?_⟩,
      Prod.ext hS hF⟩
    simpa only [hS,hF] using hv
  · intro C _
    rw [cf_card]

lemma tuple_sum (k : ℕ) (S : Finset V) :
    (∑ f : Fin k → V, if ∀ i, f i ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) ^ k := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : (Finset.univ.filter (fun f : Fin k → V => ∀ i, f i ∈ S)).card = S.card ^ k := by
    let T := Finset.univ.filter (fun f : Fin k → V => ∀ i, f i ∈ S)
    let e : (↑T : Type) ≃ (Fin k → (↑S : Type)) :=
      { toFun := fun f i => ⟨f.val i, (Finset.mem_filter.mp f.property).2 i⟩
        invFun := fun f => ⟨fun i => (f i).val, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun i => (f i).property⟩⟩
        left_inv := fun f => Subtype.ext rfl
        right_inv := fun f => funext (fun i => Subtype.ext rfl) }
    simpa [Fintype.card_fun] using Fintype.card_congr e
  rw [h, Nat.cast_pow]

end CoreProof

open CoreProof

theorem OMA.solution : type_of% @OMA.S_mo_143710.main := by
  classical
  intro V inst G hG k hk
  let marks (f : Fin k → V) : Finset V := Finset.univ.image f
  have hpos (f : Fin k → V) :
      0 ≤ (-1 : ℤ) ^ (Fintype.card V + 1) *
        raw (L G) (R G) Finset.univ (marks f) Finset.univ := by
    have hn : (marks f).Nonempty :=
      ⟨f ⟨0,hk⟩, Finset.mem_image.mpr ⟨⟨0,hk⟩, Finset.mem_univ _, rfl⟩⟩
    simpa only [Finset.card_univ] using
      raw_nonneg (L G) (R G) Finset.univ (marks f) Finset.univ hn
        (joined_top G hG) (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have heq : coreSum G k = ∑ f : Fin k → V,
      (-1 : ℤ) ^ (Fintype.card V + 1) * raw (L G) (R G) Finset.univ (marks f) Finset.univ := by
    unfold coreSum
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [raw_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro C hC
    by_cases hc : IsCore C
    · simp only [hc, true_and, if_true]
      have hh (f : Fin k → V) : marks f ⊆ cs G C ↔ ∀ i, f i ∈ cs G C := by
        simp [marks, Finset.image_subset_iff]
      simp_rw [hh, show ∀ p : Prop, ∀ [Decidable p], (if p then (-1 : ℤ) ^ C.edgeSet.ncard else 0) =
        (if p then 1 else 0) * (-1 : ℤ) ^ C.edgeSet.ncard by
          intro p dp
          by_cases h : p <;> simp [h]]
      rw [← Finset.sum_mul, tuple_sum, cs_card]
    · simp [hc]
  rw [heq]
  exact Finset.sum_nonneg (fun f _ => hpos f)
