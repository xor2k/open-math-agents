import OMAStatements.S_mo_200762

open OMA.S_mo_200762

namespace Mo200762

def spell {n : ℕ} (ws : List (List (Letter n))) : List (Letter n) :=
  (ws.map fun w => w ++ bar w).flatten

def Pack (α : Type) (N : ℕ) :=
  {ws : List (List α) // (∀ w ∈ ws, w ≠ []) ∧ ws.flatten.length = N}

lemma bar_append {n : ℕ} (u v : List (Letter n)) :
    bar (u ++ v) = bar v ++ bar u := by
  simp [bar]

lemma spell_length {n : ℕ} (ws : List (List (Letter n))) :
    (spell ws).length = 2 * ws.flatten.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp [spell, bar] at ih ⊢
    omega

lemma flatten_nonempty {α : Type} {w : List α} {ws : List (List α)}
    (h : ∀ v ∈ w :: ws, v ≠ []) : 0 < (w :: ws).flatten.length := by
  have hw := List.length_pos_iff.mpr (h w (by simp))
  simp
  omega

lemma spell_mk {n : ℕ} (ws : List (List (Letter n))) :
    FreeGroup.mk (spell ws) = 1 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change FreeGroup.mk ((w ++ bar w) ++ spell ws) = 1
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ih, mul_one]
    have h : bar w = FreeGroup.invRev w := rfl
    rw [h]
    have hi : FreeGroup.mk (FreeGroup.invRev w) = (FreeGroup.mk w)⁻¹ := by
      exact FreeGroup.toWord_inj.mp rfl
    rw [hi, mul_inv_cancel]

lemma mem_words {n N : ℕ} {t : List (Letter n)} :
    t ∈ T2N n N ↔ t.length = 2 * N ∧ FreeGroup.mk t = 1 := by
  classical
  simp only [T2N, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, h⟩
    exact ⟨by simp, h⟩
  · rintro ⟨hl, hm⟩
    exact ⟨⟨fun i => t[Fin.cast hl.symm i], by
      apply List.ext_getElem
      · simpa using hl.symm
      · intro i hi hj
        simp⟩, hm⟩

def extend {α : Type} (a : α) (cut : Bool) : List (List α) → List (List α)
  | [] => [[a]]
  | w :: ws => if cut then [a] :: w :: ws else (a :: w) :: ws

def packExtend {α : Type} {N : ℕ} (a : α) (cut : Bool) (p : Pack α N) :
    Pack α (N + 1) := by
  refine ⟨extend a cut p.val, ?_⟩
  have hp := p.property
  cases h : p.val with
  | nil => simpa [h, extend] using hp.2.symm
  | cons w ws =>
    rw [h] at hp
    cases cut <;> simp_all [extend]

lemma pack_pos {α : Type} {N : ℕ} (p : Pack α (N + 1)) : p.val ≠ [] := by
  intro h
  have hp := p.property.2
  simp [h] at hp

noncomputable def packOne (α : Type) : α ≃ Pack α 1 :=
  Equiv.ofBijective (fun a => ⟨[[a]], by simp⟩) (by
    constructor
    · intro a b h
      simpa using congrArg Subtype.val h
    · intro p
      have hp := p.property
      cases h : p.val with
      | nil => exact (pack_pos p h).elim
      | cons w ws =>
        rw [h] at hp
        cases w with
        | nil => exact (hp.1 [] (by simp) rfl).elim
        | cons a r =>
          refine ⟨a, Subtype.ext ?_⟩
          simp only [List.flatten_cons, List.length_append, List.length_cons] at hp
          have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
          have hs : ws = [] := by
            cases ws with
            | nil => rfl
            | cons v vs =>
              have ht : 0 < (v :: vs).flatten.length := flatten_nonempty
                (fun u hu => hp.1 u (List.mem_cons_of_mem _ hu))
              omega
          simp [h, hr, hs])

noncomputable def packStep (α : Type) (N : ℕ) :
    (α × Bool × Pack α (N + 1)) ≃ Pack α (N + 2) :=
  Equiv.ofBijective (fun x => packExtend x.1 x.2.1 x.2.2) (by
    constructor
    · rintro ⟨a, b, p⟩ ⟨a', b', p'⟩ e
      have h := congrArg Subtype.val e
      change extend a b p.val = extend a' b' p'.val at h
      have hp := p.property.1
      have hp' := p'.property.1
      cases ep : p.val with
      | nil => exact (pack_pos p ep).elim
      | cons w ws =>
        cases ep' : p'.val with
        | nil => exact (pack_pos p' ep').elim
        | cons w' ws' =>
          have hw := hp w (by simp [ep])
          have hw' := hp' w' (by simp [ep'])
          cases b <;> cases b' <;> simp [extend, ep, ep'] at h
          · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
            rw [show p = p' from Subtype.ext (ep.trans ep'.symm)]
          · exact (hw h.1.2).elim
          · exact (hw' h.1.2).elim
          · rcases h with ⟨rfl, rfl, rfl⟩
            rw [show p = p' from Subtype.ext (ep.trans ep'.symm)]
    · intro p
      have hp := p.property
      cases ep : p.val with
      | nil => exact (pack_pos p ep).elim
      | cons w ws =>
        rw [ep] at hp
        cases w with
        | nil => exact (hp.1 [] (by simp) rfl).elim
        | cons a r =>
          have hl : (r ++ ws.flatten).length = N + 1 := by
            have := hp.2
            simp at this ⊢
            omega
          cases r with
          | nil =>
            have hs : ws.flatten.length = N + 1 := by simpa using hl
            let q : Pack α (N + 1) :=
              ⟨ws, fun v hv => hp.1 v (List.mem_cons_of_mem _ hv), hs⟩
            refine ⟨(a, true, q), Subtype.ext ?_⟩
            change extend a true ws = p.val
            rw [ep]
            cases ws <;> simp_all [extend]
          | cons b r =>
            let q : Pack α (N + 1) := ⟨(b :: r) :: ws, by
              constructor
              · intro v hv
                rcases List.mem_cons.mp hv with rfl | hv
                · simp
                · exact hp.1 v (List.mem_cons_of_mem _ hv)
              · exact hl⟩
            exact ⟨(a, false, q), Subtype.ext (by simpa [packExtend, extend, q] using ep.symm)⟩)

lemma pack_finite (α : Type) [Finite α] (N : ℕ) : Finite (Pack α (N + 1)) := by
  induction N with
  | zero => exact Finite.of_equiv α (packOne α)
  | succ N ih => exact Finite.of_equiv (α × Bool × Pack α (N + 1)) (packStep α N)

lemma pack_card (α : Type) [Finite α] (N : ℕ) :
    Nat.card (Pack α (N + 1)) = 2 ^ N * Nat.card α ^ (N + 1) := by
  induction N with
  | zero =>
    rw [← Nat.card_congr (packOne α)]
    simp
  | succ N ih =>
    rw [← Nat.card_congr (packStep α N), Nat.card_prod, Nat.card_prod, ih]
    have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    rw [hb]
    simp only [pow_succ]
    ring

lemma card_triv {n : ℕ} (t : List (Letter n)) :
    tau t = Nat.card (Trivializations t) := by
  rfl

def forget {α : Type} {N : ℕ} (p : Pack α N) : Pack Unit N :=
  ⟨p.val.map (List.map fun _ => ()), by
    constructor
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      simpa using p.property.1 v hv
    · have h : ∀ ws : List (List α),
          (ws.map (List.map fun _ => ())).flatten.length = ws.flatten.length := by
        intro ws
        induction ws with
        | nil => rfl
        | cons w ws ih => simp [ih]
      exact (h _).trans p.property.2⟩

lemma spell_inj_of_shape {n : ℕ} {u v : List (List (Letter n))}
    (hs : u.map (List.map fun _ => ()) = v.map (List.map fun _ => ()))
    (ht : spell u = spell v) : u = v := by
  induction u generalizing v with
  | nil => simpa using hs
  | cons w ws ih =>
    cases v with
    | nil => simp at hs
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq] at hs
      have hl : w.length = z.length := by
        simpa using congrArg List.length hs.1
      change (w ++ bar w) ++ spell ws = (z ++ bar z) ++ spell zs at ht
      obtain ⟨hb, hr⟩ := List.append_inj ht (by simp [bar, hl])
      obtain ⟨hw, _⟩ := List.append_inj hb hl
      rw [hw, ih hs.2 hr]

def asPack {n N : ℕ} (t : List (Letter n)) (ht : t.length = 2 * N)
    (x : Trivializations t) : Pack (Letter n) N :=
  ⟨x.val, x.property.1, by
    have h := spell_length x.val
    have he : spell x.val = t := x.property.2
    rw [he, ht] at h
    omega⟩

lemma asPack_injective {n N : ℕ} {t : List (Letter n)} (ht : t.length = 2 * N) :
    Function.Injective (asPack t ht) := by
  intro x y h
  exact Subtype.ext (congrArg (fun p : Pack (Letter n) N => p.val) h)

lemma bound {n N : ℕ} {t : List (Letter n)} (ht : t.length = 2 * (N + 1)) :
    tau t ≤ 2 ^ N := by
  let f : Trivializations t → Pack Unit (N + 1) := fun x => forget (asPack t ht x)
  have hi : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply spell_inj_of_shape (congrArg Subtype.val e)
    exact x.property.2.trans y.property.2.symm
  have := pack_finite Unit N
  have h := Nat.card_le_card_of_injective f hi
  rw [pack_card] at h
  simpa [card_triv, Nat.card_eq_fintype_card] using h

def wordFiber (n N : ℕ) :=
  Σ t : ↥(T2N n N), ↥(Trivializations t.val)

def fiberEquiv (n N : ℕ) : Pack (Letter n) N ≃ wordFiber n N where
  toFun p :=
    ⟨⟨spell p.val, mem_words.mpr ⟨(spell_length _).trans (by rw [p.property.2]), spell_mk _⟩⟩,
      ⟨p.val, p.property.1, rfl⟩⟩
  invFun x := asPack x.1.val (mem_words.mp x.1.property).1 x.2
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨t, ht⟩, ⟨ws, hn, he⟩⟩
    change spell ws = t at he
    subst t
    rfl

lemma moment (n N : ℕ) :
    ∑ t ∈ T2N n (N + 1), tau t = 2 ^ N * (2 * n) ^ (N + 1) := by
  classical
  have := pack_finite (Letter n) N
  have : ∀ t : ↥(T2N n (N + 1)), Fintype (Trivializations t.val) := fun t =>
    have := Finite.of_injective _ (asPack_injective (mem_words.mp t.property).1)
    Fintype.ofFinite _
  have h := Nat.card_congr (fiberEquiv n (N + 1))
  rw [pack_card, Nat.card_eq_fintype_card (α := Letter n)] at h
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm n 2] at h
  rw [h]
  change _ = Nat.card (Σ t : ↥(T2N n (N + 1)), ↥(Trivializations t.val))
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc
    _ = ∑ t : ↥(T2N n (N + 1)), tau t.val :=
      (Finset.sum_attach (T2N n (N + 1)) (fun t => tau t)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [card_triv, Nat.card_eq_fintype_card]

def flip {n : ℕ} (a : Letter n) : Letter n := (a.1, !a.2)

lemma flip_flip {n : ℕ} (a : Letter n) : flip (flip a) = a := by
  cases a
  simp [flip]

lemma bar_pair {n : ℕ} (a : Letter n) : bar [a, flip a] = [a, flip a] := by
  change [flip (flip a), flip a] = _
  rw [flip_flip]

def alternating {n : ℕ} (a : Letter n) (k : ℕ) : List (Letter n) :=
  (List.replicate k [a, flip a]).flatten

lemma alternating_add {n : ℕ} (a : Letter n) (k l : ℕ) :
    alternating a (k + l) = alternating a k ++ alternating a l := by
  simp only [alternating, List.replicate_add, List.flatten_append]

def half {n : ℕ} (a : Letter n) : ℕ → List (Letter n)
  | 0 => []
  | 1 => [a]
  | k + 2 => [a, flip a] ++ half a k

lemma half_length {n : ℕ} (a : Letter n) (k : ℕ) : (half a k).length = k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih _ => simp [half, ih]

lemma half_full {n : ℕ} (a : Letter n) (k : ℕ) :
    half a k ++ bar (half a k) = alternating a k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih _ =>
    calc
      _ = [a, flip a] ++ (half a k ++ bar (half a k)) ++ [a, flip a] := by
        rw [half, bar_append, bar_pair]
        simp only [List.append_assoc]
      _ = alternating a ((1 + k) + 1) := by
        rw [alternating_add, alternating_add, ih]
        rfl
      _ = _ := by congr 1; omega

lemma alternating_length {n : ℕ} (a : Letter n) (k : ℕ) :
    (alternating a k).length = 2 * k := by
  rw [← half_full]
  simp [bar, half_length]
  omega

lemma spell_halves {n : ℕ} (a : Letter n) (ws : List (List Unit)) :
    spell (ws.map fun w => half a w.length) = alternating a ws.flatten.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (half a w.length ++ bar (half a w.length)) ++
      spell (ws.map fun v => half a v.length) = alternating a ((w :: ws).flatten.length)
    rw [half_full, ih, List.flatten_cons, List.length_append, alternating_add]

lemma map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro u
  induction u with
  | nil => intro v h; simpa using h
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf h.1, ih h.2]

lemma achieved {n : ℕ} (a : Letter n) (N : ℕ) :
    ∃ t ∈ T2N n (N + 1), tau t = 2 ^ N := by
  let t := alternating a (N + 1)
  have ht : t.length = 2 * (N + 1) := alternating_length _ _
  refine ⟨t, mem_words.mpr ⟨ht, ?_⟩, le_antisymm (bound ht) ?_⟩
  · rw [show t = half a (N + 1) ++ bar (half a (N + 1)) from (half_full _ _).symm]
    simpa [spell] using spell_mk [half a (N + 1)]
  · let f : Pack Unit (N + 1) → Trivializations t := fun p =>
      ⟨p.val.map fun w => half a w.length, by
        constructor
        · intro w hw he
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          have hl := half_length a v.length
          rw [he] at hl
          exact p.property.1 v hv (List.length_eq_zero_iff.mp hl.symm)
        · exact (spell_halves a p.val).trans (congrArg (alternating a) p.property.2)⟩
    have hi : Function.Injective f := by
      intro p q e
      apply Subtype.ext
      apply map_inj (f := fun w : List Unit => half a w.length) ?_
        (congrArg (fun x : Trivializations t => x.val) e)
      intro u v huv
      apply List.ext_getElem
      · simpa only [half_length] using congrArg List.length huv
      · intros
        exact Subsingleton.elim _ _
    have := pack_finite (Letter n) N
    have := Finite.of_injective _ (asPack_injective ht)
    have h := Nat.card_le_card_of_injective f hi
    rw [pack_card] at h
    simpa [card_triv, Nat.card_eq_fintype_card] using h

lemma vanishes {n : ℕ} (i : Fin n) :
    ∃ t : List (Letter n), FreeGroup.mk t = 1 ∧ tau t = 0 := by
  let a : Letter n := (i, true)
  let b : Letter n := (i, false)
  let t := [a, a, b, a, a, b, b, b]
  refine ⟨t, ?_, ?_⟩
  · have hb : FreeGroup.mk [b] = (FreeGroup.mk [a])⁻¹ :=
      FreeGroup.toWord_inj.mp rfl
    change FreeGroup.mk ([a] ++ [a] ++ [b] ++ [a] ++ [a] ++ [b] ++ [b] ++ [b]) = 1
    simp only [← FreeGroup.mul_mk, hb]
    group
  · have he : Trivializations t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ws h
      obtain ⟨hn, hs⟩ := h
      change spell ws = t at hs
      cases ws with
      | nil => simp [spell, t] at hs
      | cons w ws =>
        change (w ++ bar w) ++ spell ws = t at hs
        have hp : 0 < w.length := List.length_pos_iff.mpr (hn w (by simp))
        have hl : w.length ≤ 4 := by
          have hh := congrArg List.length hs
          simp [t, bar] at hh
          omega
        have htake : t.take w.length = w := by
          rw [← hs, List.append_assoc]
          simp
        have htake₂ : t.take (2 * w.length) = w ++ bar w := by
          rw [← hs, show 2 * w.length = (w ++ bar w).length by simp [bar]; omega]
          exact List.take_left
        have hh := htake₂.trans (congrArg (fun v => v ++ bar v) htake.symm)
        generalize w.length = k at hp hl hh
        interval_cases k <;> simp [t, a, b, bar] at hh
    simp [tau, he]

end Mo200762

theorem OMA.solution : type_of% @OMA.S_mo_200762.main := by
  intro n hn
  let i : Fin n := ⟨0, hn⟩
  refine ⟨Mo200762.vanishes i, ?_⟩
  intro N hN
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hs : k + 1 - 1 = k := by omega
  rw [hs]
  exact ⟨fun _ ht => Mo200762.bound ht, Mo200762.achieved (i, true) k,
    Mo200762.moment n k⟩
