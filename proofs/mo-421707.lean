import OMAStatements.S_mo_421707
open OMA.S_mo_421707
open scoped BigOperators
open Filter

namespace M421707

def ar (_ : Bool) : ℕ := 2

abbrev F (V : Type) := Formula Bool ar V

def sem (b : Bool) (x : Fin (ar b) → Bool) : Bool :=
  if b then true else !(x (0 : Fin 2) && x (1 : Fin 2))

def nand {V : Type} (p q : F V) : F V :=
  Formula.app false (Fin.cases p (fun _ => q))

@[simp] lemma eval_nand {V : Type} (p q : F V) (v : V → Bool) :
    (nand p q).eval sem v = !(p.eval sem v && q.eval sem v) := by
  rfl

def neg {V : Type} (p : F V) : F V := nand p p

def conj {V : Type} (p q : F V) : F V := neg (nand p q)

def disj {V : Type} (p q : F V) : F V := nand (neg p) (neg q)

@[simp] lemma eval_neg {V : Type} (p : F V) (v : V → Bool) :
    (neg p).eval sem v = !(p.eval sem v) := by
  simp [neg]

@[simp] lemma eval_conj {V : Type} (p q : F V) (v : V → Bool) :
    (conj p q).eval sem v = (p.eval sem v && q.eval sem v) := by
  simp [conj]

@[simp] lemma eval_disj {V : Type} (p q : F V) (v : V → Bool) :
    (disj p q).eval sem v = (p.eval sem v || q.eval sem v) := by
  cases hp : p.eval sem v <;> cases hq : q.eval sem v <;> simp [disj, hp, hq]

lemma eval_sub {V W : Type} (p : F V) (r : V → F W) (v : W → Bool) :
    (p.subst r).eval sem v = p.eval sem (fun x => (r x).eval sem v) := by
  induction p with
  | var x => rfl
  | app b ch ih =>
    change sem b (fun i => ((ch i).subst r).eval sem v) =
      sem b (fun i => (ch i).eval sem (fun x => (r x).eval sem v))
    rw [show (fun i => ((ch i).subst r).eval sem v) = _ from funext ih]

lemma complete_aux (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ p : F (Option (Fin n)),
      ∀ v, p.eval sem v = f (fun i => v (some i)) := by
  induction n with
  | zero =>
    let p : F (Option (Fin 0)) := Formula.var none
    let t := nand p (neg p)
    have ht (v : Option (Fin 0) → Bool) : t.eval sem v = true := by
      cases h : p.eval sem v <;> simp [t, h]
    let z : Fin 0 → Bool := fun i => Fin.elim0 i
    have hz (v : Option (Fin 0) → Bool) : (fun i => v (some i)) = z :=
      funext fun i => Fin.elim0 i
    cases h : f z
    · exact ⟨neg t, fun v => by rw [eval_neg, ht, hz, h]; rfl⟩
    · exact ⟨t, fun v => by rw [ht, hz, h]⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (fun v => f (Fin.cases true v))
    obtain ⟨q, hq⟩ := ih (fun v => f (Fin.cases false v))
    let r : Option (Fin n) → F (Option (Fin (n+1))) :=
      fun x => Formula.var (x.map Fin.succ)
    let x : F (Option (Fin (n+1))) := Formula.var (some 0)
    refine ⟨disj (conj x (p.subst r)) (conj (neg x) (q.subst r)), fun v => ?_⟩
    simp only [eval_disj, eval_conj, eval_neg, eval_sub, hp, hq]
    change ((v (some 0) && f (Fin.cases true (fun i => v (some i.succ)))) ||
      (!v (some 0) && f (Fin.cases false (fun i => v (some i.succ))))) = _
    have hv : Fin.cases (v (some 0)) (fun i => v (some i.succ)) =
        (fun i => v (some i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    cases h : v (some 0) <;> rw [h] at hv <;> simp [hv]

lemma complete : Complete sem := by
  intro n hn f
  obtain ⟨p, hp⟩ := complete_aux n f
  let z : Fin n := ⟨0, hn⟩
  refine ⟨p.subst (fun x => Formula.var (x.getD z)), fun v => ?_⟩
  rw [eval_sub, hp]
  rfl

lemma distinct : Function.Injective
    (fun b => (⟨ar b, sem b⟩ : Σ n : ℕ, (Fin n → Bool) → Bool)) := by
  intro a b h
  have hh := congrArg (fun (x : Σ n : ℕ, (Fin n → Bool) → Bool) => x.2 (fun _ => true)) h
  cases a <;> cases b <;> simp_all [sem]

@[simp] lemma size_var {V : Type} (x : V) :
    (Formula.var x : F V).size = 1 := rfl

@[simp] lemma size_app {V : Type} (b : Bool) (ch : Fin (ar b) → F V) :
    (Formula.app b ch).size = 1 + ∑ i, (ch i).size := rfl

lemma child_lt {V : Type} (b : Bool) (ch : Fin (ar b) → F V) (i : Fin (ar b)) :
    (ch i).size < (Formula.app b ch).size := by
  rw [size_app]
  have h : (ch i).size ≤ ∑ j, (ch j).size :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (ch j).size) (Finset.mem_univ i)
  omega

noncomputable def labs : F ℕ → Finset ℕ :=
  Formula.rec (motive := fun _ => Finset ℕ)
    (fun x => {x}) (fun _ _ ss => Finset.univ.biUnion ss)

lemma labs_le (p : F ℕ) : (labs p).card ≤ p.size := by
  induction p with
  | var x => simp [labs]
  | app b ch ih =>
    change (Finset.univ.biUnion (fun i => labs (ch i))).card ≤
      1 + ∑ i, (ch i).size
    have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun i => labs (ch i))
    have h' : (∑ i, (labs (ch i)).card) ≤ ∑ i, (ch i).size :=
      Finset.sum_le_sum (fun i _ => ih i)
    omega

noncomputable def rename (e : Equiv.Perm ℕ) (p : F ℕ) : F ℕ :=
  p.subst (fun x => Formula.var (e x))

@[simp] lemma rename_var (e : Equiv.Perm ℕ) (x : ℕ) :
    rename e (Formula.var x) = Formula.var (e x) := rfl

@[simp] lemma rename_app (e : Equiv.Perm ℕ) (b : Bool) (ch : Fin (ar b) → F ℕ) :
    rename e (Formula.app b ch) = Formula.app b (fun i => rename e (ch i)) := rfl

lemma rename_comp (e d : Equiv.Perm ℕ) (p : F ℕ) :
    rename d (rename e p) = rename (e.trans d) p := by
  induction p with
  | var x => rfl
  | app b ch ih => simp only [rename_app, ih]

lemma rename_refl (p : F ℕ) : rename (Equiv.refl ℕ) p = p := by
  induction p with
  | var x => rfl
  | app b ch ih => simp only [rename_app, ih]

lemma orbit_rename (e : Equiv.Perm ℕ) (p : F ℕ) :
    renamingOrbit (rename e p) = renamingOrbit p := by
  ext q
  change (∃ d : Equiv.Perm ℕ, rename d (rename e p) = q) ↔
    (∃ d : Equiv.Perm ℕ, rename d p = q)
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨e.trans d, (rename_comp e d p).symm.trans hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨e.symm.trans d, ?_⟩
    rw [rename_comp, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
    exact hd

lemma mem_orbit (p : F ℕ) : p ∈ renamingOrbit p :=
  ⟨Equiv.refl ℕ, rename_refl p⟩

lemma labs_rename (e : Equiv.Perm ℕ) (p : F ℕ) :
    labs (rename e p) = (labs p).image e := by
  induction p with
  | var x => simp [labs]
  | app b ch ih =>
    change Finset.univ.biUnion (fun i => labs (rename e (ch i))) =
      (Finset.univ.biUnion (fun i => labs (ch i))).image e
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ih, Finset.mem_image]
    aesop

lemma pack_labs (s : Finset ℕ) :
    ∃ e : Equiv.Perm ℕ, ∀ x ∈ s, e x < s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl ℕ, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e a) s.card), ?_⟩
    intro x hx
    rw [Finset.card_insert_of_notMem ha]
    change Equiv.swap (e a) s.card (e x) < s.card + 1
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · have h := he x hx
      rw [Equiv.swap_apply_of_ne_of_ne (fun hxa : e x = e a => ha ((e.injective hxa : x = a) ▸ hx)) (ne_of_lt h)]
      omega

def Code (m : ℕ) : ℕ → Type
  | 0 => Fin m
  | n+1 => Fin m ⊕ (Σ b : Bool, Fin (ar b) → Code m n)

lemma finite_code (m n : ℕ) : Finite (Code m n) := by
  induction n with
  | zero =>
    change Finite (Fin m)
    infer_instance
  | succ n ih =>
    let _ := ih
    change Finite (Fin m ⊕ (Σ b : Bool, Fin (ar b) → Code m n))
    infer_instance

def decode (m : ℕ) : (n : ℕ) → Code m n → F ℕ
  | 0, x => Formula.var x.val
  | _n+1, Sum.inl x => Formula.var x.val
  | n+1, Sum.inr ⟨b, ch⟩ => Formula.app b (fun i => decode m n (ch i))

lemma decode_exists (m n : ℕ) (p : F ℕ) (hs : p.size ≤ n)
    (hl : ∀ x ∈ labs p, x < m) : ∃ c : Code m n, decode m n c = p := by
  induction n generalizing p with
  | zero =>
    cases p <;> simp at hs
  | succ n ih =>
    cases p with
    | var x =>
      exact ⟨Sum.inl ⟨x, hl x (by simp [labs])⟩, rfl⟩
    | app b ch =>
      classical
      have hh (i : Fin (ar b)) : ∃ c : Code m n, decode m n c = ch i := by
        apply ih (ch i)
        · have := child_lt b ch i
          omega
        · intro x hx
          apply hl
          change x ∈ Finset.univ.biUnion (fun j => labs (ch j))
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      choose c hc using hh
      refine ⟨Sum.inr ⟨b, c⟩, ?_⟩
      change Formula.app b (fun i => decode m n (c i)) = Formula.app b ch
      simp only [hc]

lemma size_rename (e : Equiv.Perm ℕ) (p : F ℕ) : (rename e p).size = p.size := by
  induction p with
  | var x => rfl
  | app b ch ih => simp only [rename_app, size_app, ih]

abbrev S (P : F ℕ → Prop) (n : ℕ) : Set (Set (F ℕ)) :=
  renamingOrbit '' {p | p.size = n ∧ P p}

lemma finite_S (P : F ℕ → Prop) (n : ℕ) : (S P n).Finite := by
  let _ := finite_code n n
  apply (Set.finite_range (fun c : Code n n => renamingOrbit (decode n n c))).subset
  rintro _ ⟨p, ⟨hs, hp⟩, rfl⟩
  obtain ⟨e, he⟩ := pack_labs (labs p)
  obtain ⟨c, hc⟩ := decode_exists n n (rename e p) (by rw [size_rename, hs]) (by
    intro x hx
    rw [labs_rename] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (he y hy).trans_le ((labs_le p).trans (le_of_eq hs)))
  refine ⟨c, ?_⟩
  change renamingOrbit (decode n n c) = renamingOrbit p
  rw [hc, orbit_rename]

def flip : F ℕ → F ℕ
  | Formula.var x => Formula.var x
  | Formula.app b ch => Formula.app (!b) ch

lemma flip_flip (p : F ℕ) : flip (flip p) = p := by
  cases p with
  | var x => rfl
  | app b ch => cases b <;> rfl

lemma flip_rename (e : Equiv.Perm ℕ) (p : F ℕ) :
    flip (rename e p) = rename e (flip p) := by
  cases p <;> rfl

lemma flip_orbit (p : F ℕ) :
    flip '' renamingOrbit p = renamingOrbit (flip p) := by
  ext q
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨e, (flip_rename e p).symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨rename e p, ⟨e, rfl⟩, flip_rename e p⟩

lemma flip_image_injective :
    Function.Injective (fun s : Set (F ℕ) => flip '' s) := by
  intro s t h
  have hh := congrArg (fun u : Set (F ℕ) => flip '' u) h
  simpa only [Set.image_image, flip_flip, Set.image_id'] using hh

lemma taut_true (ch : Fin (ar true) → F ℕ) :
    IsTautology sem (Formula.app true ch) := by
  intro v
  rfl

lemma size_flip (p : F ℕ) : (flip p).size = p.size := by
  cases p with
  | var x => rfl
  | app b ch => cases b <;> rfl

lemma reducible_true (ch : Fin (ar true) → F ℕ)
    (h : 3 < (Formula.app true ch).size) :
    ¬ IsIrreducible sem (Formula.app true ch) := by
  intro hir
  let ψ : F ℕ := Formula.app true (fun i => Formula.var i.val)
  let r : ℕ → F ℕ := fun x => if x = 0 then ch ⟨0, by decide⟩ else ch ⟨1, by decide⟩
  have hs : ψ.size = 3 := by
    change 1 + ∑ _ : Fin 2, (1 : ℕ) = 3
    decide
  apply hir
  refine ⟨ψ, r, taut_true _, hs ▸ h, ?_⟩
  change Formula.app true (fun i => r i.val) = Formula.app true ch
  congr 1
  funext i
  have hi : i.val < 2 := i.isLt
  have hi' : i.val = 0 ∨ i.val = 1 := by omega
  rcases hi' with h0 | h1
  · have he : i = ⟨0, by decide⟩ := Fin.ext h0
    subst i
    rfl
  · have he : i = ⟨1, by decide⟩ := Fin.ext h1
    subst i
    rfl

lemma irred_false {p : F ℕ} (h : 3 < p.size) (hi : IsIrreducible sem p) :
    ∃ ch : Fin (ar false) → F ℕ, p = Formula.app false ch := by
  cases p with
  | var x => simp at h
  | app b ch =>
    cases b
    · exact ⟨ch, rfl⟩
    · exact (reducible_true ch h hi).elim

abbrev Good (n : ℕ) := S (fun p => IsTautology sem p ∧ IsIrreducible sem p) n
abbrev AllT (n : ℕ) := S (IsTautology sem) n
abbrev Mirror (n : ℕ) := (fun s : Set (F ℕ) => flip '' s) '' Good n

lemma bound (n : ℕ) (hn : 3 < n) :
    2 * (Good n).ncard ≤ (AllT n).ncard := by
  have hg : (Good n).Finite := finite_S _ _
  have hm : (Mirror n).Finite := hg.image _
  have ha : (AllT n).Finite := finite_S _ _
  have hsub : Good n ∪ Mirror n ⊆ AllT n := by
    intro s hs
    rcases hs with hs | hs
    · obtain ⟨p, ⟨hp, ht, _⟩, rfl⟩ := hs
      exact ⟨p, ⟨hp, ht⟩, rfl⟩
    · obtain ⟨_, ⟨p, ⟨hp, _, hi⟩, rfl⟩, rfl⟩ := hs
      obtain ⟨ch, rfl⟩ := irred_false (hp ▸ hn) hi
      refine ⟨flip (Formula.app false ch), ⟨(size_flip _).trans hp, taut_true ch⟩, ?_⟩
      exact (flip_orbit _).symm
  have hd : Disjoint (Good n) (Mirror n) := by
    rw [Set.disjoint_left]
    intro s hs ht
    obtain ⟨p, ⟨hp, _, hi⟩, rfl⟩ := hs
    obtain ⟨_, ⟨q, ⟨hq, _, hj⟩, rfl⟩, he⟩ := ht
    obtain ⟨ch, rfl⟩ := irred_false (hp ▸ hn) hi
    obtain ⟨dh, rfl⟩ := irred_false (hq ▸ hn) hj
    change flip '' renamingOrbit (Formula.app false dh) = renamingOrbit (Formula.app false ch) at he
    rw [flip_orbit] at he
    have hh := mem_orbit (Formula.app false ch)
    rw [← he] at hh
    obtain ⟨e, h⟩ := hh
    change Formula.app true (fun i => rename e (dh i)) = Formula.app false ch at h
    cases h
  have h1 : (Good n).ncard ≤ (Mirror n).ncard :=
    Set.ncard_le_ncard_of_injOn _ (fun s hs => ⟨s, hs, rfl⟩)
      flip_image_injective.injOn hm
  have h2 := Set.ncard_le_ncard hsub ha
  rw [Set.ncard_union_eq hd hg hm] at h2
  omega

def grow : ℕ → F ℕ
  | 0 => Formula.app true (fun _ => Formula.var 0)
  | n+1 => Formula.app true (fun _ => grow n)

lemma grow_taut (n : ℕ) : IsTautology sem (grow n) := by
  cases n <;> exact taut_true _

lemma grow_large (n : ℕ) : n ≤ (grow n).size := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := child_lt true (fun _ => grow n) (⟨0, by decide⟩ : Fin (ar true))
    exact Nat.le_trans (Nat.succ_le_succ ih) h

lemma grow_pos (n : ℕ) : 0 < (AllT (grow n).size).ncard :=
  (Set.ncard_pos (finite_S _ _)).mpr ⟨renamingOrbit (grow n), grow n, ⟨rfl, grow_taut n⟩, rfl⟩

end M421707

open M421707 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421707.main) := by
  intro h
  have ht := h Bool ar sem (fun b => by change 0 < 2; decide) distinct M421707.complete
  change Tendsto (fun n => ((Good n).ncard : ℝ) / (AllT n).ncard)
    (atTop ⊓ principal {n | 0 < (AllT n).ncard}) (nhds 1) at ht
  have he := ht.eventually (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  rw [Filter.eventually_iff_exists_mem] at he
  obtain ⟨s, hs, hval⟩ := he
  rw [Filter.mem_inf_iff] at hs
  obtain ⟨u, hu, v, hv, huv⟩ := hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let n := (grow (max N 4)).size
  have hn : max N 4 ≤ n := grow_large _
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 3 < n := by omega
  have hpos : 0 < (AllT n).ncard := grow_pos _
  have hnV : n ∈ v := Filter.mem_principal.mp hv hpos
  have hgt : (1 / 2 : ℝ) < ((Good n).ncard : ℝ) / (AllT n).ncard :=
    hval n (by rw [huv]; exact ⟨hN n hnN, hnV⟩)
  have hc : (2 : ℝ) * (Good n).ncard ≤ (AllT n).ncard := by
    exact_mod_cast bound n hn4
  have hp : (0 : ℝ) < (AllT n).ncard := by exact_mod_cast hpos
  have hlt := (lt_div_iff₀ hp).mp hgt
  linarith
