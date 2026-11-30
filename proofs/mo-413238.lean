import OMAStatements.S_mo_413238
import Mathlib

/-!
Proof file for mo-413238.
Route: Burnside's lemma for the relabelling action of `Equiv.Perm (Fin n)` on 4-regular
multiplicity functions (proved below as `burnside`), the generating-function count of
fixed points (proved below as `fixedCount_eq`), and the decomposition of an unlabelled
4-regular multigraph into the multiset of its connected components (`components`,
from `allCount_eq_types` and `types_card`).
-/

namespace OMA.P_mo_413238

open OMA.S_mo_413238 Finset

def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) : Multiplicity n :=
  fun e => m (Sym2.map σ.symm e)

lemma act_one {n : ℕ} (m : Multiplicity n) : act 1 m = m := by
  funext e
  show m (Sym2.map (fun x => x) e) = m e
  rw [Sym2.map_id']; rfl

lemma act_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (m : Multiplicity n) :
    act (σ * τ) m = act σ (act τ m) := by
  funext e; simp only [act, Sym2.map_map]; congr 2

def symEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := Sym2.map σ
  invFun := Sym2.map σ.symm
  left_inv e := by simp [Sym2.map_map, Function.comp_def]
  right_inv e := by simp [Sym2.map_map, Function.comp_def]

lemma incidence_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) (e : Edge n) :
    incidence v (Sym2.map σ e) = incidence (σ.symm v) e := by
  classical
  unfold incidence
  have h1 : (Sym2.map σ e = s(v, v)) ↔ (e = s(σ.symm v, σ.symm v)) := by
    constructor
    · intro h
      have := congrArg (Sym2.map σ.symm) h
      simpa [Sym2.map_map, Function.comp_def] using this
    · rintro rfl; simp
  have h2 : (v ∈ Sym2.map σ e) ↔ (σ.symm v ∈ e) := by
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨_, h, by simp⟩
  simp only [h1, h2]

lemma degree_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) (v : Fin n) :
    degree (act σ m) v = degree m (σ.symm v) := by
  unfold degree act
  rw [← (symEquiv σ).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [symEquiv, Equiv.coe_fn_mk, Sym2.map_map, Function.comp_def, Equiv.symm_apply_apply,
    Sym2.map_id', id]
  rw [incidence_map]

/-- 4-regular multiplicity functions as a type. -/
def Reg (n : ℕ) := {m : Multiplicity n // ∀ v, degree m v = 4}

instance (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Reg n) where
  smul σ m := ⟨act σ m.1, fun v => by rw [degree_act]; exact m.2 _⟩
  one_smul m := Subtype.ext (act_one m.1)
  mul_smul σ τ m := Subtype.ext (act_mul σ τ m.1)

lemma smul_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Reg n) : (σ • m).1 = act σ m.1 := rfl

noncomputable def regular (n : ℕ) : Finset (Multiplicity n) := by
  classical
  exact (Finset.univ : Finset (Multiplicity n)).filter (fun m => ∀ v, degree m v = 4)

noncomputable def orbitSet {n : ℕ} (m : Multiplicity n) : Finset (Multiplicity n) := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ => act σ m

noncomputable def allCount (n : ℕ) : ℕ := by
  classical
  exact ((regular n).image orbitSet).card

lemma mem_orbitSet {n : ℕ} (m m' : Multiplicity n) :
    m' ∈ orbitSet m ↔ ∃ σ, act σ m = m' := by
  classical
  unfold orbitSet; simp

lemma orbitSet_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) :
    orbitSet (act σ m) = orbitSet m := by
  ext x; rw [mem_orbitSet, mem_orbitSet]
  constructor
  · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, act_mul _ _ _⟩
  · rintro ⟨τ, rfl⟩; exact ⟨τ * σ⁻¹, by rw [← act_mul, inv_mul_cancel_right]⟩

lemma burnside (n : ℕ) [DecidableEq (Multiplicity n)] :
    ∑ σ : Equiv.Perm (Fin n), ((regular n).filter (fun m => act σ m = m)).card =
      n.factorial * allCount n := by
  classical
  letI : Fintype (Reg n) := Subtype.fintype _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) (Reg n)
  have hfix : ∀ σ : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy (Reg n) σ) =
      ((regular n).filter (fun m => act σ m = m)).card := by
    intro σ
    rw [← Finset.card_univ, ← Finset.card_map ⟨fun x : MulAction.fixedBy (Reg n) σ => x.1.1,
      fun x y h => Subtype.ext (Subtype.ext h)⟩]
    · congr 1
      ext m
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        regular, Finset.mem_filter]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x.2, congrArg Subtype.val hx⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨⟨m, h1⟩, Subtype.ext h2⟩, rfl⟩
  have hq : Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Reg n)) =
      allCount n := by
    let f : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Reg n) → Finset (Multiplicity n) :=
      Quotient.lift (fun x : Reg n => orbitSet x.1) (by
        rintro a b ⟨σ, rfl⟩
        exact orbitSet_act σ b.1)
    have hf : Function.Injective f := by
      intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      rename_i a b
      apply Quotient.sound
      have : a.1 ∈ orbitSet b.1 := by
        have h : f ⟦a⟧ = f ⟦b⟧ := hxy
        change orbitSet a.1 = orbitSet b.1 at h
        rw [← h, mem_orbitSet]; exact ⟨1, act_one _⟩
      rw [mem_orbitSet] at this
      obtain ⟨σ, hσ⟩ := this
      exact ⟨σ, Subtype.ext hσ⟩
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hf]
    unfold allCount
    congr 1
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, regular, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn
      rename_i a
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟦⟨m, hm⟩⟧, rfl⟩
  rw [← Finset.sum_congr rfl fun σ _ => hfix σ]
  convert hB using 1
  rw [hq, Fintype.card_perm, Fintype.card_fin, mul_comm]


noncomputable def orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Finset (Edge n) := by
  classical
  exact (Finset.range (orderOf σ)).image fun j => Sym2.map (⇑(σ ^ j)) e

lemma map_pow_add {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : ℕ) (e : Edge n) :
    Sym2.map (⇑(σ ^ j)) (Sym2.map (⇑(σ ^ i)) e) = Sym2.map (⇑(σ ^ (j + i))) e := by
  rw [Sym2.map_map, pow_add, Equiv.Perm.coe_mul]

lemma mem_orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (e x : Edge n) :
    x ∈ orb σ e ↔ ∃ k : ℕ, x = Sym2.map (⇑(σ ^ k)) e := by
  classical
  unfold orb
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k % orderOf σ, Nat.mod_lt _ (orderOf_pos σ), by rw [pow_mod_orderOf]⟩

lemma self_mem_orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : e ∈ orb σ e :=
  (mem_orb σ e e).2 ⟨0, by simp [Sym2.map_id']⟩

lemma orb_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {e x : Edge n} (h : x ∈ orb σ e) :
    orb σ x = orb σ e := by
  obtain ⟨i, rfl⟩ := (mem_orb σ e x).1 h
  ext y
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k + i, map_pow_add _ _ _ _⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k + (orderOf σ - 1) * i, ?_⟩
    rw [map_pow_add]
    have : k + (orderOf σ - 1) * i + i = k + orderOf σ * i := by
      have := orderOf_pos σ
      obtain ⟨o, ho⟩ : ∃ o, orderOf σ = o + 1 := ⟨orderOf σ - 1, by omega⟩
      rw [ho]; simp only [Nat.add_sub_cancel]; ring
    rw [this, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

lemma mem_orb_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e x : Edge n) :
    x ∈ orb σ e ↔ orb σ x = orb σ e := by
  constructor
  · exact orb_eq σ
  · intro h; rw [← h]; exact self_mem_orb σ x

lemma fixed_const {n : ℕ} {σ : Equiv.Perm (Fin n)} {m : Multiplicity n} (h : act σ m = m)
    (k : ℕ) (e : Edge n) : m (Sym2.map (⇑(σ ^ k)) e) = m e := by
  have h1 : ∀ e, m (Sym2.map σ e) = m e := by
    intro e
    have := congrFun h (Sym2.map σ e)
    simp only [act, Sym2.map_map] at this
    rw [← this]; congr 1; simp [Function.comp_def, Sym2.map_id']
  induction k with
  | zero => simp [Sym2.map_id']
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, ← Sym2.map_map, h1, ih]

lemma fixed_of_orb {n : ℕ} {σ : Equiv.Perm (Fin n)} {e x : Edge n} {m : Multiplicity n}
    (h : act σ m = m) (hx : x ∈ orb σ e) : m x = m e := by
  obtain ⟨k, rfl⟩ := (mem_orb σ e x).1 hx
  exact fixed_const h k e

lemma orb_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    orb σ (Sym2.map σ.symm e) = orb σ e := by
  symm
  apply orb_eq
  rw [mem_orb]
  refine ⟨1, ?_⟩
  rw [pow_one, Sym2.map_map]
  simp [Function.comp_def, Sym2.map_id']

lemma edgeCycles_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    edgeCycles σ = (Finset.univ : Finset (Edge n)).image (orb σ) := by
  unfold edgeCycles orb; congr

/-- Sum over edges grouped by orbits. -/
lemma sum_orbits {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Edge n → ℕ) :
    ∑ e : Edge n, g e = ∑ A ∈ edgeCycles σ, ∑ e ∈ A, g e := by
  classical
  have hO := edgeCycles_eq σ
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := edgeCycles σ) (g := orb σ)
    (fun e _ => by rw [hO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [hO] at hA
  obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 hA
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x; simp [mem_orb_iff]

/-- The multiplicity function attached to a choice of a multiplicity per orbit. -/
noncomputable def mk {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (A : Finset (Edge n)) → A ∈ edgeCycles σ → ℕ) : Multiplicity n := by
  classical
  exact fun e => ⟨(if h : orb σ e ∈ edgeCycles σ then p (orb σ e) h else 0) % 5,
    Nat.mod_lt _ (by norm_num)⟩

lemma orb_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : orb σ e ∈ edgeCycles σ := by
  classical
  rw [edgeCycles_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma mk_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : (A : Finset (Edge n)) → A ∈ edgeCycles σ → ℕ)
    (hp : p ∈ (edgeCycles σ).pi fun _ => Finset.range 5) (A : Finset (Edge n))
    (hA : A ∈ edgeCycles σ) (e : Edge n) (he : e ∈ A) : ((mk σ p e : Fin 5) : ℕ) = p A hA := by
  classical
  have hA' : orb σ e = A := by
    rw [edgeCycles_eq] at hA
    obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 hA
    exact orb_eq σ he
  subst hA'
  have h5 : p (orb σ e) hA < 5 := Finset.mem_range.1 (Finset.mem_pi.1 hp _ hA)
  simp only [mk, dif_pos hA]
  exact Nat.mod_eq_of_lt h5

lemma degree_mk {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : (A : Finset (Edge n)) → A ∈ edgeCycles σ → ℕ)
    (hp : p ∈ (edgeCycles σ).pi fun _ => Finset.range 5) (v : Fin n) :
    degree (mk σ p) v = ∑ x ∈ (edgeCycles σ).attach, p x.1 x.2 * ∑ e ∈ x.1, incidence v e := by
  unfold degree
  rw [sum_orbits σ, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he => by rw [mk_val σ p hp x.1 x.2 e he]

lemma fixedCount_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) [DecidableEq (Multiplicity n)] :
    fixedCount σ = ((regular n).filter (fun m => act σ m = m)).card := by
  classical
  let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 4
  let D : ℕ → Finset (Edge n) → (Fin n →₀ ℕ) := fun k A =>
    Finsupp.equivFunOnFinite.symm fun v => k * ∑ e ∈ A, incidence v e
  have h1 : fixedCount σ = (((edgeCycles σ).pi fun _ => Finset.range 5).filter
      (fun p => ∑ x ∈ (edgeCycles σ).attach, D (p x.1 x.2) x.1 = t)).card := by
    unfold fixedCount cyclePolynomial
    rw [Finset.prod_sum, MvPolynomial.coeff_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  have hD : ∀ p ∈ (edgeCycles σ).pi (fun _ => Finset.range 5),
      ((∑ x ∈ (edgeCycles σ).attach, D (p x.1 x.2) x.1 = t) ↔ ∀ v, degree (mk σ p) v = 4) := by
    intro p hp
    constructor
    · intro h v
      have := congrArg (fun f : Fin n →₀ ℕ => f v) h
      simp only [t, D, Finsupp.finsetSum_apply, Finsupp.coe_equivFunOnFinite_symm] at this
      rw [degree_mk σ p hp]; exact this
    · intro h
      ext v
      simp only [t, D, Finsupp.finsetSum_apply, Finsupp.coe_equivFunOnFinite_symm]
      rw [← degree_mk σ p hp]; exact h v
  rw [h1]
  have hrep : ∀ A ∈ edgeCycles σ, ∃ e, orb σ e = A := by
    intro A hA
    rw [edgeCycles_eq] at hA
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 hA
    exact ⟨e, he⟩
  apply Finset.card_bij (fun p _ => mk σ p)
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp, hP⟩ := hp
    simp only [regular, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hD p hp).1 hP, ?_⟩
    funext e
    simp only [act, mk, orb_symm]
  · intro p hp q hq hpq
    rw [Finset.mem_filter] at hp hq
    funext A hA
    obtain ⟨e, rfl⟩ := hrep A hA
    have := congrArg Fin.val (congrFun hpq e)
    rwa [mk_val σ p hp.1 _ hA e (self_mem_orb σ e),
      mk_val σ q hq.1 _ hA e (self_mem_orb σ e)] at this
  · intro m hm
    simp only [regular, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨hreg, hfix⟩ := hm
    let p : (A : Finset (Edge n)) → A ∈ edgeCycles σ → ℕ := fun A hA =>
      (m (Classical.choose (hrep A hA)) : ℕ)
    have hp : p ∈ (edgeCycles σ).pi fun _ => Finset.range 5 := by
      rw [Finset.mem_pi]; intro A hA; exact Finset.mem_range.2 (m _).2
    have hmk : mk σ p = m := by
      funext e
      apply Fin.ext
      rw [mk_val σ p hp (orb σ e) (orb_mem σ e) e (self_mem_orb σ e)]
      have hc := Classical.choose_spec (hrep (orb σ e) (orb_mem σ e))
      simp only [p]
      congr 1
      apply fixed_of_orb hfix
      rw [mem_orb_iff, hc]
    refine ⟨p, Finset.mem_filter.2 ⟨hp, (hD p hp).2 ?_⟩, hmk⟩
    rw [hmk]; exact hreg



/-- The isomorphism classes of connected 4-regular multigraphs on `Fin j`, as orbits. -/
noncomputable def connClasses (j : ℕ) : Finset (Finset (Multiplicity j)) := by
  classical
  exact ((regular j).filter IsConnected).image orbitSet

lemma card_connClasses (j : ℕ) : (connClasses j).card = connectedCount j := by
  classical
  unfold connClasses connectedCount regular orbitSet act
  congr 1
  rw [Finset.filter_filter]

/-- Component types on `n` vertices: multisets of pairs (size `j ≥ 1`, connected class on
`Fin j`) whose sizes add up to `n`. A multiset has at most `n` elements. -/
noncomputable def types (n : ℕ) : Finset (Multiset (Σ j : Fin (n + 1), Finset (Multiplicity j))) := by
  classical
  exact ((Finset.range (n + 1)).biUnion fun k =>
      (Finset.univ : Finset (Sym (Σ j : Fin (n + 1), Finset (Multiplicity j)) k)).image
        fun t => t.1).filter fun s =>
    (∀ x ∈ s, 1 ≤ (x.1 : ℕ) ∧ x.2 ∈ connClasses x.1) ∧ (s.map fun x => (x.1 : ℕ)).sum = n

/-- Lemma A (unique decomposition into connected components). Sending a 4-regular
multiplicity function on `Fin n` to the multiset of (size, isomorphism class) of its connected
components (each component relabelled onto `Fin j` by any bijection; the class does not
depend on the choice) is constant on orbits and induces a bijection from the orbits
(`(regular n).image orbitSet`) onto `types n`: injective by gluing the component
isomorphisms, surjective by the disjoint union relabelled onto `Fin n`. -/
def Adj {n : ℕ} (m : Multiplicity n) (i j : Fin n) : Prop := i ≠ j ∧ 0 < (m s(i, j) : ℕ)

/-- The connected component of `v` (as a set of vertices). -/
noncomputable def comp {n : ℕ} (m : Multiplicity n) (v : Fin n) : Finset (Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n)).filter fun u => Relation.ReflTransGen (Adj m) v u

noncomputable def comps {n : ℕ} (m : Multiplicity n) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).image (comp m)

/-- Canonical (order preserving) relabelling of a vertex set onto `Fin C.card`. -/
noncomputable def emb {n : ℕ} (C : Finset (Fin n)) : Fin C.card ↪o Fin n := C.orderEmbOfFin rfl

/-- The restriction of `m` to `C`, relabelled onto `Fin C.card`. -/
noncomputable def restr {n : ℕ} (m : Multiplicity n) (C : Finset (Fin n)) :
    Multiplicity C.card := fun e => m (Sym2.map (emb C) e)

lemma card_lt_succ {n : ℕ} (C : Finset (Fin n)) : C.card < n + 1 := by
  have := Finset.card_le_univ C
  simp only [Fintype.card_fin] at this
  omega

/-- (size, isomorphism class) of the piece of `m` on `C`. -/
noncomputable def cls {n : ℕ} (m : Multiplicity n) (C : Finset (Fin n)) :
    Σ j : Fin (n + 1), Finset (Multiplicity j) :=
  ⟨⟨C.card, card_lt_succ C⟩, orbitSet (restr m C)⟩

/-- The component type of `m`: the multiset of the classes of its components. -/
noncomputable def typeOf {n : ℕ} (m : Multiplicity n) :
    Multiset (Σ j : Fin (n + 1), Finset (Multiplicity j)) :=
  (comps m).val.map (cls m)

lemma w12_orbit_of_inj {k : ℕ} (x y : Multiplicity k) (f : Fin k → Fin k)
    (hf : Function.Injective f) (h : ∀ e, y (Sym2.map f e) = x e) : y ∈ orbitSet x := by
  rw [mem_orbitSet]
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨τ, funext fun e => ?_⟩
  show x (Sym2.map τ.symm e) = y e
  rw [← h, Sym2.map_map]
  have : (f ∘ τ.symm) = id := funext fun a => Equiv.ofBijective_apply_symm_apply f _ a
  rw [this, Sym2.map_id]; rfl

lemma w12_sigma {n a b : ℕ} (ha : a < n + 1) (hb : b < n + 1) (h : a = b)
    (x : Multiplicity a) (y : Multiplicity b)
    (hxy : (fun e => y (Sym2.map (Fin.cast h) e)) ∈ orbitSet x) :
    (⟨⟨a, ha⟩, orbitSet x⟩ : Σ j : Fin (n + 1), Finset (Multiplicity j)) =
      ⟨⟨b, hb⟩, orbitSet y⟩ := by
  subst h
  have hy : (fun e => y (Sym2.map (Fin.cast rfl) e)) = y := by
    funext e; congr 1; rw [show (Fin.cast (rfl : a = a)) = id from funext fun _ => rfl, Sym2.map_id]; rfl
  rw [hy] at hxy
  obtain ⟨σ, hσ⟩ := (mem_orbitSet _ _).1 hxy
  rw [← hσ, orbitSet_act]

lemma w12_emb_mem {n : ℕ} (C : Finset (Fin n)) (i : Fin C.card) : emb C i ∈ C := by
  unfold emb; exact Finset.orderEmbOfFin_mem _ _ _

/-- Relabelling invariance of `cls`: an injection `f` carrying `C` onto `C'` (equal cards)
and preserving the multiplicities of edges inside `C`. -/
lemma w12_cls_eq {n : ℕ} (m m' : Multiplicity n) (C C' : Finset (Fin n)) (f : Fin n → Fin n)
    (hinj : Set.InjOn f C) (hmap : ∀ a ∈ C, f a ∈ C') (hcard : C.card = C'.card)
    (hm : ∀ a ∈ C, ∀ b ∈ C, m' s(f a, f b) = m s(a, b)) : cls m C = cls m' C' := by
  unfold cls
  refine w12_sigma _ _ hcard _ _ ?_
  let g : Fin C.card → Fin C'.card := fun i =>
    (C'.orderIsoOfFin rfl).symm ⟨f (emb C i), hmap _ (w12_emb_mem C i)⟩
  have hg : ∀ i, emb C' (g i) = f (emb C i) := by
    intro i
    show C'.orderEmbOfFin rfl _ = _
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  refine w12_orbit_of_inj _ _ (fun i => Fin.cast hcard.symm (g i)) ?_ ?_
  · intro i j hij
    have h1 : g i = g j := by
      have := congrArg (Fin.cast hcard) hij; simpa using this
    have h2 := congrArg (emb C') h1
    rw [hg, hg] at h2
    exact (emb C).injective (hinj (w12_emb_mem C i) (w12_emb_mem C j) h2)
  · intro e
    induction e using Sym2.ind with
    | h i j =>
      simp only [Sym2.map_mk, restr, Fin.cast_cast, Fin.cast_eq_self]
      rw [hg, hg]
      exact hm _ (w12_emb_mem C i) _ (w12_emb_mem C j)

lemma w12_rtg {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) {a b : Fin n}
    (h : Relation.ReflTransGen (Adj m) a b) :
    Relation.ReflTransGen (Adj (act σ m)) (σ a) (σ b) := by
  refine h.lift σ (fun x y hxy => ?_)
  refine ⟨fun h' => hxy.1 (σ.injective h'), ?_⟩
  simpa [act] using hxy.2

lemma w12_rtg_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) (a b : Fin n) :
    Relation.ReflTransGen (Adj (act σ m)) (σ a) (σ b) ↔ Relation.ReflTransGen (Adj m) a b := by
  refine ⟨fun h => ?_, w12_rtg σ m⟩
  have := w12_rtg σ⁻¹ (act σ m) h
  rw [← act_mul, inv_mul_cancel, act_one] at this
  simpa using this

lemma w12_comp_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) (v : Fin n) :
    comp (act σ m) (σ v) = (comp m v).map σ.toEmbedding := by
  classical
  ext u
  obtain ⟨w, rfl⟩ := σ.surjective u
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]
  exact w12_rtg_iff σ m v w

lemma w12_comps_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) :
    comps (act σ m) = (comps m).map ⟨fun C => C.map σ.toEmbedding, Finset.map_injective _⟩ := by
  classical
  ext C
  simp only [comps, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := σ.surjective v
    exact ⟨_, ⟨w, rfl⟩, (w12_comp_act σ m w).symm⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨σ w, w12_comp_act σ m w⟩

lemma w12_emb_surj {n : ℕ} (C : Finset (Fin n)) {x : Fin n} (hx : x ∈ C) : ∃ i, emb C i = x := by
  refine ⟨(C.orderIsoOfFin rfl).symm ⟨x, hx⟩, ?_⟩
  show C.orderEmbOfFin rfl _ = _
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

lemma w12_adj_symm {n : ℕ} (m : Multiplicity n) : Symmetric (Adj m) :=
  fun i j h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

lemma w12_rtg_symm {α : Type*} {r : α → α → Prop} (hr : Symmetric r) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr hbc) ih

lemma w12_mem_comp {n : ℕ} (m : Multiplicity n) (v u : Fin n) :
    u ∈ comp m v ↔ Relation.ReflTransGen (Adj m) v u := by
  classical
  unfold comp; simp

lemma w12_comp_eq {n : ℕ} (m : Multiplicity n) {v u : Fin n}
    (h : Relation.ReflTransGen (Adj m) v u) : comp m u = comp m v := by
  ext w
  rw [w12_mem_comp, w12_mem_comp]
  exact ⟨fun h' => h.trans h', fun h' => (w12_rtg_symm (w12_adj_symm m) h).trans h'⟩

lemma w12_sum_card {n : ℕ} (m : Multiplicity n) : ∑ C ∈ comps m, C.card = n := by
  classical
  rw [← Finset.card_biUnion]
  · have : (comps m).biUnion (fun C => C) = Finset.univ := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      refine ⟨comp m w, ?_, (w12_mem_comp m w w).2 Relation.ReflTransGen.refl⟩
      unfold comps; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [this, Finset.card_univ, Fintype.card_fin]
  · intro C hC D hD hne
    unfold comps at hC hD
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hD)
    show Disjoint (comp m a) (comp m b)
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [w12_mem_comp] at h1 h2
    exact hne ((w12_comp_eq m h1).symm.trans (w12_comp_eq m h2))

lemma w12_incidence_inj {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) (i : Fin k)
    (e : Edge k) : incidence (f i) (Sym2.map f e) = incidence i e := by
  classical
  unfold incidence
  have h1 : (Sym2.map f e = s(f i, f i)) ↔ (e = s(i, i)) := by
    rw [← Sym2.map_mk]; exact (Sym2.map.injective hf).eq_iff
  have h2 : (f i ∈ Sym2.map f e) ↔ (i ∈ e) := by
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, h⟩; rwa [← hf h]
    · intro h; exact ⟨_, h, rfl⟩
  simp only [h1, h2]

lemma w12_mem_of_incidence {n : ℕ} (v : Fin n) (e : Edge n) (h : incidence v e ≠ 0) : v ∈ e := by
  classical
  unfold incidence at h
  split_ifs at h with h1 h2
  · rw [h1]; exact Sym2.mem_mk_left _ _
  · exact h2
  · exact absurd rfl h

lemma w12_restr_degree {n : ℕ} (m : Multiplicity n) (C : Finset (Fin n))
    (hC : ∀ a b, a ∈ C → Adj m a b → b ∈ C) (i : Fin C.card) :
    degree (restr m C) i = degree m (emb C i) := by
  classical
  unfold degree
  have hinj : Function.Injective (Sym2.map (emb C)) := Sym2.map.injective (emb C).injective
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Edge C.card)).image
    (Sym2.map (emb C)))), Finset.sum_image (fun x _ y _ h => hinj h)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [w12_incidence_inj _ (emb C).injective]; rfl
  · intro e _ he
    by_contra hne
    have hm0 : (m e : ℕ) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    have hi : incidence (emb C i) e ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 (w12_mem_of_incidence _ _ hi)
    have hw : w ∈ C := by
      by_cases hw : emb C i = w
      · rw [← hw]; exact w12_emb_mem C i
      · exact hC _ _ (w12_emb_mem C i) ⟨hw, Nat.pos_of_ne_zero hm0⟩
    obtain ⟨j, rfl⟩ := w12_emb_surj C hw
    exact he (Finset.mem_image.2 ⟨s(i, j), Finset.mem_univ _, Sym2.map_mk _ _ _⟩)

lemma w12_comp_closed {n : ℕ} (m : Multiplicity n) (v : Fin n) :
    ∀ a b, a ∈ comp m v → Adj m a b → b ∈ comp m v := by
  intro a b ha hab
  rw [w12_mem_comp] at ha ⊢
  exact ha.tail hab

lemma w12_comp_conn {n : ℕ} (m : Multiplicity n) (v : Fin n) :
    IsConnected (restr m (comp m v)) := by
  set C := comp m v with hCdef
  obtain ⟨i0, hi0⟩ := w12_emb_surj C ((w12_mem_comp m v v).2 Relation.ReflTransGen.refl)
  have key : ∀ w, Relation.ReflTransGen (Adj m) v w → ∀ i, emb C i = w →
      Relation.ReflTransGen (Adj (restr m C)) i0 i := by
    intro w hw
    induction hw with
    | refl =>
      intro i hi
      rw [(emb C).injective (hi.trans hi0.symm)]
    | tail hvb hbc ih =>
      rename_i b c
      intro i hi
      obtain ⟨j, hj⟩ := w12_emb_surj C ((w12_mem_comp m v b).2 hvb)
      refine (ih j hj).tail ⟨fun h => hbc.1 (by rw [← hj, ← hi, h]), ?_⟩
      show 0 < (m (Sym2.map (emb C) s(j, i)) : ℕ)
      rw [Sym2.map_mk, hj, hi]; exact hbc.2
  have hall : ∀ i, Relation.ReflTransGen (Adj (restr m C)) i0 i := fun i =>
    key _ ((w12_mem_comp m v _).1 (w12_emb_mem C i)) i rfl
  intro a b
  exact (w12_rtg_symm (w12_adj_symm _) (hall a)).trans (hall b)

/-- A1: the type of a 4-regular graph is a component type. -/
lemma typeOf_mem {n : ℕ} (m : Multiplicity n) (hm : m ∈ regular n) : typeOf m ∈ types n := by
  classical
  have hreg : ∀ v, degree m v = 4 := by
    unfold regular at hm; simpa using hm
  unfold types
  rw [Finset.mem_filter]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mem_biUnion]
    refine ⟨(typeOf m).card, ?_, Finset.mem_image.2 ⟨⟨typeOf m, rfl⟩, Finset.mem_univ _, rfl⟩⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    unfold typeOf comps
    rw [Multiset.card_map, ← Finset.card_def]
    exact (Finset.card_image_le).trans (by simp)
  · intro x hx
    unfold typeOf comps at hx
    rw [Multiset.mem_map] at hx
    obtain ⟨C, hC, rfl⟩ := hx
    have hC' : C ∈ (Finset.univ : Finset (Fin n)).image (comp m) := hC
    rw [Finset.mem_image] at hC'
    obtain ⟨v, _, rfl⟩ := hC'
    refine ⟨?_, ?_⟩
    · exact Finset.card_pos.2 ⟨v, (w12_mem_comp m v v).2 Relation.ReflTransGen.refl⟩
    · unfold connClasses
      refine Finset.mem_image.2 ⟨restr m (comp m v), ?_, rfl⟩
      refine Finset.mem_filter.2 ⟨?_, w12_comp_conn m v⟩
      unfold regular
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i =>
        (w12_restr_degree m _ (w12_comp_closed m v) i).trans (hreg _)⟩
  · unfold typeOf
    rw [Multiset.map_map]
    exact w12_sum_card m

/-- A2: the type is invariant under relabelling. -/
lemma typeOf_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) :
    typeOf (act σ m) = typeOf m := by
  unfold typeOf
  rw [w12_comps_act, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun C _ => ?_
  symm
  refine w12_cls_eq _ _ _ _ σ (σ.injective.injOn) (fun a ha => ?_) (Finset.card_map _).symm
    (fun a _ b _ => ?_)
  · exact Finset.mem_map_of_mem _ ha
  · simp [act]

lemma w3_card {δ γ : Type*} [DecidableEq γ] (u : Finset δ) (k : δ → γ) (y : γ) :
    Fintype.card {x : u // k x = y} = (u.val.filter fun a => y = k a).card := by
  classical
  have e : {x : u // k x = y} ≃ {x // x ∈ u.filter (fun a => y = k a)} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_filter.2 ⟨x.1.2, x.2.symm⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.1 x.2).1⟩, (Finset.mem_filter.1 x.2).2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  rfl

lemma w3_fiber {α β γ : Type*} [DecidableEq γ] (s : Finset α) (t : Finset β) (f : α → γ)
    (g : β → γ) (h : s.val.map f = t.val.map g) : ∃ e : s ≃ t, ∀ x, g (e x) = f x := by
  classical
  have hc : ∀ y, Fintype.card {x : s // f x = y} = Fintype.card {x : t // g x = y} := by
    intro y
    have := congrArg (Multiset.count y) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [w3_card, w3_card, this]
  refine ⟨(Equiv.sigmaFiberEquiv (fun x : s => f x)).symm.trans
    ((Equiv.sigmaCongrRight fun y => Fintype.equivOfCardEq (hc y)).trans
      (Equiv.sigmaFiberEquiv (fun x : t => g x))), fun x => ?_⟩
  exact (Fintype.equivOfCardEq (hc (f x)) ⟨x, rfl⟩).2

lemma w3_orbit {j j' : ℕ} (hj : j = j') (A : Multiplicity j) (B : Multiplicity j')
    (h : HEq (orbitSet A) (orbitSet B)) :
    ∃ ρ : Fin j → Fin j', Function.Injective ρ ∧ ∀ x y, B s(ρ x, ρ y) = A s(x, y) := by
  subst hj
  have h' := eq_of_heq h
  have hB : B ∈ orbitSet A := by rw [h', mem_orbitSet]; exact ⟨1, act_one _⟩
  obtain ⟨τ, hτ⟩ := (mem_orbitSet _ _).1 hB
  refine ⟨τ, τ.injective, fun x y => ?_⟩
  rw [← hτ]
  simp [act]

lemma w3_emb_idx {n : ℕ} (C : Finset (Fin n)) (a : Fin n) (ha : a ∈ C) :
    emb C ((C.orderIsoOfFin rfl).symm ⟨a, ha⟩) = a := by
  rw [emb, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

lemma w3_cls {n : ℕ} (m m' : Multiplicity n) (C C' : Finset (Fin n))
    (h : cls m' C' = cls m C) : ∃ ψ : Fin n → Fin n, (∀ a ∈ C, ψ a ∈ C') ∧
      (∀ a ∈ C, ∀ b ∈ C, ψ a = ψ b → a = b) ∧
      ∀ a ∈ C, ∀ b ∈ C, m' s(ψ a, ψ b) = m s(a, b) := by
  classical
  unfold cls at h
  rw [Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hj : C.card = C'.card := by
    have := congrArg Fin.val h1
    simpa using this.symm
  obtain ⟨ρ, hρi, hρ⟩ := w3_orbit hj (restr m C) (restr m' C') h2.symm
  refine ⟨fun a => if ha : a ∈ C then emb C' (ρ ((C.orderIsoOfFin rfl).symm ⟨a, ha⟩)) else a,
    ?_, ?_, ?_⟩
  · intro a ha
    simp only [dif_pos ha]
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro a ha b hb hab
    simp only [dif_pos ha, dif_pos hb] at hab
    have := hρi ((emb C').injective hab)
    have := (C.orderIsoOfFin rfl).symm.injective this
    exact congrArg Subtype.val this
  · intro a ha b hb
    simp only [dif_pos ha, dif_pos hb]
    have := hρ ((C.orderIsoOfFin rfl).symm ⟨a, ha⟩) ((C.orderIsoOfFin rfl).symm ⟨b, hb⟩)
    simp only [restr, Sym2.map_pair_eq, w3_emb_idx] at this
    exact this

lemma w3_mem_self {n : ℕ} (m : Multiplicity n) (v : Fin n) : v ∈ comp m v := by
  classical
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.refl

lemma w3_comp_eq {n : ℕ} (m : Multiplicity n) {u v : Fin n} (hu : u ∈ comp m v) :
    comp m u = comp m v := by
  classical
  have hs : Symmetric (Relation.ReflTransGen (Adj m)) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head ⟨hbc.1.symm, by rw [Sym2.eq_swap]; exact hbc.2⟩ ih
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hw; exact hu.trans hw
  · intro hw; exact (hs hu).trans hw

lemma w3_comp_mem {n : ℕ} (m : Multiplicity n) (v : Fin n) : comp m v ∈ comps m := by
  classical
  simp only [comps, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨v, rfl⟩

lemma w3_eq_of_mem {n : ℕ} (m : Multiplicity n) {C : Finset (Fin n)} (hC : C ∈ comps m)
    {x : Fin n} (hx : x ∈ C) : comp m x = C := by
  classical
  simp only [comps, Finset.mem_image, Finset.mem_univ, true_and] at hC
  obtain ⟨w, rfl⟩ := hC
  exact w3_comp_eq m hx

lemma w3_zero {n : ℕ} (m : Multiplicity n) {a b : Fin n} (hab : comp m a ≠ comp m b) :
    m s(a, b) = 0 := by
  by_contra hne
  have hpos : 0 < (m s(a, b) : ℕ) := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
  by_cases h : a = b
  · exact hab (h ▸ rfl)
  · apply hab
    have hb : b ∈ comp m a := by
      classical
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.single ⟨h, hpos⟩
    exact (w3_comp_eq m hb).symm

/-- A3: graphs with the same type are isomorphic. -/
lemma typeOf_inj {n : ℕ} (m m' : Multiplicity n) (hm : m ∈ regular n) (hm' : m' ∈ regular n)
    (h : typeOf m = typeOf m') : ∃ σ : Equiv.Perm (Fin n), act σ m = m' := by
  classical
  obtain ⟨φ, hφ⟩ := w3_fiber (comps m) (comps m') (cls m) (cls m') h
  have hψ : ∀ C : comps m, ∃ ψ : Fin n → Fin n, (∀ a ∈ C.1, ψ a ∈ (φ C).1) ∧
      (∀ a ∈ C.1, ∀ b ∈ C.1, ψ a = ψ b → a = b) ∧
      ∀ a ∈ C.1, ∀ b ∈ C.1, m' s(ψ a, ψ b) = m s(a, b) :=
    fun C => w3_cls m m' C.1 (φ C).1 (hφ C)
  choose ψ hψ1 hψ2 hψ3 using hψ
  let f : Fin n → Fin n := fun v => ψ ⟨comp m v, w3_comp_mem m v⟩ v
  have hfC : ∀ (C : comps m) (v : Fin n), v ∈ C.1 → f v = ψ C v := by
    intro C v hv
    have hc : (⟨comp m v, w3_comp_mem m v⟩ : comps m) = C :=
      Subtype.ext (w3_eq_of_mem m C.2 hv)
    show ψ _ v = _
    rw [hc]
  have hkey : ∀ v, comp m' (f v) = (φ ⟨comp m v, w3_comp_mem m v⟩).1 := fun v =>
    w3_eq_of_mem m' (φ _).2 (hψ1 _ v (w3_mem_self m v))
  have hcomp : ∀ u v, comp m' (f u) = comp m' (f v) → comp m u = comp m v := by
    intro u v huv
    rw [hkey, hkey] at huv
    have := φ.injective (Subtype.ext huv)
    exact congrArg Subtype.val this
  have hinj : Function.Injective f := by
    intro u v huv
    have hc := hcomp u v (by rw [huv])
    let C : comps m := ⟨comp m u, w3_comp_mem m u⟩
    have hu : u ∈ C.1 := w3_mem_self m u
    have hv : v ∈ C.1 := by
      show v ∈ comp m u
      rw [hc]; exact w3_mem_self m v
    exact hψ2 C u hu v hv (by rw [← hfC C u hu, ← hfC C v hv]; exact huv)
  have hbij : Function.Bijective f := ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hbij
  have H : ∀ e, m' (Sym2.map f e) = m e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
    rw [Sym2.map_pair_eq]
    by_cases hab : comp m a = comp m b
    · let C : comps m := ⟨comp m a, w3_comp_mem m a⟩
      have ha : a ∈ C.1 := w3_mem_self m a
      have hb : b ∈ C.1 := by
        show b ∈ comp m a
        rw [hab]; exact w3_mem_self m b
      rw [hfC C a ha, hfC C b hb]
      exact hψ3 C a ha b hb
    · rw [w3_zero m hab, w3_zero m' (fun h => hab (hcomp a b h))]
  refine ⟨σ, ?_⟩
  funext e
  show m (Sym2.map σ.symm e) = m' e
  rw [← H (Sym2.map σ.symm e), Sym2.map_map]
  congr 1
  have : f ∘ ⇑σ.symm = id := by
    funext x
    exact Equiv.ofBijective_apply_symm_apply f hbij x
  rw [this, Sym2.map_id]; rfl

lemma w4_deg {n j : ℕ} (φ : Fin j ↪ Fin n) (M : Multiplicity n) (G : Multiplicity j)
    (hM : ∀ w, M (Sym2.map φ w) = G w) (x : Fin j)
    (h0 : ∀ z : Edge n, φ x ∈ z → (∀ w, Sym2.map φ w ≠ z) → M z = 0) :
    degree M (φ x) = degree G x := by
  classical
  unfold degree
  have hinc : ∀ w, incidence (φ x) (Sym2.map φ w) = incidence x w := by
    intro w; unfold incidence
    have h1 : Sym2.map φ w = s(φ x, φ x) ↔ w = s(x, x) := by
      rw [show s(φ x, φ x) = Sym2.map φ s(x, x) by simp]
      exact (Sym2.map.injective φ.injective).eq_iff
    have h2 : φ x ∈ Sym2.map φ w ↔ x ∈ w := by
      rw [Sym2.mem_map]; constructor
      · rintro ⟨a, ha, h⟩; rw [φ.injective h] at ha; exact ha
      · intro h; exact ⟨x, h, rfl⟩
    simp only [h1, h2]
  have hs : ∑ w : Sym2 (Fin j), (G w : ℕ) * incidence x w = ∑ z ∈ Finset.univ.map
      ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩, (M z : ℕ) * incidence (φ x) z := by
    rw [Finset.sum_map]; simp only [Function.Embedding.coeFn_mk, hM, hinc]
  rw [hs]; symm
  apply Finset.sum_subset (subset_univ _)
  intro z _ hz
  have hz' : ∀ w, Sym2.map φ w ≠ z := fun w hw => hz (by simp [← hw])
  by_cases hx : φ x ∈ z
  · rw [h0 z hx hz']; simp
  · have hne : z ≠ s(φ x, φ x) := by rintro rfl; exact hx (Sym2.mem_mk_left _ _)
    unfold incidence; simp [hx, hne]

lemma w4_cls {n j : ℕ} (m : Multiplicity n) (C : Finset (Fin n)) (hj : j < n + 1)
    (s : Finset (Multiplicity j)) (G : Multiplicity j) (hG : orbitSet G = s)
    (φ : Fin j ↪ Fin n) (hC : C = Finset.univ.map φ) (hm : ∀ w, m (Sym2.map φ w) = G w) :
    cls m C = ⟨⟨j, hj⟩, s⟩ := by
  classical
  have hcard : C.card = j := by rw [hC, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  subst hcard; subst hG
  unfold cls
  refine Sigma.ext rfl (heq_of_eq ?_)
  let e1 : Fin C.card ≃ C := (C.orderIsoOfFin rfl).toEquiv
  have hmemφ : ∀ i, φ i ∈ C := fun i => by
    have := Finset.mem_map_of_mem φ (mem_univ i); rwa [← hC] at this
  let e2 : Fin C.card ≃ C := Equiv.ofBijective (fun i => ⟨φ i, hmemφ i⟩)
    ⟨fun a b h => φ.injective (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
      rw [hC] at hv; simp only [Finset.mem_map, mem_univ, true_and] at hv
      obtain ⟨a, ha⟩ := hv; exact ⟨a, Subtype.ext ha⟩⟩
  let σ : Equiv.Perm (Fin C.card) := (e2.trans e1.symm).symm
  have hσ : ∀ i, emb C (σ.symm i) = φ i := by
    intro i
    simp only [σ, Equiv.symm_symm, Equiv.trans_apply, emb, e1]
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [e2]; rfl
  have hact : act σ (restr m C) = G := by
    funext w
    simp only [act, restr, Sym2.map_map]
    rw [show (⇑(emb C) ∘ ⇑σ.symm) = ⇑φ from funext hσ, hm]
  rw [← hact, orbitSet_act]

lemma w4_main {n k : ℕ} (x : Fin k → Σ j : Fin (n + 1), Finset (Multiplicity j))
    (hx1 : ∀ i, 1 ≤ ((x i).1 : ℕ)) (g : ∀ i, Multiplicity (x i).1)
    (hg : ∀ i, g i ∈ regular _) (hc : ∀ i, IsConnected (g i))
    (ho : ∀ i, orbitSet (g i) = (x i).2) (e : (Σ i, Fin ((x i).1 : ℕ)) ≃ Fin n) :
    ∃ m ∈ regular n, typeOf m = Finset.univ.val.map x := by
  classical
  let F : Sym2 (Σ i, Fin ((x i).1 : ℕ)) → Fin 5 := Sym2.lift ⟨fun a b =>
    if h : a.1 = b.1 then g a.1 s(a.2, cast (congrArg (fun i => Fin ((x i).1 : ℕ)) h.symm) b.2)
    else 0, by
      rintro ⟨i, a⟩ ⟨j, b⟩
      by_cases h : i = j
      · subst h; simp [Sym2.eq_swap]
      · simp [h, Ne.symm h]⟩
  let m : Multiplicity n := fun z => F (Sym2.map e.symm z)
  have hF1 : ∀ i (a b : Fin ((x i).1 : ℕ)), m s(e ⟨i, a⟩, e ⟨i, b⟩) = g i s(a, b) := by
    intro i a b; simp [m, F]
  have hF0 : ∀ i j a b, i ≠ j → m s(e ⟨i, a⟩, e ⟨j, b⟩) = 0 := by
    intro i j a b h; simp [m, F, h]
  let φ : ∀ i, Fin ((x i).1 : ℕ) ↪ Fin n := fun i =>
    ⟨fun a => e ⟨i, a⟩, fun a b h => by simpa using e.injective h⟩
  have hmφ : ∀ i w, m (Sym2.map (φ i) w) = g i w := by
    intro i w; induction w using Sym2.ind with
    | _ a b => rw [Sym2.map_pair_eq]; exact hF1 _ _ _
  have h0 : ∀ i a (z : Edge n), φ i a ∈ z → (∀ w, Sym2.map (φ i) w ≠ z) → m z = 0 := by
    intro i a z hz hw
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hz
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective u
    by_cases hij : i = j
    · subst hij; exact absurd (Sym2.map_pair_eq _ _ _) (hw s(a, b))
    · exact hF0 i j a b hij
  have hreg : m ∈ regular n := by
    unfold regular; simp only [mem_filter, mem_univ, true_and]
    intro v; obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective v
    have := w4_deg (φ i) m (g i) (hmφ i) a (h0 i a)
    change degree m (φ i a) = 4; rw [this]
    have := hg i; unfold regular at this; simp only [mem_filter, mem_univ, true_and] at this
    exact this a
  let B : Fin k → Finset (Fin n) := fun i => Finset.univ.map (φ i)
  have hcomp : ∀ i a, comp m (φ i a) = B i := by
    intro i a; ext v; unfold comp; simp only [mem_filter, mem_univ, true_and, B, mem_map]
    constructor
    · intro h
      induction h with
      | refl => exact ⟨a, rfl⟩
      | tail _ hadj ih =>
        obtain ⟨c, hc'⟩ := ih; subst hc'
        rename_i v' _
        obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective v'
        by_cases hij : i = j
        · subst hij; exact ⟨b, rfl⟩
        · exfalso; have := hadj.2
          rw [show φ i c = e ⟨i, c⟩ from rfl, hF0 i j c b hij] at this; simp at this
    · rintro ⟨b, rfl⟩
      exact (hc i a b).lift (φ i) (fun p q hpq => ⟨(φ i).injective.ne hpq.1, by
        rw [← Sym2.map_pair_eq, hmφ]; exact hpq.2⟩)
  have hcomps : comps m = Finset.univ.image B := by
    ext C; unfold comps; simp only [mem_image, mem_univ, true_and]; constructor
    · rintro ⟨v, rfl⟩; obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective v; exact ⟨i, (hcomp i a).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨φ i ⟨0, hx1 i⟩, hcomp _ _⟩
  have hBinj : Function.Injective B := by
    intro i j h
    have : φ i ⟨0, hx1 i⟩ ∈ B j := h ▸ Finset.mem_map_of_mem _ (mem_univ _)
    simp only [B, mem_map, mem_univ, true_and] at this
    obtain ⟨b, hb⟩ := this
    exact (congrArg Sigma.fst (e.injective hb)).symm
  refine ⟨m, hreg, ?_⟩
  unfold typeOf
  rw [hcomps]
  rw [show Finset.univ.image B = Finset.univ.map ⟨B, hBinj⟩ by ext; simp]
  rw [Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  exact w4_cls m (B i) (x i).1.2 (x i).2 (g i) (ho i) (φ i) rfl (hmφ i)

/-- A4: every component type is realised (disjoint union). -/
lemma typeOf_surj {n : ℕ} (t : Multiset (Σ j : Fin (n + 1), Finset (Multiplicity j)))
    (ht : t ∈ types n) : ∃ m ∈ regular n, typeOf m = t := by
  classical
  unfold types at ht; simp only [mem_filter] at ht
  obtain ⟨-, hall, hsum⟩ := ht
  set l := t.toList with hl
  have hmem : ∀ i : Fin l.length, l.get i ∈ t := fun i => by
    rw [← Multiset.mem_toList]; exact List.get_mem _ _
  have hg : ∀ i : Fin l.length, ∃ G : Multiplicity (l.get i).1, G ∈ regular _ ∧
      IsConnected G ∧ orbitSet G = (l.get i).2 := by
    intro i
    obtain ⟨-, h2⟩ := hall _ (hmem i)
    unfold connClasses at h2; simp only [mem_image, mem_filter] at h2
    obtain ⟨G, ⟨hG, hGc⟩, hGo⟩ := h2; exact ⟨G, hG, hGc, hGo⟩
  choose G hG using hg
  have hcard : Fintype.card (Σ i : Fin l.length, Fin ((l.get i).1 : ℕ)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]; simp only [Fintype.card_fin]
    refine Eq.trans ?_ hsum
    conv_rhs => rw [← Multiset.coe_toList t]
    rw [Multiset.map_coe, Multiset.sum_coe]
    exact Fin.sum_univ_fun_getElem l (fun x => (x.1 : ℕ))
  obtain ⟨m, hm, hty⟩ := w4_main l.get (fun i => (hall _ (hmem i)).1) G (fun i => (hG i).1)
    (fun i => (hG i).2.1) (fun i => (hG i).2.2) (Fintype.equivOfCardEq hcard)
  refine ⟨m, hm, ?_⟩
  rw [hty, Fin.univ_val_map, List.ofFn_get, hl, Multiset.coe_toList]

lemma orbitSet_iff_typeOf {n : ℕ} (a b : Multiplicity n) (ha : a ∈ regular n)
    (hb : b ∈ regular n) : orbitSet a = orbitSet b ↔ typeOf a = typeOf b := by
  constructor
  · intro h
    have : a ∈ orbitSet b := by rw [← h, mem_orbitSet]; exact ⟨1, act_one _⟩
    obtain ⟨σ, rfl⟩ := (mem_orbitSet _ _).1 this
    exact typeOf_act σ b
  · intro h
    obtain ⟨σ, rfl⟩ := typeOf_inj a b ha hb h
    exact (orbitSet_act σ a).symm

lemma allCount_eq_types (n : ℕ) : allCount n = (types n).card := by
  classical
  have ht : types n = (regular n).image typeOf := by
    ext t
    rw [Finset.mem_image]
    constructor
    · intro h; exact typeOf_surj t h
    · rintro ⟨m, hm, rfl⟩; exact typeOf_mem m hm
  rw [ht]
  unfold allCount
  apply Finset.card_bij (fun O hO => typeOf (Classical.choose (Finset.mem_image.1 hO)))
  · intro O hO
    exact Finset.mem_image_of_mem _ (Classical.choose_spec (Finset.mem_image.1 hO)).1
  · intro O hO O' hO' h
    have s1 := Classical.choose_spec (Finset.mem_image.1 hO)
    have s2 := Classical.choose_spec (Finset.mem_image.1 hO')
    rw [← s1.2, ← s2.2]
    exact (orbitSet_iff_typeOf _ _ s1.1 s2.1).2 h
  · intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ht
    have hO : orbitSet m ∈ (regular n).image orbitSet := Finset.mem_image_of_mem _ hm
    refine ⟨orbitSet m, hO, ?_⟩
    have s1 := Classical.choose_spec (Finset.mem_image.1 hO)
    exact (orbitSet_iff_typeOf _ _ s1.1 hm).1 s1.2

/-- Helper for Lemma B: the coefficient of a product of sums of monomials,
as a sum over choices of one exponent index per factor. With `s = Finset.Ico 1 n`,
`t j = range (n / j + 1)`, `w j i = i * j`, `a j i = (c j).multichoose i` this expands
`(smallerComponents c n).coeff n`. -/
lemma coeff_prod_sum_monomial (s : Finset ℕ) (t : ℕ → Finset ℕ) (w : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℕ)
    (n : ℕ) :
    (∏ j ∈ s, ∑ i ∈ t j, Polynomial.monomial (w j i) (a j i)).coeff n =
      ∑ p ∈ s.pi t, if ∑ x ∈ s.attach, w x.1 (p x.1 x.2) = n
        then ∏ x ∈ s.attach, a x.1 (p x.1 x.2) else 0 := by
  rw [Finset.prod_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp_all [eq_comm]

lemma wb_mem_types (n : ℕ) (s : Multiset (Σ j : Fin (n + 1), Finset (Multiplicity j))) :
    s ∈ types n ↔
      (∀ x ∈ s, 1 ≤ (x.1 : ℕ) ∧ x.2 ∈ connClasses x.1) ∧ (s.map fun x => (x.1 : ℕ)).sum = n := by
  classical
  unfold types
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_biUnion]
    refine ⟨Multiset.card s, ?_, Finset.mem_image.2 ⟨⟨s, rfl⟩, Finset.mem_univ _, rfl⟩⟩
    rw [Finset.mem_range]
    have := Multiset.card_nsmul_le_sum (s := s.map fun x => (x.1 : ℕ)) (a := 1)
      (by intro a ha; obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha; exact (h.1 x hx).1)
    simp at this
    omega

lemma wb_split (n : ℕ) (hn : 1 ≤ n) :
    (types n).card = (connClasses n).card +
      ((types n).filter fun s => ∀ x ∈ s, (x.1 : ℕ) < n).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := types n)
    (fun s => ∀ x ∈ s, (x.1 : ℕ) < n), add_comm]
  congr 1
  symm
  refine Finset.card_bij (fun c _ => ({⟨Fin.last n, c⟩} : Multiset _)) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter, wb_mem_types]
    simp [hn, hc]
  · intro a _ b _ h
    simpa using h
  · intro s hs
    rw [Finset.mem_filter, wb_mem_types] at hs
    obtain ⟨⟨h1, hsum⟩, hne⟩ := hs
    push_neg at hne
    obtain ⟨⟨⟨j, hj⟩, c⟩, hx, hxn⟩ := hne
    simp only at hxn
    have hjn : j = n := by omega
    subst hjn
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
    have ht : t = 0 := by
      rw [Multiset.map_cons, Multiset.sum_cons] at hsum
      simp only at hsum
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro y hy
      have h1y := (h1 y (Multiset.mem_cons_of_mem hy)).1
      have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun x => (x.1 : ℕ)) hy)
      omega
    subst ht
    exact ⟨c, (h1 _ (Multiset.mem_cons_self _ _)).2, rfl⟩

lemma wb_filter_sum {α ι : Type*} (q : α → Prop) [DecidablePred q] (S : Finset ι)
    (F : ι → Multiset α) : (∑ x ∈ S, F x).filter q = ∑ x ∈ S, (F x).filter q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

/-- Pairs of size `j` with a connected class. -/
noncomputable def wb_A (n j : ℕ) : Finset (Σ j : Fin (n + 1), Finset (Multiplicity j)) := by
  classical
  exact (Finset.univ : Finset (Σ j : Fin (n + 1), Finset (Multiplicity j))).filter
    fun y => (y.1 : ℕ) = j ∧ y.2 ∈ connClasses y.1

lemma wb_card_A (n j : ℕ) (hj : j < n + 1) : (wb_A n j).card = (connClasses j).card := by
  classical
  symm
  refine Finset.card_bij (fun c _ => (⟨⟨j, hj⟩, c⟩ : Σ j : Fin (n + 1), Finset (Multiplicity j)))
    ?_ ?_ ?_
  · intro c hc
    unfold wb_A
    simp [hc]
  · intro a _ b _ h
    simpa using h
  · intro y hy
    unfold wb_A at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨⟨k, hk⟩, c⟩ := y
    obtain ⟨h1, h2⟩ := hy
    simp only at h1
    subst h1
    exact ⟨c, h2, rfl⟩

/-- The index set of the sigma decomposition. -/
noncomputable def wb_P (n : ℕ) : Finset (∀ j ∈ Finset.Ico 1 n, ℕ) := by
  classical
  exact ((Finset.Ico 1 n).pi fun j => Finset.range (n / j + 1)).filter
    fun p => ∑ x ∈ (Finset.Ico 1 n).attach, p x.1 x.2 * x.1 = n

/-- Choices of parts of each size. -/
abbrev wb_F (n : ℕ) (p : ∀ j ∈ Finset.Ico 1 n, ℕ) : Type :=
  ∀ x : {x // x ∈ Finset.Ico 1 n}, Sym {y // y ∈ wb_A n x.1} (p x.1 x.2)

lemma wb_coeff (n : ℕ) :
    (smallerComponents connectedCount n).coeff n =
      ((wb_P n).sigma fun p => (Finset.univ : Finset (wb_F n p))).card := by
  classical
  unfold smallerComponents
  rw [coeff_prod_sum_monomial, Finset.card_sigma, wb_P, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [Finset.card_univ, Fintype.card_pi, Finset.univ_eq_attach]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hx := (Finset.mem_Ico.1 x.2)
    rw [Sym.card_sym_eq_multichoose, Fintype.card_coe, wb_card_A n x.1 (by omega),
      card_connClasses]
  · rfl

lemma wb_map_sum {α β ι : Type*} (g : α → β) (S : Finset ι) (F : ι → Multiset α) :
    (∑ x ∈ S, F x).map g = ∑ x ∈ S, (F x).map g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

lemma wb_sum_filter {α : Type*} (g : α → ℕ) (S : Finset ℕ) (s : Multiset α) :
    ∑ j ∈ S, s.filter (fun y => g y = j) = s.filter (fun y => g y ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ih, Multiset.filter_add_filter]
    have h0 : s.filter (fun y => g y = a ∧ g y ∈ S) = 0 := by
      rw [Multiset.filter_eq_nil]
      rintro y _ ⟨h1, h2⟩
      exact ha (h1 ▸ h2)
    rw [h0, add_zero]
    congr 1
    funext y
    simp [Finset.mem_insert]

lemma wb_msum {ι : Type*} (S : Finset ι) (F : ι → Multiset ℕ) :
    (∑ x ∈ S, F x).sum = ∑ x ∈ S, (F x).sum := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]

/-- The multiset assembled from a choice of parts. -/
noncomputable def wb_G (n : ℕ) (p : ∀ j ∈ Finset.Ico 1 n, ℕ) (f : wb_F n p) :
    Multiset (Σ j : Fin (n + 1), Finset (Multiplicity j)) :=
  ∑ x, (f x).1.map Subtype.val

lemma wb_size {n j : ℕ} (y : {y // y ∈ wb_A n j}) : (y.1.1 : ℕ) = j := by
  have := y.2
  unfold wb_A at this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this.1

lemma wb_sum_part {n : ℕ} (x : {x // x ∈ Finset.Ico 1 n}) (k : ℕ) (t : Sym {y // y ∈ wb_A n x.1} k) :
    ((t.1.map Subtype.val).map fun y => (y.1 : ℕ)).sum = k * x.1 := by
  rw [Multiset.map_map]
  have : Multiset.map ((fun y : Σ j : Fin (n + 1), Finset (Multiplicity j) => (y.1 : ℕ)) ∘
      Subtype.val) t.1 = Multiset.map (fun _ => x.1) t.1 :=
    Multiset.map_congr rfl (fun z _ => wb_size z)
  rw [this, Multiset.map_const', Multiset.sum_replicate, t.2, smul_eq_mul]

lemma wb_G_weight (n : ℕ) (p : ∀ j ∈ Finset.Ico 1 n, ℕ) (f : wb_F n p) :
    ((wb_G n p f).map fun y => (y.1 : ℕ)).sum = ∑ x ∈ (Finset.Ico 1 n).attach, p x.1 x.2 * x.1 := by
  unfold wb_G
  rw [wb_map_sum, wb_msum]
  exact Finset.sum_congr (Finset.univ_eq_attach _) fun x _ => wb_sum_part x _ (f x)

lemma wb_filter_G (n : ℕ) (p : ∀ j ∈ Finset.Ico 1 n, ℕ) (f : wb_F n p)
    (x : {x // x ∈ Finset.Ico 1 n}) :
    (wb_G n p f).filter (fun y => (y.1 : ℕ) = x.1) = (f x).1.map Subtype.val := by
  classical
  unfold wb_G
  rw [wb_filter_sum, Finset.sum_eq_single x]
  · rw [Multiset.filter_eq_self]
    intro y hy
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy
    exact wb_size z
  · intro x' _ hx'
    rw [Multiset.filter_eq_nil]
    intro y hy
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy
    rw [wb_size z]
    exact fun h => hx' (Subtype.ext h)
  · simp

lemma wb_small (n : ℕ) (hn : 1 ≤ n) :
    ((types n).filter fun s => ∀ x ∈ s, (x.1 : ℕ) < n).card =
      (smallerComponents connectedCount n).coeff n := by
  classical
  rw [wb_coeff]
  symm
  refine Finset.card_bij (fun a _ => wb_G n a.1 a.2) ?_ ?_ ?_
  · rintro ⟨p, f⟩ ha
    rw [Finset.mem_sigma] at ha
    have hP := ha.1
    unfold wb_P at hP
    rw [Finset.mem_filter] at hP
    have hmem : ∀ y ∈ wb_G n p f, ∃ x : {x // x ∈ Finset.Ico 1 n},
        (y.1 : ℕ) = x.1 ∧ y.2 ∈ connClasses y.1 := by
      intro y hy
      unfold wb_G at hy
      obtain ⟨x, _, hx⟩ := Multiset.mem_sum.1 hy
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hx
      have := z.2
      unfold wb_A at this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨x, this⟩
    rw [Finset.mem_filter, wb_mem_types]
    refine ⟨⟨fun y hy => ?_, ?_⟩, fun y hy => ?_⟩
    · obtain ⟨x, h1, h2⟩ := hmem y hy
      have := Finset.mem_Ico.1 x.2
      exact ⟨by omega, h2⟩
    · rw [wb_G_weight]; exact hP.2
    · obtain ⟨x, h1, h2⟩ := hmem y hy
      have := Finset.mem_Ico.1 x.2
      omega
  · rintro ⟨p, f⟩ _ ⟨q, h⟩ _ hEq
    simp only at hEq
    have hx : ∀ x, (f x).1.map Subtype.val = (h x).1.map Subtype.val := fun x => by
      rw [← wb_filter_G n p f x, ← wb_filter_G n q h x, hEq]
    have hx' : ∀ x, (f x).1 = (h x).1 := fun x =>
      Multiset.map_injective Subtype.val_injective (hx x)
    have hpq : p = q := by
      funext j hj
      have := congrArg Multiset.card (hx' ⟨j, hj⟩)
      rwa [(f _).2, (h _).2] at this
    subst hpq
    have : f = h := funext fun x => Subtype.ext (hx' x)
    subst this
    rfl
  · intro s hs
    rw [Finset.mem_filter, wb_mem_types] at hs
    obtain ⟨⟨h1, hsum⟩, hlt⟩ := hs
    have hA : ∀ x : {x // x ∈ Finset.Ico 1 n},
        ∀ y ∈ s.filter (fun y => (y.1 : ℕ) = x.1), y ∈ wb_A n x.1 := by
      intro x y hy
      rw [Multiset.mem_filter] at hy
      unfold wb_A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.2, (h1 y hy.1).2⟩
    let p : ∀ j ∈ Finset.Ico 1 n, ℕ := fun j _ => Multiset.card (s.filter fun y => (y.1 : ℕ) = j)
    let f : wb_F n p := fun x =>
      ⟨(s.filter fun y => (y.1 : ℕ) = x.1).pmap Subtype.mk (hA x), Multiset.card_pmap _ _ _⟩
    have hG : wb_G n p f = s := by
      unfold wb_G
      simp only [f, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
      rw [Finset.univ_eq_attach,
        Finset.sum_attach (Finset.Ico 1 n) (fun j => s.filter fun y => (y.1 : ℕ) = j),
        wb_sum_filter, Multiset.filter_eq_self]
      intro y hy
      rw [Finset.mem_Ico]
      exact ⟨(h1 y hy).1, hlt y hy⟩
    have hW := wb_G_weight n p f
    rw [hG, hsum] at hW
    refine ⟨⟨p, f⟩, ?_, hG⟩
    rw [Finset.mem_sigma]
    refine ⟨?_, Finset.mem_univ _⟩
    unfold wb_P
    rw [Finset.mem_filter, Finset.mem_pi]
    refine ⟨fun j hj => ?_, hW.symm⟩
    have hj1 := (Finset.mem_Ico.1 hj).1
    show p j hj ∈ Finset.range (n / j + 1)
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
    have := Finset.single_le_sum (f := fun x : {x // x ∈ Finset.Ico 1 n} => p x.1 x.2 * x.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨j, hj⟩)
    simp only at this
    omega

/-- Lemma B (Euler transform count). For `n ≥ 1`, the multisets in `types n` are
either a single connected class of size `n` (`card_connClasses n` of them) or have all parts of
size `< n`; the latter are counted by the coefficient of `x ^ n` in `smallerComponents`,
since choosing `i` parts with repetition among `connectedCount j` classes of size `j` is
counted by `Nat.multichoose`, and the product over `j` multiplies the generating series. -/
lemma types_card (n : ℕ) (hn : 1 ≤ n) :
    (types n).card = connectedCount n + (smallerComponents connectedCount n).coeff n := by
  rw [wb_split n hn, card_connClasses, wb_small n hn]

/-- Lemma 3, from lemmas A and B above. -/
lemma components (n : ℕ) (hn : 1 ≤ n) :
    allCount n = connectedCount n + (smallerComponents connectedCount n).coeff n := by
  rw [allCount_eq_types, types_card n hn]

end OMA.P_mo_413238

theorem OMA.solution : type_of% @OMA.S_mo_413238.main := by
  classical
  intro n hn
  rw [← OMA.P_mo_413238.components n hn, ← OMA.P_mo_413238.burnside n]
  exact Finset.sum_congr rfl fun σ _ => (OMA.P_mo_413238.fixedCount_eq σ).symm
