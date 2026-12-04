import OMAStatements.S_mo_467765

open OMA.S_mo_467765
open Set TopologicalSpace

namespace Mo467765

abbrev Vert := Set ℕ
abbrev Edge := Vert × Vert × ℕ

inductive Space
  | vertex (a : Vert)
  | middle (e : Edge)
  | point (e : Edge) (side : Bool) (j : ℕ)

open Space

def endpoint (e : Edge) (s : Bool) : Vert :=
  if s then e.1 else e.2.1

def region : Space → ℕ → Set Space
  | vertex a, n => {y | match y with
    | vertex b => b = a
    | middle _ => False
    | point e s _ => endpoint e s = a ∧ n ≤ e.2.2}
  | middle e, n => {y | match y with
    | vertex _ => False
    | middle f => f = e
    | point f _ j => f = e ∧ n ≤ j}
  | point e s j, _ => {point e s j}

lemma mem_region_self (x : Space) (n : ℕ) : x ∈ region x n := by
  cases x <;> simp [region]

lemma region_mono (x : Space) {m n : ℕ} (h : m ≤ n) : region x n ⊆ region x m := by
  intro y hy
  cases x <;> cases y <;> simp_all [region] <;> omega

lemma region_inside {x y : Space} {n : ℕ} (h : y ∈ region x n) :
    region y n ⊆ region x n := by
  cases y with
  | point e s j => simpa [region] using h
  | vertex b =>
    cases x <;> simp_all [region]
  | middle f =>
    cases x <;> simp_all [region]

instance : TopologicalSpace Space where
  IsOpen U := ∀ x ∈ U, ∃ n, region x n ⊆ U
  isOpen_univ := fun _ _ => ⟨0, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨m, hm⟩ := hU x hx.1
    obtain ⟨n, hn⟩ := hV x hx.2
    exact ⟨max m n, fun _ hy =>
      ⟨hm (region_mono x (le_max_left m n) hy), hn (region_mono x (le_max_right m n) hy)⟩⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨n, hn⟩ := hS U hU x hxU
    exact ⟨n, hn.trans (subset_sUnion_of_mem hU)⟩

lemma region_open (x : Space) (n : ℕ) : IsOpen (region x n) :=
  fun _ hy => ⟨n, region_inside hy⟩

lemma open_region {U : Set Space} (h : IsOpen U) {x : Space} (hx : x ∈ U) :
    ∃ n, region x n ⊆ U := h x hx

def bound : Space → ℕ
  | vertex _ => 0
  | middle e => e.2.2 + 1
  | point e _ j => max (e.2.2 + 1) (j + 1)

lemma space_t2 : T2Space Space := by
  rw [t2Space_iff]
  intro x y hxy
  let r := max (bound x) (bound y)
  have hx : bound x ≤ r := le_max_left _ _
  have hy : bound y ≤ r := le_max_right _ _
  refine ⟨region x r, region y r, region_open _ _, region_open _ _,
    mem_region_self _ _, mem_region_self _ _, disjoint_left.mpr ?_⟩
  intro z hz h'z
  clear_value r
  cases x <;> cases y <;> cases z <;>
    simp [region, bound] at hx hy hz h'z hxy <;> grind

def grade : Space → ℕ → ℕ × ℕ × ℕ
  | vertex _, n => (0, n, 0)
  | middle e, n => (1, e.2.2, n)
  | point e _ j, _ => (2, e.2.2, j)

def layer (k : ℕ × ℕ × ℕ) : Set (Set Space) :=
  { U | ∃ x n, grade x n = k ∧ U = region x n }

def candidates (x : Space) (k : ℕ × ℕ × ℕ) : Set (Set Space) :=
  match x with
  | vertex a => {region (vertex a) k.2.1}
  | middle e => {region (vertex e.1) k.2.1, region (vertex e.2.1) k.2.1, region (middle e) k.2.2}
  | point e s j =>
    {region (vertex e.1) k.2.1, region (vertex e.2.1) k.2.1, region (middle e) k.2.2,
      region (point e s j) 0}

lemma candidates_finite (x : Space) (k : ℕ × ℕ × ℕ) : (candidates x k).Finite := by
  cases x <;> simp [candidates]

lemma layer_locallyFinite (k : ℕ × ℕ × ℕ) : IsLocallyFiniteFamily (layer k) := by
  intro x
  let r := max (k.2.1 + 1) (k.2.2 + 1)
  have hr₁ : k.2.1 + 1 ≤ r := le_max_left _ _
  have hr₂ : k.2.2 + 1 ≤ r := le_max_right _ _
  refine ⟨region x r, region_open _ _, mem_region_self _ _, (candidates_finite x k).subset ?_⟩
  rintro U ⟨⟨y, n, hy, rfl⟩, z, hz, hx⟩
  clear_value r
  rcases k with ⟨tag, a, b⟩
  cases x <;> cases y <;> cases z <;>
    simp [region, grade, candidates] at hr₁ hr₂ hy hz hx ⊢ <;>
    try (first | contradiction | omega)
  all_goals try simp_all
  all_goals try grind [endpoint]
  all_goals
    simp only [endpoint] at hz
    split at hz <;> simp_all

def decode (n : ℕ) : ℕ × ℕ × ℕ :=
  ((Nat.unpair n).1, Nat.unpair (Nat.unpair n).2)

lemma decode_pair (a b c : ℕ) : decode (Nat.pair a (Nat.pair b c)) = (a, b, c) := by
  simp [decode, Nat.unpair_pair]

lemma layer_basis : IsTopologicalBasis (⋃ n, layer (decode n)) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U hU
    obtain ⟨k, x, n, _, rfl⟩ := mem_iUnion.mp hU
    exact region_open _ _
  · intro x U hx hU
    obtain ⟨n, hn⟩ := open_region hU hx
    let k := grade x n
    refine ⟨region x n, mem_iUnion.mpr ⟨Nat.pair k.1 (Nat.pair k.2.1 k.2.2), ?_⟩,
      mem_region_self _ _, hn⟩
    exact ⟨x, n, by rw [decode_pair], rfl⟩

lemma region_vertex_hits (e : Edge) (s : Bool) (n m : ℕ) (h : n ≤ e.2.2) :
    (region (vertex (endpoint e s)) n ∩ region (middle e) m).Nonempty :=
  ⟨point e s m, by simp [region, h]⟩

lemma no_discrete_basis : ¬ HasSigmaDiscreteBasis Space := by
  classical
  rintro ⟨D, hD, hB⟩
  have hex (a : Vert) : ∃ n U, U ∈ D n ∧ vertex a ∈ U ∧ U ⊆ region (vertex a) 0 := by
    obtain ⟨U, hU, ha, hs⟩ := hB.mem_nhds_iff.mp
      ((region_open (vertex a) 0).mem_nhds (mem_region_self (vertex a) 0))
    obtain ⟨n, hn⟩ := mem_iUnion.mp hU
    exact ⟨n, U, hn, ha, hs⟩
  choose n U hU hmem hsub using hex
  have hOpen (a : Vert) : IsOpen (U a) :=
    hB.isOpen (mem_iUnion.mpr ⟨n a, hU a⟩)
  have hinj : Function.Injective n := by
    intro a b hab
    obtain ⟨p, hp⟩ := open_region (hOpen a) (hmem a)
    obtain ⟨q, hq⟩ := open_region (hOpen b) (hmem b)
    let e : Edge := (a, b, max p q)
    obtain ⟨W, hW, hm, hWs⟩ := hD (n a) (middle e)
    obtain ⟨m, hmW⟩ := open_region hW hm
    have haW : (U a ∩ W).Nonempty := by
      have h := region_vertex_hits e true p m (le_max_left p q)
      exact h.mono (inter_subset_inter hp hmW)
    have hbW : (U b ∩ W).Nonempty := by
      have h := region_vertex_hits e false q m (le_max_right p q)
      exact h.mono (inter_subset_inter hq hmW)
    have heq : U a = U b := hWs ⟨hU a, haW⟩ ⟨hab ▸ hU b, hbW⟩
    have hb : vertex b ∈ region (vertex a) 0 := hsub a (heq ▸ hmem b)
    exact (show b = a from hb).symm
  let bad : Vert := {i | ¬ ∃ a : Vert, n a = i ∧ i ∈ a}
  have h : n bad ∈ bad ↔ ¬ n bad ∈ bad := by
    change (¬ ∃ a : Vert, n a = n bad ∧ n bad ∈ a) ↔ _
    constructor
    · exact fun hn hm => hn ⟨bad, rfl, hm⟩
    · rintro hn ⟨a, ha, hm⟩
      exact hn (hinj ha ▸ hm)
  tauto

end Mo467765

theorem OMA.solution : type_of% @OMA.S_mo_467765.main := by
  exact ⟨Mo467765.Space, inferInstance, Mo467765.space_t2,
    ⟨fun n => Mo467765.layer (Mo467765.decode n), fun n => Mo467765.layer_locallyFinite _,
      Mo467765.layer_basis⟩, Mo467765.no_discrete_basis⟩
