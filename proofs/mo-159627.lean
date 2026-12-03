import OMAStatements.S_mo_159627
import Mathlib

open OMA.S_mo_159627
open SimpleGraph

/- The two copies of K₃,₃ below refute the requested inequality. The file
   proves its negation. The revised file has not been run through Lean. -/

namespace Mo159627Counterexample

abbrev GraphIndex := Option (Fin 2)

def copyVertices (i : Fin 2) : Finset (Fin 10) :=
  if i = 0 then {0, 1, 2, 3, 4, 5} else {0, 1, 6, 7, 8, 9}

def activeVertices : GraphIndex → Finset (Fin 10)
  | none => Finset.univ
  | some i => copyVertices i

abbrev Vertex (j : GraphIndex) : Type :=
  match j with
  | none => Fin 10
  | some i => {v : Fin 10 // v ∈ copyVertices i}

instance vertexFintype (j : GraphIndex) : Fintype (Vertex j) := by
  cases j with
  | none => exact inferInstanceAs (Fintype (Fin 10))
  | some i => exact Finset.fintypeCoeSort (copyVertices i)

instance vertexDecidableEq (j : GraphIndex) : DecidableEq (Vertex j) := by
  cases j with
  | none => exact inferInstanceAs (DecidableEq (Fin 10))
  | some i => exact inferInstanceAs (DecidableEq {v : Fin 10 // v ∈ copyVertices i})

def vertexCode : (j : GraphIndex) → Vertex j → Fin 10
  | none, v => v
  | some _, v => v.val

def vertexOfCode : (j : GraphIndex) → (v : Fin 10) → v ∈ activeVertices j → Vertex j
  | none, v, _ => v
  | some _, v, hv => ⟨v, hv⟩

lemma vertexCode_ofCode (j : GraphIndex) (v : Fin 10) (hv : v ∈ activeVertices j) :
    vertexCode j (vertexOfCode j v hv) = v := by
  cases j <;> rfl

lemma vertexCode_injective (j : GraphIndex) : Function.Injective (vertexCode j) := by
  cases j with
  | none => exact fun _ _ h => h
  | some i => exact fun _ _ h => Subtype.ext h

/- The rotation of the union is from
   https://mathoverflow.net/questions/162153/additivity-of-genus-of-a-graph/162159 -/
def unionRows : Fin 10 → List (Fin 10) :=
  ![[3, 4, 8, 5, 6, 7], [3, 7, 8, 4, 6, 5], [3, 5, 4], [0, 1, 2],
    [0, 2, 1], [0, 2, 1], [0, 1, 9], [0, 9, 1], [0, 1, 9], [6, 8, 7]]

def rows : GraphIndex → Fin 10 → List (Fin 10)
  | none, v => unionRows v
  | some i, v =>
    if v ∈ copyVertices i then
      (unionRows v).filter (fun w => decide (w ∈ copyVertices i))
    else []

def rowAdj (j : GraphIndex) (u v : Fin 10) : Prop :=
  v ∈ rows j u

instance rowAdjDecidable (j : GraphIndex) : DecidableRel (rowAdj j) :=
  fun u v => inferInstanceAs (Decidable (v ∈ rows j u))

lemma rowAdj_symm (j : GraphIndex) :
    ∀ u v : Fin 10, rowAdj j u v → rowAdj j v u := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma rowAdj_irrefl (j : GraphIndex) : ∀ u : Fin 10, ¬ rowAdj j u u := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma rowAdj_active (j : GraphIndex) :
    ∀ u v : Fin 10, rowAdj j u v → u ∈ activeVertices j := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

def counterGraph (j : GraphIndex) : SimpleGraph (Vertex j) where
  Adj u v := rowAdj j (vertexCode j u) (vertexCode j v)
  symm := ⟨fun u v => rowAdj_symm j (vertexCode j u) (vertexCode j v)⟩
  loopless := ⟨fun u => rowAdj_irrefl j (vertexCode j u)⟩

instance graphAdjDecidable (j : GraphIndex) : DecidableRel (counterGraph j).Adj :=
  fun u v => rowAdjDecidable j (vertexCode j u) (vertexCode j v)

lemma copy_adj_sub (i : Fin 2) :
    ∀ u v : Fin 10, rowAdj (some i) u v → rowAdj none u v := by
  fin_cases i <;> decide +kernel

def counterCopies (i : Fin 2) : (counterGraph none).Subgraph where
  verts := (copyVertices i : Set (Fin 10))
  Adj := rowAdj (some i)
  adj_sub := fun {u v} => copy_adj_sub i u v
  edge_vert := fun {u v} => rowAdj_active (some i) u v
  symm := ⟨rowAdj_symm (some i)⟩

def dartCode (j : GraphIndex) (d : (counterGraph j).Dart) : Fin 10 × Fin 10 :=
  (vertexCode j d.fst, vertexCode j d.snd)

lemma dartCode_injective (j : GraphIndex) : Function.Injective (dartCode j) := by
  intro d e h
  apply Dart.ext
  exact Prod.ext (vertexCode_injective j (congrArg Prod.fst h))
    (vertexCode_injective j (congrArg Prod.snd h))

def dartOfCode (j : GraphIndex) (u v : Fin 10) (h : rowAdj j u v) :
    (counterGraph j).Dart := by
  let a := vertexOfCode j u (rowAdj_active j u v h)
  let b := vertexOfCode j v (rowAdj_active j v u (rowAdj_symm j u v h))
  refine ⟨(a, b), ?_⟩
  change rowAdj j (vertexCode j a) (vertexCode j b)
  simpa only [a, b, vertexCode_ofCode] using h

def cyclicNext (l : List (Fin 10)) (v : Fin 10) : Fin 10 :=
  (l.drop (l.idxOf v + 1)).headD (l.headD 0)

lemma next_adj (j : GraphIndex) :
    ∀ u v : Fin 10, rowAdj j u v → rowAdj j u (cyclicNext (rows j u) v) := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma prev_adj (j : GraphIndex) :
    ∀ u v : Fin 10, rowAdj j u v → rowAdj j u (cyclicNext (rows j u).reverse v) := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

def nextDart (j : GraphIndex) (d : (counterGraph j).Dart) : (counterGraph j).Dart :=
  dartOfCode j (vertexCode j d.fst)
    (cyclicNext (rows j (vertexCode j d.fst)) (vertexCode j d.snd))
    (next_adj j (vertexCode j d.fst) (vertexCode j d.snd) d.adj)

def prevDart (j : GraphIndex) (d : (counterGraph j).Dart) : (counterGraph j).Dart :=
  dartOfCode j (vertexCode j d.fst)
    (cyclicNext (rows j (vertexCode j d.fst)).reverse (vertexCode j d.snd))
    (prev_adj j (vertexCode j d.fst) (vertexCode j d.snd) d.adj)

lemma prev_next (j : GraphIndex) :
    ∀ d : (counterGraph j).Dart, prevDart j (nextDart j d) = d := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma next_prev (j : GraphIndex) :
    ∀ d : (counterGraph j).Dart, nextDart j (prevDart j d) = d := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

def rotation (j : GraphIndex) : Equiv.Perm (counterGraph j).Dart :=
  ⟨nextDart j, prevDart j, prev_next j, next_prev j⟩

lemma sameCycle_pow_point {α : Type*} (p : Equiv.Perm α) (x : α) (n : ℕ) :
    p.SameCycle x ((p ^ n) x) := by
  exact ⟨(n : ℤ), by rw [zpow_natCast]⟩

lemma sameCycle_of_roots {α β γ : Type*} [Finite α] {N : ℕ}
    (p : Equiv.Perm α) (label : α → β) (encode : α → γ)
    (he : Function.Injective encode) (root : β → γ)
    (hstep : ∀ x, label (p x) = label x)
    (hroot : ∀ x, ∃ k : Fin N, encode ((p ^ k.val) x) = root (label x))
    (x y : α) : p.SameCycle x y ↔ label x = label y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have invariant (n : ℕ) : label ((p ^ n) x) = label x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    exact (invariant k).symm.trans (congrArg label hk)
  · intro h
    obtain ⟨m, hm⟩ := hroot x
    obtain ⟨n, hn⟩ := hroot y
    have heq : (p ^ m.val) x = (p ^ n.val) y :=
      he (hm.trans ((congrArg root h).trans hn.symm))
    have hc := sameCycle_pow_point p x m.val
    rw [heq] at hc
    exact hc.trans (sameCycle_pow_point p y n.val).symm

def vertexRoot (j : GraphIndex) (v : Vertex j) : Fin 10 × Fin 10 :=
  (vertexCode j v, (rows j (vertexCode j v)).headD 0)

lemma rotation_fst (j : GraphIndex) :
    ∀ d : (counterGraph j).Dart, (rotation j d).fst = d.fst := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma rotation_reaches_root (j : GraphIndex) :
    ∀ d : (counterGraph j).Dart, ∃ k : Fin 6,
      dartCode j (((rotation j) ^ k.val) d) = vertexRoot j d.fst := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma rotation_valid (j : GraphIndex) : IsRotation (counterGraph j) (rotation j) := by
  intro d e
  exact sameCycle_of_roots (rotation j) (fun d => d.fst) (dartCode j)
    (dartCode_injective j) (vertexRoot j) (rotation_fst j) (rotation_reaches_root j) d e

def faceLists : GraphIndex → List (List (Fin 10 × Fin 10))
  | none =>
    [[(0, 3), (3, 1), (1, 7), (7, 0)],
     [(0, 4), (4, 2), (2, 3), (3, 0)],
     [(0, 8), (8, 1), (1, 4), (4, 0)],
     [(0, 5), (5, 2), (2, 4), (4, 1), (1, 6), (6, 9), (9, 8), (8, 0)],
     [(0, 6), (6, 1), (1, 5), (5, 0)],
     [(0, 7), (7, 9), (9, 6), (6, 0)],
     [(1, 3), (3, 2), (2, 5), (5, 1)],
     [(1, 8), (8, 9), (9, 7), (7, 1)]]
  | some i =>
    if i = 0 then
      [[(0, 3), (3, 1), (1, 4), (4, 0), (0, 5), (5, 2), (2, 4), (4, 1), (1, 5), (5, 0)],
       [(0, 4), (4, 2), (2, 3), (3, 0)],
       [(1, 3), (3, 2), (2, 5), (5, 1)]]
    else
      [[(0, 8), (8, 1), (1, 6), (6, 9), (9, 8), (8, 0), (0, 6), (6, 1), (1, 7), (7, 0)],
       [(0, 7), (7, 9), (9, 6), (6, 0)],
       [(1, 8), (8, 9), (9, 7), (7, 1)]]

def faceLabel (j : GraphIndex) (d : (counterGraph j).Dart) : ℕ :=
  (faceLists j).findIdx (fun l => l.contains (dartCode j d))

def faceRoot (j : GraphIndex) (n : ℕ) : Fin 10 × Fin 10 :=
  ((faceLists j).drop n |>.headD []).headD (0, 0)

def certifiedFaces (j : GraphIndex) : Equiv.Perm (counterGraph j).Dart :=
  facePerm (counterGraph j) (rotation j)

lemma face_label_step (j : GraphIndex) :
    ∀ d : (counterGraph j).Dart, faceLabel j (certifiedFaces j d) = faceLabel j d := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma face_reaches_root (j : GraphIndex) :
    ∀ d : (counterGraph j).Dart, ∃ k : Fin 10,
      dartCode j (((certifiedFaces j) ^ k.val) d) = faceRoot j (faceLabel j d) := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma face_label_bounded (j : GraphIndex) :
    ∀ d : (counterGraph j).Dart, faceLabel j d < (faceLists j).length := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma face_label_surjective (j : GraphIndex) :
    ∀ a : Fin (faceLists j).length, ∃ d : (counterGraph j).Dart, faceLabel j d = a.val := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma face_orbit_card (j : GraphIndex) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (certifiedFaces j))) =
      (faceLists j).length := by
  let S := Equiv.Perm.SameCycle.setoid (certifiedFaces j)
  have hc := sameCycle_of_roots (certifiedFaces j) (faceLabel j) (dartCode j)
    (dartCode_injective j) (faceRoot j) (face_label_step j) (face_reaches_root j)
  let f : Quotient S → Fin (faceLists j).length :=
    Quotient.lift (fun d => ⟨faceLabel j d, face_label_bounded j d⟩)
      (fun d e h => Fin.ext ((hc d e).mp h))
  have hi : Function.Injective f := by
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro d e h
    apply Quotient.sound
    exact (hc d e).mpr (congrArg Fin.val h)
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨d, hd⟩ := face_label_surjective j a
    exact ⟨Quotient.mk S d, Fin.ext hd⟩
  exact (Nat.card_eq_of_bijective f ⟨hi, hs⟩).trans (Nat.card_fin _)

def origin (j : GraphIndex) : Vertex j :=
  vertexOfCode j 0 (by
    cases j with
    | none => decide
    | some i => fin_cases i <;> decide)

lemma short_paths (j : GraphIndex) :
    ∀ v : Vertex j, v = origin j ∨ (counterGraph j).Adj (origin j) v ∨
      ∃ w : Vertex j, (counterGraph j).Adj (origin j) w ∧ (counterGraph j).Adj w v := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma component_card (j : GraphIndex) : Nat.card (counterGraph j).ConnectedComponent = 1 := by
  have hr (v : Vertex j) : (counterGraph j).Reachable (origin j) v := by
    rcases short_paths j v with h | h | ⟨w, hw, hv⟩
    · subst v
      exact SimpleGraph.Reachable.refl _
    · exact h.reachable
    · exact hw.reachable.trans hv.reachable
  have hp : (counterGraph j).Preconnected :=
    fun u v => (hr u).symm.trans (hr v)
  letI : Subsingleton (counterGraph j).ConnectedComponent :=
    hp.subsingleton_connectedComponent
  exact Nat.card_of_subsingleton ((counterGraph j).connectedComponentMk (origin j))

lemma has_neighbor (j : GraphIndex) :
    ∀ v : Vertex j, ∃ w : Vertex j, (counterGraph j).Adj v w := by
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma isolated_empty (j : GraphIndex) :
    {v : Vertex j | ∀ w : Vertex j, ¬ (counterGraph j).Adj v w} = ∅ := by
  ext v
  constructor
  · intro h
    obtain ⟨w, hw⟩ := has_neighbor j v
    exact False.elim (h w hw)
  · intro h
    simp at h

lemma rotation_face_card (j : GraphIndex) :
    numFaces (counterGraph j) (rotation j) = (faceLists j).length := by
  unfold numFaces
  rw [isolated_empty, Set.ncard_empty, Nat.add_zero]
  exact face_orbit_card j

def vertexCount : GraphIndex → ℕ
  | none => 10
  | some _ => 6

def edgeCount : GraphIndex → ℕ
  | none => 18
  | some _ => 9

lemma vertex_card (j : GraphIndex) : Nat.card (Vertex j) = vertexCount j := by
  rw [Nat.card_eq_fintype_card]
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma dart_card (j : GraphIndex) : Nat.card (counterGraph j).Dart = 2 * edgeCount j := by
  rw [Nat.card_eq_fintype_card]
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma edge_card (j : GraphIndex) : (counterGraph j).edgeSet.ncard = edgeCount j := by
  have he := (counterGraph j).dart_card_eq_twice_card_edges
  have hd : Fintype.card (counterGraph j).Dart = 2 * edgeCount j := by
    simpa only [Nat.card_eq_fintype_card] using dart_card j
  rw [← (counterGraph j).coe_edgeFinset, Set.ncard_coe_finset]
  omega

lemma first_four_injective {α : Type*} (p : Equiv.Perm α) (x : α)
    (h₁ : p x ≠ x) (h₂ : p (p x) ≠ x) (h₃ : p (p (p x)) ≠ x) :
    Function.Injective (fun i : Fin 4 => (p ^ i.val) x) := by
  have ordered (i j : Fin 4) (hle : i.val ≤ j.val)
      (h : (p ^ i.val) x = (p ^ j.val) x) : i = j := by
    by_contra hne
    have hne' : i.val ≠ j.val := fun h' => hne (Fin.ext h')
    have hi := i.isLt
    have hj := j.isLt
    have hadd : j.val = i.val + (j.val - i.val) := by omega
    have hret : (p ^ (j.val - i.val)) x = x := by
      apply (p ^ i.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hadd]
      exact h.symm
    have hdiff : j.val - i.val = 1 ∨ j.val - i.val = 2 ∨ j.val - i.val = 3 := by
      omega
    rcases hdiff with hd | hd | hd
    · rw [hd] at hret
      exact h₁ hret
    · rw [hd] at hret
      exact h₂ hret
    · rw [hd] at hret
      exact h₃ hret
  intro i j h
  rcases le_total i.val j.val with hle | hle
  · exact ordered i j hle h
  · exact (ordered j i hle h.symm).symm

lemma four_darts_per_cycle {α : Type*} [Finite α] (p : Equiv.Perm α)
    (hfour : ∀ x : α, Function.Injective (fun i : Fin 4 => (p ^ i.val) x)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) * 4 ≤ Nat.card α := by
  let S := Equiv.Perm.SameCycle.setoid p
  let Q := Quotient S
  let f : Q × Fin 4 → α := fun a => (p ^ a.2.val) a.1.out
  have hproj (a : Q × Fin 4) : Quotient.mk S (f a) = a.1 := by
    calc
      Quotient.mk S (f a) = Quotient.mk S a.1.out :=
        (Quotient.sound (s := S) (sameCycle_pow_point p a.1.out a.2.val)).symm
      _ = a.1 := Quotient.out_eq _
  have hf : Function.Injective f := by
    rintro ⟨q, i⟩ ⟨r, j⟩ h
    have hqr : q = r := (hproj (q, i)).symm.trans
      ((congrArg (Quotient.mk S) h).trans (hproj (r, j)))
    subst r
    have hij : i = j := hfour q.out h
    exact congrArg (Prod.mk q) hij
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hf

def leftSide (j : GraphIndex) (v : Vertex j) : Bool :=
  decide ((vertexCode j v).val < 3 ∨ (vertexCode j v).val = 9)

lemma copy_dart_switches_side (i : Fin 2) :
    ∀ d : (counterGraph (some i)).Dart,
      leftSide (some i) d.snd = !(leftSide (some i) d.fst) := by
  fin_cases i <;> decide +kernel

lemma copy_other_dart (i : Fin 2) :
    ∀ d : (counterGraph (some i)).Dart,
      ∃ e : (counterGraph (some i)).Dart, d.fst = e.fst ∧ d ≠ e := by
  fin_cases i <;> decide +kernel

lemma copy_rotation_moves_dart (i : Fin 2) (p : Equiv.Perm (counterGraph (some i)).Dart)
    (hp : IsRotation (counterGraph (some i)) p) (d : (counterGraph (some i)).Dart) :
    p d ≠ d := by
  intro h
  obtain ⟨e, hde, hne⟩ := copy_other_dart i d
  exact hne (((hp d e).mpr hde).eq_of_left h)

lemma copy_face_bound (i : Fin 2) (p : Equiv.Perm (counterGraph (some i)).Dart)
    (hp : IsRotation (counterGraph (some i)) p) :
    numFaces (counterGraph (some i)) p ≤ 4 := by
  let G := counterGraph (some i)
  let f := facePerm G p
  let side := leftSide (some i)
  have hf (d : G.Dart) : (f d).fst = d.snd := by
    have hc : p.SameCycle d.symm (p d.symm) := by
      simpa only [pow_one] using sameCycle_pow_point p d.symm 1
    exact ((hp d.symm (p d.symm)).mp hc).symm
  have hflip (d : G.Dart) : side (f d).fst = !(side d.fst) := by
    rw [hf]
    exact copy_dart_switches_side i d
  have hbool : ∀ b : Bool, b ≠ !b := by decide
  have h₁ (d : G.Dart) : f d ≠ d := by
    intro h
    have h' := hflip d
    rw [h] at h'
    exact hbool _ h'
  have h₂ (d : G.Dart) : f (f d) ≠ d := by
    intro h
    have hs : (f d).snd = d.fst := by rw [← hf (f d), h]
    have hr : f d = d.symm := Dart.ext _ _ (Prod.ext (hf d) hs)
    exact copy_rotation_moves_dart i p hp d.symm hr
  have h₃ (d : G.Dart) : f (f (f d)) ≠ d := by
    intro h
    have h' : side (f (f (f d))).fst = !(side d.fst) := by
      rw [hflip (f (f d)), hflip (f d), hflip d]
      cases side d.fst <;> rfl
    rw [h] at h'
    exact hbool _ h'
  have hc := four_darts_per_cycle f (fun d => first_four_injective f d (h₁ d) (h₂ d) (h₃ d))
  have hd : Nat.card G.Dart = 18 := dart_card (some i)
  rw [hd] at hc
  unfold numFaces
  rw [isolated_empty, Set.ncard_empty, Nat.add_zero]
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) ≤ 4
  omega

def realizesGenus {V : Type} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ p : Equiv.Perm G.Dart, IsRotation G p ∧
    (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G p : ℤ) =
      2 * (Nat.card G.ConnectedComponent : ℤ) - 2 * (g : ℤ)

lemma realizes_one (j : GraphIndex) : realizesGenus (counterGraph j) 1 := by
  refine ⟨rotation j, rotation_valid j, ?_⟩
  rw [vertex_card, edge_card, rotation_face_card, component_card]
  cases j with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

lemma union_genus_bound : genus (counterGraph none) ≤ 1 := by
  change sInf {g | realizesGenus (counterGraph none) g} ≤ 1
  exact Nat.sInf_le (show 1 ∈ {g | realizesGenus (counterGraph none) g} from realizes_one none)

lemma copy_genus_bound (i : Fin 2) : 1 ≤ genus (counterGraph (some i)) := by
  by_contra h
  have hz : genus (counterGraph (some i)) = 0 := by omega
  have ha : genus (counterGraph (some i)) ∈ {g | realizesGenus (counterGraph (some i)) g} := by
    change sInf {g | realizesGenus (counterGraph (some i)) g} ∈ _
    exact Nat.sInf_mem ⟨1, realizes_one (some i)⟩
  rw [hz] at ha
  obtain ⟨p, hp, he⟩ : realizesGenus (counterGraph (some i)) 0 := ha
  rw [vertex_card, edge_card, component_card] at he
  change (6 : ℤ) - 9 + (numFaces (counterGraph (some i)) p : ℤ) = 2 * 1 - 2 * 0 at he
  have hf := copy_face_bound i p hp
  omega

lemma copy_coe_genus_bound (i : Fin 2) : 1 ≤ genus (counterCopies i).coe := by
  change 1 ≤ genus (counterGraph (some i))
  exact copy_genus_bound i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma copies_adj_disjoint :
    ∀ (i j : Fin 2) (u v : Fin 10), i ≠ j → rowAdj (some i) u v → ¬ rowAdj (some j) u v := by
  decide +kernel

lemma copies_edges_disjoint (i j : Fin 2) (hij : i ≠ j) :
    Disjoint (counterCopies i).edgeSet (counterCopies j).edgeSet := by
  apply Set.disjoint_left.mpr
  intro e
  refine Sym2.inductionOn e ?_
  intro u v hi hj
  exact copies_adj_disjoint i j u v hij
    (SimpleGraph.Subgraph.mem_edgeSet.mp hi)
    (SimpleGraph.Subgraph.mem_edgeSet.mp hj)

lemma copy_vertex_intersection_card :
    ∀ i j : Fin 2, i ≠ j → (copyVertices i ∩ copyVertices j).card ≤ 2 := by
  decide +kernel

lemma copies_vertices_overlap (i j : Fin 2) (hij : i ≠ j) :
    ((counterCopies i).verts ∩ (counterCopies j).verts).ncard ≤ 2 := by
  have he : (counterCopies i).verts ∩ (counterCopies j).verts =
      (↑(copyVertices i ∩ copyVertices j) : Set (Fin 10)) := by
    ext v
    change (v ∈ copyVertices i ∧ v ∈ copyVertices j) ↔ v ∈ copyVertices i ∩ copyVertices j
    exact Finset.mem_inter.symm
  rw [he, Set.ncard_coe_finset]
  exact copy_vertex_intersection_card i j hij

end Mo159627Counterexample

open Mo159627Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro h
  have hsum := h (Fin 10) (counterGraph none) 2 counterCopies
    (fun i j hij => ⟨copies_edges_disjoint i j hij, copies_vertices_overlap i j hij⟩)
  rw [Fin.sum_univ_two] at hsum
  have h₀ := copy_coe_genus_bound 0
  have h₁ := copy_coe_genus_bound 1
  have hu := union_genus_bound
  omega
