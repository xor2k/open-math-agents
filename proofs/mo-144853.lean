import OMAStatements.S_mo_144853

open OMA.S_mo_144853

namespace Mo144853Proof

abbrev Dart := Fin 19 × Fin 3

def vertices : Fin 19 → Fin 3 → Fin 11 :=
  ![![0, 1, 5], ![1, 3, 5], ![3, 0, 5],
    ![1, 2, 6], ![2, 3, 6], ![3, 1, 6],
    ![2, 0, 7], ![0, 3, 7], ![3, 2, 7],
    ![1, 0, 8], ![0, 4, 8], ![4, 1, 8],
    ![2, 1, 9], ![1, 4, 9], ![4, 2, 9],
    ![0, 2, 10], ![2, 4, 10], ![4, 0, 10],
    ![0, 0, 1]]

def edges : Fin 19 → Fin 3 → Fin 29 :=
  ![![1, 2, 3], ![4, 5, 2], ![6, 3, 5],
    ![7, 8, 9], ![10, 11, 8], ![4, 9, 11],
    ![12, 13, 14], ![6, 15, 13], ![10, 14, 15],
    ![16, 17, 18], ![19, 20, 17], ![21, 18, 20],
    ![7, 22, 23], ![21, 24, 22], ![25, 23, 24],
    ![12, 26, 27], ![25, 28, 26], ![19, 27, 28],
    ![0, 16, 1]]

def oppositeTable : Fin 19 → Fin 3 → Dart :=
  ![![(18, 2), (1, 2), (2, 1)],
    ![(5, 0), (2, 2), (0, 1)],
    ![(7, 0), (0, 2), (1, 1)],
    ![(12, 0), (4, 2), (5, 1)],
    ![(8, 0), (5, 2), (3, 1)],
    ![(1, 0), (3, 2), (4, 1)],
    ![(15, 0), (7, 2), (8, 1)],
    ![(2, 0), (8, 2), (6, 1)],
    ![(4, 0), (6, 2), (7, 1)],
    ![(18, 1), (10, 2), (11, 1)],
    ![(17, 0), (11, 2), (9, 1)],
    ![(13, 0), (9, 2), (10, 1)],
    ![(3, 0), (13, 2), (14, 1)],
    ![(11, 0), (14, 2), (12, 1)],
    ![(16, 0), (12, 2), (13, 1)],
    ![(6, 0), (16, 2), (17, 1)],
    ![(14, 0), (17, 2), (15, 1)],
    ![(10, 0), (15, 2), (16, 1)],
    ![(18, 0), (9, 0), (0, 0)]]

def opposite (d : Dart) : Dart := oppositeTable d.1 d.2

def boundary : Dart := (18, 0)

def start (d : Dart) : Fin 11 := vertices d.1 d.2

def finish (d : Dart) : Fin 11 := vertices d.1 (d.2 + 1)

def edgeAt (d : Dart) : Fin 29 := edges d.1 d.2

set_option maxHeartbeats 0 in
lemma dart_checks (d : Dart) :
    (edgeAt d = 0 ↔ d = boundary) ∧
    (edgeAt d ≠ 0 → start d ≠ finish d) ∧
    (d ≠ boundary → opposite d ≠ d) ∧
    opposite (opposite d) = d ∧
    edgeAt (opposite d) = edgeAt d ∧
    (start (opposite d) = finish d ∧ finish (opposite d) = start d) := by
  rcases d with ⟨t, i⟩
  revert i
  fin_cases t <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma equal_edges (d₁ d₂ : Dart) :
    edgeAt d₁ = edgeAt d₂ → d₂ = d₁ ∨ d₂ = opposite d₁ := by
  rcases d₁ with ⟨t₁, i₁⟩
  rcases d₂ with ⟨t₂, i₂⟩
  revert t₂ i₂
  fin_cases t₁ <;> fin_cases i₁ <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma interior_edges (d₁ d₂ : Dart) :
    start d₁ ≠ 0 → finish d₁ ≠ 0 →
    ((start d₁ = start d₂ ∧ finish d₁ = finish d₂) ∨
      (start d₁ = finish d₂ ∧ finish d₁ = start d₂)) →
    edgeAt d₁ = edgeAt d₂ := by
  rcases d₁ with ⟨t₁, i₁⟩
  rcases d₂ with ⟨t₂, i₂⟩
  revert t₂ i₂
  fin_cases t₁ <;> fin_cases i₁ <;> decide

def edgeDart : Fin 29 → Dart :=
  ![(18, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0),
    (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (6, 0), (6, 1), (6, 2),
    (7, 1), (9, 0), (9, 1), (9, 2), (10, 0), (10, 1), (11, 0),
    (12, 1), (12, 2), (13, 1), (14, 0), (15, 1), (15, 2), (16, 1)]

set_option maxHeartbeats 0 in
lemma edge_dart (e : Fin 29) : edgeAt (edgeDart e) = e := by
  fin_cases e <;> decide

def nextCorner (d : Dart) : Dart :=
  ((opposite d).1, (opposite d).2 + 1)

def cornerRoot : Fin 11 → Dart :=
  ![(0, 0), (0, 1), (3, 1), (1, 1), (10, 1), (0, 2),
    (3, 2), (6, 2), (9, 2), (12, 2), (15, 2)]

def cornerSteps : Fin 19 → Fin 3 → ℕ × ℕ :=
  ![![(0, 0), (0, 0), (0, 0)],
    ![(8, 1), (0, 0), (1, 2)],
    ![(5, 1), (1, 9), (2, 1)],
    ![(6, 3), (0, 0), (0, 0)],
    ![(7, 1), (2, 4), (1, 2)],
    ![(1, 5), (7, 2), (2, 1)],
    ![(5, 3), (3, 7), (0, 0)],
    ![(2, 8), (4, 2), (1, 2)],
    ![(3, 3), (6, 2), (2, 1)],
    ![(2, 7), (7, 3), (0, 0)],
    ![(6, 4), (0, 0), (1, 2)],
    ![(5, 1), (3, 6), (2, 1)],
    ![(1, 7), (5, 4), (0, 0)],
    ![(4, 5), (4, 2), (1, 2)],
    ![(3, 3), (2, 6), (2, 1)],
    ![(4, 6), (4, 4), (0, 0)],
    ![(3, 5), (2, 4), (1, 2)],
    ![(1, 5), (5, 5), (2, 1)],
    ![(9, 1), (8, 2), (1, 8)]]

lemma corner_root (x : Fin 11) : start (cornerRoot x) = x := by
  fin_cases x <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma corner_travel (d : Dart) :
    (nextCorner^[(cornerSteps d.1 d.2).1]) d = cornerRoot (start d) ∧
    (nextCorner^[(cornerSteps d.1 d.2).2]) (cornerRoot (start d)) = d := by
  rcases d with ⟨t, i⟩
  fin_cases t <;> fin_cases i <;> decide

lemma vertex_link (x : Fin 11) :
    (∃ d : Dart, start d = x) ∧
    ∀ a b : Dart, start a = x → start b = x →
      ∃ k : ℕ, (nextCorner^[k]) a = b := by
  refine ⟨⟨cornerRoot x, corner_root x⟩, ?_⟩
  intro a b ha hb
  obtain ⟨hback, _⟩ := corner_travel a
  obtain ⟨_, hforward⟩ := corner_travel b
  refine ⟨(cornerSteps b.1 b.2).2 + (cornerSteps a.1 a.2).1, ?_⟩
  rw [Function.iterate_add_apply, hback, ha, ← hb, hforward]

def pathFirst : Fin 11 → Dart :=
  ![(18, 0), (18, 0), (18, 0), (18, 0), (18, 0), (18, 0),
    (0, 0), (18, 0), (18, 0), (0, 0), (18, 0)]

def pathLast : Fin 11 → Dart :=
  ![(18, 0), (0, 0), (15, 0), (7, 0), (10, 0), (2, 1),
    (5, 1), (6, 1), (9, 1), (12, 1), (17, 1)]

lemma path_endpoints (x : Fin 11) :
    start (pathFirst x) = 0 ∧
    finish (pathFirst x) = start (pathLast x) ∧
    finish (pathLast x) = x := by
  fin_cases x <;> decide

def Adjacent (a b : Fin 11) : Prop :=
  ∃ (t : Fin 19) (i : Fin 3), vertices t i = a ∧ vertices t (i + 1) = b

lemma adjacent_reverse {a b : Fin 11} (h : Adjacent a b) : Adjacent b a := by
  obtain ⟨t, i, ha, hb⟩ := h
  obtain ⟨hstart, hfinish⟩ := (dart_checks (t, i)).2.2.2.2.2
  exact ⟨(opposite (t, i)).1, (opposite (t, i)).2, hstart.trans hb, hfinish.trans ha⟩

lemma connected_path (u v : Fin 11) : Relation.ReflTransGen Adjacent u v := by
  have forward (x : Fin 11) :
      Adjacent 0 (finish (pathFirst x)) ∧ Adjacent (finish (pathFirst x)) x := by
    obtain ⟨hstart, hmiddle, hfinish⟩ := path_endpoints x
    exact ⟨⟨(pathFirst x).1, (pathFirst x).2, hstart, rfl⟩,
      ⟨(pathLast x).1, (pathLast x).2, hmiddle.symm, hfinish⟩⟩
  have hu : Relation.ReflTransGen Adjacent u 0 :=
    (Relation.ReflTransGen.single (adjacent_reverse (forward u).2)).tail
      (adjacent_reverse (forward u).1)
  have hv : Relation.ReflTransGen Adjacent 0 v :=
    (Relation.ReflTransGen.single (forward v).1).tail (forward v).2
  exact hu.trans hv

def disk : DiskTriangulation 10 where
  numEdges := 29
  numFaces := 19
  eb := 0
  vert := vertices
  edge := edges
  bdry_dart := boundary
  opp := opposite
  bdry_unique := fun d => (dart_checks d).1
  bdry_loop := by decide
  no_interior_loops := fun t i => (dart_checks (t, i)).2.1
  opp_bdry := by decide
  opp_ne_self := fun d => (dart_checks d).2.2.1
  opp_invol := fun d => (dart_checks d).2.2.2.1
  opp_edge := fun d => (dart_checks d).2.2.2.2.1
  opp_orient := fun d _ => (dart_checks d).2.2.2.2.2
  edge_unique := equal_edges
  edge_surj := fun e => ⟨(edgeDart e).1, (edgeDart e).2, edge_dart e⟩
  no_interior_multiedge := interior_edges
  vertex_link_single := vertex_link
  connected := connected_path
  euler_disk := by decide

lemma small_dart (d : Dart) : (start d).val < 5 ∨ (finish d).val < 5 := by
  rcases d with ⟨t, i⟩
  fin_cases t <;> fin_cases i <;> decide

lemma adjacent_small {u v : Fin 11} (h : disk.Adj u v) :
    u.val < 5 ∨ v.val < 5 := by
  obtain ⟨t, i, hu, hv⟩ := h
  change start (t, i) = u at hu
  change finish (t, i) = v at hv
  simpa only [hu, hv] using small_dart (t, i)

end Mo144853Proof

theorem OMA.solution : type_of% @OMA.S_mo_144853.main := by
  intro hall
  obtain ⟨f, hf⟩ := hall 10 Mo144853Proof.disk
  let center (j : Fin 6) : Fin 11 := ⟨j.val + 5, by
    have hj := j.isLt
    omega⟩
  have hcenter : Function.Injective center := by
    intro a b h
    have hv := congrArg Fin.val h
    change a.val + 5 = b.val + 5 at hv
    apply Fin.ext
    omega
  have small_next (j : Fin 6) : (f (f.symm (center j) + 1)).val < 5 := by
    have h := Mo144853Proof.adjacent_small (hf (f.symm (center j)))
    rw [f.apply_symm_apply] at h
    exact h.resolve_left (by
      change ¬ (j.val + 5 < 5)
      omega)
  let g (j : Fin 6) : Fin 5 := ⟨(f (f.symm (center j) + 1)).val, small_next j⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hv := congrArg Fin.val hab
    change (f (f.symm (center a) + 1)).val =
      (f (f.symm (center b) + 1)).val at hv
    have hstep : f.symm (center a) + 1 = f.symm (center b) + 1 :=
      f.injective (Fin.ext hv)
    exact hcenter (f.symm.injective (add_right_cancel hstep))
  have hcard : (6 : ℕ) ≤ 5 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg
  omega
