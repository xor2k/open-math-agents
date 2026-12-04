import OMAStatements.S_mo_218258
import Mathlib

open OMA.S_mo_218258

namespace OMA.Mo218258

abbrev edge (cube : Bool) (u v : Fin 8) : Prop :=
  if cube then
    u.val ^^^ v.val = 1 ∨ u.val ^^^ v.val = 2 ∨ u.val ^^^ v.val = 4
  else
    u + 1 = v ∨ v + 1 = u ∨ u + 4 = v

lemma edge_symmetry : ∀ (cube : Bool) (u v : Fin 8), edge cube u v → edge cube v u := by
  decide

lemma edge_irreflexive : ∀ (cube : Bool) (v : Fin 8), ¬ edge cube v v := by
  decide

def graph (cube : Bool) : SimpleGraph (Fin 8) where
  Adj := edge cube
  symm := ⟨edge_symmetry cube⟩
  loopless := ⟨edge_irreflexive cube⟩

def level (cube : Bool) (v : Fin 8) : ℕ :=
  if cube then
    v.val % 2 + (v.val / 2) % 2 + v.val / 4
  else
    if v = 0 then 0 else if edge false 0 v then 1 else 2

lemma level_zero : ∀ (cube : Bool) (v : Fin 8), level cube v = 0 ↔ v = 0 := by
  decide

lemma level_step : ∀ (cube : Bool) (u v : Fin 8),
    edge cube u v → level cube v ≤ level cube u + 1 := by
  decide

lemma level_predecessor : ∀ (cube : Bool) (v : Fin 8),
    v ≠ 0 → ∃ u : Fin 8, edge cube u v ∧ level cube v = level cube u + 1 := by
  decide

lemma walk_of_level (cube : Bool) (v : Fin 8) :
    ∃ p : (graph cube).Walk 0 v, p.length = level cube v := by
  generalize hn : level cube v = n
  induction n generalizing v with
  | zero =>
      have hv : v = 0 := (level_zero cube v).mp hn
      subst v
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
      have hv : v ≠ 0 := by
        intro h
        have hzero := (level_zero cube v).mpr h
        omega
      obtain ⟨u, huv, hlevel⟩ := level_predecessor cube v hv
      have hu : level cube u = n := by omega
      obtain ⟨p, hp⟩ := ih u hu
      have ha : (graph cube).Adj u v := huv
      exact ⟨p.concat ha, by rw [SimpleGraph.Walk.length_concat, hp]⟩

lemma walk_level_bound (cube : Bool) {u v : Fin 8} (p : (graph cube).Walk u v) :
    level cube v ≤ level cube u + p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
      have hstep := level_step cube u w h
      rw [SimpleGraph.Walk.length_cons]
      omega

lemma graph_edist (cube : Bool) (v : Fin 8) :
    (graph cube).edist 0 v = (level cube v : ℕ∞) := by
  obtain ⟨p, hp⟩ := walk_of_level cube v
  apply le_antisymm
  · simpa only [hp] using SimpleGraph.edist_le p
  · rw [SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro _ ⟨q, rfl⟩
    have := walk_level_bound cube q
    have hz := (level_zero cube 0).mpr rfl
    have hq : level cube v ≤ q.length := by omega
    change (↑(level cube v) : ℕ∞) ≤ ↑q.length
    exact WithTop.coe_le_coe.mpr hq

lemma graph_connected (cube : Bool) : (graph cube).Connected := by
  constructor
  intro u v
  obtain ⟨p, _⟩ := walk_of_level cube u
  obtain ⟨q, _⟩ := walk_of_level cube v
  exact ⟨p.reverse.append q⟩

lemma ncard_pred (p : Fin 8 → Prop) [DecidablePred p] :
    {v | p v}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

lemma graph_degree (cube : Bool) (v : Fin 8) :
    ((graph cube).neighborSet v).ncard = 3 := by
  change {w | edge cube v w}.ncard = 3
  rw [ncard_pred]
  exact (by decide : ∀ (b : Bool) (u : Fin 8),
    (Finset.univ.filter (edge b u)).card = 3) cube v

lemma layer_card (cube : Bool) (k : ℕ) :
    layerSize (graph cube) 0 k = (Finset.univ.filter (fun v => level cube v = k)).card := by
  unfold layerSize
  have h : {v | (graph cube).edist 0 v = k} = {v | level cube v = k} := by
    ext v
    simp [graph_edist]
  rw [h, ncard_pred]

lemma layer_bound (cube : Bool) (k : ℕ) :
    layerSize (graph cube) 0 k ≤ if cube then 3 else 4 := by
  rw [layer_card]
  by_cases hk : k < 4
  · exact (by decide : ∀ (b : Bool) (j : Fin 4),
      (Finset.univ.filter (fun v => level b v = j.val)).card ≤ if b then 3 else 4)
      cube ⟨k, hk⟩
  · have hmax : ∀ (b : Bool) (v : Fin 8), level b v < 4 := by decide
    have hempty : Finset.univ.filter (fun v => level cube v = k) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun he => hk (he ▸ hmax cube v)
    simp [hempty]

end OMA.Mo218258

theorem OMA.solution : type_of% @OMA.S_mo_218258.main := by
  open OMA.Mo218258 in
  refine ⟨graph true, graph false, graph_connected true, graph_connected false,
    graph_degree true, graph_degree false, ?_, ?_, layer_bound true, layer_bound false⟩
  · rw [layer_card]
    decide
  · rw [layer_card]
    decide
