import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Two pentagons with different departures at both ends of a shared edge give an
8-cycle. If two pentagons share a path of length two, a pentagon through the
third edge at its middle vertex can supply the required different departures.
-/

namespace OMA
namespace PentagonCover

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}
variable (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
variable (hsq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)

include htri in
private theorem three_edges_ne {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) : a ≠ d := by
  rintro rfl
  exact htri _ _ _ hab hbc hcd

include hsq in
private theorem middle_eq {a b x y : V} (hab : a ≠ b)
    (hax : G.Adj a x) (hxb : G.Adj x b) (hay : G.Adj a y) (hyb : G.Adj y b) : x = y :=
  (hsq _ _ _ _ hax hxb hyb.symm hay.symm).resolve_left hab

/-- A pentagon through the distinguished edge `a-b`, described by its complementary walk. -/
private structure Pentagon (G : SimpleGraph V) (a b : V) where
  first : V
  middle : V
  last : V
  edge : G.Adj a b
  start_adj : G.Adj a first
  first_adj : G.Adj first middle
  middle_adj : G.Adj middle last
  end_adj : G.Adj last b

private def Pentagon.reverse {a b : V} (p : Pentagon G a b) : Pentagon G b a :=
  ⟨p.last, p.middle, p.first, p.edge.symm, p.end_adj.symm, p.middle_adj.symm,
    p.first_adj.symm, p.start_adj.symm⟩

private def Pentagon.otherEdgeAtStart {a b : V} (p : Pentagon G a b) : Pentagon G a p.first :=
  ⟨b, p.last, p.middle, p.start_adj, p.edge, p.end_adj.symm, p.middle_adj.symm, p.first_adj.symm⟩

include htri in
private theorem Pentagon.first_ne_end {a b : V} (p : Pentagon G a b) : p.first ≠ b :=
  three_edges_ne htri p.first_adj p.middle_adj p.end_adj

include htri hsq in
private theorem Pentagon.middle_ne_of_first_ne {a b : V} (p q : Pentagon G a b)
    (hfirst : p.first ≠ q.first) : p.middle ≠ q.middle := by
  intro heq
  have hq : G.Adj q.first p.middle := by rw [heq]; exact q.first_adj
  exact hfirst (middle_eq hsq (three_edges_ne htri p.edge p.end_adj.symm p.middle_adj.symm)
    p.start_adj p.first_adj q.start_adj hq)

include htri hsq in
private theorem eight_of_pentagons {a b : V} (p q : Pentagon G a b)
    (hfirst : p.first ≠ q.first) (hlast : p.last ≠ q.last) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  have hdg := p.middle_ne_of_first_ne htri hsq q hfirst
  rcases p with ⟨c, d, e, hab, hac, hcd, hde, heb⟩
  rcases q with ⟨f, g, h, _, haf, hfg, hgh, hhb⟩
  change c ≠ f at hfirst
  change e ≠ h at hlast
  change d ≠ g at hdg
  let tail : G.Walk c a :=
    .cons hcd (.cons hde (.cons heb (.cons hhb.symm (.cons hgh.symm
      (.cons hfg.symm (.cons haf.symm .nil))))))
  have hlength : 3 ≤ (Walk.cons hac tail).length := (by decide : 3 ≤ 8)
  refine ⟨a, .cons hac tail, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlength⟩, rfl⟩
  rw [Walk.tail_cons]
  apply (Walk.isPath_copy _ _ _).mpr
  apply Walk.IsPath.mk'
  change [c, d, e, b, h, g, f, a].Nodup
  -- The remaining pairs are adjacent or joined by a walk of length three.
  simp [List.nodup_cons,
    hcd.ne, three_edges_ne htri hac.symm hab heb.symm,
    three_edges_ne htri hcd hde heb, three_edges_ne htri hac.symm hab hhb.symm,
    three_edges_ne htri hac.symm haf hfg, hfirst, hac.ne.symm,
    hde.ne, three_edges_ne htri hcd.symm hac.symm hab, three_edges_ne htri hde heb hhb.symm,
    hdg, three_edges_ne htri hcd.symm hac.symm haf, three_edges_ne htri hde heb hab.symm,
    heb.ne, hlast, three_edges_ne htri heb hhb.symm hgh.symm,
    three_edges_ne htri heb hab.symm haf, three_edges_ne htri hde.symm hcd.symm hac.symm,
    hhb.ne.symm, three_edges_ne htri hab.symm haf hfg,
    three_edges_ne htri hhb.symm hgh.symm hfg.symm, hab.ne.symm,
    hgh.ne.symm, three_edges_ne htri hhb hab.symm haf, three_edges_ne htri hgh.symm hfg.symm haf.symm,
    hfg.ne.symm, three_edges_ne htri hgh hhb hab.symm, haf.ne.symm]

private theorem third_neighbor [Fintype V] [DecidableRel G.Adj] {a b c : V}
    (hdeg : G.degree a = 3) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    ∃ d, G.Adj a d ∧ d ≠ b ∧ d ≠ c ∧ (∀ x, G.Adj a x → x = b ∨ x = c ∨ x = d) := by
  classical
  have hsub : {b, c} ⊆ G.neighborFinset a := by
    simp [Finset.insert_subset_iff, hab, hac]
  have hcard : (G.neighborFinset a \ {b, c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hdeg]
    simp [hbc]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  have hdmem : d ∈ G.neighborFinset a \ {b, c} := by simp [hd]
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hdmem
  refine ⟨d, hdmem.1, hdmem.2.1, hdmem.2.2, ?_⟩
  intro x hax
  by_cases hmem : x ∈ ({b, c} : Finset V)
  · exact (by simpa using hmem : x = b ∨ x = c) |>.imp_right Or.inl
  · have hx : x ∈ G.neighborFinset a \ {b, c} := Finset.mem_sdiff.mpr ⟨by simpa using hax, hmem⟩
    exact Or.inr (Or.inr (by simpa [hd] using hx))

variable [Fintype V] [DecidableRel G.Adj]
variable (hdeg : ∀ a, G.degree a = 3)
variable (hcover : ∀ ⦃a b⦄, G.Adj a b → Nonempty (Pentagon G a b))

include htri hcover in
/-- Covering the third edge at `a` gives a pentagon that also uses one of the first two. -/
private theorem coverThirdAtStart {a b c : V} (ha : G.degree a = 3)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    ∃ (x : V) (p : Pentagon G a x), (x = b ∨ x = c) ∧ p.first ≠ b ∧ p.first ≠ c := by
  obtain ⟨d, had, hdb, hdc, hall⟩ := third_neighbor ha hab hac hbc
  obtain ⟨p⟩ := hcover had
  have hx : p.first = b ∨ p.first = c :=
    (hall _ p.start_adj).imp_right fun h => h.resolve_right (p.first_ne_end htri)
  exact ⟨p.first, p.otherEdgeAtStart, hx, hdb, hdc⟩

include htri hsq hdeg hcover in
/-- Different departures at one end suffice in a cubic graph covered by pentagons. -/
private theorem eight_of_different_starts {a b : V} (p q : Pentagon G a b)
    (hfirst : p.first ≠ q.first) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  have finish {x y : V} (p q r : Pentagon G x y) (hp : r.first ≠ p.first)
      (hq : r.first ≠ q.first) (h : p.last ≠ q.last) :
      ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
    by_cases hr : p.last = r.last
    · exact eight_of_pentagons htri hsq q r hq.symm (fun heq => h (hr.trans heq.symm))
    · exact eight_of_pentagons htri hsq p r hp.symm hr
  by_cases hlast : q.last = p.last
  · rcases q with ⟨f, g, h, hab, haf, hfg, hgh, hhb⟩
    change p.first ≠ f at hfirst
    change h = p.last at hlast
    subst h
    let q : Pentagon G a b := ⟨f, g, p.last, hab, haf, hfg, hgh, hhb⟩
    -- Cover the third edge at b, the middle vertex of the common path a-b-p.last.
    have hmiddle := p.middle_ne_of_first_ne htri hsq q hfirst
    obtain ⟨x, r, hx, hra, hrLast⟩ := coverThirdAtStart htri hcover (hdeg b)
      p.edge.symm p.end_adj.symm (p.reverse.first_ne_end htri).symm
    rcases hx with rfl | rfl
    · exact finish p.reverse q.reverse r hrLast hrLast hfirst
    · exact finish p.reverse.otherEdgeAtStart q.reverse.otherEdgeAtStart r hra hra hmiddle
  · exact eight_of_pentagons htri hsq p q hfirst (Ne.symm hlast)

end PentagonCover
end OMA

open SimpleGraph OMA.PentagonCover in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ hV hdeg htri hsq hcov
  have hcover ⦃a b : V⦄ (hab : G.Adj a b) : Nonempty (Pentagon G a b) := by
    obtain ⟨x, y, z, hbx, hxy, hyz, hza⟩ := hcov a b hab
    exact ⟨⟨z, y, x, hab, hza.symm, hyz.symm, hxy.symm, hbx.symm⟩⟩
  suffices ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 by
    obtain ⟨v, w, hw, hlen⟩ := this
    exact ⟨3, v, w, by decide, hw, hlen⟩
  obtain ⟨a⟩ := hV
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp (by rw [hdeg]; decide)
  obtain ⟨p⟩ := hcover hab
  obtain ⟨x, q, hx, hqb, hqp⟩ :=
    coverThirdAtStart htri hcover (hdeg a) hab p.start_adj (p.first_ne_end htri).symm
  rcases hx with rfl | rfl
  · exact eight_of_different_starts htri hsq hdeg hcover p q hqp.symm
  · exact eight_of_different_starts htri hsq hdeg hcover p.otherEdgeAtStart q hqb.symm
