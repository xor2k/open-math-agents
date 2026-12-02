import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1
import Mathlib

/-! In a rooted tree, take `z` to be the ancestor of `x` that is `min r (depth x)` steps above `x`.
Distances from a fixed vertex `y` along an upward path in a tree first decrease and then increase
(once a step increases the distance, every further step does). This gives
`d(z,y) + m ≤ d(x,y)` or `d(z,y) + d(o,z) ≤ d(o,y)`, from which the claim follows. -/

namespace GeoTree

variable {V : Type} {T : SimpleGraph V}

lemma concat_path (hT : T.IsTree) (y : V) {u v : V} (h : T.Adj u v)
    (hd : T.dist y u + 1 = T.dist y v) :
    ∃ p : T.Walk y u, (p.concat h).IsPath ∧ p.length = T.dist y u := by
  classical
  obtain ⟨p, hp, hl⟩ := (hT.connected y u).exists_path_of_dist
  refine ⟨p, hp.concat ?_ h, hl⟩
  intro hmem
  have h1 := SimpleGraph.dist_le (p.takeUntil v hmem)
  have h2 := p.length_takeUntil_le_length hmem
  omega

lemma step (hT : T.IsTree) (y : V) {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c)
    (hd : T.dist y a + 1 = T.dist y b) (hne : c ≠ a) : T.dist y b + 1 = T.dist y c := by
  rcases hT.dist_eq_dist_add_one_of_adj y hbc with h | h
  · exfalso
    obtain ⟨p, hp, _⟩ := concat_path hT y hab hd
    obtain ⟨r, hr, _⟩ := concat_path hT y hbc.symm h.symm
    have := (hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp⟩ ⟨_, hr⟩
    have he : p.concat hab = r.concat hbc.symm := congrArg Subtype.val this
    obtain ⟨hv, _⟩ := SimpleGraph.Walk.concat_inj he
    exact hne hv.symm
  · omega

lemma parent (hT : T.IsTree) (o : V) {v : V} (hv : v ≠ o) :
    ∃ u, T.Adj u v ∧ T.dist o u + 1 = T.dist o v := by
  classical
  obtain ⟨p, hp⟩ := (hT.connected v o).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hv
  | cons h q =>
    rename_i u
    refine ⟨u, h.symm, ?_⟩
    have h1 := SimpleGraph.dist_le q
    have h2 := hT.dist_eq_dist_add_one_of_adj o h.symm
    have h3 := SimpleGraph.dist_comm (G := T) (u := o) (v := u)
    have h4 := SimpleGraph.dist_comm (G := T) (u := o) (v := v)
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

lemma up (hT : T.IsTree) (o y : V) : ∀ n : ℕ, ∀ z z' : V, T.dist o z = n → T.Adj z' z →
    T.dist o z' + 1 = T.dist o z → T.dist y z' = T.dist y z + 1 →
    T.dist y o = T.dist y z + T.dist o z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z z' hz hadj hd hy
    by_cases hz' : z' = o
    · subst hz'
      simp at hd
      omega
    · obtain ⟨z'', h'', hd''⟩ := parent hT o hz'
      have hs := step hT y hadj.symm h''.symm (by omega) (by
        intro e; subst e; omega)
      have := ih (n - 1) (by omega) z' z'' (by omega) h'' hd'' (by omega)
      omega

lemma anc (hT : T.IsTree) (o x : V) : ∀ m : ℕ, m ≤ T.dist o x →
    ∃ z, T.dist o z + m = T.dist o x ∧ ∀ y,
      (T.dist z y + m ≤ T.dist x y ∨ T.dist z y + T.dist o z ≤ T.dist o y) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨x, by simp, fun y => Or.inl (by simp)⟩
  | succ m ih =>
    intro hm
    obtain ⟨z, hz, hb⟩ := ih (by omega)
    have hzo : z ≠ o := by
      intro e; subst e; simp at hz; omega
    obtain ⟨z', hadj, hd⟩ := parent hT o hzo
    refine ⟨z', by omega, fun y => ?_⟩
    have hby := hb y
    have dy := fun a b => SimpleGraph.dist_comm (G := T) (u := a) (v := b)
    rcases hT.dist_eq_dist_add_one_of_adj y hadj with h | h
    · have hu := up hT o y _ z z' rfl hadj hd h
      have := dy z y; have := dy z' y; have := dy x y; have := dy o y
      have := dy o z; have := dy o z'
      omega
    · have := dy z y; have := dy z' y; have := dy x y; have := dy o y
      omega

end GeoTree

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1.H1 := by
  unfold OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1.H1
  intro V _ T hT o x r
  by_cases hr : r ≤ T.dist o x
  · obtain ⟨z, hz, hb⟩ := GeoTree.anc hT o x r hr
    refine ⟨z, fun y h1 h2 => ?_⟩
    have := hb y
    have := SimpleGraph.dist_comm (G := T) (u := z) (v := y)
    have := SimpleGraph.dist_comm (G := T) (u := o) (v := z)
    omega
  · obtain ⟨z, hz, hb⟩ := GeoTree.anc hT o x (T.dist o x) le_rfl
    have hzo : z = o := by
      have : T.dist o z = 0 := by omega
      exact ((hT.connected o z).dist_eq_zero_iff).mp this |>.symm
    subst hzo
    refine ⟨z, fun y h1 h2 => ?_⟩
    have := hb y
    have := SimpleGraph.dist_comm (G := T) (u := z) (v := y)
    omega
