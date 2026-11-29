import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Finiteness

/-!
# Accessible subgroups of free groups

Source: https://mathoverflow.net/questions/180947
Credit: @xor2k

The question, quoted (TeX markup written out in plain text):

'Let F be a nonabelian free finitely generated group, and F = G_0 |> G_1 |> G_2 ... a strictly
descending subnormal chain of subgroups (G_n <| G_{n-1} for each n in N) each closed in F (with
respect to the profinite topology). Set H = intersection over n in N of G_n.
Is it possible for H to be nontrivial and finitely generated?
Since it seems possible, I further assume that [F : G_n] < infinity for n in N making the
assumption on being closed in the profinite topology superfluous.'

The source page has no accepted answer and the question is not closed. The copy of the page
used here (a dump ending April 2024) shows no answer at all; later answers were not available.

Reading choices.

* The question is a yes/no question ('Is it possible ...'), asked under the final extra
  assumption that every `G_n` has finite index in `F`. The positive claim is stated: such a
  chain with `H` nontrivial and finitely generated exists.
* 'a nonabelian free finitely generated group' is the free group of rank `n` with `2 ≤ n`,
  here `FreeGroup (Fin n)`. The post fixes `F` first and then asks about the chain, so the
  claim is stated for EVERY rank `n ≥ 2` (for every such `F` there is a chain). This is the
  stronger of the two possible readings ('for every F' against 'for some F') and implies the
  other one.
* The chain is a map `G : ℕ → Subgroup F` with `G 0 = ⊤` (that is `G_0 = F`), strictly
  descending (`G (k+1) < G k`), with `G (k+1)` normal in `G k` for every `k` (expressed by
  `((G (k+1)).subgroupOf (G k)).Normal`), and every `G k` of finite index in `F`.
* A subgroup of finite index is closed in the profinite topology, so, as the post says, the
  closedness assumption is superfluous and is not stated separately.
* `H` is the intersection `⨅ k, G k`; 'nontrivial' is `H ≠ ⊥` and 'finitely generated' is
  `Subgroup.FG`.
-/

namespace OMA.S_mo_180947

/-- In every free group `F` of finite rank `n ≥ 2` there is a strictly descending chain
`F = G 0 > G 1 > G 2 > ...` of subgroups of finite index, each normal in the previous one, whose
intersection is nontrivial and finitely generated. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ G : ℕ → Subgroup (FreeGroup (Fin n)),
        G 0 = ⊤ ∧
        (∀ k, G (k + 1) < G k) ∧
        (∀ k, ((G (k + 1)).subgroupOf (G k)).Normal) ∧
        (∀ k, (G k).FiniteIndex) ∧
        (⨅ k, G k) ≠ ⊥ ∧
        (⨅ k, G k).FG := by
  sorry

end OMA.S_mo_180947
