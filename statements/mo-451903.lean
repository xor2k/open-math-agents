import Mathlib

/-!
# Are the jumps of a càdlàg function 'summable'?

Source: https://mathoverflow.net/questions/451903
Credit: @xor2k

The post defines a transfinite notion of summability for a family `x = (x_α)_{α ∈ S}` indexed
by a totally ordered set `(S, ≤)`, and then asks (second listed question, quoted exactly):

'Given a càdlàg function $f \colon [0,1] \to \mathbb{R}$, is
$(f(t)-f(t-))_{t \in \mathcal{D}(f)}$ necessarily summable?'

where 'we write $\mathcal{D}(f) \subset (0,1]$ for the set of discontinuity points of $f$'.
`main` is the positive claim as asked. It is false; the proof file is a disproof.

The definitions of the post, as formalized below (the post's wording in single quotes):

* 'an interval of (S, ≤) is a set I ⊂ S such that for every α, β ∈ I with α ≤ β, we have
  {γ ∈ S : α ≤ γ ≤ β} ⊂ I': this is `Set.OrdConnected`. An initial segment is `IsLowerSet`.
* 'P(J) ⊂ P [is] the set of elements of P that contain at least one element of J': `touching`.
* The ordering '≤_C naturally inherited from ≤' on pairwise disjoint nonempty intervals: its
  strict part is `Before I I'` (every element of `I` is below every element of `I'`).
* 'A nice partition of (S, ≤) is a partition P of S such that every element of P is a
  non-empty interval of (S, ≤) and the total ordering ≤_P is a well-ordering':
  `IsNicePartition`. Well-ordering is stated as: every nonempty subfamily has a least member.
* 'an x-nice partition of (S, ≤) is a nice partition P of (S, ≤) such that for each I ∈ P,
  ∑_{α ∈ I} ‖x_α‖ < ∞': the extra condition is `Summable` of the norms on each part.
* The value `∑^{P,≤}_{α ∈ J} x_α ∈ V ∪ {NaN}` for initial segments `J`, defined in the post by
  a recursive procedure with three cases (J empty; P(J) has a maximum I; J nonempty and P(J)
  has no maximum). Here `V = ℝ`, the value is an `Option ℝ` (`none` is NaN), and the
  recursion is expressed by `IsSumFn x P g`: the function `g` on sets obeys the three
  recursion laws of the post at every initial segment. Reading choice: 'summable' is stated
  as: there is an x-nice partition `P` and a function `g` obeying the recursion laws for `P`
  with `g univ ≠ none`. Since the three cases are exclusive and exhaustive and the recursion
  is well-founded (it descends along the well-ordered family P(J)), such a `g` exists and is
  unique on initial segments, so this is the post's definition. (The disproof does not depend
  on this choice: it shows that there is no x-nice partition at all.)
* 'We say that x ∈ V^S is summable if there exists an x-nice partition of (S, ≤) and
  ∑_{α ∈ S} x_α ≠ NaN': `OrderSummable`.

Further reading choices: `f` is a function on the subtype `Set.Icc (0:ℝ) 1`; càdlàg means
right-continuous at every point with a left limit at every point (both conditions are void
at the endpoint where they make no sense). `D(f)` is the set of points where `f` is not
continuous, as a subtype with the order of the reals; for a càdlàg `f` it lies in `(0,1]`
automatically. `f(t-)` is the limit of `f` at `t` from the left (`limUnder` along `𝓝[<] t`),
which exists for a càdlàg `f` at every `t > 0`. Only the second listed question is stated;
the first (has the notion been studied) is not a precise claim, and the third is conditional
on the second.

Disclosure: the update in the question says that Anthony Quas provided a negative answer, and
answer 451911 on the page (score 1, not accepted) records his counterexample (jumps at the
triadic rationals). The source dump ends April 2024; later answers were not available. The
disproof here uses a simpler function: a step function with value `(-1)^m / m` on
`[1/m, 1/(m-1))`, whose jumps at the points `1/n` are not absolutely summable near `0`.
-/

namespace OMA.S_mo_451903

open Set Filter Topology

variable {S : Type*} [LinearOrder S]

/-- `P(J)`: the members of `P` that contain at least one element of `J`. -/
def touching (P : Set (Set S)) (J : Set S) : Set (Set S) :=
  {I | I ∈ P ∧ (I ∩ J).Nonempty}

/-- The strict inherited order on disjoint nonempty intervals: `I` lies entirely below `I'`. -/
def Before (I I' : Set S) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I', a < b

/-- A nice partition: a partition of `S` into nonempty intervals such that the inherited
order on the parts is a well-ordering (every nonempty subfamily has a least part). -/
def IsNicePartition (P : Set (Set S)) : Prop :=
  Setoid.IsPartition P ∧ (∀ I ∈ P, I.OrdConnected) ∧
    ∀ Q : Set (Set S), Q ⊆ P → Q.Nonempty → ∃ I ∈ Q, ∀ I' ∈ Q, I' ≠ I → Before I I'

/-- An `x`-nice partition: a nice partition each of whose parts is absolutely summable. -/
def IsXNicePartition (x : S → ℝ) (P : Set (Set S)) : Prop :=
  IsNicePartition P ∧ ∀ I ∈ P, Summable (fun a : I => ‖x a‖)

/-- `I` is the maximum of `P(J)` for the inherited order. -/
def IsMaxPart (P : Set (Set S)) (J I : Set S) : Prop :=
  I ∈ touching P J ∧ ∀ I' ∈ touching P J, I' ≠ I → Before I' I

/-- The limit condition of the third case of the recursion: for every neighbourhood `U` of `v`
there is `γ ∈ J` such that for every `β ∈ J` with `γ ≤ β` the value at `{α | α ≤ β}` is a
real number lying in `U`. -/
def IsLimitValue (g : Set S → Option ℝ) (J : Set S) (v : ℝ) : Prop :=
  ∀ U ∈ 𝓝 v, ∃ γ ∈ J, ∀ β ∈ J, γ ≤ β → ∃ y ∈ U, g (Iic β) = some y

/-- `g` obeys the recursion laws of the post for the sums `∑^{P,≤}_{α ∈ J} x_α` at every
initial segment `J` (`none` stands for NaN):
* `J = ∅`: the value is `0`;
* `P(J)` has a maximum `I`: the value is the value at `⋃ (P(J) \ {I})` plus `∑_{α ∈ I ∩ J} x_α`
  if the former is a real number, and NaN otherwise;
* `J ≠ ∅` and `P(J)` has no maximum: the value is the limit `v` described by `IsLimitValue`
  if there is one, and NaN otherwise. -/
def IsSumFn (x : S → ℝ) (P : Set (Set S)) (g : Set S → Option ℝ) : Prop :=
  ∀ J : Set S, IsLowerSet J →
    (J = ∅ → g J = some 0) ∧
    (∀ I, IsMaxPart P J I →
      g J = (g (⋃₀ (touching P J \ {I}))).map (fun v => v + ∑' a : ↥(I ∩ J), x a)) ∧
    (J.Nonempty → (¬ ∃ I, IsMaxPart P J I) →
      (∀ v, IsLimitValue g J v → g J = some v) ∧
      ((¬ ∃ v, IsLimitValue g J v) → g J = none))

/-- Summability in the sense of the post: there is an `x`-nice partition, and the sum over
all of `S` computed by the recursion is not NaN. -/
def OrderSummable (x : S → ℝ) : Prop :=
  ∃ P : Set (Set S), IsXNicePartition x P ∧
    ∃ g : Set S → Option ℝ, IsSumFn x P g ∧ g univ ≠ none

/-- Càdlàg on `[0,1]`: right-continuous with left limits at every point. -/
def IsCadlag (f : Icc (0:ℝ) 1 → ℝ) : Prop :=
  ∀ t, ContinuousWithinAt f (Ici t) t ∧ ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)

/-- The jump family `(f(t) - f(t-))` indexed by the discontinuity points of `f`. -/
noncomputable def jumps (f : Icc (0:ℝ) 1 → ℝ) : {t // ¬ ContinuousAt f t} → ℝ :=
  fun t => f t - limUnder (𝓝[<] (t : Icc (0:ℝ) 1)) f

/-- The claim asked about (false): the jumps of every càdlàg function on `[0,1]` are summable. -/
theorem main : ∀ f : Icc (0:ℝ) 1 → ℝ, IsCadlag f → OrderSummable (jumps f) := by
  sorry

end OMA.S_mo_451903
