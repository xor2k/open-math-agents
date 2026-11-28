# Handoff of the lane "non-OEIS catalogue rows with odd-length ids" (helper session lefttosolve4)

Written for an agent without the context of the session that produced it. Files next to this one:
* `dropped_rows.tsv`: the 317 rows screened and dropped (`id<TAB>DROP<TAB>reason`), so nobody screens them again;
* `kept_rows.tsv`: the 12 rows kept (8) or marked doubtful (4), with the screener's note (claim, where it is settled,
  proof route, reading choices);
* `erdos_formalization_survey.tsv`: survey of existing public Lean 4 formalizations for 31 deep Erdős leaves
  (item, found or not, repository and file, licence, size and toolchain);
* `erdos_leaf_screening.tsv`: screening verdicts for the 32 last-open Erdős reduction leaves (31 need a deep theorem
  that Mathlib lacks; `Erdos1.erdos_1.variants.least_N_9.R1.H2` is a finite search of about 1e11 nodes, far beyond
  kernel evaluation at about 2e4 simple steps per second).

## 1. Pool definition (recomputable)

Source: `data/extra2.json` on upstream main (`rows`, each row a list: id, title, flag, topic tags, text, url, authors,
two numbers, site tags, tag string, flag). Filter, applied on 2026-11-28 about 19:15 UTC:
1. the id does not start with `oeis`;
2. the id has an ODD number of characters (collision rule with the second agent on the account);
3. there is no `statements/<id>.lean` on upstream main;
4. no pull request in ANY state mentions the id in its title. Titles are free-form, so the test was: the id occurs
   in some title of `gh pr list --state all --limit 100000 --json number,title,state` (39192 titles then) as a
   whole token, that is, not preceded or followed by a letter, digit, `_` or `-`. Note that `gh pr list` silently
   truncates at its limit: use a limit well above the number of pull requests.
Result: 329 rows (mse 157, mo 154, wpc 9, aist 5, burdzy 4). All 3368 `arxiv-` ids have 16 characters, so none
passes rule 2; `itp-`, `gillibert-`, `tarski-`, `isometric-` rows were all excluded by rules 2 to 4.
Screening result: 317 dropped, 8 kept, 4 doubtful (see the two TSV files).

## 2. Working setup, and what cost time

* The catalogue row of a MathOverflow or Math Stack Exchange item carries only the title (the `text` field is
  empty for most `mo-` rows): the page must be read. The web fetch tool refused mathoverflow.net and
  math.stackexchange.com; the public Stack Exchange API works without a key:
  `api.stackexchange.com/2.3/questions/<number>?site=mathoverflow.net&filter=withbody` and
  `.../questions/<number>/answers?site=mathoverflow.net&filter=withbody&order=desc&sort=votes`
  (use `site=math` for Math Stack Exchange; the number is the part of the id after the dash).
* Screening was done by four agents with 82 rows each, deciding most rows from title and tags and fetching only the
  concrete-looking ones; about two minutes of wall-clock time per chunk. About 96 percent of the rows are soft
  questions, big lists, open problems, or need theory Mathlib lacks.
* Pitfall for these sources: the statement must formalize what the QUESTION asks, in the form in which it was
  settled, and the header must quote the question and say which answer it relies on. A lemma from an answer, or a
  remark the question calls obvious, is not a faithful statement of the row; such cases are flagged below.
  When a question asks "is it true that X" and the answer is a counterexample, state X and refute it
  (`theorem OMA.disproof : ¬ (type_of% @OMA.S_<id>.main)`).
* Shapes that passed the checker: statement file = `import Mathlib`, a `/-! ... -/` header with the quote, the
  reading choices, `Source: <url>` and `Credit: @<handle>`, `namespace OMA.S_<id with non-alphanumerics as _>`,
  optional definitions, exactly one `theorem main : ... := by sorry`. Proof file = first line
  `import OMAStatements.S_<...>`, then `theorem OMA.solution : type_of% @OMA.S_<...>.main := ...`.
* Checking a proof of a statement that is not on main yet: put the statement file at `statements/<id>.lean` in the
  checkout that `tools/check.sh` uses before running `tools/check.sh proofs/<id>.lean`.
* `native_decide` is banned; finite checks go through `decide +kernel` on Bool functions written by structural
  recursion with a proved link to the mathematical statement. Measured kernel speed: about 50 to 100 microseconds
  per simple big-number step, so keep each evaluation below about 1e6 steps and split larger ranges.
* Every Lean run was kept under an 8 GB memory cap (`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`).

## 3. The 12 kept and doubtful rows

### mo-7969 (kept)

* Title: Irreducible polynomials with constrained coefficients
* Source: https://mathoverflow.net/questions/7969/irreducible-polynomials-with-constrained-coefficients
* Claim formalized: For every n ≥ 1 and d = 2^n − 1, at least half of the 2^(d+1) polynomials Σ_{i≤d} s_i X^i (all s_i = ±1) are irreducible over ℚ; stated as `Fintype.card (Fin (d+1) → ℤˣ) ≤ 2 * Nat.card {s // Irreducible (signPoly d s)}`.
* Why this reading / remarks: The question ("about how many ±1 polynomials of degree d are irreducible?") is open-ended; this is part 3 of the top-voted answer, formalized in the form proved there. FLAGGED to the coordinator as a result from an answer, not the question's own claim.
* Proof route: Eisenstein at 2 after x ↦ x+1 for sign vectors with an odd number of −1 (n ≥ 2); n = 1 separately (degree 1).
* Screening note (claim, where settled, route, reading choices): (1) For n ≥ 1 and d = 2^n − 1, at least half of the 2^(d+1) integer polynomials of degree d with all d+1 coefficients in {±1} are irreducible over ℚ (equivalently ℤ, being primitive). (2) True; part 3 of the top answer (Eisenstein at 2). (3) Modulo 2 such f equals 1+x+…+x^d = (x+1)^d, so f(x+1) ≡ x^d mod 2; its constant term f(1) ≡ 2 mod 4 exactly when the number of −1 coefficients is odd (half of all sign choices), so f(x+1) is Eisenstein at 2 and irreducible. (4) Can state the stronger per-polynomial form 'odd number of −1 coefficients ⇒ irreducible' plus the counting; use Polynomial ℤ with Irreducible (primitive) or over ℚ; the GRH and asymptotic claims are out of scope.
* State: READY line sent to the coordinating session. Branches on the fork: `helper4/statement-mo-7969` (commit e20026426e145588f9c0ce54c4588b9b26026648) and `helper4/mo-7969` (commit 6e0c152c2006a5804bb569dd79aa5b2480a7379f); statement and proof were accepted twice by tools/check.sh.

### mse-2722327 (kept)

* Title: A limit involving the Thue–Morse sequence
* Source: https://math.stackexchange.com/questions/2722327/a-limit-involving-the-thue-morse-sequence
* Claim formalized: With t_0 = 1, t_n = (−1)^n t_{⌊n/2⌋}: for every natural m > 0 the sums Σ_{k=1}^{2^n−1} t_k k^m tend to 0 (as a limit in ℂ, with the complex power).
* Why this reading / remarks: The question conjectures (a) L(z) exists for all complex z, (b) L is entire, (c) L(z) = 0 if [and only if, struck out] z is a positive integer. Only the "if" half of (c) is settled on the page (by the question's own update, the Prouhet identity), and only that is stated; the header says so.
* Proof route: t(2^n + k) = −t(k) for k < 2^n; induction gives Σ_{k<2^n} t_k k^j = 0 for j < n, so the sums are exactly 0 for n > m.
* Screening note (claim, where settled, route, reading choices): (1) Let t_0=1, t_n=(-1)^n t_{floor(n/2)} (Thue-Morse signs). For all naturals m>=1 and n>=m+1, sum_{k=0}^{2^n-1} t_k k^m = 0 (Prouhet); hence L(m)=lim_n sum_{k=1}^{2^n-1} t_k k^m = 0 for every positive integer m, the "if" part of conjecture (c). (2) True; the question update states the "if" part is certainly true; classical Prouhet-Tarry-Escott argument. (3) Induction on n: split k<2^{n+1} into k and 2^n+k with t_{2^n+k}=-t_k, expand (2^n+k)^m binomially; stronger hypothesis sum t_k k^j=0 for all j<n. (4) Reading: formalize as eventual vanishing of partial sums (or Tendsto to 0); define t via recurrence or (-1)^(binary digit sum); include k=0 term is harmless since m>=1. Parts (a),(b) and "only if" are open/false and excluded.
* State: READY line sent to the coordinating session. Branches on the fork: `helper4/statement-mse-2722327` (commit 637a1c4efea1c43242c6f81f46c48d1f5967985d) and `helper4/mse-2722327` (commit d2c6d437371ba9ea004dce43ef39dc929c2cf639); statement and proof were accepted twice by tools/check.sh.

### mse-4930059 (kept)

* Title: For each integer $k,$ does there exist a $k-$tuple of primes, $(p_n)_{n=1}^{k},$ s.t. for each $n,\ p_{n+1}=2p_n- 1$ or $p_{n+1} =2p_n+1?$
* Source: https://math.stackexchange.com/questions/4930059/for-each-integer-k-does-there-exist-a-k-tuple-of-primes-p-n-n-1k
* Claim formalized: Statement: `∃ p : ℕ → ℕ, (∀ n, (p n).Prime) ∧ ∀ n, p (n+1) = 2 * p n - 1 ∨ p (n+1) = 2 * p n + 1`; the proof file REFUTES it (`OMA.disproof`).
* Why this reading / remarks: The question asks whether such k-tuples exist for every k (open) and, as a further question, whether an infinite sequence exists. Only the further question is settled (top-voted and only answer: no), so the statement is the infinite-sequence existence claim as asked, and it is refuted.
* Proof route: Mod 3 forces the same sign at every step once a term exceeds 3; then p(n+j) = 2^j (q ± 1) ∓ 1 and Fermat makes a later term divisible by q.
* Screening note (claim, where settled, route, reading choices): (1) There is no infinite sequence p : ℕ → ℕ of primes with p(n+1) = 2·p(n) − 1 or p(n+1) = 2·p(n) + 1 for every n. (2) True; shown in the top answer (the finite-k question stays open and is NOT the target). (3) Once a term q > 3 appears (immediate after ≤2 steps), mod 3 forces the same sign every step, so p(n+j) = 2^j(q±1) ∓ 1; with j = q−1, Fermat gives q | p(n+q−1) > q, a contradiction. (4) State only the infinite-sequence negation; handle the small start values 2 and 3 explicitly; natural-number subtraction is fine since p ≥ 2.
* State: READY line sent to the coordinating session. Branches on the fork: `helper4/statement-mse-4930059` (commit 984ee47c6658e6edeb9f2b3af5d9c673480f1ce0) and `helper4/mse-4930059` (commit a5320e3899e592c27caed3d8f1b5ae217d480a4a); statement and proof were accepted twice by tools/check.sh.

### mo-291754 (kept)

* Title: What is the smallest sphere whose surface includes 100 integer points?
* Source: https://mathoverflow.net/questions/291754/what-is-the-smallest-sphere-whose-surface-includes-100-integer-points
* Claim formalized: Statement: `IsLeast {r : ℝ | 0 ≤ r ∧ 100 ≤ (spherePoints r).ncard} (Real.sqrt 74)`, where `spherePoints r` is the set of integer points (x, y, z) with x² + y² + z² = r².
* Why this reading / remarks: The question asks for the smallest sphere centred at the origin with at least n integer points; an answer gives 74 (120 points) for n = 100. The statement fixes n = 100, the case answered on the page.
* Proof route: Finite count of representations of m as a sum of three squares for m ≤ 74 by kernel evaluation, plus the reduction from real radius to integer squared radius.
* Screening note (claim, where settled, route, reading choices): (1) Let N(m)=#{(x,y,z) in Z^3 : x^2+y^2+z^2=m}. The smallest m in N with N(m)>=100 is m=74 (N(74)=120, N(m)<100 for all m<74), i.e. the smallest origin-centred sphere with >=100 integer points has radius sqrt 74. (2) True: an answer gives 74 with exactly 120 points; minimality checked by my own enumeration (largest below 74 is 96 at m=62,65,66,69). (3) Finite computation: decide/native_decide counting over the box [-8,8]^3 for each m<=74. (4) Reading: question asks r_n generally; formal statement fixes n=100 and states minimality over squared radius m (centred at origin, as in the question).
* State: READY line sent to the coordinating session. Branches on the fork: `helper4/statement-mo-291754` (commit 15956048ce503d831dcee0fd54cac4049836501a) and `helper4/mo-291754` (commit fae97b496357b59b5abd1d38b612cdc5fb01f3ac); statement and proof were accepted twice by tools/check.sh.

### mse-4029655 (kept)

* Title: Small question about the Lonely runner conjecture
* Source: https://math.stackexchange.com/questions/4029655/small-question-about-the-lonely-runner-conjecture
* Why this reading / remarks: Reduction question about the lonely runner conjecture: may one assume a runner of speed 0? Confirmed in the comments (standard). The statement would be the equivalence of the two universally quantified forms. Near-trivial; check that this equivalence is really what the question asks before stating it.
* Screening note (claim, where settled, route, reading choices): (1) Lonely-runner reduction: for real speeds v_1..v_k pairwise distinct, runner i is lonely at time t if ‖(v_i − v_j)t‖ ≥ 1/k for all j ≠ i (‖·‖ = distance to nearest integer). Claim: [for every k and every distinct speed vector, every runner is lonely at some t] iff [for every k and every distinct speed vector containing a 0, the zero-speed runner is lonely at some t]. (2) True; confirmed in the comments (standard WLOG). (3) Lonely-ness depends only on speed differences; shift all speeds by −v_i, which keeps them distinct. (4) Choose t ∈ ℝ vs t > 0 (same on both sides), positions mod 1 via Int.fract or the round-distance; risk: statement is near-trivial.
* State: Not started (no Lean written). 

### mo-369168 (kept)

* Title: Two more counterexamples to a conjecture from 1975 about hamiltonicity of digraphs
* Source: https://mathoverflow.net/questions/369168/two-more-counterexamples-to-a-conjecture-from-1975-about-hamiltonicity-of-digrap
* Why this reading / remarks: The question lists three explicit digraphs on 6 vertices as counterexamples to the Nash-Williams degree-sequence conjecture for directed Hamilton cycles; the page has no answer, the screener verified the claim by brute force. The exact form of the conjecture must be fixed and justified in the header.
* Screening note (claim, where settled, route, reading choices): (1) The three digraphs on vertex set Fin 6 listed in the question (g1, g2, g3, given by explicit arc lists) are each strongly connected, satisfy Nash-Williams degree-sequence condition (with out-degrees d+_1<=...<=d+_n and in-degrees d-_1<=...<=d-_n, for all 1<=i<n/2: d+_i>=i+1 or d-_{n-i}>=n-i, and d-_i>=i+1 or d+_{n-i}>=n-i), and have no directed Hamilton cycle; hence they are counterexamples to that conjecture. (2) True, by my own brute-force check (all 120 cyclic orders fail; sorted degrees g1,g3: 2,2,2,4,4,4; g2: 2,2,2,4,4,5); question has no answer. (3) decide over permutations of Fin 6 plus degree computation. (4) Reading: must fix the exact form of the 1975 conjecture (strict i<n/2 as in Kuehn-Osthus-Treglown); can state just non-Hamiltonicity plus the degree condition for each graph, one theorem per graph or a conjunction.
* State: Not started (no Lean written). 

### mo-468771 (kept)

* Title: Congruence obstructions for three consecutive powerful numbers
* Source: https://mathoverflow.net/questions/468771/congruence-obstructions-for-three-consecutive-powerful-numbers
* Why this reading / remarks: FAITHFULNESS DOUBT: the settled part (odd B) is a remark the question itself calls obvious; the question's real content (even B) is only conditionally answered. Probably not a faithful statement of the row.
* Screening note (claim, where settled, route, reading choices): (1) For every odd integer B and every natural k, the three integers B^k-1, B^k, B^k+1 are not all powerful (powerful: every prime p dividing m has p^2 | m); more generally no odd a has a-1 and a+1 both powerful (nonzero case). (2) True; the question itself says the odd case is visible by naked eye: a-1, a+1 are consecutive even numbers so one is 2 mod 4, hence divisible by 2 but not 4. (3) Parity: one of a-1, a+1 is 2 mod 4. (4) Reading: handle B^k-1=0 (B=1 or k=0): 0 is divisible by every p^2 so treat via a+1=2 being non-powerful; Q2 for even B is only conditionally answered and is NOT included. Trivial item.
* State: Not started (no Lean written). 

### mse-1414857 (kept)

* Title: Would this proof strategy work for proving the lonely runner conjecture?
* Source: https://math.stackexchange.com/questions/1414857/would-this-proof-strategy-work-for-proving-the-lonely-runner-conjecture
* Why this reading / remarks: Question: are three runners with speeds 1, 2, 4 on a circle ever equidistant? The top answer shows never. State it with `Int.fract` for the speeds as given.
* Screening note (claim, where settled, route, reading choices): (1) Three runners on a unit circle with speeds 1,2,4 (equivalently 0,1,3 after subtracting speed 1) are never pairwise equidistant: there is no real t such that the positions fract(t), fract(2t), fract(4t) are pairwise at circular distance 1/3, i.e. for no t is {fract(t)-0, fract(3t)-0} (relative to the speed-1 runner, using t and 3t) equal to {1/3, 2/3}. (2) True; top answer (score 11) gives it, with hand argument: if fract(t) in {1/3,2/3} then fract(3t)=0. (3) fract(t)=1/3 or 2/3 implies 3t is an integer; elementary. (4) Reading: state relative to the speed-0/1/3 frame, e.g. not exists t:R, fract t in {1/3,2/3} and fract (3t) in {1/3,2/3} and fract t <> fract (3t); or directly with Int.fract differences for speeds 1,2,4.
* State: Not started (no Lean written). 

### mse-3563821 (doubtful)

* Title: Possible relationship between non-divisors of odd perfect numbers and coefficients of corresponding cyclotomic polynomials?
* Source: https://math.stackexchange.com/questions/3563821/possible-relationship-between-non-divisors-of-odd-perfect-numbers-and-coefficien
* Why this reading / remarks: DOUBTFUL: "no odd perfect number is divisible by 105" is a side claim cited in a soft question about cyclotomic relations, not the question's own claim.
* Screening note (claim, where settled, route, reading choices): (1) No odd perfect number is divisible by 105: there is no odd N with sigma(N)=2N and 105 | N. (2) True, cited as known in the question; the answer sketches the abundancy argument I(5*3^2*7^2)>2. (3) If 3^a || N with a odd then 4 | sigma(3^a) | 2N, impossible for N odd; so 9|N, likewise 49|N (sigma(7^a) divisible by 8 for a odd); then d=9*5*49 | N with sigma(d)/d = 4446/2205 > 2, and sigma(N)/N >= sigma(d)/d for d|N, contradiction. (4) Reading: Mathlib Nat.Perfect / ArithmeticFunction.sigma; the source question (cyclotomic relation) is soft, this is the settled side claim; MAYBE because multiplicativity and abundancy-monotonicity lemmas need some work.
* State: Not started (no Lean written). An item folder with the row and the screening note existed locally only; nothing else.

### mo-251557 (doubtful)

* Title: Localizing Bondy's metaconjecture on hamiltonicity
* Source: https://mathoverflow.net/questions/251557/localizing-bondys-metaconjecture-on-hamiltonicity
* Why this reading / remarks: DOUBTFUL: the disproof needs "every connected 2-regular finite graph is Hamiltonian" in Mathlib, likely more than three hours.
* Screening note (claim, where settled, route, reading choices): (1) Bondy's localized subconjecture is false: let P(H) be 'H has exactly two vertices'; every connected graph on ≥3 vertices whose every vertex neighbourhood satisfies P (i.e. 2-regular) is Hamiltonian, yet C_4 is such a graph and is not pancyclic (no triangle). (2) False; counterexample in the answer. (3) A connected finite 2-regular graph is a cycle and so Hamiltonian; C_4 has no 3-cycle. (4) P must be formalized as a property of finite graphs (for example via the neighbourhood's cardinality); 'locally P' means the induced neighbourhood subgraph; pancyclic means a cycle of every length 3..n. Risk: proving connected 2-regular ⇒ Hamiltonian in Mathlib may take over three hours.
* State: Not started (no Lean written). 

### mo-132269 (doubtful)

* Title: An elementary expression for $_3F_2(1,1,9/4;2,2;-1)$
* Source: https://mathoverflow.net/questions/132269/an-elementary-expression-for-3f-21-1-9-42-2-1
* Why this reading / remarks: DOUBTFUL: closed form of an alternating Gamma-quotient series; needs a series-integral interchange and an elementary antiderivative, fiddly in Mathlib; the target form (asker's or answerer's) must be chosen.
* Screening note (claim, where settled, route, reading choices): (1) S = sum_{n>=1} (-1)^n Gamma(5/4+n)/(n^2 Gamma(n)) equals Gamma(1/4)/16*(8*8^(1/4)-16-ln((24*sqrt(69708+49291*sqrt2)+3168*sqrt2+4481)/4096)+arctan(24*sqrt(49291*sqrt2-13260)/6913)); equivalently 3F2(1,1,9/4;2,2;-1) = (2/5)(8-4*8^(1/4)+pi-6ln2+4ln(1+2^(1/4))-4arctan(2^(1/4))+2ln(1+sqrt2)). (2) TRUE, top answer (score 19) via DLMF 16.5.2. (3) Write term as Gamma(5/4)*(5/4)_n/(n*n!)... turn series into int_0^1 (4/5)(1-(1+t)^(-5/4))/t dt (termwise binomial series, alternating, dominated convergence), then substitute u=(1+t)^(1/4) and integrate rational function. (4) Choose target form: the answer closed form (cleaner) vs the asker log/arctan form (needs extra algebra); could also state only the integral identity as a weaker variant. Series-integral swap and elementary antiderivative are fiddly in Mathlib.
* State: Not started (no Lean written). 

### mse-4948667 (doubtful)

* Title: T/F: If $\alpha\in\mathbb{R}_{>1}$ is not Pisot, then $\{\lfloor\alpha^n\rfloor:n\in\mathbb{N}\}$ contains infinitely many odd and even integers
* Source: https://math.stackexchange.com/questions/4948667/t-f-if-alpha-in-mathbbr-1-is-not-pisot-then-lfloor-alphan-rfloor
* Why this reading / remarks: DOUBTFUL: the title speaks of non-Pisot alpha, the body of non-integer alpha. Under the non-integer reading alpha = 2 + sqrt 3 refutes it elementarily (floor(alpha^n) is always odd), but alpha is a Pisot number; under the non-Pisot reading the refutation needs a nested-interval construction plus a cardinality argument for transcendence. Decide the reading from the page first.
* Screening note (claim, where settled, route, reading choices): (1) Claim to refute: for every alpha>1 that is not a Pisot number (resp. not an integer), {floor(alpha^n) : n in N} contains infinitely many even and infinitely many odd integers. (2) FALSE: answer (score 2) constructs, for every 0/1 sequence c, some alpha>1 with floor(alpha^n) = c_n mod 2 for all n, by nested closed intervals; uncountably many such alpha, so a transcendental (hence non-Pisot) one exists. (3) Nested intervals I_n=[a_n,(a_n^n+1/2)^(1/n)] starting in [100,100.5], Bernoulli inequality shows x^(n+1) sweeps length >=50 so a parity-correct subinterval exists; for non-Pisot either take two branches (uncountable) minus countable algebraic numbers, or just exhibit the set as uncountable. (4) Formal version: exists alpha>1, Transcendental Q alpha and forall n>=1, Even floor(alpha^n) (avoids defining Pisot); or ¬(forall alpha>1, alpha not in N -> infinitely many even and odd) which is immediate with alpha=2+sqrt3 only if one proves that parity fact. Transcendence via cardinality is the awkward part.
* State: Not started (no Lean written). 

## 4. Other open ends

None: no other work of this lane exists outside the branches named above and the files in this folder.
