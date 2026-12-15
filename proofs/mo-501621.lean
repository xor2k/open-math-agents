import OMAStatements.S_mo_501621
open OMA.S_mo_501621 MvPolynomial
namespace OMA_Helpers
noncomputable section
variable {k : Type} [Field k] {n r s : ℕ} {I : Ideal (S k n)}
abbrev V (k : Type) [Field k] (n r : ℕ) := Fin r → S k n
variable {a : Fin r → ℕ} {b : Fin s → ℕ}

def pr (a : Fin r → ℕ) (t : ℕ) (x : V k n r) : V k n r :=
  fun j => if a j ≤ t then homogeneousComponent (t - a j) (x j) else 0

lemma prG (a : Fin r → ℕ) (t : ℕ) (x : V k n r) : graded a t (pr a t x) := by
  intro j
  unfold pr
  split <;> simp_all [homogeneousComponent_mem, ← mem_homogeneousSubmodule]

lemma prE {x : V k n r} {u : ℕ} (h : graded a u x) (t : ℕ) :
    pr a t x = if t = u then x else 0 := by
  funext j
  specialize h j
  simp only [pr, ite_apply, Pi.zero_apply]
  split at h
  · rw [homogeneousComponent_of_mem (show x j ∈ homogeneousSubmodule _ k (u - a j) from h)]
    split_ifs <;> first | rfl | omega
  · simp [h]

lemma prSum (a : Fin r → ℕ) (x : V k n r) :
    ∃ N : ℕ, ∑ i ∈ Finset.range N, pr a i x = x := by
  classical
  let N := (Finset.univ.sup fun j => a j + (x j).totalDegree) + 1
  refine ⟨N, ?_⟩
  funext j
  have hj : a j + (x j).totalDegree < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => a j + (x j).totalDegree) (Finset.mem_univ j))
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (sum_homogeneousComponent (x j))
  symm
  apply Finset.sum_of_injOn (fun i => i + a j) (add_left_injective (a j)).injOn
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at *
    omega
  · intro i hi hn
    simp only [Finset.mem_range, Set.mem_image, Finset.mem_coe] at *
    unfold pr
    split
    · apply homogeneousComponent_eq_zero
      by_contra! h
      exact hn ⟨i - a j, by omega, by omega⟩
    · rfl
  · intro i hi
    simp [pr]

lemma commPr (d : V k n s →ₗ[S k n] V k n r)
    (hd : ∀ t x, graded b t x → graded a t (d x)) (x : V k n s) (t : ℕ) :
    pr a t (d x) = d (pr b t x) := by
  obtain ⟨N,hN⟩ := prSum b x
  rw [← hN, map_sum]
  have aux {l : ℕ} (c : Fin l → ℕ) (y : ℕ → V k n l) (hy : ∀ i, graded c i (y i)) :
      pr c t (∑ i ∈ Finset.range N, y i) =
      ∑ i ∈ Finset.range N, if t = i then y i else 0 := by
    simp_rw [← fun i => prE (hy i) t]
    funext j
    simp only [pr, Finset.sum_apply, map_sum]
    split <;> simp
  rw [aux a _ (fun i => hd _ _ (prG _ _ _)), aux b _ (fun i => prG _ _ _), map_sum]
  simp [apply_ite d]

def space (k : Type) [Field k] (n : ℕ) (a : Fin r → ℕ) (t : ℕ) : Submodule k (V k n r) :=
  Submodule.pi Set.univ (fun j => if a j ≤ t then homogeneousSubmodule _ k (t - a j) else ⊥)

lemma sg {x : V k n r} {t : ℕ} : x ∈ space k n a t ↔ graded a t x := by
  simp only [space, Submodule.mem_pi, Set.mem_univ, true_implies, graded]
  apply forall_congr'
  intro j
  split <;> simp [mem_homogeneousSubmodule]

lemma gen_deg (v : Fin s → V k n r) (hv : ∀ i, graded a (b i) (v i))
    (t : ℕ) (x : V k n s) (hx : graded b t x) :
    graded a t (Fintype.linearCombination (S k n) v x) := by
  rw [← sg, Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro i _
  specialize hx i
  split at hx
  · rename_i hi
    rw [sg]
    intro j
    have h := hv i j
    simp only [Pi.smul_apply, smul_eq_mul]
    split at h
    · rename_i hj
      rw [if_pos (hj.trans hi), ← show t - b i + (b i - a j) = t - a j by omega]
      exact hx.mul h
    · simp [h, isHomogeneous_zero]
  · simp [hx]

lemma hdim (t : ℕ) :
    Module.finrank k (homogeneousSubmodule (Fin (n+1)) k t) = (n+t).choose n := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e : Sym (Fin (n+1)) t ≃ {d : Fin (n+1) →₀ ℕ | d.degree = t} :=
    Sym.equivNatSum _ _
  let := Fintype.ofEquiv _ e
  rw [LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp _),
    Module.finrank_finsupp, ← Fintype.card_congr e, Sym.card_sym_eq_choose]
  simp [Nat.add_right_comm n 1 t]
  exact Nat.choose_symm_add.symm

lemma minimal (K : Submodule (S k n) (V k n r))
    (hK : ∀ x ∈ K, ∀ t, pr a t x ∈ K) :
    ∃ (s : ℕ) (b : Fin s → ℕ) (d : V k n s →ₗ[S k n] V k n r),
    LinearMap.range d = K ∧ (∀ t x, graded b t x → graded a t (d x)) ∧
    ∀ x, d x = 0 → ∀ i, constantCoeff (x i) = 0 := by
  classical
  let T := {x : V k n r | x ∈ K ∧ ∃ t, graded a t x}
  have eq : Submodule.span (S k n) T = K := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx => hx.1) ?_
    intro x hx
    obtain ⟨N,h⟩ := prSum a x
    rw [← h]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨hK x hx i, i, prG _ _ _⟩
  let U := {u : Finset (V k n r) | ↑u ⊆ T ∧ Submodule.span (S k n) (↑u : Set _) = K}
  have non : U.Nonempty := by
    obtain ⟨u,hu,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp
      (show (Submodule.span (S k n) T).FG by rw [eq]; exact IsNoetherian.noetherian _)
    exact ⟨u, hu, he.symm.trans eq⟩
  obtain ⟨u,hu,hm⟩ := (wellFounded_lt (α := Finset (V k n r))).has_min U non
  let e := (Fintype.equivFin (↥u)).symm
  let v := fun i => (e i).val
  have he : Set.range v = (↑u : Set _) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hz
      obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  choose b hb using fun i => (hu.1 (e i).property).2
  refine ⟨_, b, Fintype.linearCombination _ v, ?_, gen_deg v hb, ?_⟩
  · rw [← hu.2, ← he]
    ext x
    simp only [LinearMap.mem_range, Fintype.linearCombination_apply,
      Submodule.mem_span_range_iff_exists_fun]
  intro x hx i
  by_contra hn
  let y := pr b (b i) x
  have hy : ∑ j, y j • v j = 0 := by
    rw [← Fintype.linearCombination_apply (S k n), ← commPr _ (gen_deg v hb), hx]
    funext j
    simp [pr]
  let L := Submodule.span (S k n) (↑(u.erase (v i)) : Set (V k n r))
  have hi : y i • v i ∈ L := by
    rw [← Finset.add_sum_erase _ (fun j => y j • v j) (Finset.mem_univ i)] at hy
    rw [eq_neg_of_add_eq_zero_left hy]
    apply L.neg_mem
    apply L.sum_mem
    intro j hj
    apply L.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1
      (e.injective (Subtype.ext h)), (e j).property⟩
  have hvi : v i ∈ L := by
    have hu' : IsUnit (y i) := by
      simpa [y, pr, homogeneousComponent_zero, ← constantCoeff_eq] using
        (isUnit_iff_ne_zero.mpr hn).map (C : k →+* S k n)
    obtain ⟨z,hz⟩ := hu'.exists_left_inv
    simpa [smul_smul, hz] using L.smul_mem z hi
  apply hm (u.erase (v i)) _ (Finset.erase_ssubset (e i).property)
  refine ⟨Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset _ _)) hu.1, ?_⟩
  rw [← Submodule.span_insert_eq_span hvi, ← Finset.coe_insert,
    Finset.insert_erase (e i).property, hu.2]

def ev (i : ℕ) : S k n →ₐ[k] S k n :=
  aeval (fun j : Fin (n+1) => if j.val < i then 0 else X j)

lemma ev0 (p : S k n) : ev 0 p = p := by
  have e : (ev 0 : S k n →ₐ[k] S k n) = AlgHom.id _ _ := by
    ext j
    simp [ev]
  rw [e]; rfl

lemma evS (i : ℕ) (p : S k n) : ev (i+1) (ev i p) = ev (i+1) p := by
  have e : (ev (i+1) : S k n →ₐ[k] S k n).comp (ev i) = ev (i+1) := by
    ext j
    simp only [AlgHom.comp_apply, ev, aeval_X]
    split
    · rename_i h
      rw [map_zero, if_pos (by omega)]
    · rw [aeval_X]
  exact DFunLike.congr_fun e p

lemma evD (i : ℕ) (hi : i < n+1) (p : S k n) :
    ∃ q : S k n, ev i p = ev i (X ⟨i,hi⟩ * q) + ev (i+1) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v, by rw [map_add, hu, hv, mul_add, map_add, map_add]; abel⟩
  | mul_X p j hp =>
    by_cases h : j.val = i
    · have he : j = ⟨i,hi⟩ := Fin.ext h
      subst j
      exact ⟨p, by rw [mul_comm]; simp [ev]⟩
    obtain ⟨u,hu⟩ := hp
    have e : ev (i+1) (X j : S k n) = ev i (X j) := by
      simp only [ev, aeval_X]
      split_ifs <;> first | rfl | omega
    refine ⟨u * X j, ?_⟩
    rw [map_mul, hu, add_mul, ← mul_assoc, map_mul, map_mul (ev (i+1)), e]
    simp only [map_mul]

lemma evLin (i : ℕ) (d : V k n s →ₗ[S k n] V k n r)
    {x y : V k n s} (h : ∀ j, ev i (x j) = ev i (y j)) :
    ∀ j, ev i (d x j) = ev i (d y j) := by
  have exp (z : V k n s) : (∑ j, z j • Pi.single j (1 : S k n)) = z := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  intro j
  rw [← exp x, ← exp y]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, h]

def Lifts (i : ℕ) (d : V k n s →ₗ[S k n] V k n r) :=
  ∀ x, (∀ j, ev i (d x j) = 0) → ∃ y, d y = 0 ∧ ∀ j, ev i (x j) = ev i (y j)

lemma advance {l i : ℕ} (hi : i < n+1)
    (d : V k n s →ₗ[S k n] V k n r) (f : V k n l →ₗ[S k n] V k n s)
    (he : LinearMap.range f = LinearMap.ker d)
    (hd : Lifts i d) (hf : Lifts i f) : Lifts (i+1) f := by
  intro x hx
  let u : S k n := X ⟨i,hi⟩
  have hu : ev i u ≠ 0 := by simp [u, ev, X_ne_zero]
  have hu' : ev (i+1) u = 0 := by simp [u, ev]
  have hh (j) : ∃ q, ev i (f x j) = ev i (u*q) := by
    simpa [hx, u] using evD i hi (f x j)
  choose z hz using hh
  have hz' : ∀ j, ev i (f x j) = ev i ((u • z) j) := hz
  have ez : ∀ j, ev i (d z j) = 0 := by
    have dx : d (f x) = 0 := LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self f x)
    intro j
    have h := (evLin i d hz' j).symm
    simpa [dx, map_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hu] using h
  obtain ⟨w, hw, hzw⟩ := hd z ez
  obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp (he.symm ▸ LinearMap.mem_ker.mpr hw : w ∈ LinearMap.range f)
  have ex (j) : ev i (f (x - u • v) j) = 0 := by
    simp [map_smul, Pi.smul_apply, smul_eq_mul, hz j, hzw j]
  obtain ⟨y,hy,hy'⟩ := hf _ ex
  exact ⟨y,hy, fun j => by simpa [evS, Pi.smul_apply, smul_eq_mul, hu'] using congrArg (ev (i+1)) (hy' j)⟩

lemma stop (d : V k n s →ₗ[S k n] V k n r)
    (h : Lifts (n+1) d)
    (hd : ∀ x j, constantCoeff (d x j) = 0)
    (hm : ∀ x, d x = 0 → ∀ i, constantCoeff (x i) = 0) : s = 0 := by
  have e (p : S k n) : ev (n+1) p = C (constantCoeff p) := by
    unfold ev
    rw [show (fun j : Fin (n+1) => if j.val < n+1 then (0 : S k n) else X j) = 0
      from funext fun j => if_pos j.isLt]
    exact aeval_zero p
  by_contra hn
  obtain ⟨y,hy,h'⟩ := h 1 (fun j => by simp [e, hd])
  simpa [e, hm _ hy] using h' ⟨0,Nat.pos_of_ne_zero hn⟩

structure Stage (k : Type) [Field k] (n : ℕ) where
  size : ℕ
  wt : Fin size → ℕ
  K : Submodule (S k n) (V k n size)
  closed : ∀ x ∈ K, ∀ t, pr wt t x ∈ K

namespace Stage
variable (A : Stage k n)
def sz := (minimal A.K A.closed).choose
def w : Fin A.sz → ℕ := (minimal A.K A.closed).choose_spec.choose
def f : V k n A.sz →ₗ[S k n] V k n A.size :=
  (minimal A.K A.closed).choose_spec.choose_spec.choose

lemma spec : LinearMap.range A.f = A.K ∧
    (∀ t x, graded A.w t x → graded A.wt t (A.f x)) ∧
    ∀ x, A.f x = 0 → ∀ i, constantCoeff (x i) = 0 :=
  (minimal A.K A.closed).choose_spec.choose_spec.choose_spec

def nextS : Stage k n where
  size := A.sz
  wt := A.w
  K := LinearMap.ker A.f
  closed := by
    intro x hx t
    rw [LinearMap.mem_ker, ← commPr _ A.spec.2.1, LinearMap.mem_ker.mp hx]
    funext j
    simp [pr]

def seq : ℕ → Stage k n
  | 0 => A
  | i+1 => (seq i).nextS

lemma ex (i : ℕ) : LinearMap.range (A.seq (i+1)).f = LinearMap.ker (A.seq i).f :=
  (A.seq (i+1)).spec.1

lemma lifts (i : ℕ) (hi : i ≤ n+1) : ∀ l, i ≤ l → Lifts i (A.seq l).f := by
  induction i with
  | zero =>
    intro l _ x hx
    exact ⟨x, funext fun j => by simpa [ev0] using hx j, fun _ => rfl⟩
  | succ i ih =>
    rintro (_|l) hl
    · omega
    exact advance hi (A.seq l).f (A.seq (l+1)).f (A.ex l)
      (ih (by omega) l (by omega)) (ih (by omega) _ (by omega))

lemma bounded (i : ℕ) (hi : n+1 < i) : (A.seq i).size = 0 := by
  obtain _|l := i
  · omega
  obtain _|l := l
  · omega
  apply stop (A.seq (l+1)).f (A.lifts _ le_rfl _ (by omega)) _ (A.seq (l+1)).spec.2.2
  intro x
  apply (A.seq l).spec.2.2
  have h := LinearMap.mem_range_self (A.seq (l+1)).f x
  rw [A.ex] at h
  exact LinearMap.mem_ker.mp h
end Stage

lemma existsRes (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I) :
    Nonempty (Resolution I) := by
  let aug : V k n 1 →ₗ[S k n] (S k n ⧸ I) :=
    I.mkQ.comp (LinearMap.proj 0)
  have he (x : V k n 1) : aug x = Ideal.Quotient.mk I (x 0) := rfl
  let A : Stage k n := {
    size := 1
    wt := 0
    K := LinearMap.ker aug
    closed := by
      intro x hx t
      rw [LinearMap.mem_ker, he, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      simpa [pr] using hI _ hx t }
  refine ⟨{
    length := n+1
    rank := fun i => (A.seq i).size
    bounded := A.bounded
    shift := fun i => (A.seq i).wt
    aug := aug
    d := fun i => (A.seq i).f
    aug_deg := ?_
    d_deg := fun i => (A.seq i).spec.2.1
    onto := ?_
    exact_aug := A.spec.1
    exact_d := A.ex }⟩
  · intro t x hx
    change V k n 1 at x
    change graded (0 : Fin 1 → ℕ) t x at hx
    refine ⟨x 0, ?_, rfl⟩
    simpa [mem_homogeneousSubmodule] using hx 0
  · intro y
    obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨fun _ => p, hp⟩

def part (k : Type) [Field k] (n t i : ℕ) : Submodule k (S k n) :=
  if i ≤ t then homogeneousSubmodule _ k (t-i) else ⊥

instance partFin (t i : ℕ) : Module.Finite k (part k n t i) := by
  by_cases h : i ≤ t
  · rw [part, if_pos h]
    exact Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  · rw [part, if_neg h]
    infer_instance

def pe (k : Type) [Field k] (n : ℕ) (a : Fin r → ℕ) (t : ℕ) :
    space k n a t ≃ₗ[k] (∀ j, part k n t (a j)) where
  toFun x j := ⟨x.val j, x.property j (Set.mem_univ j)⟩
  invFun x := ⟨fun j => (x j).val, fun j _ => (x j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance spaceFin (t : ℕ) : Module.Finite k (space k n a t) :=
  Module.Finite.equiv (pe k n a t).symm

lemma spdim (t : ℕ) :
    Module.finrank k (space k n a t) = ∑ j, if a j ≤ t then (n+(t-a j)).choose n else 0 := by
  rw [(pe k n a t).finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a j ≤ t
  · rw [part, if_pos h, if_pos h]
    exact hdim (k := k) (n := n) _
  · rw [part, if_neg h, if_neg h]
    simp

variable {M : Type} [AddCommGroup M] [Module k M] [Module (S k n) M] [IsScalarTower k (S k n) M]

def im (a : Fin r → ℕ) (d : V k n r →ₗ[S k n] M) (t : ℕ) : Submodule k M :=
  (space k n a t).map (d.restrictScalars k)

lemma rankstep (f : V k n r →ₗ[S k n] M) (d : V k n s →ₗ[S k n] V k n r)
    (hd : ∀ t x, graded b t x → graded a t (d x))
    (he : LinearMap.range d = LinearMap.ker f) (t : ℕ) :
    Module.finrank k (im a f t) + Module.finrank k (im b d t) =
    Module.finrank k (space k n a t) := by
  let g := (f.restrictScalars k).domRestrict (space k n a t)
  have heq : (LinearMap.ker g).map (space k n a t).subtype = im b d t := by
    ext x
    constructor
    · rintro ⟨⟨y,hy⟩,hg,rfl⟩
      have hy' : y ∈ LinearMap.range d := he.symm ▸ (show y ∈ LinearMap.ker f from hg)
      obtain ⟨z,rfl⟩ := hy'
      refine ⟨pr b t z, sg.mpr (prG _ _ _), ?_⟩
      change d (pr b t z) = d z
      rw [← commPr d hd, prE (sg.mp hy), if_pos rfl]
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨d z, sg.mpr (hd _ _ (sg.mp hz))⟩, ?_, rfl⟩
      change d z ∈ LinearMap.ker f
      rw [← he]
      exact LinearMap.mem_range_self _ _
  have hh := g.finrank_range_add_finrank_ker
  have eq : LinearMap.range g = im a f t := LinearMap.range_domRestrict _ _
  rw [eq] at hh
  rw [← heq, Submodule.finrank_map_subtype_eq]
  exact hh

lemma augIm (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I)
    (F : Resolution I) (t : ℕ) : im (F.shift 0) F.aug t = piece I t := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact F.aug_deg _ _ (sg.mp hx)
  rintro _ ⟨p,hp,rfl⟩
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨x,hx⟩ := F.onto (q p)
  have rep (i : ℕ) : ∃ z, z ∈ homogeneousSubmodule _ k i ∧
      q z = F.aug (pr (F.shift 0) i x) := F.aug_deg i _ (prG _ _ _)
  choose z hz hz' using rep
  obtain ⟨N,hN⟩ := prSum (F.shift 0) x
  let u := Finset.range N
  have hdiff : (∑ i ∈ u, z i) - p ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q _ = 0
    rw [map_sub, map_sum]
    simp_rw [hz']
    rw [← map_sum, hN, hx, sub_self]
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hI _ hdiff t)
  change q (homogeneousComponent t ((∑ i ∈ u, z i) - p)) = 0 at h
  rw [map_sub, map_sum, homogeneousComponent_of_mem hp, if_pos rfl] at h
  simp_rw [fun i => homogeneousComponent_of_mem (m := t) (hz i)] at h
  rw [Finset.sum_ite_eq, map_sub, sub_eq_zero] at h
  refine ⟨pr (F.shift 0) t x, sg.mpr (prG _ _ _), ?_⟩
  change F.aug _ = q p
  by_cases ht : t ∈ u
  · rw [← hz']
    simpa [ht] using h
  · have hh : pr (F.shift 0) t x = 0 := by
      have hh := congrArg (pr (F.shift 0) t) hN
      have ht' : t ∉ Finset.range N := ht
      have aux : pr (F.shift 0) t (∑ i ∈ Finset.range N, pr (F.shift 0) i x) =
          ∑ i ∈ Finset.range N, pr (F.shift 0) t (pr (F.shift 0) i x) := by
        funext j
        simp only [pr, Finset.sum_apply, map_sum]
        split <;> simp
      rw [aux] at hh
      simp_rw [fun i => prE (prG (F.shift 0) i x) t] at hh
      simpa [Finset.sum_ite_eq, ht'] using hh.symm
    rw [hh, map_zero]
    simpa [ht] using h

def B (n : ℕ) : PowerSeries ℤ := PowerSeries.mk 1 ^ (n+1)
def term (a : Fin r → ℕ) : Polynomial ℤ := ∑ j, Polynomial.X ^ a j

lemma coeffTerm (a : Fin r → ℕ) (n t : ℕ) :
    PowerSeries.coeff t ((term a : PowerSeries ℤ) * B n) =
    ((∑ j, if a j ≤ t then (n+(t-a j)).choose n else 0 : ℕ) : ℤ) := by
  unfold term B
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum,
    Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
    PowerSeries.coeff_X_pow_mul', PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mk]
  simp

def H (F : Resolution I) : ℕ → PowerSeries ℤ
  | 0 => hilbertSeries I
  | i+1 => PowerSeries.mk fun t => (Module.finrank k (im (F.shift (i+1)) (F.d i) t) : ℤ)

lemma lastH (F : Resolution I) : H F (F.length+1) = 0 := by
  have he : IsEmpty (Fin (F.rank (F.length+1))) := by
    rw [F.bounded _ (by omega)]
    infer_instance
  ext t
  have hm : im (F.shift (F.length+1)) (F.d F.length) t = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,_,rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  rw [H, PowerSeries.coeff_mk, hm]
  simp

lemma telescope (F : Resolution I)
    (h : ∀ i, H F i + H F (i+1) = (term (F.shift i) : PowerSeries ℤ) * B n) :
    hilbertSeries I * (1 - PowerSeries.X) ^ (n + 1) =
      (kPolynomial F : PowerSeries ℤ) := by
  have hh (l : ℕ) :
      ((Polynomial.coeToPowerSeries.ringHom
        (∑ i ∈ Finset.range l, (-1 : Polynomial ℤ) ^ i * term (F.shift i))) * B n) =
        H F 0 - (-1)^l * H F l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, map_add, add_mul, ih, map_mul, map_pow, map_neg, map_one,
        mul_assoc, Polynomial.coeToPowerSeries.ringHom_apply, ← h, pow_succ]
      ring
  have eq : (kPolynomial F : PowerSeries ℤ) * B n = hilbertSeries I := by
    have e := hh (F.length+1)
    rw [lastH, mul_zero, sub_zero] at e
    exact e
  rw [← eq, mul_assoc]
  unfold B
  rw [← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, mul_one]

lemma recurrence (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I)
    (F : Resolution I) (i : ℕ) :
    H F i + H F (i+1) = (term (F.shift i) : PowerSeries ℤ) * B n := by
  ext t
  rw [map_add, coeffTerm, ← spdim (k := k)]
  cases i with
  | zero =>
    have e := rankstep (a := F.shift 0) (b := F.shift 1) F.aug (F.d 0)
      (F.d_deg 0) F.exact_aug t
    rw [augIm hI] at e
    simp only [H, hilbertSeries, PowerSeries.coeff_mk, ← e, Nat.cast_add]
  | succ i =>
    have e := rankstep (a := F.shift (i+1)) (b := F.shift (i+1+1)) (F.d i) (F.d (i+1))
      (F.d_deg (i+1)) (F.exact_d i) t
    simp only [H, PowerSeries.coeff_mk, ← e, Nat.cast_add]

end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_501621.main := by
  intro k _ n I hI
  refine ⟨OMA_Helpers.existsRes hI, fun F => ?_⟩
  exact OMA_Helpers.telescope F (OMA_Helpers.recurrence hI F)
