import OMAStatements.S_mo_176735

open Matrix BigOperators
open scoped Finset

namespace AntiCheeger

private abbrev V (k : ℕ) := Option (Bool ⊕ ((Bool × Fin k) ⊕ (Fin k × Bool)))

private abbrev hub {k : ℕ} : V k := none
private abbrev center {k : ℕ} (b : Bool) : V k := some (.inl b)
private abbrev leaf {k : ℕ} (b : Bool) (i : Fin k) : V k := some (.inr (.inl (b,i)))
private abbrev rim {k : ℕ} (i : Fin k) (b : Bool) : V k := some (.inr (.inr (i,b)))

private def adj {k : ℕ} : V k → V k → Prop
  | none, some (.inl _) | some (.inl _), none => True
  | none, some (.inr (.inr _)) | some (.inr (.inr _)), none => True
  | some (.inl b), some (.inr (.inl (c,_)))
  | some (.inr (.inl (c,_))), some (.inl b) => b = c
  | some (.inr (.inr (i,b))), some (.inr (.inr (j,c))) => i = j ∧ b ≠ c
  | _, _ => False

private def graph (k : ℕ) : SimpleGraph (V k) where
  Adj := adj
  symm := by
    constructor
    intro a b h
    rcases a with (_ | (a | (⟨a,i⟩ | ⟨i,a⟩))) <;>
      rcases b with (_ | (b | (⟨b,j⟩ | ⟨j,b⟩))) <;>
      simp_all [adj, eq_comm]
  loopless := by
    constructor
    intro a
    rcases a with (_ | (a | (⟨a,i⟩ | ⟨i,a⟩))) <;> simp [adj]

private instance {k : ℕ} : DecidableRel (graph k).Adj := fun a b => by
  rcases a with (_ | (a | (⟨a,i⟩ | ⟨i,a⟩))) <;>
    rcases b with (_ | (b | (⟨b,j⟩ | ⟨j,b⟩))) <;>
    simp only [graph, adj] <;> infer_instance

private theorem connected (k : ℕ) : (graph k).Connected := by
  have h : ∀ w, (graph k).Reachable hub w := by
    rintro (_ | (b | (⟨b,i⟩ | ⟨i,b⟩)))
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show (graph k).Adj hub (center b) from trivial)
    · exact (SimpleGraph.Adj.reachable (show (graph k).Adj hub (center b) from trivial)).trans
        (SimpleGraph.Adj.reachable (show (graph k).Adj (center b) (leaf b i) from rfl))
    · exact SimpleGraph.Adj.reachable (show (graph k).Adj hub (rim i b) from trivial)
  constructor
  exact fun a b => (h a).symm.trans (h b)

private def weightSum {k : ℕ} {R : Type*} [AddCommMonoid R] (f : V k → R) (v : V k) :=
  ∑ w, if (graph k).Adj v w then f w else 0

private theorem weight_hub {k : ℕ} {R : Type*} [AddCommMonoid R] (f : V k → R) :
    weightSum f hub = (f (center false) + f (center true)) +
      ∑ i : Fin k, (f (rim i false) + f (rim i true)) := by
  simp [weightSum, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    graph, adj, center, rim, add_comm]

private theorem weight_center {k : ℕ} {R : Type*} [AddCommMonoid R] (f : V k → R) (b : Bool) :
    weightSum f (center b) = f hub + ∑ i : Fin k, f (leaf b i) := by
  cases b <;> simp [weightSum, Fintype.sum_option, Fintype.sum_sum_type,
    Fintype.sum_prod_type, graph, adj]

private theorem weight_leaf {k : ℕ} {R : Type*} [AddCommMonoid R] (f : V k → R)
    (b : Bool) (i : Fin k) : weightSum f (leaf b i) = f (center b) := by
  cases b <;> simp [weightSum, Fintype.sum_option, Fintype.sum_sum_type,
    graph, adj]

private theorem weight_rim {k : ℕ} {R : Type*} [AddCommMonoid R] (f : V k → R)
    (i : Fin k) (b : Bool) : weightSum f (rim i b) = f hub + f (rim i (!b)) := by
  cases b <;> simp [weightSum, Fintype.sum_option, Fintype.sum_sum_type,
    Fintype.sum_prod_type, graph, adj]

private theorem degree_eq {k : ℕ} (v : V k) :
    (graph k).degree v = weightSum (fun _ => 1) v :=
  SimpleGraph.degree_eq_sum_if_adj _ _

private theorem degree_hub (k : ℕ) : (graph k).degree hub = 2 + k * 2 := by
  rw [degree_eq, weight_hub]
  simp

private theorem degree_center {k : ℕ} (b : Bool) : (graph k).degree (center b) = 1 + k := by
  rw [degree_eq, weight_center]
  simp

private theorem degree_leaf {k : ℕ} (b : Bool) (i : Fin k) :
    (graph k).degree (leaf b i) = 1 := by rw [degree_eq, weight_leaf]

private theorem degree_rim {k : ℕ} (i : Fin k) (b : Bool) :
    (graph k).degree (rim i b) = 2 := by rw [degree_eq, weight_rim]

private theorem positive {k : ℕ} (v : V k) : 0 < (graph k).degree v := by
  rcases v with (_ | (b | (⟨b,i⟩ | ⟨i,b⟩)))
  · exact (degree_hub k).symm ▸ (by omega)
  · exact (degree_center b).symm ▸ (by omega)
  · exact (degree_leaf b i).symm ▸ (by decide)
  · exact (degree_rim i b).symm ▸ (by decide)

private theorem total (k : ℕ) : ∑ v, (graph k).degree v = 10 * k + 4 := by
  simp [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    degree_hub, degree_center, degree_leaf, degree_rim]
  omega

private noncomputable abbrev label (k : ℕ) : Fin (Fintype.card (V k)) ≃ V k :=
  (Fintype.equivFin (V k)).symm

private noncomputable def finGraph (k : ℕ) : SimpleGraph (Fin (Fintype.card (V k))) :=
  (graph k).comap (label k)

private noncomputable instance (k : ℕ) : DecidableRel (finGraph k).Adj :=
  fun i j => inferInstanceAs (Decidable ((graph k).Adj (label k i) (label k j)))

private theorem finConnected (k : ℕ) : (finGraph k).Connected :=
  ((SimpleGraph.Iso.comap (label k) (graph k)).connected_iff).mpr (connected k)

private theorem finWeight {k : ℕ} {R : Type*} [AddCommMonoid R] (f : V k → R)
    (i : Fin (Fintype.card (V k))) :
    (∑ j, if (finGraph k).Adj i j then f (label k j) else 0) = weightSum f (label k i) :=
  (label k).sum_comp (fun w => if (graph k).Adj (label k i) w then f w else 0)

private theorem finDegree {k : ℕ} (i : Fin (Fintype.card (V k))) :
    (finGraph k).degree i = (graph k).degree (label k i) := by
  rw [show (finGraph k).degree i = ∑ j, if (finGraph k).Adj i j then (1 : ℕ) else 0 from
    SimpleGraph.degree_eq_sum_if_adj (finGraph k) i, degree_eq]
  exact finWeight (fun _ => 1) i

private theorem finTotal (k : ℕ) : OMA.S_mo_176735.vol (finGraph k) = 10 * k + 4 := by
  unfold OMA.S_mo_176735.vol
  simp_rw [finDegree]
  rw [show (∑ i, (graph k).degree (label k i)) = ∑ v, (graph k).degree v from
    (label k).sum_comp (fun v => (graph k).degree v), total]

private def signal {k : ℕ} (t : ℝ) : V k → ℝ
  | some (.inl false) => -t
  | some (.inl true) => t
  | some (.inr (.inl (false,_))) => 1
  | some (.inr (.inl (true,_))) => -1
  | _ => 0

private theorem signal_eq {k : ℕ} {t : ℝ}
    (ht : t ^ 2 * (1 + (k : ℝ)) = k) (v : V k) :
    weightSum (signal t) v = -t * (graph k).degree v * signal t v := by
  rcases v with (_ | (b | (⟨b,i⟩ | ⟨i,b⟩)))
  · rw [weight_hub]
    simp [signal]
  · rw [weight_center, degree_center]
    cases b <;> simp [signal] <;> nlinarith
  · rw [weight_leaf, degree_leaf]
    cases b <;> simp [signal]
  · rw [weight_rim]
    cases b <;> simp [signal]

private theorem eigen (k : ℕ) (t : ℝ) (ht : t ^ 2 * (1 + (k : ℝ)) = k) (hk : 0 < k) :
    1 + t ∈ spectrum ℝ (OMA.S_mo_176735.normLap (finGraph k)) := by
  let G := finGraph k
  let s : Fin (Fintype.card (V k)) → ℝ := fun i => Real.sqrt (G.degree i)
  let x : Fin (Fintype.card (V k)) → ℝ := fun i => s i * signal t (label k i)
  have hs (i) : 0 < s i := by
    apply Real.sqrt_pos.2
    rw [finDegree]
    exact_mod_cast positive (label k i)
  have hs2 (i) : s i ^ 2 = (G.degree i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hx : x ≠ 0 := by
    intro hz
    have hh := congrFun hz ((label k).symm (leaf false ⟨0,hk⟩))
    simp [x, signal, leaf, (hs _).ne'] at hh
  have hdiag : diagonal (fun i => (s i)⁻¹) *ᵥ x = fun i => signal t (label k i) := by
    funext i
    rw [Matrix.mulVec_diagonal]
    dsimp [x]
    rw [← mul_assoc, inv_mul_cancel₀ (hs i).ne', one_mul]
  have hmul : OMA.S_mo_176735.normLap G *ᵥ x = (1 + t) • x := by
    funext i
    rw [OMA.S_mo_176735.normLap, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change x i - (diagonal (fun j => (s j)⁻¹) *ᵥ
      (G.adjMatrix ℝ *ᵥ (diagonal (fun j => (s j)⁻¹) *ᵥ x))) i = (1 + t) * x i
    rw [hdiag, Matrix.mulVec_diagonal, SimpleGraph.adjMatrix_mulVec_apply]
    have hsum : (∑ j ∈ G.neighborFinset i, signal t (label k j)) =
        weightSum (signal t) (label k i) := by
      rw [← finWeight (signal t) i, ← Finset.sum_filter]
      congr 1
      ext j
      simp [G]
    rw [hsum, signal_eq ht, ← finDegree, ← hs2]
    dsimp [x]
    field_simp [(hs i).ne']
    ring
  rw [← Matrix.spectrum_toLin']
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector
  exact ⟨Module.End.mem_eigenspace_iff.mpr hmul, hx⟩

private theorem cutBound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) {k : ℕ} (f : Fin k → Fin n × Fin n)
    (hf : Function.Injective f)
    (hi : ∀ i, G.Adj (f i).1 (f i).2 ∧ ((f i).1 ∈ S ↔ (f i).2 ∈ S)) :
    2 * OMA.S_mo_176735.boundary G S + k ≤ OMA.S_mo_176735.vol G := by
  let A := (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)
  let B := A.image Prod.swap
  let C := Finset.univ.image f
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2)
  have ha {p} : p ∈ A ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
    simp [A, and_assoc]
  have hb {p} : p ∈ B → p.1 ∉ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 := by
    intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h₁, h₂, h₃⟩ := ha.mp hq
    exact ⟨h₂, h₁, h₃.symm⟩
  have hc {p} : p ∈ C → G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S) := by
    intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hi i
  have hab : Disjoint A B := Finset.disjoint_left.mpr fun _ hp hq => (hb hq).1 (ha.mp hp).1
  have habc : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (ha.mp hp).2.1 ((hc hq).2.mp (ha.mp hp).1)
    · exact (hb hp).1 ((hc hq).2.mpr (hb hp).2.1)
  have hsub : (A ∪ B) ∪ C ⊆ E := by
    intro p hp
    have h : G.Adj p.1 p.2 := by
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact (ha.mp hp).2.2
        · exact (hb hp).2.2
      · exact (hc hp).1
    simp [E, h]
  have he : E.card = OMA.S_mo_176735.vol G := by
    rw [Finset.card_eq_sum_ones, show E = _ from rfl, Finset.sum_filter, Fintype.sum_prod_type]
    unfold OMA.S_mo_176735.vol
    apply Finset.sum_congr rfl
    intro i _
    exact (SimpleGraph.degree_eq_sum_if_adj G i).symm
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint habc, Finset.card_union_of_disjoint hab,
    show B.card = A.card from Finset.card_image_of_injective _ Prod.swap_injective,
    show C.card = k by simp [C, Finset.card_image_of_injective _ hf], he] at h
  change 2 * A.card + k ≤ _
  omega

private theorem finCut {k : ℕ} (S : Finset (Fin (Fintype.card (V k)))) :
    2 * OMA.S_mo_176735.boundary (finGraph k) S + k ≤ 10 * k + 4 := by
  let r (i : Fin k) (b : Bool) := (label k).symm (rim i b)
  let h := (label k).symm hub
  let f (i : Fin k) :=
    if r i false ∈ S ↔ r i true ∈ S then (r i false, r i true)
    else if r i false ∈ S ↔ h ∈ S then (r i false, h) else (r i true, h)
  let index : V k → Option (Fin k) := fun
    | some (.inr (.inr (i,_))) => some i
    | _ => none
  have hr (i : Fin k) (b : Bool) : index (label k (r i b)) = some i := by
    simp [r, index, rim]
  have hindex (i : Fin k) : index (label k (f i).1) = some i := by
    dsimp [f]
    split_ifs <;> apply hr
  have hrim (i : Fin k) : (finGraph k).Adj (r i false) (r i true) := by
    change adj (label k (r i false)) (label k (r i true))
    simp [r, rim, adj]
  have hhub (i : Fin k) (b : Bool) : (finGraph k).Adj (r i b) h := by
    change adj (label k (r i b)) (label k h)
    simp [r, h, rim, hub, adj]
  rw [← finTotal]
  apply cutBound _ S f
  · intro i j hij
    exact Option.some.inj ((hindex i).symm.trans ((congrArg (fun p => index (label k p.1)) hij).trans (hindex j)))
  · intro i
    dsimp [f]
    split_ifs with h₁ h₂
    · exact ⟨hrim i, h₁⟩
    · exact ⟨hhub i false, h₂⟩
    · exact ⟨hhub i true, by tauto⟩

end AntiCheeger

open AntiCheeger OMA.S_mo_176735

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176735.main) := by
  intro H
  obtain ⟨δ, hδ, Hδ⟩ := H (1 / 16) (by norm_num)
  obtain ⟨k, hk'⟩ := exists_nat_gt (δ⁻¹)
  have hkR : (0 : ℝ) < k := (inv_pos.mpr hδ).trans hk'
  have hk : 0 < k := by exact_mod_cast hkR
  have hkδ : 1 < (k : ℝ) * δ := by
    apply (div_lt_iff₀ hδ).mp
    simpa [one_div] using hk'
  have hd : (0 : ℝ) < 1 + k := by positivity
  let t := Real.sqrt ((k : ℝ) / (1 + k))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = (k : ℝ) / (1 + k) := Real.sq_sqrt (by positivity)
  have ht : t ^ 2 * (1 + (k : ℝ)) = k := by
    rw [ht2, div_mul_cancel₀ _ hd.ne']
  have ht1 : t ≤ 1 := by
    have h : t ^ 2 < 1 := by
      rw [ht2, div_lt_iff₀ hd]
      linarith
    nlinarith [sq_nonneg (t - 1)]
  have he : 2 - δ ≤ 1 + t := by
    have h : 1 / (1 + (k : ℝ)) < δ := by
      apply (div_lt_iff₀ hd).mpr
      linarith [mul_comm δ (k : ℝ)]
    have h' : 1 - t ^ 2 = 1 / (1 + (k : ℝ)) := by
      rw [ht2]
      field_simp [hd.ne']
      <;> ring
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  obtain ⟨S, hS⟩ := Hδ _ (finGraph k) (finConnected k)
    (fun i => (finDegree i).symm ▸ positive (label k i))
    ⟨1 + t, eigen k t ht hk, he⟩
  have hC : 2 * (boundary (finGraph k) S : ℝ) + k ≤ 10 * (k : ℝ) + 4 := by
    exact_mod_cast finCut S
  rw [finTotal, Nat.cast_add, Nat.cast_mul] at hS
  have hp : (0 : ℝ) < (↑(10 : ℕ) * (k : ℝ) + ↑(4 : ℕ)) := by positivity
  have hS' := (le_div_iff₀ hp).mp hS
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  norm_num at hS'
  linarith
