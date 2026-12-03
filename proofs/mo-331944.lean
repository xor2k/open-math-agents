import OMAStatements.S_mo_331944
import Mathlib

namespace H331944
open OMA.S_mo_331944 MeasureTheory

lemma sum_fib {V : Type*} [Fintype V] (f : V → ℕ) (n : ℕ) (hf : ∀ v, f v < n) :
    ∑ j ∈ Finset.range n, (j : ℝ) * ((Finset.univ.filter fun v => f v = j).card : ℝ)
      = ∑ v, (f v : ℝ) := by
  have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range n) (g := f)
    (fun v _ => Finset.mem_range.2 (hf v)) (fun v => (f v : ℝ))
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (j : ℝ)) (fun v hv => by
    simp only [Finset.mem_filter] at hv; rw [hv.2])]
  simp [mul_comm]

lemma avg_tree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (n : ℕ)
    (hn : Fintype.card V ≤ n) :
    ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass G j
      = 2 * ((Fintype.card V : ℝ) - 1) / Fintype.card V := by
  classical
  unfold degreeMass degreeClass
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [sum_fib (fun v => G.degree v) n (fun v => lt_of_lt_of_le (G.degree_lt_card_verts v) hn)]
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hG.card_edgeFinset
  rw [← Nat.cast_sum]
  rw [h1]
  have h3 : (Fintype.card V : ℝ) = (G.edgeFinset.card : ℝ) + 1 := by exact_mod_cast h2.symm
  rw [h3]; push_cast; ring


lemma mem_dc {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (j d : ℕ)
    (hj : v ∈ degreeClass G j) (hd : v ∈ degreeClass G d) : j = d := by
  classical
  unfold degreeClass at hj hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hd
  omega

lemma mass_le {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    0 ≤ degreeMass G j ∧ degreeMass G j ≤ 1 := by
  unfold degreeMass
  refine ⟨by positivity, ?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

lemma mass_const {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (d : ℕ)
    (h : ∀ v, v ∈ degreeClass G d) (j : ℕ) :
    degreeMass G j = if j = d then 1 else 0 := by
  unfold degreeMass
  split_ifs with hj
  · subst hj
    have : degreeClass G j = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  · have : degreeClass G j = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv; exact hj (mem_dc G v j d hv (h v))
    simp [this]

lemma small_tree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (hn : Fintype.card V ≤ 2) : ∀ v, v ∈ degreeClass G (Fintype.card V - 1) := by
  classical
  intro v
  unfold degreeClass
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : ∀ u, G.degree u < Fintype.card V := fun u => G.degree_lt_card_verts u
  by_contra hne
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hG.card_edgeFinset
  have h3 : ∑ u, G.degree u < ∑ _u : V, (Fintype.card V - 1) :=
    Finset.sum_lt_sum (fun u _ => by have := hlt u; omega)
      ⟨v, Finset.mem_univ _, by have := hlt v; omega⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
  have hpos : 1 ≤ Fintype.card V := by
    have := hlt v; omega
  interval_cases h : Fintype.card V <;> omega

lemma big_tree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (hn : 3 ≤ Fintype.card V) (k : ℕ) : (degreeClass G k).card < Fintype.card V := by
  classical
  rcases (Finset.card_le_univ (degreeClass G k)).lt_or_eq with h | h
  · exact h
  exfalso
  have hall : degreeClass G k = Finset.univ := Finset.eq_univ_of_card _ h
  have hd : ∀ u, G.degree u = k := by
    intro u
    have := Finset.mem_univ u
    rw [← hall] at this
    unfold degreeClass at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    convert this
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hG.card_edgeFinset
  simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> omega
  · have : Fintype.card V * 2 ≤ Fintype.card V * k := Nat.mul_le_mul_left _ hk
    omega

end H331944


open H331944 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_331944.main := by
  intro Ω _ μ ν _ _ n k w hw T hT S hS hμ hν
  have tree : ∀ ω, (T ω).IsTree := fun ω => (hT ω).1.1
  have : (MeasureTheory.ae ν).NeBot := MeasureTheory.ae_neBot.2 (IsProbabilityMeasure.ne_zero ν)
  obtain ⟨ω₀, hω₀⟩ := hS.exists
  have hn0 : 1 ≤ n := by
    obtain ⟨v⟩ := (tree ω₀).connected.nonempty
    exact Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact v.elim0
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have intT : ∀ j, Integrable (fun ω => OMA.S_mo_331944.degreeMass (T ω) j) μ := fun j =>
      Integrable.of_bound (hμ j) 1 (Filter.Eventually.of_forall fun ω => by
        have := mass_le (T ω) j; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
    have intS : ∀ j, Integrable (fun ω => OMA.S_mo_331944.degreeMass (S ω) j) ν := fun j =>
      Integrable.of_bound (hν j) 1 (Filter.Eventually.of_forall fun ω => by
        have := mass_le (S ω) j; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
    have eT : ∫ ω, ∑ j ∈ Finset.range n, (j : ℝ) * OMA.S_mo_331944.degreeMass (T ω) j ∂μ
        = 2 * ((n : ℝ) - 1) / n := by
      have : ∀ ω, ∑ j ∈ Finset.range n, (j : ℝ) * OMA.S_mo_331944.degreeMass (T ω) j
          = 2 * ((n : ℝ) - 1) / n := fun ω => by
        rw [avg_tree (T ω) (tree ω) n (by simp)]; simp
      simp only [this, integral_const, probReal_univ, one_smul]
    have eS : ∫ ω, ∑ j ∈ Finset.range n, (j : ℝ) * OMA.S_mo_331944.degreeMass (S ω) j ∂ν
        ≤ 2 * ((n : ℝ) - 2) / (n - 1) := by
      have hb : ∀ᵐ ω ∂ν, ∑ j ∈ Finset.range n, (j : ℝ) * OMA.S_mo_331944.degreeMass (S ω) j
          ≤ 2 * ((n : ℝ) - 2) / (n - 1) := by
        filter_upwards [hS] with ω hω
        have hlt := big_tree (T ω) (tree ω) (by simp; omega) k
        simp only [Fintype.card_fin] at hlt
        have hm1 := hω.1.card_pos
        rw [avg_tree (S ω) hω.2.1 n (by simp; omega)]
        simp only [Fintype.card_coe]
        set m := (OMA.S_mo_331944.degreeClass (T ω) k).card
        have hm : (m : ℝ) ≤ n - 1 := by
          have : m + 1 ≤ n := hlt
          have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          push_cast at this; linarith
        have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      calc _ ≤ ∫ _ω, 2 * ((n : ℝ) - 2) / (n - 1) ∂ν :=
            integral_mono_ae (integrable_finsetSum _ fun j _ => (intS j).const_mul _)
              (integrable_const _) hb
        _ = _ := by simp
    have eq : ∫ ω, ∑ j ∈ Finset.range n, (j : ℝ) * OMA.S_mo_331944.degreeMass (T ω) j ∂μ
        = ∫ ω, ∑ j ∈ Finset.range n, (j : ℝ) * OMA.S_mo_331944.degreeMass (S ω) j ∂ν := by
      rw [integral_finsetSum _ fun j _ => (intT j).const_mul _,
        integral_finsetSum _ fun j _ => (intS j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_const_mul, h j]
    rw [eq] at eT
    rw [eT] at eS
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at eS
    nlinarith
  · intro hn
    have hTall : ∀ ω v, v ∈ OMA.S_mo_331944.degreeClass (T ω) (n - 1) := fun ω v => by
      have := small_tree (T ω) (tree ω) (by simpa using hn) v
      simpa using this
    have hk : k = n - 1 := by
      obtain ⟨v, hv⟩ := hω₀.1
      exact mem_dc _ v k (n - 1) hv (hTall ω₀ v)
    subst hk
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have mT : ∀ ω j, OMA.S_mo_331944.degreeMass (T ω) j = if j = n - 1 then 1 else 0 :=
      fun ω j => mass_const _ _ (hTall ω) j
    have mS : ∀ᵐ ω ∂ν, ∀ j, OMA.S_mo_331944.degreeMass (S ω) j = if j = n - 1 then 1 else 0 := by
      filter_upwards [hS] with ω hω
      intro j
      have : Nonempty ↥(OMA.S_mo_331944.degreeClass (T ω) (n - 1)) := hω.1.to_subtype
      have hc : Fintype.card ↥(OMA.S_mo_331944.degreeClass (T ω) (n - 1)) = n := by
        rw [Fintype.card_coe, Finset.eq_univ_of_forall (hTall ω)]; simp
      have := small_tree (S ω) hω.2.1 (by omega)
      rw [hc] at this
      exact mass_const _ _ this j
    intro j
    rw [integral_congr_ae (Filter.Eventually.of_forall (mT · j) : _ =ᵐ[μ] _),
      integral_congr_ae (mS.mono fun ω h => h j)]
    simp
