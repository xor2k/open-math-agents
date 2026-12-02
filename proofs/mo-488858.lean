import OMAStatements.S_mo_488858

open Set Filter Topology
open OMA.S_mo_488858

namespace MO488858

private inductive Space
  | limit
  | isolated
  | term (n : ℕ) (positive : Bool)

open Space

/-- All points except `limit` are isolated. Each open neighborhood of `limit` contains
`isolated` and a tail of each of the two sequences of terms. -/
private instance : TopologicalSpace Space where
  IsOpen s := limit ∈ s → isolated ∈ s ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ b, term n b ∈ s
  isOpen_univ := fun _ => ⟨mem_univ _, 0, fun _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht hx
    obtain ⟨hs₀, N, hN⟩ := hs hx.1
    obtain ⟨ht₀, M, hM⟩ := ht hx.2
    exact ⟨⟨hs₀, ht₀⟩, max N M, fun n hn b =>
      ⟨hN n ((le_max_left N M).trans hn) b, hM n ((le_max_right N M).trans hn) b⟩⟩
  isOpen_sUnion := by
    intro S hS hx
    obtain ⟨s, hs, hx'⟩ := mem_sUnion.mp hx
    obtain ⟨hs₀, N, hN⟩ := hS s hs hx'
    exact ⟨mem_sUnion.mpr ⟨s, hs, hs₀⟩, N, fun n hn b =>
      mem_sUnion.mpr ⟨s, hs, hN n hn b⟩⟩

private theorem open_rule {s : Set Space} (hs : IsOpen s) (hx : limit ∈ s) :
    isolated ∈ s ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ b, term n b ∈ s :=
  hs hx

private theorem singleton_open {x : Space} (hx : x ≠ limit) : IsOpen ({x} : Set Space) :=
  fun h => (hx (mem_singleton_iff.mp h).symm).elim

private theorem subtype_singleton_open {U : Set Space} {x : U} (hx : x.val ≠ limit) :
    IsOpen ({x} : Set U) := by
  have heq : (Subtype.val : U → Space) ⁻¹' {x.val} = {x} := by
    ext z
    exact Subtype.val_injective.eq_iff
  rw [← heq]
  exact (singleton_open hx).preimage continuous_subtype_val

private theorem mem_of_open_singleton {X : Type*} [TopologicalSpace X] {x : X} {s : Set X}
    (ho : IsOpen ({x} : Set X)) (hx : x ∈ closure s) : x ∈ s := by
  obtain ⟨y, hy, hys⟩ := mem_closure_iff.mp hx {x} ho (mem_singleton x)
  exact (mem_singleton_iff.mp hy) ▸ hys

private theorem weak : WLLPO Space := by
  intro U hU f
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases hx with ⟨⟨hneg, hpos⟩, hint⟩
  by_cases hx₀ : x.val = limit
  · have hyU : isolated ∈ U := (open_rule hU (hx₀ ▸ x.property)).1
    let y : U := ⟨isolated, hyU⟩
    have hspecializes : y ⤳ x := by
      apply (subtype_specializes_iff y x).mpr
      change isolated ⤳ x.val
      rw [hx₀]
      exact specializes_iff_forall_open.mpr fun _ hs hp => (open_rule hs hp).1
    have heq : f y = f x := specializes_iff_eq.mp (hspecializes.map f.continuous)
    have hnonpos : f x ≤ 0 :=
      closure_minimal (fun _ hz => le_of_lt hz) (isClosed_le f.continuous continuous_const) hneg
    have hnonneg : 0 ≤ f x :=
      closure_minimal (fun _ hz => le_of_lt hz) (isClosed_le continuous_const f.continuous) hpos
    have hy : y ∈ interior (closure {z : U | f z ≠ 0}) :=
      specializes_iff_forall_open.mp hspecializes _ isOpen_interior hint
    have hyo : IsOpen ({y} : Set U) := subtype_singleton_open (fun h => nomatch h)
    exact (mem_of_open_singleton hyo (interior_subset hy)) (heq.trans (le_antisymm hnonpos hnonneg))
  · have ho := subtype_singleton_open hx₀
    have hlt := mem_of_open_singleton (s := {z : U | f z < 0}) ho hneg
    have hgt := mem_of_open_singleton (s := {z : U | 0 < f z}) ho hpos
    change f x < 0 at hlt
    change 0 < f x at hgt
    exact (not_lt_of_ge hgt.le) hlt

private noncomputable def amplitude (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by
  unfold amplitude
  positivity

private noncomputable def signed : Space → ℝ
  | limit => 0
  | isolated => 0
  | term n false => -amplitude n
  | term n true => amplitude n

private theorem continuous_signed : Continuous signed := by
  refine continuous_def.mpr fun s hs => ?_
  change limit ∈ signed ⁻¹' s →
    isolated ∈ signed ⁻¹' s ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ b, term n b ∈ signed ⁻¹' s
  intro hlim
  have hzero : 0 ∈ s := hlim
  have hlim_pos : Tendsto amplitude atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_neg : Tendsto (fun n => -amplitude n) atTop (𝓝 0) := by
    simpa only [neg_zero] using hlim_pos.neg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_pos.eventually (hs.mem_nhds hzero))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim_neg.eventually (hs.mem_nhds hzero))
  refine ⟨hzero, max N M, fun n hn b => ?_⟩
  cases b
  · exact hM n ((le_max_right N M).trans hn)
  · exact hN n ((le_max_left N M).trans hn)

private theorem not_strong : ¬ LLPO Space := by
  intro h
  let f : C((univ : Set Space), ℝ) :=
    ⟨fun x => signed x.val, continuous_signed.comp continuous_subtype_val⟩
  let p : (univ : Set Space) := ⟨limit, mem_univ _⟩
  have hit {s : Set (univ : Set Space)} (hs : IsOpen s) (hp : p ∈ s) (b : Bool) :
      ∃ n : ℕ, (⟨term n b, mem_univ _⟩ : (univ : Set Space)) ∈ s := by
    have hlim : limit ∈ (fun z : (univ : Set Space) => z.val) '' s := ⟨p, hp, rfl⟩
    obtain ⟨_, N, hN⟩ := open_rule (isOpen_univ.isOpenMap_subtype_val s hs) hlim
    obtain ⟨z, hzs, hz⟩ := hN N le_rfl b
    have hz' : z = (⟨term N b, mem_univ _⟩ : (univ : Set Space)) := Subtype.ext hz
    exact ⟨N, hz' ▸ hzs⟩
  have hpneg : p ∈ closure {x | f x < 0} := by
    refine mem_closure_iff.mpr fun s hs hp => ?_
    obtain ⟨n, hn⟩ := hit hs hp false
    exact ⟨_, hn, neg_lt_zero.mpr (amplitude_pos n)⟩
  have hppos : p ∈ closure {x | 0 < f x} := by
    refine mem_closure_iff.mpr fun s hs hp => ?_
    obtain ⟨n, hn⟩ := hit hs hp true
    exact ⟨_, hn, amplitude_pos n⟩
  have hp : p ∈ closure {x | f x < 0} ∩ closure {x | 0 < f x} := ⟨hpneg, hppos⟩
  rw [h univ isOpen_univ f] at hp
  exact hp

end MO488858

theorem OMA.solution : type_of% @OMA.S_mo_488858.main :=
  ⟨MO488858.Space, inferInstance, MO488858.weak, MO488858.not_strong⟩
