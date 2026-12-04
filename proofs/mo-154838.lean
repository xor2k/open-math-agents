import OMAStatements.S_mo_154838
open OMA.S_mo_154838
open Filter Topology Uniformity

namespace OMA

def hallRel {G : Type*} [Group G] (V : Subgroup G) : Set (G × G) :=
  {p | p.2 * p.1⁻¹ ∈ V}

def hallBasis {G : Type*} [Group G] (Θ : Set (Subgroup G))
    (hne : Θ.Nonempty) (hinf : ∀ V ∈ Θ, ∀ W ∈ Θ, V ⊓ W ∈ Θ) :
    FilterBasis (G × G) where
  sets := hallRel '' Θ
  nonempty := by
    obtain ⟨V, hV⟩ := hne
    exact ⟨hallRel V, ⟨V, hV, rfl⟩⟩
  inter_sets := by
    rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    exact ⟨hallRel (V ⊓ W), ⟨V ⊓ W, hinf V hV W hW, rfl⟩, fun _ h => h⟩

lemma hallBasis_hasBasis {G : Type*} [Group G] (Θ : Set (Subgroup G))
    (hne : Θ.Nonempty) (hinf : ∀ V ∈ Θ, ∀ W ∈ Θ, V ⊓ W ∈ Θ) :
    (hallBasis Θ hne hinf).filter.HasBasis (· ∈ Θ) hallRel := by
  constructor
  intro s
  rw [(hallBasis Θ hne hinf).hasBasis.mem_iff]
  constructor
  · rintro ⟨_, ⟨V, hV, rfl⟩, hs⟩
    exact ⟨V, hV, hs⟩
  · rintro ⟨V, hV, hs⟩
    exact ⟨hallRel V, ⟨V, hV, rfl⟩, hs⟩

lemma hall_normal_mem {G : Type*} [Group G] {W : Subgroup G} (hW : W.Normal)
    (x y : G) : y * x⁻¹ ∈ W ↔ x⁻¹ * y ∈ W := by
  constructor
  · intro h
    simpa [mul_assoc] using hW.conj_mem _ h x⁻¹
  · intro h
    simpa [mul_assoc] using hW.conj_mem _ h x

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_154838.main := by
  intro G _ Θ hne hsep hinf hnormal
  let F := (OMA.hallBasis Θ hne hinf).filter
  have hb : F.HasBasis (· ∈ Θ) OMA.hallRel := OMA.hallBasis_hasBasis Θ hne hinf
  have hdiag : 𝓟 (SetRel.id : SetRel G G) ≤ F := by
    apply hb.ge_iff.mpr
    intro V hV
    apply mem_principal.mpr
    rintro ⟨a, b⟩ hab
    change a = b at hab
    subst b
    change a * a⁻¹ ∈ V
    simpa using V.one_mem
  have hsymm : Tendsto Prod.swap F F := by
    apply (hb.tendsto_iff hb).mpr
    intro V hV
    refine ⟨V, hV, ?_⟩
    rintro ⟨a, b⟩ hab
    change b * a⁻¹ ∈ V at hab
    change a * b⁻¹ ∈ V
    simpa using V.inv_mem hab
  have hcomp : (F.lift' fun s => SetRel.comp s s) ≤ F := by
    have hm : Monotone (fun s : Set (G × G) => SetRel.comp s s) := by
      intro s t h p hp
      rcases hp with ⟨b, hb₁, hb₂⟩
      exact ⟨b, h hb₁, h hb₂⟩
    apply ((hb.lift' hm).le_basis_iff hb).mpr
    intro V hV
    refine ⟨V, hV, ?_⟩
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    change b * a⁻¹ ∈ V at hab
    change c * b⁻¹ ∈ V at hbc
    change c * a⁻¹ ∈ V
    have he : c * a⁻¹ = (c * b⁻¹) * (b * a⁻¹) := by group
    rw [he]
    exact V.mul_mem hbc hab
  let u : UniformSpace G := UniformSpace.ofCore ⟨F, hdiag, hsymm, hcomp⟩
  refine ⟨u, ?_⟩
  letI : UniformSpace G := u
  change IsTopologicalGroup G ∧ T2Space G ∧
    (∀ x : G, (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | y * x⁻¹ ∈ V})) ∧
    (∀ x : G, (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | x⁻¹ * y ∈ V})) ∧
    (𝓤 G).HasBasis (· ∈ Θ) OMA.hallRel
  have hunif : (𝓤 G).HasBasis (· ∈ Θ) OMA.hallRel := hb
  have hr (x : G) : (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | y * x⁻¹ ∈ V}) := by
    rw [nhds_eq_comap_uniformity]
    exact hunif.comap (Prod.mk x)
  have hl (x : G) : (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | x⁻¹ * y ∈ V}) := by
    constructor
    intro s
    rw [(hr x).mem_iff]
    constructor
    · rintro ⟨V, hV, hs⟩
      obtain ⟨W, hW, hn, hWV⟩ := hnormal V hV
      exact ⟨W, hW, fun y hy => hs (hWV ((OMA.hall_normal_mem hn x y).mpr hy))⟩
    · rintro ⟨V, hV, hs⟩
      obtain ⟨W, hW, hn, hWV⟩ := hnormal V hV
      exact ⟨W, hW, fun y hy => hs (hWV ((OMA.hall_normal_mem hn x y).mp hy))⟩
  have hmul : Continuous (fun p : G × G => p.1 * p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a, b⟩
    change Tendsto (fun p : G × G => p.1 * p.2) (𝓝 (a, b)) (𝓝 (a * b))
    rw [nhds_prod_eq]
    apply (((hr a).prod (hr b)).tendsto_iff (hr (a * b))).mpr
    intro V hV
    obtain ⟨W, hW, hn, hWV⟩ := hnormal V hV
    refine ⟨(W, W), ⟨hW, hW⟩, ?_⟩
    rintro ⟨c, d⟩ ⟨hc, hd⟩
    change c * a⁻¹ ∈ W at hc
    change d * b⁻¹ ∈ W at hd
    change (c * d) * (a * b)⁻¹ ∈ V
    apply hWV
    have he : (c * d) * (a * b)⁻¹ = (c * a⁻¹) * (a * (d * b⁻¹) * a⁻¹) := by
      group
    rw [he]
    exact W.mul_mem hc (hn.conj_mem _ hd a)
  have hinv : Continuous (fun x : G => x⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro x
    change Tendsto (fun y : G => y⁻¹) (𝓝 x) (𝓝 x⁻¹)
    apply ((hr x).tendsto_iff (hl x⁻¹)).mpr
    intro V hV
    refine ⟨V, hV, ?_⟩
    intro y hy
    change y * x⁻¹ ∈ V at hy
    change (x⁻¹)⁻¹ * y⁻¹ ∈ V
    simpa using V.inv_mem hy
  have hT2 : T2Space G := by
    apply t2Space_iff_nhds.mpr
    intro x y hxy
    have hn : ¬ ∀ V ∈ Θ, y * x⁻¹ ∈ V := by
      intro hy
      have he := hsep (y * x⁻¹) hy
      exact hxy ((mul_inv_eq_one.mp he).symm)
    push_neg at hn
    obtain ⟨V, hV, hnV⟩ := hn
    refine ⟨_, (hr x).mem_of_mem hV, _, (hr y).mem_of_mem hV, ?_⟩
    apply Set.disjoint_left.mpr
    intro z hz hz'
    change z * x⁻¹ ∈ V at hz
    change z * y⁻¹ ∈ V at hz'
    apply hnV
    have he : y * x⁻¹ = (z * y⁻¹)⁻¹ * (z * x⁻¹) := by group
    rw [he]
    exact V.mul_mem (V.inv_mem hz') hz
  letI : ContinuousMul G := ⟨hmul⟩
  letI : ContinuousInv G := ⟨hinv⟩
  exact ⟨IsTopologicalGroup.mk, hT2, hr, hl, hunif⟩
