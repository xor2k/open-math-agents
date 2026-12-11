import OMAStatements.S_mo_478936
import Mathlib.Tactic

namespace OMA.Mo478936Aux

open OMA.S_mo_478936

private theorem paritySpin (p : ℤ × ℤ) : isSpin (sublatticeParity p) := by
  unfold sublatticeParity
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem parityAdj (p q : ℤ × ℤ) (h : isAdj p q) :
    sublatticeParity p * sublatticeParity q = -1 := by
  have hd : q.1 + q.2 = p.1 + p.2 + 1 ∨ q.1 + q.2 = p.1 + p.2 - 1 := by
    rcases h with h | h | h | h
    · left; omega
    · right; omega
    · left; omega
    · right; omega
  unfold sublatticeParity
  rcases hd with hd | hd <;> split <;> split <;> omega

private theorem parityCast (p q : ℤ × ℤ) (h : isAdj p q) :
    (sublatticeParity p : ℚ) * (sublatticeParity q : ℚ) = -1 := by
  exact_mod_cast parityAdj p q h

private theorem gaugeOne (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ)
    (h : isAdj p q) :
    edgeEnergy K K k (sublatticeParity p * σ p) (τ p)
        (sublatticeParity q * σ q) (τ q) =
      edgeEnergy (-K) K (-k) (σ p) (τ p) (σ q) (τ q) := by
  simp only [edgeEnergy, Int.cast_mul]
  linear_combination
    -(K * (σ p : ℚ) * (σ q : ℚ) +
      k * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ)) * parityCast p q h

private theorem gaugeBoth (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ)
    (h : isAdj p q) :
    edgeEnergy K K k (sublatticeParity p * σ p) (sublatticeParity p * τ p)
        (sublatticeParity q * σ q) (sublatticeParity q * τ q) =
      edgeEnergy (-K) (-K) k (σ p) (τ p) (σ q) (τ q) := by
  simp only [edgeEnergy, Int.cast_mul]
  linear_combination
    -(K * (σ p : ℚ) * (σ q : ℚ) + K * (τ p : ℚ) * (τ q : ℚ) +
      k * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ) *
        ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ) - 1)) *
      parityCast p q h

private theorem obstruction (K k : ℚ) (a b : ℤ) (ha : isSpin a) (hb : isSpin b)
    (hK : K ≠ 0) (hk : k < 0) :
    ¬ (0 ≤ (a : ℚ) * K ∧ 0 ≤ (b : ℚ) * K ∧ 0 ≤ (a : ℚ) * (b : ℚ) * k) := by
  rintro ⟨h₁, h₂, h₃⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num at h₁ h₂ h₃ <;> first | linarith | exact hK (by linarith)

private theorem edgeBounds (K k : ℚ) (h₁ : k < -2 * K) (h₂ : k < 2 * K)
    (su tu sv tv : ℤ) (hsu : isSpin su) (htu : isSpin tu)
    (hsv : isSpin sv) (htv : isSpin tv) :
    k ≤ edgeEnergy K K k su tu sv tv ∧
    (edgeEnergy K K k su tu sv tv = k ↔ (su * tu) * (sv * tv) = -1) ∧
    ((su * tu) * (sv * tv) = 1 →
      0 < -2 * k - 2 * K ∧ 0 < -2 * k + 2 * K ∧
      (edgeEnergy K K k su tu sv tv - k = -2 * k - 2 * K ∨
       edgeEnergy K K k su tu sv tv - k = -2 * k + 2 * K)) := by
  rcases hsu with rfl | rfl <;> rcases htu with rfl | rfl <;>
    rcases hsv with rfl | rfl <;> rcases htv with rfl | rfl <;>
    norm_num [edgeEnergy]
  all_goals
    (repeat' apply And.intro) <;>
      first | linarith | (intro h; linarith) | (ring_nf <;> simp)

private theorem sumBounds (m : ℕ) (f : Fin m → ℚ) (k : ℚ)
    (h : ∀ i, k ≤ f i) :
    (m : ℚ) * k ≤ finSumQ m f ∧
    (finSumQ m f = (m : ℚ) * k ↔ ∀ i, f i = k) := by
  induction m with
  | zero =>
    simp [finSumQ]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => h i.succ)
    have hcast : ((n.succ : ℕ) : ℚ) * k = k + (n : ℚ) * k := by
      rw [Nat.cast_succ]
      ring
    rw [hcast, finSumQ]
    constructor
    · linarith [h 0, ht.1]
    · constructor
      · intro he i
        refine Fin.cases ?_ (fun j => ?_) i
        · linarith [h 0, ht.1]
        · exact (ht.2.mp (by linarith [h 0, ht.1])) j
      · intro he
        rw [he 0, ht.2.mpr (fun i => he i.succ)]

private theorem spinMul {a b : ℤ} (ha : isSpin a) (hb : isSpin b) :
    isSpin (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [isSpin]

private theorem spinSq {a : ℤ} (ha : isSpin a) : a * a = 1 := by
  rcases ha with rfl | rfl <;> norm_num

private theorem groundBounds (m : ℕ) (edges : Fin m → (ℤ × ℤ) × (ℤ × ℤ))
    (K k : ℚ) (h₁ : k < -2 * K) (h₂ : k < 2 * K)
    (σ τ : ℤ × ℤ → ℤ) (hσ : ∀ p, isSpin (σ p)) (hτ : ∀ p, isSpin (τ p)) :
    (m : ℚ) * k ≤ hamiltonian m edges K K k σ τ ∧
    (hamiltonian m edges K K k σ τ = (m : ℚ) * k ↔
      ∀ e : Fin m, (σ (edges e).1 * τ (edges e).1) *
        (σ (edges e).2 * τ (edges e).2) = -1) := by
  have he (e : Fin m) :=
    edgeBounds K k h₁ h₂ _ _ _ _ (hσ (edges e).1) (hτ (edges e).1)
      (hσ (edges e).2) (hτ (edges e).2)
  unfold hamiltonian
  have hs := sumBounds m _ k (fun e => (he e).1)
  exact ⟨hs.1, hs.2.trans ⟨fun h e => (he e).2.1.mp (h e),
    fun h e => (he e).2.1.mpr (h e)⟩⟩

private theorem localEdge (K k : ℚ) (a η s : ℤ)
    (ha : isSpin a) (hη : isSpin η) (hs : isSpin s) :
    edgeEnergy K K k a (η * a) s (-η * s) = k := by
  rcases ha with rfl | rfl <;> rcases hη with rfl | rfl <;>
    rcases hs with rfl | rfl <;> norm_num [edgeEnergy]

end OMA.Mo478936Aux

open OMA.S_mo_478936 OMA.Mo478936Aux in
theorem OMA.solution : type_of% @OMA.S_mo_478936.main := by
  refine ⟨⟨paritySpin, parityAdj, gaugeOne, gaugeBoth, obstruction⟩,
    edgeBounds, ?_, ?_⟩
  · intro m edges K k h₁ h₂ hadj
    refine ⟨groundBounds m edges K k h₁ h₂, ?_⟩
    intro σ c hσ hc
    let τ (p : ℤ × ℤ) := c * sublatticeParity p * σ p
    have hτ (p : ℤ × ℤ) : isSpin (τ p) :=
      spinMul (spinMul hc (paritySpin p)) (hσ p)
    have hprod (p : ℤ × ℤ) : σ p * τ p = c * sublatticeParity p := by
      calc
        σ p * τ p = c * sublatticeParity p * (σ p * σ p) := by dsimp [τ]; ring
        _ = c * sublatticeParity p := by rw [spinSq (hσ p), mul_one]
    apply (groundBounds m edges K k h₁ h₂ σ τ hσ hτ).2.mpr
    intro e
    rw [hprod, hprod]
    calc
      _ = (c * c) * (sublatticeParity (edges e).1 * sublatticeParity (edges e).2) := by ring
      _ = -1 := by rw [spinSq hc, parityAdj _ _ (hadj e), one_mul]
  · intro K k η s₁ s₂ s₃ s₄ hη h₁ h₂ h₃ h₄
    have hp (s : ℤ) (hs : isSpin s) : edgeEnergy K K k 1 η s (-η * s) = k := by
      simpa only [mul_one] using localEdge K k 1 η s (Or.inl rfl) hη hs
    have hm (s : ℤ) (hs : isSpin s) :
        edgeEnergy K K k (-1) (-η) s (-η * s) = k := by
      simpa only [mul_neg, mul_one] using localEdge K k (-1) η s (Or.inr rfl) hη hs
    rw [hp s₁ h₁, hp s₂ h₂, hp s₃ h₃, hp s₄ h₄,
      hm s₁ h₁, hm s₂ h₂, hm s₃ h₃, hm s₄ h₄]
    constructor <;> ring
