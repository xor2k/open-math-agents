import OMAStatements.S_mo_396672
import Mathlib

/-!
Proof for mo-396672 (Andreadakis type inclusion). Let L n be the lower central series of the
acted group, indexed from 0, and D j the subgroup of those m with rho(m)(x) x^-1 in L (i+j) for
all i and all x in L i. Steps: the three subgroups lemma modulo a normal subgroup gives
[L i, L j] <= L (i+j+1); acting trivially modulo L j implies membership in D j (induction on i);
[D j, D l] <= D (j+l); hence the lower central series of I = J(1) satisfies gamma_(k+1) I <= D (k+1).
-/

namespace OMA.P396672

open OMA.S_mo_396672
open scoped commutatorElement

variable {π M : Type*} [Group π] [Group M]

/-- The lower central series of the whole group, indexed from 0. -/
abbrev L (π : Type*) [Group π] (n : ℕ) : Subgroup π := (⊤ : Subgroup π).lowerCentralSeries n

/-- Three subgroups lemma modulo a normal subgroup. -/
theorem three_le {G : Type*} [Group G] (N H₁ H₂ H₃ : Subgroup G) [N.Normal]
    (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) : ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  have key : ∀ K : Subgroup G, K ≤ N ↔ K.map (QuotientGroup.mk' N) = ⊥ := by
    intro K
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  rw [Subgroup.map_commutator, Subgroup.map_commutator] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

/-- `[gamma_{i+1}, gamma_{j+1}] ≤ gamma_{i+j+2}`. -/
theorem comm_L_le (j : ℕ) : ∀ i : ℕ, ⁅L π i, L π j⁆ ≤ L π (i + j + 1) := by
  induction j with
  | zero => intro i; exact le_of_eq rfl
  | succ j ih =>
    intro i
    have e : L π (j + 1) = ⁅L π j, (⊤ : Subgroup π)⁆ := rfl
    rw [e, Subgroup.commutator_comm]
    apply three_le
    · rw [Subgroup.commutator_comm ⊤ (L π i)]
      have : ⁅L π i, (⊤ : Subgroup π)⁆ = L π (i + 1) := rfl
      rw [this]
      have h := ih (i + 1)
      have e2 : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
      rw [e2] at h
      exact h
    · have h := ih i
      have h2 : ⁅⁅L π i, L π j⁆, (⊤ : Subgroup π)⁆ ≤ ⁅L π (i + j + 1), (⊤ : Subgroup π)⁆ :=
        Subgroup.commutator_mono h le_rfl
      have e2 : i + (j + 1) + 1 = (i + j + 1) + 1 := by omega
      rw [e2]
      exact h2

theorem L_anti {a b : ℕ} (h : a ≤ b) : L π b ≤ L π a :=
  (⊤ : Subgroup π).lowerCentralSeries_antitone h

theorem aut_mem (φ : MulAut π) (i : ℕ) {x : π} (hx : x ∈ L π i) : φ x ∈ L π i := by
  have h := (Subgroup.characteristic_iff_comap_eq.1
    (inferInstance : (L π i).Characteristic)) φ
  have : x ∈ (L π i).comap φ.toMonoidHom := by rw [h]; exact hx
  exact this

/-- The subgroup of `m` moving `gamma_{i+1}` into `gamma_{i+j+1}` for all `i`. -/
def D (ρ : M →* MulAut π) (j : ℕ) : Subgroup M where
  carrier := {m | ∀ i, ∀ x ∈ L π i, ρ m x * x⁻¹ ∈ L π (i + j)}
  one_mem' := by
    intro i x _
    simp
  mul_mem' := by
    intro m n hm hn i x hx
    have h1 := hm i (ρ n x) (aut_mem (ρ n) i hx)
    have h2 := hn i x hx
    have e : ρ (m * n) x * x⁻¹ = (ρ m (ρ n x) * (ρ n x)⁻¹) * (ρ n x * x⁻¹) := by
      rw [map_mul]; simp
    rw [e]
    exact mul_mem h1 h2
  inv_mem' := by
    intro m hm i x hx
    have hy := aut_mem (ρ m⁻¹) i hx
    have h1 := hm i (ρ m⁻¹ x) hy
    have e : ρ m (ρ m⁻¹ x) = x := by
      rw [map_inv]; simp
    rw [e] at h1
    have := inv_mem h1
    simpa using this

theorem mem_D (ρ : M →* MulAut π) (j : ℕ) (m : M) :
    m ∈ D ρ j ↔ ∀ i, ∀ x ∈ L π i, ρ m x * x⁻¹ ∈ L π (i + j) := Iff.rfl

theorem quot_comm {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {a g : G}
    (h : ⁅a, g⁆ ∈ N) : (a : G ⧸ N) * (g : G ⧸ N) = (g : G ⧸ N) * (a : G ⧸ N) := by
  have h1 : ((⁅a, g⁆ : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 h
  rw [commutatorElement_def] at h1
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
  calc (a : G ⧸ N) * (g : G ⧸ N)
      = ((a : G ⧸ N) * g * (a : G ⧸ N)⁻¹ * (g : G ⧸ N)⁻¹) * (g * a) := by group
    _ = g * a := by rw [h1, one_mul]

theorem comm_identity {Q : Type*} [Group Q] (a b x y : Q) (hA : ∀ q : Q, a * q = q * a)
    (hbx : b * x = x * b) (hbc : b * (x * y * x⁻¹ * y⁻¹) = (x * y * x⁻¹ * y⁻¹) * b) :
    (a * x) * (b * y) * (a * x)⁻¹ * (b * y)⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  calc (a * x) * (b * y) * (a * x)⁻¹ * (b * y)⁻¹
      = (a * (x * b * y * x⁻¹)) * a⁻¹ * y⁻¹ * b⁻¹ := by group
    _ = ((x * b * y * x⁻¹) * a) * a⁻¹ * y⁻¹ * b⁻¹ := by rw [hA]
    _ = (x * b) * y * x⁻¹ * y⁻¹ * b⁻¹ := by group
    _ = (b * x) * y * x⁻¹ * y⁻¹ * b⁻¹ := by rw [hbx]
    _ = (b * (x * y * x⁻¹ * y⁻¹)) * b⁻¹ := by group
    _ = ((x * y * x⁻¹ * y⁻¹) * b) * b⁻¹ := by rw [hbc]
    _ = x * y * x⁻¹ * y⁻¹ := by group

/-- Lemma 1: acting trivially modulo `gamma_{j+1}` gives membership in `D j`. -/
theorem mem_D_of_triv (ρ : M →* MulAut π) (j : ℕ) (m : M)
    (hm : ∀ x : π, ρ m x * x⁻¹ ∈ L π j) : m ∈ D ρ j := by
  rw [mem_D]
  intro i
  induction i with
  | zero =>
    intro x _
    rw [Nat.zero_add]
    exact hm x
  | succ i ih =>
    intro z hz
    have e : L π (i + 1) = ⁅L π i, (⊤ : Subgroup π)⁆ := rfl
    rw [e, Subgroup.commutator_def] at hz
    have hN : (L π (i + 1 + j)).Normal := inferInstance
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, _, rfl⟩ := hz
      set a := ρ m x * x⁻¹ with ha
      set b := ρ m y * y⁻¹ with hb
      have hamem : a ∈ L π (i + j) := ih x hx
      have hbmem : b ∈ L π j := hm y
      have eax : ρ m x = a * x := by rw [ha]; group
      have eby : ρ m y = b * y := by rw [hb]; group
      have e1 : ρ m ⁅x, y⁆ = ⁅a * x, b * y⁆ := by
        rw [map_commutatorElement, eax, eby]
      rw [e1, ← QuotientGroup.eq_one_iff]
      have hA : ∀ q : π ⧸ L π (i + 1 + j), (a : π ⧸ L π (i + 1 + j)) * q = q * a := by
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        apply quot_comm
        have h : ⁅a, g⁆ ∈ ⁅L π (i + j), (⊤ : Subgroup π)⁆ :=
          Subgroup.commutator_mem_commutator hamem (Subgroup.mem_top g)
        have e3 : ⁅L π (i + j), (⊤ : Subgroup π)⁆ = L π (i + j + 1) := rfl
        rw [e3] at h
        exact L_anti (by omega) h
      have hbx : (b : π ⧸ L π (i + 1 + j)) * x = x * b := by
        apply quot_comm
        have h : ⁅b, x⁆ ∈ ⁅L π j, L π i⁆ := Subgroup.commutator_mem_commutator hbmem hx
        exact L_anti (by omega) (comm_L_le i j h)
      have hbc : (b : π ⧸ L π (i + 1 + j)) * ((x : π ⧸ L π (i + 1 + j)) * y * (x : π ⧸ L π (i + 1 + j))⁻¹ * (y : π ⧸ L π (i + 1 + j))⁻¹)
          = ((x : π ⧸ L π (i + 1 + j)) * y * (x : π ⧸ L π (i + 1 + j))⁻¹ * (y : π ⧸ L π (i + 1 + j))⁻¹) * b := by
        have hc : ⁅x, y⁆ ∈ L π (i + 1) := by
          rw [e]; exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
        have h : ⁅b, ⁅x, y⁆⁆ ∈ ⁅L π j, L π (i + 1)⁆ :=
          Subgroup.commutator_mem_commutator hbmem hc
        have h2 := quot_comm (L π (i + 1 + j)) (L_anti (by omega) (comm_L_le (i + 1) j h))
        rw [commutatorElement_def] at h2
        simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using h2
      have h3 := comm_identity _ _ _ _ hA hbx hbc
      simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [h3]
      group
    | one => simp
    | mul z w _ _ hz hw =>
      have e2 : ρ m (z * w) * (z * w)⁻¹ = (ρ m z * z⁻¹) * (z * (ρ m w * w⁻¹) * z⁻¹) := by
        rw [map_mul]; group
      rw [e2]
      exact mul_mem hz (hN.conj_mem _ hw z)
    | inv z _ hz =>
      have e2 : ρ m z⁻¹ * z⁻¹⁻¹ = z⁻¹ * (ρ m z * z⁻¹)⁻¹ * z⁻¹⁻¹ := by
        rw [map_inv]; group
      rw [e2]
      exact hN.conj_mem _ (inv_mem hz) z⁻¹

/-- Lemma 2: `[D j, D l] ≤ D (j + l)`. -/
theorem comm_D_le (ρ : M →* MulAut π) (j l : ℕ) : ⁅D ρ j, D ρ l⁆ ≤ D ρ (j + l) := by
  rw [Subgroup.commutator_le]
  intro m hm n hn
  rw [mem_D] at hm hn ⊢
  have step : ∀ i, ∀ x ∈ L π i, ρ m (ρ n x) * (ρ n (ρ m x))⁻¹ ∈ L π (i + (j + l)) := by
    intro i x hx
    obtain ⟨a, hamem, ha⟩ : ∃ a ∈ L π (i + j), ρ m x = a * x :=
      ⟨ρ m x * x⁻¹, hm i x hx, by group⟩
    obtain ⟨b, hbmem, hb⟩ : ∃ b ∈ L π (i + l), ρ n x = b * x :=
      ⟨ρ n x * x⁻¹, hn i x hx, by group⟩
    obtain ⟨c, hcmem, hc⟩ : ∃ c ∈ L π (i + l + j), ρ m b = c * b :=
      ⟨ρ m b * b⁻¹, hm _ b hbmem, by group⟩
    obtain ⟨c', hc'mem, hc'⟩ : ∃ c' ∈ L π (i + j + l), ρ n a = c' * a :=
      ⟨ρ n a * a⁻¹, hn _ a hamem, by group⟩
    have e : ρ m (ρ n x) * (ρ n (ρ m x))⁻¹ = c * ⁅b, a⁆ * c'⁻¹ := by
      rw [hb, ha, map_mul, map_mul, hc, hc', ha, hb, commutatorElement_def]
      group
    rw [e]
    have hba : ⁅b, a⁆ ∈ L π (i + (j + l)) := by
      have h : ⁅b, a⁆ ∈ ⁅L π (i + l), L π (i + j)⁆ :=
        Subgroup.commutator_mem_commutator hbmem hamem
      exact L_anti (by omega) (comm_L_le (i + j) (i + l) h)
    have hc2 : c ∈ L π (i + (j + l)) := L_anti (by omega) hcmem
    have hc'2 : c' ∈ L π (i + (j + l)) := L_anti (by omega) hc'mem
    exact mul_mem (mul_mem hc2 hba) (inv_mem hc'2)
  intro i x hx
  have hy : ρ (n * m)⁻¹ x ∈ L π i := aut_mem _ i hx
  have h := step i _ hy
  have e : ρ ⁅m, n⁆ x * x⁻¹
      = ρ m (ρ n (ρ (n * m)⁻¹ x)) * (ρ n (ρ m (ρ (n * m)⁻¹ x)))⁻¹ := by
    have e1 : ρ n (ρ m (ρ (n * m)⁻¹ x)) = x := by
      rw [map_inv, map_mul]; simp
    have e2 : ρ m (ρ n (ρ (n * m)⁻¹ x)) = ρ ⁅m, n⁆ x := by
      have : ⁅m, n⁆ = m * n * (n * m)⁻¹ := by rw [commutatorElement_def]; group
      rw [this, map_mul, map_mul]; rfl
    rw [e1, e2]
  rw [e]
  exact h

theorem triv_iff (ρ : M →* MulAut π) (k : ℕ) (m : M) :
    InJohnson ρ k m ↔ ∀ x : π, ρ m x * x⁻¹ ∈ L π k := by
  unfold InJohnson
  constructor
  · intro h x
    have h1 := h x
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1]
    simp
  · intro h x
    have h1 := (QuotientGroup.eq_one_iff (N := L π k) _).2 (h x)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    exact mul_inv_eq_one.1 h1

theorem lcs_le (ρ : M →* MulAut π) (I : Subgroup M) (hI : ∀ m : M, m ∈ I ↔ InJohnson ρ 1 m) :
    ∀ k : ℕ, I.lowerCentralSeries k ≤ D ρ (k + 1) := by
  have h0 : I ≤ D ρ 1 := by
    intro m hm
    exact mem_D_of_triv ρ 1 m ((triv_iff ρ 1 m).1 ((hI m).1 hm))
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have e : I.lowerCentralSeries (k + 1) = ⁅I.lowerCentralSeries k, I⁆ := rfl
    rw [e]
    exact (Subgroup.commutator_mono ih h0).trans (comm_D_le ρ (k + 1) 1)

theorem result (π M : Type*) [Group π] [Group M] (ρ : M →* MulAut π) (I : Subgroup M)
    (hI : ∀ m : M, m ∈ I ↔ InJohnson ρ 1 m) (k : ℕ) (m : M)
    (hm : m ∈ I.lowerCentralSeries k) : InJohnson ρ (k + 1) m := by
  rw [triv_iff]
  intro x
  have h := (mem_D ρ (k + 1) m).1 (lcs_le ρ I hI k hm) 0 x (Subgroup.mem_top x)
  rw [Nat.zero_add] at h
  exact h

end OMA.P396672

theorem OMA.solution : type_of% @OMA.S_mo_396672.main :=
  fun π M _ _ ρ I hI k m hm => OMA.P396672.result π M ρ I hI k m hm
