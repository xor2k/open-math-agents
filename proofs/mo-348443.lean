import OMAStatements.S_mo_348443

open OMA.S_mo_348443

namespace OMA.P348443

section
variable (p n : ℕ) (G : Type) [Group G]

instance act : MulAction G (PTuple p n G) where
  smul g t := ⟨fun i => g * t.1 i * g⁻¹, by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have h := (t.2.1 i j).eq
      change g * t.1 i * g⁻¹ * (g * t.1 j * g⁻¹) = g * t.1 j * g⁻¹ * (g * t.1 i * g⁻¹)
      calc _ = g * (t.1 i * t.1 j) * g⁻¹ := by group
        _ = g * (t.1 j * t.1 i) * g⁻¹ := by rw [h]
        _ = _ := by group
    · obtain ⟨k, hk⟩ := t.2.2 i
      refine ⟨k, ?_⟩
      change (g * t.1 i * g⁻¹) ^ p ^ k = 1
      rw [conj_pow, hk]; group⟩
  one_smul t := Subtype.ext (funext fun i => by change 1 * t.1 i * 1⁻¹ = t.1 i; group)
  mul_smul g h t := Subtype.ext (funext fun i => by
    change g * h * t.1 i * (g * h)⁻¹ = g * (h * t.1 i * h⁻¹) * g⁻¹; group)

theorem smul_val (g : G) (t : PTuple p n G) (i : Fin n) : (g • t).1 i = g * t.1 i * g⁻¹ := rfl

/-- pairs of a commuting `p`-power tuple and an element commuting with it -/
abbrev Pairs : Type := {q : G × PTuple p n G // ∀ i, Commute q.1 (q.2.1 i)}

theorem chi_eq : chi p n G = Nat.card (MulAction.orbitRel.Quotient G (PTuple p n G)) := by
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun s t => ?_)
  change (∃ g : G, ∀ i, t.1 i = g * s.1 i * g⁻¹) ↔ (MulAction.orbitRel G (PTuple p n G)) s t
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g⁻¹, Subtype.ext (funext fun i => ?_)⟩
    change g⁻¹ * t.1 i * g⁻¹⁻¹ = s.1 i
    rw [h i]; group
  · rintro ⟨g, h⟩
    refine ⟨g⁻¹, fun i => ?_⟩
    have : g * t.1 i * g⁻¹ = s.1 i := congrFun (congrArg Subtype.val h) i
    rw [← this]; group

theorem burn : chi p n G * Nat.card G = Nat.card (Pairs p n G) := by
  rw [chi_eq, ← Nat.card_prod]
  refine Nat.card_congr ((MulAction.sigmaFixedByEquivOrbitsProdGroup G (PTuple p n G)).symm.trans ?_)
  refine (Equiv.subtypeProdEquivSigmaSubtype
    (fun (g : G) (t : PTuple p n G) => t ∈ MulAction.fixedBy (PTuple p n G) g)).symm.trans ?_
  refine Equiv.subtypeEquivRight fun q => ?_
  rw [MulAction.mem_fixedBy]
  constructor
  · intro h i
    have : q.1 * q.2.1 i * q.1⁻¹ = q.2.1 i := congrFun (congrArg Subtype.val h) i
    exact mul_inv_eq_iff_eq_mul.1 this
  · intro h
    refine Subtype.ext (funext fun i => ?_)
    exact mul_inv_eq_iff_eq_mul.2 (h i)

/-- the holonomies along the coordinate circles -/
def hol {d : ℕ} (f : Flat d G) : Fin d → G := fun i => f (Pi.mulSingle i (Multiplicative.ofAdd 1))

theorem hol_comm {d : ℕ} (f : Flat d G) (i j : Fin d) : Commute (hol G f i) (hol G f j) :=
  (Commute.all (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ) _).map f

theorem hol_inj {d : ℕ} : Function.Injective (hol G (d := d)) := by
  intro f f' h
  refine MonoidHom.pi_ext fun i x => ?_
  have e : (f.comp (MonoidHom.mulSingle (fun _ : Fin d => Multiplicative ℤ) i))
      = (f'.comp (MonoidHom.mulSingle (fun _ : Fin d => Multiplicative ℤ) i)) :=
    MonoidHom.ext_mint (congrFun h i)
  exact DFunLike.congr_fun e x

theorem hol_surj {d : ℕ} (t : Fin d → G) (ht : ∀ i j, Commute (t i) (t j)) : ∃ f : Flat d G, hol G f = t := by
  refine ⟨MonoidHom.noncommPiCoprod (fun i => zpowersHom G (t i)) ?_, funext fun i => ?_⟩
  · intro i j _ x y
    exact (ht i j).zpow_zpow _ _
  · unfold hol
    refine (MonoidHom.noncommPiCoprod_mulSingle (N := fun _ : Fin d => Multiplicative ℤ) _ i _).trans ?_
    simp

variable {p n G}

/-- for a `p`-group gauge fields are the same as commuting tuples -/
noncomputable def flatEquiv (hG : IsPGroup p G) (d : ℕ) : Flat d G ≃ PTuple p d G :=
  Equiv.ofBijective (fun f => ⟨hol G f, hol_comm G f, fun i => hG _⟩)
    ⟨fun _ _ h => hol_inj G (congrArg Subtype.val h), fun t => by
      obtain ⟨f, hf⟩ := hol_surj G t.1 t.2.1
      exact ⟨f, Subtype.ext hf⟩⟩

theorem flatEquiv_val (hG : IsPGroup p G) (d : ℕ) (f : Flat d G) : (flatEquiv hG d f).1 = hol G f := rfl

/-- a tuple of length `n + 1` is an element commuting with a tuple of length `n` -/
def consEquiv (hG : IsPGroup p G) : Pairs p n G ≃ PTuple p (n + 1) G where
  toFun q := ⟨Fin.cons q.1.1 q.1.2.1, by
    refine ⟨fun i j => ?_, fun i => hG _⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact Commute.refl _
    · exact q.2 j
    · exact (q.2 i).symm
    · exact q.1.2.2.1 i j⟩
  invFun t := ⟨(t.1 0, ⟨fun i => t.1 i.succ, fun i j => t.2.1 _ _, fun i => t.2.2 _⟩), fun i => t.2.1 _ _⟩
  left_inv q := rfl
  right_inv t := Subtype.ext (funext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> rfl)

theorem partition [Finite G] (hG : IsPGroup p G) : (chi p n G : ℚ) = Z (n + 1) G := by
  have h := burn p n G
  rw [Nat.card_congr ((consEquiv hG).trans (flatEquiv hG (n + 1)).symm)] at h
  have h0 : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [Z, eq_div_iff h0]
  exact_mod_cast h

/-- gauge equivalence of framed gauge fields -/
def flatSetoid (d : ℕ) (G : Type) [Group G] : Setoid (Flat d G) where
  r f f' := ∃ g : G, f' = (MulAut.conj g).toMonoidHom.comp f
  iseqv := by
    refine ⟨fun f => ⟨1, ?_⟩, ?_, ?_⟩
    · ext x; simp
    · rintro f _ ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      ext x; simp [mul_assoc]
    · rintro f _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
      refine ⟨g' * g, ?_⟩
      ext x; simp [mul_assoc]

noncomputable def statesEquiv (d : ℕ) (G : Type) [Group G] :
    (Quotient (flatSetoid d G) → ℂ) ≃ₗ[ℂ] States d G where
  toFun φ := ⟨fun f => φ (Quotient.mk (flatSetoid d G) f), fun g f =>
    congrArg φ (Quotient.sound (s := flatSetoid d G) ((flatSetoid d G).symm ⟨g, rfl⟩))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := Quotient.lift (s := flatSetoid d G) ψ.1 (by
    rintro f _ ⟨g, rfl⟩
    exact (ψ.2 g f).symm)
  left_inv φ := funext fun q => Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl

theorem states [Finite G] (hG : IsPGroup p G) : Module.finrank ℂ (States n G) = chi p n G := by
  haveI : Finite (Flat n G) := Finite.of_equiv _ (flatEquiv hG n).symm
  haveI : Finite (Quotient (flatSetoid n G)) := inferInstance
  haveI := Fintype.ofFinite (Quotient (flatSetoid n G))
  rw [← (statesEquiv n G).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Quotient.congr (flatEquiv hG n) fun f f' => ?_)
  change (∃ g : G, f' = (MulAut.conj g).toMonoidHom.comp f) ↔ ∃ g : G, ∀ i, hol G f' i = g * hol G f i * g⁻¹
  refine exists_congr fun g => ⟨?_, fun h => hol_inj G (funext h)⟩
  rintro rfl i
  rfl

theorem abel [Finite G] (hG : IsPGroup p G) (hc : ∀ a b : G, a * b = b * a) : chi p n G = Nat.card G ^ n := by
  have e : Nat.card (Fin n → G) = Nat.card G ^ n := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
  rw [← e]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun t : Fin n → G => Quotient.mk (conjSetoid p n G) ⟨t, fun i j => hc _ _, fun i => hG _⟩) ⟨?_, ?_⟩)
  · intro s t h
    obtain ⟨g, hg⟩ := Quotient.exact h
    funext i
    have : t i = g * s i * g⁻¹ := hg i
    rw [this, hc g, mul_assoc, mul_inv_cancel, mul_one]
  · intro q
    refine Quotient.inductionOn q fun t => ⟨t.1, rfl⟩

theorem zero : chi p 0 G = 1 := by
  haveI : Subsingleton (PTuple p 0 G) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  haveI : Nonempty (PTuple p 0 G) := ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, Nonempty.map (Quotient.mk _) inferInstance⟩

theorem mem_c {g h : G} : h ∈ Subgroup.centralizer ({g} : Set G) ↔ g * h = h * g := by
  rw [Subgroup.mem_centralizer_iff]
  simp

variable (p n G) in
/-- cutting along a circle with holonomy `g` -/
def glue : (Σ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1}, Pairs p n (Subgroup.centralizer ({g.1} : Set G))) →
    Pairs p (n + 1) G := fun q =>
  ⟨(q.2.1.1.1, ⟨Fin.cons q.1.1 (fun i => (q.2.1.2.1 i).1), by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact Commute.refl _
      · exact mem_c.1 (q.2.1.2.1 j).2
      · exact (mem_c.1 (q.2.1.2.1 i).2).symm
      · exact congrArg Subtype.val (q.2.1.2.2.1 i j).eq
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact q.1.2
      · obtain ⟨k, hk⟩ := q.2.1.2.2.2 i
        exact ⟨k, congrArg Subtype.val hk⟩⟩), fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (mem_c.1 q.2.1.1.2).symm
    · exact congrArg Subtype.val (q.2.2 i).eq⟩

theorem glue_bij : Function.Bijective (glue p n G) := by
  constructor
  · rintro ⟨⟨g, hg⟩, ⟨⟨⟨h, hh⟩, ⟨t, ht⟩⟩, hq⟩⟩ ⟨⟨g', hg'⟩, ⟨⟨⟨h', hh'⟩, ⟨t', ht'⟩⟩, hq'⟩⟩ e
    have e1 := congrArg Subtype.val e
    have eh : h = h' := congrArg Prod.fst e1
    have et : (Fin.cons g (fun i => (t i).1) : Fin (n + 1) → G) = Fin.cons g' (fun i => (t' i).1) :=
      congrArg Subtype.val (congrArg Prod.snd e1)
    have eg : g = g' := congrFun et 0
    subst eg
    subst eh
    have et' : t = t' := funext fun i => Subtype.ext (congrFun et i.succ)
    subst et'
    rfl
  · rintro ⟨⟨h, t⟩, hq⟩
    refine ⟨⟨⟨t.1 0, t.2.2 0⟩, ⟨(⟨h, mem_c.2 (hq 0).eq.symm⟩,
      ⟨fun i => ⟨t.1 i.succ, mem_c.2 (t.2.1 0 i.succ).eq⟩, fun i j => ?_, fun i => ?_⟩), fun i => ?_⟩⟩, ?_⟩
    · exact Subtype.ext (t.2.1 i.succ j.succ).eq
    · obtain ⟨k, hk⟩ := t.2.2 i.succ
      exact ⟨k, Subtype.ext hk⟩
    · exact Subtype.ext (hq i.succ).eq
    · refine Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun i => ?_)))
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem recursion [Finite G] : (chi p (n + 1) G : ℚ) = ∑ᶠ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
      ((Nat.card (Subgroup.centralizer ({g.1} : Set G)) : ℚ) / Nat.card G) *
        chi p n (Subgroup.centralizer ({g.1} : Set G)) := by
  haveI := Fintype.ofFinite {g : G // ∃ k : ℕ, g ^ p ^ k = 1}
  have h0 : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h := burn p (n + 1) G
  rw [← Nat.card_congr (Equiv.ofBijective _ (glue_bij (p := p) (n := n) (G := G))), Nat.card_sigma] at h
  rw [finsum_eq_sum_of_fintype]
  have h' : (chi p (n + 1) G : ℚ) * Nat.card G = ∑ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
      (Nat.card (Pairs p n (Subgroup.centralizer ({g.1} : Set G))) : ℚ) := by exact_mod_cast h
  rw [← mul_left_inj' h0, h', Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← burn]
  push_cast
  field_simp

end

end OMA.P348443

open OMA.P348443 in
theorem OMA.solution : type_of% @OMA.S_mo_348443.main := by
  intro p _ G _ _ n
  exact ⟨fun hG => ⟨partition hG, states hG⟩, recursion, fun hG hc => abel hG hc, zero⟩
