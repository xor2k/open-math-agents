import OMAStatements.S_mo_485050
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_485050

namespace OrbitProof

variable {G : GroupData} {H K L : G.Carrier → Prop}

def c (G : GroupData) (g x : G.Carrier) :=
  G.mul (G.inv g) (G.mul x g)

lemma c_one (x : G.Carrier) : c G G.one x = x := by
  have e := G.inv_mul G.one
  rw [G.mul_one] at e
  unfold c
  rw [e, G.one_mul, G.mul_one]

lemma c_mul (g h x : G.Carrier) :
    c G (G.mul g h) x = c G h (c G g x) := by
  have e : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
    have r : G.mul (G.mul g h) (G.mul (G.inv h) (G.inv g)) = G.one := by
      rw [G.mul_assoc, ← G.mul_assoc h, G.mul_inv, G.one_mul, G.mul_inv]
    calc
      _ = G.mul (G.inv (G.mul g h)) G.one := (G.mul_one _).symm
      _ = _ := by rw [← r, ← G.mul_assoc, G.inv_mul, G.one_mul]
  simp only [c, e, G.mul_assoc]

lemma cancel (g x : G.Carrier) : c G g (c G (G.inv g) x) = x := by
  rw [← c_mul, G.inv_mul, c_one]

lemma rev (a : Conjugate G H K) : Conjugate G K H := by
  obtain ⟨g, hg⟩ := a
  change ∀ x, H x ↔ K (c G g x) at hg
  refine ⟨G.inv g, fun x => ?_⟩
  change K x ↔ H (c G (G.inv g) x)
  rw [hg, cancel]

lemma comp (a : Conjugate G H K) (b : Conjugate G K L) : Conjugate G H L := by
  obtain ⟨g, hg⟩ := a
  obtain ⟨h, hh⟩ := b
  refine ⟨G.mul g h, fun x => ?_⟩
  change H x ↔ L (c G (G.mul g h) x)
  rw [c_mul]
  exact (hg x).trans (hh _)

lemma invariant (A : GroupAction G) (E : G.Carrier → Prop) (g : G.Carrier)
    (p : A.Space) : OrbitStratum A E (A.act g p) ↔ OrbitStratum A E p := by
  have a : Conjugate G (Stab A (A.act g p)) (Stab A p) := by
    refine ⟨g, fun x => ?_⟩
    unfold Stab
    constructor
    · intro h
      rw [A.act_mul, A.act_mul, h, ← A.act_mul, G.inv_mul, A.act_one]
    · intro h
      have t := congrArg (A.act g) h
      rw [← A.act_mul, ← G.mul_assoc, G.mul_inv, G.one_mul, A.act_mul] at t
      exact t
  exact ⟨comp (rev a), comp a⟩

lemma rigid (fin : IsFiniteSub G H) (sub : ∀ x, K x → H x) :
    Conjugate G K H ↔ ∀ x, K x ↔ H x := by
  constructor
  · rintro ⟨g, hg⟩
    change ∀ x, K x ↔ H (c G g x) at hg
    obtain ⟨n, f, u, hu, _⟩ := fin
    letI : Finite {x // H x} := Finite.of_injective f (Function.LeftInverse.injective hu)
    have hk (x : {x // H x}) : K (c G (G.inv g) x.val) :=
      (hg _).mpr (by rw [cancel]; exact x.property)
    let t : {x // H x} → {x // H x} := fun x => ⟨_, sub _ (hk x)⟩
    have inj : Function.Injective t := by
      intro x y he
      have he' : c G (G.inv g) x.val = c G (G.inv g) y.val := congrArg Subtype.val he
      apply Subtype.ext
      simpa only [cancel] using congrArg (c G g) he'
    intro x
    refine ⟨sub x, fun hx => ?_⟩
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj ⟨x, hx⟩
    have eq : c G (G.inv g) y.val = x := congrArg Subtype.val hy
    exact eq ▸ hk y
  · intro h
    refine ⟨G.one, fun x => ?_⟩
    change K x ↔ H (c G G.one x)
    rw [c_one]
    exact h x

end OrbitProof

open OrbitProof

theorem OMA.solution : type_of% @OMA.S_mo_485050.main := by
  refine ⟨fun _ => invariant, ?_, ?_, fun _ _ _ => rigid, ?_⟩
  · intro G A E F
    constructor
    · intro a p
      exact ⟨fun b => comp b a, fun b => comp b (rev a)⟩
    · intro a p h
      exact a (comp (rev h.1) h.2)
  · intro G A D fin p
    have dim (q : A.Space) : D.orbitDim q = D.dimG := by
      simpa only [D.finite_stab_dim_zero q (fin q), Nat.add_zero] using D.orbit_stabilizer_dim q
    refine ⟨dim p, D.closed_of_minimal_dim p ?_⟩
    intro q h
    rw [dim q, dim p] at h
    exact Nat.lt_irrefl _ h
  · intro G A E fin p hp S
    have eq (g : G.Carrier) (s : S.Slice) :
        OrbitStratum A E (A.act g (S.embed s)) ↔ FixedLocus S.rep (S.chart s) := by
      rw [invariant]
      have r := rigid (fin p) (S.stab_subset s)
      constructor
      · intro a h hh
        exact (S.chart_stab s h hh).mp ((r.mp (comp a (rev hp)) h).mpr hh)
      · intro a
        apply comp _ hp
        exact r.mpr fun h => ⟨S.stab_subset s h, fun hh => (S.chart_stab s h hh).mpr (a h hh)⟩
    refine ⟨⟨FixedLocus S.rep, ?_, eq⟩, eq⟩
    refine ⟨S.rep.act_zero, ?_, ?_⟩
    · intro u v hu hv h hh
      rw [S.rep.act_add h hh, hu h hh, hv h hh]
    · intro d v hv h hh
      rw [S.rep.act_smul h hh, hv h hh]
