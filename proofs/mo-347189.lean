import OMAStatements.S_mo_347189
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas

open OMA.S_mo_347189

namespace HomologyProof

variable {L M : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]
  {d s : L →ₗ[ℚ] L} {b : L →ₗ[ℚ] L →ₗ[ℚ] L}
  {e t : M →ₗ[ℚ] M} {c : M →ₗ[ℚ] M →ₗ[ℚ] M}

abbrev B (d : L →ₗ[ℚ] L) := (LinearMap.range d).comap (LinearMap.ker d).subtype

def cyc (h : IsDGLA d s b) (x y : LinearMap.ker d) : LinearMap.ker d :=
  ⟨b x y, by
    rw [LinearMap.mem_ker, h.2.2.2, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2]
    simp⟩

noncomputable def pair (h : IsDGLA d s b) :
    LinearMap.ker d →ₗ[ℚ] LinearMap.ker d →ₗ[ℚ] Homology d where
  toFun x := (B d).mkQ.comp
    ({ toFun := cyc h x
       map_add' := fun y z => Subtype.ext (map_add (b x) y.val z.val)
       map_smul' := fun a y => Subtype.ext (map_smul (b x) a y.val) } : LinearMap.ker d →ₗ[ℚ] LinearMap.ker d)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (B d).mkQ (cyc h (x+y) z) = (B d).mkQ (cyc h x z) + (B d).mkQ (cyc h y z)
    rw [← map_add]
    apply congrArg (B d).mkQ
    apply Subtype.ext
    simp [cyc]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    change (B d).mkQ (cyc h (a • x) z) = a • (B d).mkQ (cyc h x z)
    rw [← map_smul]
    apply congrArg (B d).mkQ
    apply Subtype.ext
    simp [cyc]

noncomputable def bracket (h : IsDGLA d s b) :
    Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d := by
  refine (pair h).liftQ₂ (B d) (B d) ?_ ?_
  · rintro x ⟨u, hu⟩
    change d u = x.val at hu
    apply LinearMap.ext
    intro y
    change (Submodule.Quotient.mk (cyc h x y) : Homology d) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨b u y, ?_⟩
    change d (b u y) = b x y
    rw [h.2.2.2, hu, LinearMap.mem_ker.mp y.2, map_zero, add_zero]
  · rintro y ⟨u, hu⟩
    change d u = y.val at hu
    apply LinearMap.ext
    intro x
    change (Submodule.Quotient.mk (cyc h x y) : Homology d) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨b (s x) u, ?_⟩
    change d (b (s x) u) = b x y
    have hx := h.2.2.1 x
    rw [LinearMap.mem_ker.mp x.2, map_zero, eq_comm, neg_eq_zero] at hx
    rw [h.2.2.2, hx, h.2.1, hu]
    simp

lemma criterion (h : IsDGLA d s b) :
    HomologyAbelian d b ↔ ∀ x y, bracket h x y = 0 := by
  constructor
  · intro ha x y
    obtain ⟨u, rfl⟩ := (B d).mkQ_surjective x
    obtain ⟨v, rfl⟩ := (B d).mkQ_surjective y
    change (Submodule.Quotient.mk (cyc h u v) : Homology d) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ha u v u.2 v.2
  · intro ha x y hx hy
    let u : LinearMap.ker d := ⟨x, hx⟩
    let v : LinearMap.ker d := ⟨y, hy⟩
    have H := ha ((B d).mkQ u) ((B d).mkQ v)
    change (Submodule.Quotient.mk (cyc h u v) : Homology d) = 0 at H
    rw [Submodule.Quotient.mk_eq_zero] at H
    exact H

lemma transport (h : IsDGLA d s b) (g : IsDGLA e t c)
    {f : L →ₗ[ℚ] M} (q : IsQuasiIso d b e c f) :
    HomologyAbelian d b ↔ HomologyAbelian e c := by
  obtain ⟨m, hi, hs⟩ := q
  let F := inducedHomology f m.1
  have nat : ∀ x y, F (bracket h x y) = bracket g (F x) (F y) := by
    intro x y
    obtain ⟨u, rfl⟩ := (B d).mkQ_surjective x
    obtain ⟨v, rfl⟩ := (B d).mkQ_surjective y
    let k : LinearMap.ker d → LinearMap.ker e := fun z =>
      ⟨f z, by rw [LinearMap.mem_ker, m.1, LinearMap.mem_ker.mp z.2, map_zero]⟩
    change (B e).mkQ (k (cyc h u v)) = (B e).mkQ (cyc g (k u) (k v))
    exact congrArg (B e).mkQ (Subtype.ext (m.2 u v))
  rw [criterion h, criterion g]
  constructor
  · intro H x y
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, rfl⟩ := hs y
    exact (nat u v).symm.trans (by rw [H, map_zero])
  · intro H x y
    apply hi
    exact (nat x y).trans ((H _ _).trans (map_zero F).symm)

lemma step (h : IsDGLA d s b) (g : IsDGLA e t c) (q : QuasiIsoStep d b e c) :
    HomologyAbelian d b ↔ HomologyAbelian e c := by
  rcases q with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact transport h g hf
  · exact (transport g h hf).symm

lemma invariant (h : IsDGLA d s b) (z : ZigZagAbelian d b) : HomologyAbelian d b := by
  obtain ⟨k, V, A, D, ds, ss, bs, hv, h0, hn, _, hb⟩ := z
  have chain : ∀ i, HomologyAbelian d b ↔ HomologyAbelian (ds i) (bs i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact step h (hv 0) h0
    | succ i ih => exact ih.trans (step (hv _) (hv _) (hn i))
  apply (chain (Fin.last k)).mpr
  rw [hb]
  intro x y _ _
  simp

lemma finish (q : QuasiIsoStep d b (0 : M →ₗ[ℚ] M) 0) : ZigZagAbelian d b := by
  refine ⟨0, fun _ => M, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => 0, fun _ => LinearMap.id, fun _ => 0, ?_, q, fun i => Fin.elim0 i, rfl, rfl⟩
  intro i
  simp [IsDGLA]

lemma zeroCriterion (h : IsDGLA 0 s b) : ZigZagAbelian 0 b ↔ b = 0 := by
  constructor
  · intro z
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨u, hu⟩ := invariant h z x y rfl rfl
    exact hu.symm
  · rintro rfl
    apply finish (M := L)
    left
    refine ⟨LinearMap.id, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
    have H : ∀ x : Homology (0 : L →ₗ[ℚ] L),
        inducedHomology (d₁ := 0) (d₂ := 0) LinearMap.id (fun _ => rfl) x = x := by
      intro x
      obtain ⟨u, rfl⟩ := (B _).mkQ_surjective x
      rfl
    exact ⟨fun {x y} he => (H x).symm.trans (he.trans (H y)), fun x => ⟨x, H x⟩⟩

variable (G : Type) [LieRing G] [LieAlgebra ℚ G]

lemma loops :
    IsDGLA 0 (posLoopParity G) (posLoopBracket G) ∧
    (ZigZagAbelian 0 (posLoopBracket G) ↔ ∀ x y : G, ⁅x, y⁆ = 0) := by
  have inv : (posLoopParity G).comp (posLoopParity G) = LinearMap.id := by
    ext a x
    simp [posLoopParity, smul_smul, ← mul_pow]
  have h : IsDGLA 0 (posLoopParity G) (posLoopBracket G) := by
    refine ⟨fun _ => rfl, fun x => DFunLike.congr_fun inv x, ?_, ?_⟩ <;> simp
  refine ⟨h, (zeroCriterion h).trans ?_⟩
  constructor
  · intro he x y
    have H := DFunLike.congr_fun (DFunLike.congr_fun he (Finsupp.single 0 x))
      (Finsupp.single 0 y)
    simpa [posLoopBracket] using H
  · intro he
    ext a x b y
    simp [posLoopBracket, he]

open LieAlgebra.SpecialLinear

abbrev S := sl (Fin 2) ℚ

lemma nonabelian : ¬ ∀ x y : S, ⁅x, y⁆ = 0 := by
  intro h
  let x : S := single (0 : Fin 2) 1 (by decide) (1 : ℚ)
  let y : S := single (1 : Fin 2) 0 (by decide) (1 : ℚ)
  have H := congrArg (fun z : S => z.val 0 0) (h x y)
  change (⁅x,y⁆ : S).val 0 0 = (0 : ℚ) at H
  rw [sl_bracket] at H
  simp [x, y, val_single] at H

lemma cone :
    IsDGLA (coneDiff G) (coneParity G) (coneBracket G) ∧
    Subsingleton (Homology (coneDiff G)) ∧
    ZigZagAbelian (coneDiff G) (coneBracket G) := by
  have hz : ∀ x : Homology (coneDiff G), x = 0 := by
    intro x
    obtain ⟨⟨⟨a,b⟩, h⟩, rfl⟩ := (B (coneDiff G)).mkQ_surjective x
    have hb : b = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp h)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨(0,a), Prod.ext rfl hb.symm⟩
  have : Subsingleton (Homology (coneDiff G)) :=
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  refine ⟨?_, inferInstance, ?_⟩
  · simp [IsDGLA, coneDiff, coneParity, coneBracket, add_comm]
    intro x y
    rw [← lie_skew x y, neg_add_cancel]
  · apply finish (M := Fin 0 → ℚ)
    left
    refine ⟨0, by simp [IsDGLAMor], ?_⟩
    exact ⟨fun {_ _} _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end HomologyProof

open HomologyProof

theorem OMA.solution : type_of% @OMA.S_mo_347189.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, loops, ?_⟩, cone, ?_, ?_⟩
  · intro L _ _ d s b h
    exact ⟨bracket h, fun _ _ => rfl⟩
  · intro L _ _ d s b h
    exact invariant h
  · intro L _ _ s b h
    exact zeroCriterion h
  · exact fun z => nonabelian ((loops S).2.mp z)
  · intro he
    apply nonabelian
    intro x y
    exact congrArg Prod.fst (DFunLike.congr_fun (DFunLike.congr_fun he (x, 0)) (y, 0))
  · intro G _ _
    constructor
    · intro h x y
      apply (Module.forall_dual_apply_eq_zero_iff ℚ ⁅x, y⁆).mp
      exact fun f => neg_eq_zero.mp (h f x y)
    · intro h f x y
      rw [h, map_zero, neg_zero]
