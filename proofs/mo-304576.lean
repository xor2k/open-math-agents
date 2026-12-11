import OMAStatements.S_mo_304576

namespace OMA.Sol_mo_304576

open CategoryTheory
open OMA.S_mo_304576

private lemma isWeq_id {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) (X : C) :
    F.isWeq (𝟙 X) :=
  F.isWeq_iso (Iso.refl X)

private lemma part1 {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) (A : C) :
    (IsCofibrant F A ↔
      ∀ {E : C} (p : E ⟶ A), isTrivFib F p → ∃ s : A ⟶ E, s ≫ p = 𝟙 A) ∧
    (∀ (bot : C) (init : ∀ X : C, bot ⟶ X),
      (∀ {X : C} (u v : bot ⟶ X), u = v) →
      (IsCofibrant F A ↔ IsCofibration F (init A))) := by
  refine ⟨⟨fun hA E p hp => hA p hp (𝟙 A), ?_⟩, fun bot init huniq => ⟨?_, ?_⟩⟩
  · intro hsec E B p hp f
    rcases F.pullbackAlongFib f p hp.1 with ⟨pb, hpb_fib, hpb_weq⟩
    have hpb_triv : isTrivFib F pb.fst := ⟨hpb_fib, hpb_weq hp.2⟩
    rcases hsec pb.fst hpb_triv with ⟨s, hs⟩
    refine ⟨s ≫ pb.snd, ?_⟩
    rw [Category.assoc, ← pb.comm, ← Category.assoc, hs, Category.id_comp]
  · intro hA E Y p hp u v huv
    rcases hA p hp v with ⟨l, hl⟩
    exact ⟨l, huniq _ _, hl⟩
  · intro hcof E B p hp f
    rcases hcof p hp (init E) f (huniq _ _) with ⟨l, _, hl⟩
    exact ⟨l, hl⟩

private lemma part2 {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) {A B : C} (f : A ⟶ B) :
    ∃ (E : C) (j : A ⟶ E) (q : E ⟶ A) (p : E ⟶ B),
      j ≫ q = 𝟙 A ∧
      isTrivFib F q ∧
      F.isWeq j ∧
      F.isFib p ∧
      j ≫ p = f ∧
      RightHomotopic F (q ≫ f) p := by
  let PB := F.pathObject B
  let AB := F.binProd A B
  have hd₀_weq : F.isWeq PB.d₀ :=
    F.twoOutOfThree_left PB.refl_weq (by rw [PB.refl_d₀]; exact isWeq_id F B)
  rcases F.pullbackAlongFib f PB.d₀ PB.d₀_fib with ⟨pb₀, _, hpb₀_weq⟩
  have hpb₀_fst_weq : F.isWeq pb₀.fst := hpb₀_weq hd₀_weq
  let g : AB.obj ⟶ PB.prodXX.obj := PB.prodXX.lift (AB.fst ≫ f) AB.snd
  rcases F.pullbackAlongFib g (PB.prodXX.lift PB.d₀ PB.d₁) PB.pair_fib with ⟨pb, hpb_fib, _⟩
  let E : C := pb.obj
  let q : E ⟶ A := pb.fst ≫ AB.fst
  let p : E ⟶ B := pb.fst ≫ AB.snd
  have hq_fib : F.isFib q := F.isFib_comp hpb_fib (F.binProd_fst_fib A B)
  have hp_fib : F.isFib p := F.isFib_comp hpb_fib (F.binProd_snd_fib A B)
  have hg₀ : g ≫ PB.prodXX.fst = AB.fst ≫ f :=
    PB.prodXX.lift_fst _ _
  have hg₁ : g ≫ PB.prodXX.snd = AB.snd :=
    PB.prodXX.lift_snd _ _
  have hq_comm : q ≫ f = pb.snd ≫ PB.d₀ := by
    have h := congrArg (· ≫ PB.prodXX.fst) pb.comm
    simpa only [Category.assoc, hg₀, PB.prodXX.lift_fst, q] using h
  have hp_comm : p = pb.snd ≫ PB.d₁ := by
    have h := congrArg (· ≫ PB.prodXX.snd) pb.comm
    simpa only [Category.assoc, hg₁, PB.prodXX.lift_snd, p] using h
  have hφ_cond :
      AB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ g =
        pb₀.snd ≫ PB.prodXX.lift PB.d₀ PB.d₁ := by
    apply PB.prodXX.lift_uniq
    · simp only [Category.assoc, hg₀, PB.prodXX.lift_fst]
      rw [← Category.assoc, AB.lift_fst, pb₀.comm]
    · simp only [Category.assoc, hg₁, AB.lift_snd, PB.prodXX.lift_snd]
  let φ : pb₀.obj ⟶ E := pb.lift (AB.lift pb₀.fst (pb₀.snd ≫ PB.d₁)) pb₀.snd hφ_cond
  let ψ : E ⟶ pb₀.obj := pb₀.lift q pb.snd hq_comm
  have hφ_fst : φ ≫ pb.fst = AB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) :=
    pb.lift_fst _ _ _
  have hφ_snd : φ ≫ pb.snd = pb₀.snd := pb.lift_snd _ _ _
  have hψ_fst : ψ ≫ pb₀.fst = q := pb₀.lift_fst _ _ _
  have hψ_snd : ψ ≫ pb₀.snd = pb.snd := pb₀.lift_snd _ _ _
  have hφq : φ ≫ q = pb₀.fst := by
    change φ ≫ pb.fst ≫ AB.fst = _
    rw [← Category.assoc, hφ_fst, AB.lift_fst]
  have hφψ : φ ≫ ψ = 𝟙 pb₀.obj := by
    apply pb₀.lift_uniq
    · rw [Category.assoc, hψ_fst, hφq, Category.id_comp]
    · rw [Category.assoc, hψ_snd, hφ_snd, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 E := by
    apply pb.lift_uniq
    · apply AB.lift_uniq
      · rw [Category.assoc ψ φ pb.fst, hφ_fst, Category.assoc, AB.lift_fst,
          hψ_fst, Category.id_comp]
      · rw [Category.assoc ψ φ pb.fst, hφ_fst, Category.assoc, AB.lift_snd,
          ← Category.assoc, hψ_snd, Category.id_comp, ← hp_comm]
    · rw [Category.assoc, hφ_snd, hψ_snd, Category.id_comp]
  let e : pb₀.obj ≅ E := ⟨φ, ψ, hφψ, hψφ⟩
  have hq_weq : F.isWeq q :=
    F.twoOutOfThree_left (F.isWeq_iso e) (by
      change F.isWeq (φ ≫ q)
      rw [hφq]
      exact hpb₀_fst_weq)
  have hj_cond : AB.lift (𝟙 A) f ≫ g = (f ≫ PB.refl) ≫ PB.prodXX.lift PB.d₀ PB.d₁ := by
    apply PB.prodXX.lift_uniq
    · simp only [Category.assoc, hg₀, PB.prodXX.lift_fst, PB.refl_d₀, Category.comp_id]
      rw [← Category.assoc, AB.lift_fst, Category.id_comp]
    · simp only [Category.assoc, hg₁, AB.lift_snd, PB.prodXX.lift_snd,
        PB.refl_d₁, Category.comp_id]
  let j : A ⟶ E := pb.lift (AB.lift (𝟙 A) f) (f ≫ PB.refl) hj_cond
  have hj_fst : j ≫ pb.fst = AB.lift (𝟙 A) f := pb.lift_fst _ _ _
  have hjq : j ≫ q = 𝟙 A := by
    change j ≫ pb.fst ≫ AB.fst = _
    rw [← Category.assoc, hj_fst, AB.lift_fst]
  have hjp : j ≫ p = f := by
    change j ≫ pb.fst ≫ AB.snd = _
    rw [← Category.assoc, hj_fst, AB.lift_snd]
  have hj_weq : F.isWeq j :=
    F.twoOutOfThree_right hq_weq (by rw [hjq]; exact isWeq_id F A)
  have hrh : RightHomotopic F (q ≫ f) p :=
    ⟨pb.snd, hq_comm.symm, hp_comm.symm⟩
  exact ⟨E, j, q, p, hjq, ⟨hq_fib, hq_weq⟩, hj_weq, hp_fib, hjp, hrh⟩

private lemma part3 {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) {A X Y : C}
    (hA : IsCofibrant F A) (w : X ⟶ Y) (hw : F.isWeq w) (g : A ⟶ Y) :
    ∃ f : A ⟶ X, RightHomotopic F (f ≫ w) g := by
  rcases part2 F w with ⟨E, j, q, p, _, _, hj_weq, hp_fib, hjp, hrh⟩
  have hp_weq : F.isWeq p := F.twoOutOfThree_left hj_weq (by rw [hjp]; exact hw)
  rcases hA p ⟨hp_fib, hp_weq⟩ g with ⟨h, hh⟩
  rcases hrh with ⟨H, hH₀, hH₁⟩
  refine ⟨h ≫ q, h ≫ H, ?_, ?_⟩
  · rw [Category.assoc, hH₀, Category.assoc]
  · rw [Category.assoc, hH₁, hh]

private lemma part4 {C : Type*} [Category C] (cyl : CylinderFunctor C) {A X : C} (i : A ⟶ X) :
    IsWeakPushout (cyl.e₀.app A) i (cyl.I.map i) (cyl.e₀.app X) ↔ HasHEP cyl i := by
  constructor
  · intro ⟨_, hwp⟩ Y f H hcomm
    exact hwp H f hcomm
  · intro hhep
    refine ⟨(cyl.e₀.naturality i).symm, fun u v hcomm => hhep v u hcomm⟩

end OMA.Sol_mo_304576

theorem OMA.solution : type_of% @OMA.S_mo_304576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C inst F A
    exact OMA.Sol_mo_304576.part1 F A
  · intro C inst F A B f
    exact OMA.Sol_mo_304576.part2 F f
  · intro C inst F A X Y hA w hw g
    exact OMA.Sol_mo_304576.part3 F hA w hw g
  · intro C inst cyl A X i
    exact OMA.Sol_mo_304576.part4 cyl i
