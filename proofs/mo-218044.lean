import OMAStatements.S_mo_218044
open Set Bundle OMA.S_mo_218044
namespace MoHelper

variable {X Y Z F G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace F] [TopologicalSpace G]

lemma reads {p : Z → X} (e : Trivialization F p) : ReadsSections e := by
  let d := e.toOpenPartialHomeomorph
  constructor
  · intro s hs
    have hm : MapsTo s e.baseSet e.source := fun x hx =>
      e.mem_source.mpr ((hs x hx).symm ▸ hx : p (s x) ∈ e.baseSet)
    constructor
    · intro h
      exact (d.continuousOn.comp h hm).snd
    · intro h
      have hc : ContinuousOn (fun x => (x, (e (s x)).2)) e.baseSet :=
        continuousOn_id.prodMk h
      apply (d.continuousOn_symm.comp hc (fun x hx => e.mem_target.mpr hx)).congr
      intro x hx
      change s x = d.symm (x, (e (s x)).2)
      have he : e (s x) = (x, (e (s x)).2) := Prod.ext ((e.coe_fst (hm hx)).trans (hs x hx)) rfl
      rw [← he]
      exact (d.left_inv (hm hx)).symm
  · intro f
    refine ⟨fun x => d.symm (x, f x), ?_, ?_⟩
    · intro x hx
      have ht : (x, f x) ∈ e.target := e.mem_target.mpr hx
      exact ⟨e.proj_symm_apply ht, d.right_inv ht⟩
    · intro t ht x hx
      change t x = d.symm (x, f x)
      rw [← (ht x hx).2]
      apply (d.left_inv _).symm
      exact e.mem_source.mpr (by rw [(ht x hx).1]; exact hx)

lemma splitChart {p : Z → X} {q : Y → X} (e : Trivialization (F × G) p)
    (t : Trivialization F q) (a : Z → Y) (hb : e.baseSet = t.baseSet)
    (hs : ∀ z, z ∈ e.source ↔ a z ∈ t.source)
    (h : ∀ z ∈ e.source, t (a z) = ((e z).1, (e z).2.1)) :
    ∃ c : Trivialization G a, c.baseSet = t.source ∧
      ∀ z, c z = (a z, (e z).2.2) := by
  let d := e.toOpenPartialHomeomorph
  let u := t.toOpenPartialHomeomorph
  let f : Z → Y × G := fun z => (a z, (e z).2.2)
  let g : Y × G → X × F × G := fun y => ((t y.1).1, (t y.1).2, y.2)
  have hg : MapsTo g (t.source ×ˢ univ) e.target := by
    intro y hy
    apply e.mem_target.mpr
    rw [hb]
    exact t.mem_target.mp (u.map_source hy.1)
  have hi : ∀ y ∈ t.source ×ˢ (univ : Set G), f (d.symm (g y)) = y := by
    intro y hy
    have hz : d.symm (g y) ∈ e.source := d.map_target (hg hy)
    have he : e (d.symm (g y)) = g y := d.right_inv (hg hy)
    apply Prod.ext
    · apply u.injOn ((hs _).mp hz) hy.1
      change t (a _) = t y.1
      rw [h _ hz, he]
    · exact congrArg (fun w : X × F × G => w.2.2) he
  refine ⟨{
    toFun := f
    invFun := fun y => d.symm (g y)
    source := e.source
    target := t.source ×ˢ univ
    map_source' := fun z hz => ⟨(hs z).mp hz, mem_univ _⟩
    map_target' := fun y hy => d.map_target (hg hy)
    left_inv' := ?_
    right_inv' := hi
    open_source := d.open_source
    open_target := u.open_source.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := t.source
    open_baseSet := u.open_source
    source_eq := Set.ext hs
    target_eq := rfl
    proj_toFun := fun _ _ => rfl
  }, rfl, fun _ => rfl⟩
  · intro z hz
    change d.symm ((t (a z)).1, (t (a z)).2, (e z).2.2) = z
    rw [h z hz]
    exact d.left_inv hz
  · apply ContinuousOn.prodMk _ d.continuousOn.snd.snd
    have hc := d.continuousOn.fst.prodMk d.continuousOn.snd.fst
    apply (u.continuousOn_symm.comp hc ?_).congr
    · intro z hz
      change a z = u.symm ((e z).1, (e z).2.1)
      rw [← h z hz]
      exact (u.left_inv ((hs z).mp hz)).symm
    · intro z hz
      change ((e z).1, (e z).2.1) ∈ t.target
      rw [← h z hz]
      exact u.map_source ((hs z).mp hz)
  · have hc : ContinuousOn (fun y : Y × G => t y.1) (t.source ×ˢ univ) :=
      u.continuousOn.comp continuous_fst.continuousOn (fun _ hy => hy.1)
    exact d.continuousOn_symm.comp (hc.fst.prodMk (hc.snd.prodMk continuous_snd.continuousOn)) hg

end MoHelper

open MoHelper

theorem OMA.solution : type_of% @OMA.S_mo_218044.main := by
  intro M V ι instM instV instR T E B hb hi halt hchange
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨reads _, ?_⟩
    have H : ∀ p : E.TotalSpace, p.1 ∈ T.baseSet i →
        (T.localTriv i (anchor T E p)).2 = (E.localTriv i p).2.1 := by
      intro p hp
      change T.coordChange (T.indexAt p.1) i p.1 (p.2 : V × Cov V).1 =
        (E.coordChange (E.indexAt p.1) i p.1 p.2).1
      rw [hi]
      exact (hchange _ _ _ ⟨T.mem_baseSet_at _, hp⟩ p.2).1.symm
    have hbase : (E.localTriv i).baseSet = (T.localTriv i).baseSet :=
      congrFun hb i
    have hs : ∀ p, p ∈ (E.localTriv i).source ↔ anchor T E p ∈ (T.localTriv i).source := by
      intro p
      rw [Trivialization.mem_source, Trivialization.mem_source, hbase]
      rfl
    obtain ⟨c, hc, hf⟩ := splitChart (E.localTriv i) (T.localTriv i) (anchor T E)
      hbase hs (fun p hp => Prod.ext rfl (H p ((T.localTriv i).mem_source.mp ((hs p).mp hp))))
    exact ⟨c, hc.trans (T.localTriv i).source_eq, reads c, fun p hp => ⟨H p hp, hf p⟩⟩
  · intro i j p hp
    have he : p.1 ∈ E.baseSet i ∩ E.baseSet j := by rw [hb]; exact hp
    have hc : E.coordChange i j p.1 (E.localTriv i p).2 = (E.localTriv j p).2 :=
      E.coordChange_comp (E.indexAt p.1) i j p.1 ⟨⟨E.mem_baseSet_at _, he.1⟩, he.2⟩ p.2
    have h := hchange i j p.1 hp (E.localTriv i p).2
    rw [hc] at h
    refine ⟨h.2, ?_⟩
    rw [h.1, h.2, halt i j p.1 hp, add_zero]
  · rintro s _ hs ⟨x⟩
    constructor
    intro v w
    have hv := hs (⟨x, v⟩ : T.TotalSpace)
    have hw := hs (⟨x, w⟩ : T.TotalSpace)
    have he : (⟨x, v⟩ : T.TotalSpace) = ⟨x, w⟩ := hv.symm.trans hw
    exact congrArg (fun p : T.TotalSpace => (p.2 : V)) he
