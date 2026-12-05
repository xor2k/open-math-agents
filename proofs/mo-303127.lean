import OMAStatements.S_mo_303127

namespace OMA.P_mo_303127

open S_mo_303127

universe u

variable {K G V : Type u} [NontriviallyNormedField K] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace K V]

private def toPoints (r : ClassicalRep K G V) : PointsRep K G V where
  act _ _ g v := r.act.comp (g.prodMk v)
  naturality _ _ _ := ContinuousMap.ext fun _ => rfl
  unit_act _ _ v := ContinuousMap.ext fun x => r.unit_act (v x)
  mul_act _ _ g h v := ContinuousMap.ext fun x => r.mul_act (g x) (h x) (v x)
  add_act _ _ g v w := ContinuousMap.ext fun x => r.add_act (g x) (v x) (w x)
  scalar_act _ _ g c v := ContinuousMap.ext fun x => r.scalar_act (g x) (c x) (v x)

private def universalAct (r : PointsRep K G V) : C(G × V, V) :=
  r.act (G × V) ContinuousMap.fst ContinuousMap.snd

-- Pulling back the universal pair of sections recovers the action on any pair.
private theorem act_eq (r : PointsRep K G V) {X : Type u} [TopologicalSpace X]
    (g : C(X, G)) (v : C(X, V)) (x : X) :
    r.act X g v x = universalAct r (g x, v x) := by
  have h := r.naturality (g.prodMk v) ContinuousMap.fst ContinuousMap.snd
  exact (DFunLike.congr_fun h x).symm

-- The laws for constant sections on a point give the laws of the continuous action.
private def toClassical (r : PointsRep K G V) : ClassicalRep K G V where
  act := universalAct r
  unit_act v := by
    have h := r.unit_act PUnit.{u+1} (ContinuousMap.const _ v)
    simpa only [act_eq, ContinuousMap.one_apply, ContinuousMap.const_apply] using
      DFunLike.congr_fun h PUnit.unit
  mul_act g h v := by
    have hmul := r.mul_act PUnit.{u+1} (ContinuousMap.const _ g) (ContinuousMap.const _ h)
      (ContinuousMap.const _ v)
    simpa only [act_eq, ContinuousMap.mul_apply, ContinuousMap.const_apply] using
      DFunLike.congr_fun hmul PUnit.unit
  add_act g v w := by
    have h := r.add_act PUnit.{u+1} (ContinuousMap.const _ g) (ContinuousMap.const _ v)
      (ContinuousMap.const _ w)
    simpa only [act_eq, ContinuousMap.add_apply, ContinuousMap.const_apply] using
      DFunLike.congr_fun h PUnit.unit
  scalar_act g c v := by
    have h := r.scalar_act PUnit.{u+1} (ContinuousMap.const _ g) (ContinuousMap.const _ c)
      (ContinuousMap.const _ v)
    simpa only [act_eq, scale, ContinuousMap.coe_mk, ContinuousMap.const_apply] using
      DFunLike.congr_fun h PUnit.unit

private def repEquiv : ClassicalRep K G V ≃ PointsRep K G V where
  toFun := toPoints
  invFun := toClassical
  left_inv r := by
    cases r
    rfl
  right_inv r := by
    have h : (toPoints (toClassical r)).act = r.act := by
      funext X inst g v
      exact ContinuousMap.ext fun x => (act_eq r g v x).symm
    generalize toPoints (toClassical r) = s at h ⊢
    cases s
    cases r
    simpa only [PointsRep.mk.injEq] using h

end OMA.P_mo_303127

theorem OMA.solution : type_of% @OMA.S_mo_303127.main := by
  intros
  refine ⟨OMA.P_mo_303127.repEquiv, ?_⟩
  intros
  rfl
