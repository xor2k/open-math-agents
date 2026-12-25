import OMAStatements.S_mo_53852

/-!
Source: https://mathoverflow.net/questions/53852
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Circular billiard caustic. A chord direction v with unit norm hitting
the boundary circle at q is reflected to v - 2 (v.q) q. The impact parameter
q x v is preserved up to sign by reflection, and every point of the line through
q with direction v has norm at least |q x v|. Hence the open disc of radius
below |q x v| is never visited: a concrete orbit-avoided region. Scope: circular
billiard only, not genericity of incompatible regions.
-/

open OMA.S_mo_53852

theorem OMA.solution : type_of% @OMA.S_mo_53852.main := by
  intro qx qy vx vy hq hv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linear_combination hv + 4*(vx*qx + vy*qy)^2*hq
  · congr 1
    ring
  · intro t
    nlinarith [sq_nonneg (qx*vx + qy*vy + t), hv, hq,
      show (qx + t*vx)^2 + (qy + t*vy)^2 - (qx*vy - qy*vx)^2 - (qx*vx + qy*vy + t)^2
        = (t^2 - qx^2 - qy^2)*(vx^2 + vy^2 - 1) by ring]
