module
public import BCHM.Types.Comparison
import BCHM.Session1.Restriction
import BCHM.Session2.Residues
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Field and divisor data prior to constructing the map to the
normalized graph. In particular, a chart calculation on a frame does
not require a prior extension of that rational map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

structure Frame (B : Pencil J) (G : Cut C) where
  R : Bundle (Pencil.twist G J)
  H : Divisor R.T
  pol : Restriction R.π G.H H
  z : G.G.F
  resz : G.reduces J.z z
  relation : Principal (J.g • Pencil.twist G J) z
  U : Variety k
  ν : Normalization B.E U
  field : U.F ≃+* R.T.F
  primitive : ∃ t : U.F, RestrictsFunction ν.ι (B.r.pull (C.u ^ J.a / C.t ^ J.b)) t ∧
    field t = R.ζ
  coefficients : ∀ a b, G.reduces a b →
    ∃ t : U.F, RestrictsFunction ν.ι (B.r.pull a) t ∧ field t = R.ι b

def frame (T : PencilModel B G) : Frame B G :=
  ⟨T.R,T.H,T.pol,T.z,T.resz,T.relation,T.U,T.ν,T.field,T.primitive,T.coefficients⟩

theorem restrictDominant {M : Divisor X} (π : Y.S ⟶ X.S) (ι : X.F →+* Y.F)
    (pull : ∀ f, RestrictsFunction π f (ι f)) (hx : IsNormal X.S) (hm : QCartier M) :
    ∃ H : Divisor Y, Restriction π M H := by
  obtain ⟨d,hd,hc⟩ := hm
  obtain ⟨A,_,hA,t,s,⟨_,_,ht,_⟩,hs,hl⟩ := Session1.restrictCartier_exists hx π hc
  have hu0 := (map_ne_zero ι).mpr ht
  obtain ⟨F,hF,_⟩ := principalExists (ι t/s) (div_ne_zero hu0 hs)
  have hC := cartierAdd hA (show Cartier F from
    fun _ => ⟨⊤,_,trivial,hF.1,fun P _ => hF.2 P⟩)
  let H := (d:ℝ)⁻¹ • (A+F)
  have he : d • H = A+F := by
    unfold H
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hd).ne',one_smul]
  refine ⟨H,d,hd,hc,he.symm ▸ hC,fun P => ?_⟩
  obtain ⟨a,b,ha,hb,hb0,hb'⟩ := hl P
  refine ⟨a,b * ι t,ha,by simpa only [div_mul_cancel₀ _ ht] using restrictMul hb (pull t),
    mul_ne_zero hb0 hu0,?_⟩
  rw [← smul_eq_mul,← Finsupp.smul_apply,Nat.cast_smul_eq_nsmul,he,Finsupp.add_apply,
    hb',hF.2,ord,ord,ord,Scheme.ord_mul hs hb0,Scheme.ord_div _ hu0 hs,Scheme.ord_mul hb0 hu0]
  push_cast
  ring

theorem restrictBundle {N M : Divisor X} (R : Bundle N) (hx : IsNormal X.S) (hm : QCartier M) :
    ∃ H : Divisor R.T, Restriction R.π M H := by
  exact restrictDominant R.π R.ι R.pull hx hm

end BCHM.Comparison.PencilExpansion
end
