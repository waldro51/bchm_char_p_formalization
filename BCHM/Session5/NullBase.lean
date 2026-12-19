module

public import BCHM.Session5.DropProjective
public import BCHM.Session5.MovBases
public import BCHM.Session5.SteinBase
public import BCHM.Session5.DimCurve
public import BCHM.Session5.NormalBase
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.Lengths

/-! A single polarization on the normalization of the base. On every
normal model the pullback has degree zero on the vertical curves and
degree at least one on all the other curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] {X U Y V : Variety k} {π : X.S ⟶ U.S}

def absoluteMap (X : Variety k) : X.S ⟶ (point k).S := X.toSpec

theorem absoluteProjective (hx : IsHProjective X.toSpec) :
    ProjectiveOver (absoluteMap X) := ⟨hx,Category.comp_id _⟩

theorem absoluteVertical (C : Curve X) : C.Vertical (absoluteMap X) :=
  fun _ _ => Subsingleton.elim (α := PrimeSpectrum k) _ _

namespace NormalBase
variable (B : NormalBase U)
variable [IsAlgClosed k]

theorem degreeTest (hp : ProjectiveOver π) (hx : IsNormal X.S)
    {f : X.S ⟶ B.V.S} (he : f ≫ B.a.f = π)
    {H : Divisor B.V} {G : Divisor X}
    (hh : AmpleCartier (absoluteMap B.V) H) (hg : Restricts f H G) (C : Curve X) :
    (C.Vertical π ∧ degree C G = 0) ∨ 1 ≤ degree C G := by
  have hk : f ≫ B.V.toSpec = X.toSpec := by
    rw [← B.a.projective.2,← Category.assoc,he,hp.2]
  have e : degree C G = mapDeg C (C.f ≫ f) H :=
    mapDegRestriction hx hx B.normal C C.overK hk hg
  by_cases hv : C.Vertical π
  · exact Or.inl ⟨hv,e.trans (mapDegVertical hx C (f := C.f ≫ f)
      (B.vertical he hv) (realCartier hh.1))⟩
  have hnc : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y := by
    by_contra! hn
    apply hv
    rw [← he]
    exact fun x y => congrArg B.a.f (hn x y)
  let E : Curve B.V := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ f,
    by rw [Category.assoc,hk,C.overK],hnc⟩
  have hpos := amplePositiveDegree B.normal E (ampleOfCartier hh) (absoluteVertical E)
  right
  rw [e]
  change 1 ≤ degree E H
  simpa using Session4.indexDegree B.normal E (realCartier hh.1) (e := 1)
    one_pos (by simpa using hh.1) hpos

end NormalBase
end BCHM.NV
end
