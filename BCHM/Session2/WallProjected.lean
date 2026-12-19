module

public import BCHM.Session2.WallChartMap
public import BCHM.Session2.WallExclude
public import BCHM.Session5.IncidenceOpen
import BCHM.Session2.WallFixed
import BCHM.Session2.WallPolar
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The affine bundle chart is projective and birational over the
image of the marked prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
variable {k : Type u} [Field k] {X W Y Z S : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}
  {B : View R o Z}

namespace Coordinates
variable (L : Coordinates G T ν)

theorem nonempty : (L.U.U₀ : Set L.U.T.S).Nonempty := by
  let η := genericPoint L.U.T.S
  refine ⟨η,?_⟩
  by_contra h
  have hZ : L.U.Zᵢ.val ⤳ η := specializes_iff_mem_closure.mpr
    (show η ∈ L.U.Zᵢ.locus by rw [L.U.axes.2];exact h)
  have he := (hZ.antisymm (genericPoint_specializes _)).eq
  have hco := L.U.Zᵢ.property
  rw [he] at hco
  have hη : Order.coheight η = 0 := Order.coheight_eq_zero.mpr
    (fun _ _ => genericPoint_specializes _)
  exact zero_ne_one (hη.symm.trans hco)

def chart := NR.openPart L.U.T L.U.U₀ L.nonempty
abbrev j : L.chart.S ⟶ L.U.T.S := L.U.U₀.ι

instance : IsOpenImmersion L.j := inferInstanceAs (IsOpenImmersion L.U.U₀.ι)
instance : IsDominant L.j :=
  ⟨L.j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty L.j)⟩

theorem chartNormal : IsNormal L.chart.S := NR.normalOpenPart _ L.U.normal _

def field : Y.F ≃+* L.chart.F := L.e.trans (functionFieldEquiv_openImmersion L.j)

def Leads (B : View R o Z) (π : L.chart.S ⟶ Z.S) : Prop :=
  ∀ (f : X.F) (s : Y.F), RestrictsFunction ν.ι (p.pull f) s →
    RestrictsFunction π (B.move D f) (L.field s)

theorem overBase (hg : G.Valid) (π : L.chart.S ⟶ Z.S) (hr : L.Leads B π) :
    π ≫ B.π = L.j ≫ L.U.π ≫ G.π := by
  have := D.affine
  apply ext_of_isAffine
  ext a
  apply L.chart.S.germToFunctionField_injective ⊤
  have h := hr _ _ (L.res (reduceOld G hg a))
  rw [View.move,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,B.acts,
    field,RingEquiv.trans_apply,L.coeff] at h
  have h' := restrictUnique (restrictTop L.U.π (G.π.appTop a))
    (L.U.pull (G.G.S.germToFunctionField ⊤ (G.π.appTop a)))
  rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,restrictUnique (restrictTop π (B.π.appTop a)) h,
    ← h',← Boundary.topComp]
  rw [Scheme.Hom.comp_appTop L.U.π,CommRingCat.comp_apply]
  rfl

theorem projectionAt [IsAlgClosed k] (hc : Retained C) (hg : G.Valid)
    (pos : 0 ≤ slope D.ρ (F.v o.castSucc)) (h : AllPowers G) (A : Polar B C) :
    ∃ π : L.chart.S ⟶ Z.S, ProjectiveOver π ∧ π (genericPoint L.chart.S) = B.E.val ∧ L.Leads B π := by
  obtain ⟨π,hπ,hr⟩ := L.toView hc hg A L.j (fun y => y.property)
  have hov := L.overBase hg π (B := B) hr
  have := L.U.T.compact
  have : AlgebraicGeometry.IsNoetherian L.U.T.S := {}
  have : NoetherianSpace L.U.U₀.toScheme := NoetherianSpace.set (L.U.U₀ : Set L.U.T.S)
  have : QuasiCompact L.U.U₀.ι := quasiCompact_of_compactSpace _
  have : AlgebraicGeometry.IsIntegral L.U.U₀.toScheme := L.chart.integral
  have : IsDominant L.U.U₀.ι := inferInstanceAs (IsDominant L.j)
  have : IsSeparated (B.π ≫ W.toSpec) := by rw [B.overBase];exact Z.quasiProjective.isSeparated
  have := IsSeparated.of_comp B.π W.toSpec
  refine ⟨π,⟨?_,?_⟩,hπ,hr⟩
  · apply Boundary.projective (U := L.U.U₀)
      (IsProjectiveMorphism.comp L.U.projective.1 G.projective.1) π hov
    apply L.excludes pos hg h π
    intro f s hf hs
    obtain ⟨a,ha⟩ := function B T hf
    refine ⟨a,?_⟩
    have hu := hr _ _ hs
    rw [← ha] at hu
    exact restrictUnique (restrictTop π a) hu
  rw [← B.overBase,← Category.assoc,hov,Category.assoc,Category.assoc,G.projective.2,
    L.U.projective.2]
  rfl

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
