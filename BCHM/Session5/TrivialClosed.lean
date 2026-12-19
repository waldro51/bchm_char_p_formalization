module

public import BCHM.Session5.MovCovers
public import BCHM.Session5.MovClosed
public import BCHM.Session5.MovStrict
public import BCHM.Session5.DimCurve
public import BCHM.Types.NefReduction
import BCHM.Session1.Restriction

/-! Numerical triviality passes from a projective parametrization of a
closed set to every curve in that set, and to every normal model of it. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV Session1
variable {k : Type u} [Field k] {X T W Y U : Variety k} {π : X.S ⟶ U.S}

theorem coverInImage [IsAlgClosed k] {f : W.S ⟶ X.S} (hp : ProjectiveOver f)
    (C : Curve X) (hc : Set.range C.f ⊆ Set.range f) :
    ∃ (A : Curve W) (g : A.T.S ⟶ C.T.S), AlgebraicGeometry.IsFinite g ∧
      Function.Surjective g ∧ g ≫ C.f = A.f ≫ f := by
  obtain ⟨V,j,q,hj,hij,he,hs⟩ := NV.closedImage hp
  have hh : Set.range C.f ⊆ Set.range j := by
    rw [← he] at hc
    exact hc.trans (by rintro _ ⟨x,rfl⟩; exact ⟨q x,rfl⟩)
  obtain ⟨u,hu⟩ := closedFactor j hh
  have hk : u ≫ V.toSpec = C.T.toSpec := by rw [← hj.2,← Category.assoc,hu,C.overK]
  have hn : ∃ x y, u x ≠ u y := by
    obtain ⟨x,y,h⟩ := C.nonconstant
    rw [← hu] at h
    exact ⟨x,y,fun e => h (congrArg j e)⟩
  let B : Curve V := ⟨C.T,C.normal,C.dim,C.proper,u,hk,hn⟩
  have hv : B.Vertical (U := Dimension.CurveTheory.point k) V.toSpec := by
    intro x y
    exact Subsingleton.elim (α := PrimeSpectrum k) _ _
  obtain ⟨A,g,hg,hs',he',_⟩ := Foundations.liftCurve (U := Dimension.CurveTheory.point k) V.toSpec q
    (projectiveOnImage hj he hp) hs B hv
  change g ≫ u = A.f ≫ q at he'
  exact ⟨A,g,hg,hs',by rw [← hu,← Category.assoc,he',Category.assoc,he]⟩

theorem trivialOnImage [IsAlgClosed k] (hn : IsNormal X.S) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) {f : W.S ⟶ X.S} (hf : f ≫ X.toSpec = W.toSpec)
    {L : Divisor X} {N : Divisor W} (hL : RCartier L) (hr : Restricts f L N)
    (ht : AbsTrivial N) (C : Curve X) (hc : Set.range C.f ⊆ Set.range f) :
    degree C L = 0 := by
  have := X.quasiProjective.isSeparated
  have hproj : ProjectiveOver f :=
    ⟨IsProjectiveMorphism.of_comp f X.toSpec (by rw [hf]; exact hp),hf⟩
  obtain ⟨A,g,hg,hs,he⟩ := coverInImage hproj C hc
  obtain ⟨d,e,hd,he',hdeg⟩ := coverDegree g hs
  have hk : g ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK,← Category.assoc,he,Category.assoc,hf,A.overK]
  have h0 : mapDeg A (A.f ≫ f) L = 0 :=
    (mapDegRestriction hw hw hn A A.overK hf hr).symm.trans (ht.2 A)
  rw [← he,mapDegCover hw hn hn A C C.overK hk hs d e he' hdeg hL] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

theorem normalizedFibreOfIrreducible (f : W.S ⟶ Y.S) (hf : ProjectiveOver f)
    (y : Y.S) (hy : IsClosed ({y} : Set Y.S)) (hi : IsIrreducible (f ⁻¹' {y})) :
    Nonempty (NormalizedFibre f y) := by
  obtain ⟨x,hx⟩ := QuasiSober.sober hi (hy.preimage f.continuous)
  obtain ⟨R,i,hp,hc,he⟩ := pointClosure x
  have hr : Set.range i = f ⁻¹' {y} := he.trans hx.def
  have hu : ProjectiveOver (i ≫ f) := ⟨IsProjectiveMorphism.comp hp.1 hf.1,
    by rw [Category.assoc,hf.2,hp.2]⟩
  have ht := projectiveOverPoint _ hu y hy (fun x => hr.le (Set.mem_range_self x))
  obtain ⟨T,a,ha,hfin⟩ := Resolution.normalization R
  have ht' : IsHProjective T.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 ht
  exact ⟨R,i,hc,hr,hp.2,T,ha,ht',a,hfin⟩

theorem normalizedFibreRange {f : W.S ⟶ Y.S} {y : Y.S} (F : NormalizedFibre f y) :
    Set.range (F.a.f ≫ F.i) = f ⁻¹' {y} := by
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
    (Resolution.surjective F.a),Set.image_univ,F.image]

end BCHM.NR
end
