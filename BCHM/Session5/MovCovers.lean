module

public import BCHM.Session5.MovEffective
public import BCHM.Session5.MovLifts
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import BCHM.Session1.BBRestriction

/-! Degrees after a finite cover and change of rational frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

private theorem fieldHomAt {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.IsFinite f]
    (x : X) (y : Y) (h : f x = y) :
    ∃ e : Y.presheaf.stalk y →+* X.presheaf.stalk x, e.QuasiFinite ∧
      X.fromSpecStalk x ≫ f = Spec.map (CommRingCat.ofHom e) ≫ Y.fromSpecStalk y := by
  subst y
  exact ⟨(f.stalkMap x).hom, f.quasiFiniteAt x, (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm⟩

theorem coverDegree {T R : Variety k} (f : R.S ⟶ T.S) [AlgebraicGeometry.IsFinite f]
    (hf : Function.Surjective f) : ∃ (d : ℕ) (e : T.F →+* R.F), 0 < d ∧
      R.S.fromSpecStalk (genericPoint R.S) ≫ f =
        Spec.map (CommRingCat.ofHom e) ≫ T.S.fromSpecStalk (genericPoint T.S) ∧
      (letI := e.toAlgebra; Module.finrank T.F R.F = d) := by
  have hη : f (genericPoint R.S) = genericPoint T.S := by
    obtain ⟨x,hx⟩ := hf (genericPoint T.S)
    exact ((show f (genericPoint R.S) ⤳ genericPoint T.S from
      hx ▸ (genericPoint_specializes x).map f.continuous).antisymm (genericPoint_specializes _)).eq
  obtain ⟨e,he,h⟩ := fieldHomAt f _ _ hη
  let := e.toAlgebra
  have : Algebra.QuasiFinite T.F R.F := he
  have : Module.Finite T.F R.F := Module.Finite.of_quasiFinite
  exact ⟨_,e,Module.finrank_pos,h,rfl⟩

/-- Degree of a rational frame on the parameter curve. This definition
also covers constant parametrizations. -/
def mapDeg (C : Curve X) (f : C.T.S ⟶ Y.S) (A : Divisor Y) : ℝ :=
  sInf {d | ∃ G : Divisor C.T, Restricts f A G ∧ d = G.sum (fun _ x => x)}

theorem mapDegConst [IsAlgClosed k] (hx : IsNormal X.S)
    (C : Curve X) {f : C.T.S ⟶ Y.S} (hc : ∀ x y, f x = f y)
    {A : Divisor Y} (ha : RCartier A) :
    {d | ∃ G : Divisor C.T, Restricts f A G ∧ d = G.sum (fun _ x => x)} = {0} := by
  ext d
  constructor
  · rintro ⟨G,⟨n,c,L,M,hm,-,e⟩,rfl⟩
    have hz : Restricts C.f 0 G :=
      ⟨n,c,fun _ => 0,M,fun i => constant_restriction f hc (hm i),by simp,e⟩
    exact ((degreeRestriction C 0 realZero hx).2 G hz).symm.trans (degree_zero hx C)
  · rintro (rfl : d = 0)
    exact ⟨0,restrictsConstant hc ha,by simp⟩

theorem mapDegEval [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (C : Curve X) {f : C.T.S ⟶ Y.S} (hf : f ≫ Y.toSpec = C.T.toSpec)
    {A : Divisor Y} {G : Divisor C.T} (h : Restricts f A G) :
    mapDeg C f A = G.sum (fun _ x => x) := by
  have ha : RCartier A := by
    obtain ⟨n,c,L,M,hm,e,-⟩ := h
    exact ⟨n,c,L,fun i => (hm i).1,e⟩
  by_cases he : ∃ x y, f x ≠ f y
  · let B : Curve Y := { C with f := f, overK := hf, nonconstant := he }
    exact (degreeRestriction B A ha hy).2 G h
  push Not at he
  have hz := mapDegConst hx C he ha
  have hg : G.sum (fun _ x => x) ∈ ({0} : Set ℝ) := hz ▸
    (show G.sum (fun _ x => x) ∈ {d | ∃ G : Divisor C.T, Restricts f A G ∧
      d = G.sum (fun _ x => x)} from ⟨G,h,rfl⟩)
  unfold mapDeg
  rw [hz, csInf_singleton]
  exact (Set.mem_singleton_iff.mp hg).symm

theorem mapDegRestriction [IsAlgClosed k] (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hz : IsNormal Z.S) (C : Curve X)
    {g : C.T.S ⟶ W.S} (hg : g ≫ W.toSpec = C.T.toSpec)
    {f : W.S ⟶ Z.S} (hf : f ≫ Z.toSpec = W.toSpec)
    {A : Divisor Z} {H : Divisor W} (h : Restricts f A H) :
    mapDeg C g H = mapDeg C (g ≫ f) A := by
  obtain ⟨n,c,L,M,hm,ha,hh⟩ := h
  choose N hN using fun i => restrictCartier_exists hz (g ≫ f) (hm i).1
  let B := ∑ i, c i • N i
  have hc : Restricts g H B :=
    ⟨n,c,M,N,fun i => restrictCartierThrough hz (hm i) (hN i),hh,rfl⟩
  have hz' : Restricts (g ≫ f) A B := ⟨n,c,L,N,hN,ha,rfl⟩
  exact (mapDegEval hx hw C hg hc).trans
    (mapDegEval hx hz C (by rw [Category.assoc, hf, hg]) hz').symm

theorem mapDegPull [IsAlgClosed k] (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hz : IsNormal Z.S) (C : Curve X)
    {g : C.T.S ⟶ W.S} (hg : g ≫ W.toSpec = C.T.toSpec)
    {a : Modification W Z} {A : Divisor Z} {H : Divisor W} (ha : RCartier A)
    (h : PullsTo a A H) : mapDeg C g H = mapDeg C (g ≫ a.f) A := by
  obtain ⟨n,c,L,hm,e⟩ := ha
  choose N hN using fun i => restrictCartier_exists hz (g ≫ a.f) (hm i)
  have hz' : Restricts (g ≫ a.f) A (∑ i, c i • N i) := ⟨n,c,L,N,hN,e,rfl⟩
  exact (mapDegEval hx hw C hg (pullRestricts hz hw h g hz')).trans
    (mapDegEval hx hz C (by rw [Category.assoc, a.projective.2, hg]) hz').symm

theorem mapDegCover [IsAlgClosed k] (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hz : IsNormal Z.S) (C : Curve X) (B : Curve W)
    {f : B.T.S ⟶ Z.S} (hf : f ≫ Z.toSpec = B.T.toSpec)
    {g : C.T.S ⟶ B.T.S} (hg : g ≫ B.T.toSpec = C.T.toSpec)
    (hs : Function.Surjective g) (d : ℕ) (e : B.T.F →+* C.T.F)
    (he : C.T.S.fromSpecStalk (genericPoint C.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ B.T.S.fromSpecStalk (genericPoint B.T.S))
    (hd : letI := e.toAlgebra; Module.finrank B.T.F C.T.F = d)
    {A : Divisor Z} (ha : RCartier A) :
    mapDeg C (g ≫ f) A = (d : ℝ) * mapDeg B f A := by
  by_cases hn : ∃ x y, f x ≠ f y
  · have hn' : ∃ x y, (g ≫ f) x ≠ (g ≫ f) y := by
      obtain ⟨x,y,hne⟩ := hn
      obtain ⟨x,rfl⟩ := hs x
      obtain ⟨y,rfl⟩ := hs y
      exact ⟨x,y,hne⟩
    let D : Curve Z := { B with f := f, overK := hf, nonconstant := hn }
    let D' : Curve Z := ⟨C.T,C.normal,C.dim,C.proper,g ≫ f,by rw [Category.assoc,hf,hg],hn'⟩
    exact degreeCover hz D D' g rfl d e he hd A ha
  push Not at hn
  have hn' : ∀ x y, (g ≫ f) x = (g ≫ f) y := fun x y => hn _ _
  unfold mapDeg
  rw [mapDegConst hx C hn' ha, mapDegConst hw B hn ha, csInf_singleton, mul_zero]

theorem graphHasDegree [IsAlgClosed k] (hπ : ProjectiveOver π) (G : Polarized π)
    (C : Curve X) (hC : C.Vertical π) (O : X.S.Opens) (hO : C.f (genericPoint C.T.S) ∈ O)
    [IsIso (G.a.f ∣_ O)] : ∃ d, GraphDegree G C d ∧ 0 ≤ d := by
  have := isProper_of_isProjectiveMorphism G.a.f G.a.projective.1
  obtain ⟨l,hl⟩ := liftCurveOverOpen C G.a.f O hO
  have hg : Lifts G.toMapGraph C l := ⟨hl,O,hO,inferInstance⟩
  by_cases hn : ∃ x y, G.b (l x) ≠ G.b (l y)
  · have hk : (l ≫ G.b) ≫ G.Y.toSpec = C.T.toSpec := by
      rw [← G.projective.2, Category.assoc, ← Category.assoc G.b, G.compatible,
        Category.assoc G.a.f, hπ.2, ← Category.assoc, hl, C.overK]
    let B : Curve G.Y := { C with f := l ≫ G.b, overK := hk, nonconstant := hn }
    have h := ampleReal G.ample
    obtain ⟨D,hD⟩ := (degreeRestriction B G.L h G.normalY).1
    refine ⟨degree B G.L, ⟨l,hg,D,hD,((degreeRestriction B G.L h G.normalY).2 D hD).symm⟩,?_⟩
    have hv : B.Vertical G.ρ := by
      intro x y
      change (l ≫ G.b ≫ G.ρ) x = (l ≫ G.b ≫ G.ρ) y
      rw [G.compatible, ← Category.assoc, hl]
      exact hC x y
    suffices hh : 0 ≤ B.cls G.L by simpa [Curve.cls, h] using hh
    by_cases he : B.cls = 0
    · simp [he]
    exact ((ampleConeCriterion G.ρ G.projective G.normalY G.L h).mp
      G.ample _ (curve_mem hv) he).le
  · push Not at hn
    exact ⟨0, graphDegreeOfConstant G C l hg hn, le_rfl⟩

end BCHM.NV
