module

public import BCHM.Session3.OpenDiscrepancy
public import BCHM.Session3.FlipPositivity
public import BCHM.Types.BasePointFree
public import BCHM.Session4.FibreDimensions
import BCHM.Session1.BBRestriction
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Session3.Open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U V : Variety k}
   {K B L : Divisor X} {π : X.S ⟶ U.S} {ρ : Y.S ⟶ V.S}

theorem onOpenReal (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X} (h : RCartier D) :
    RCartier (divisor i D) := by
  obtain ⟨n,c,A,D',hA,_,he⟩ := restrict_real i h
  exact ⟨n,c,D',fun r => (hA r).2.1,he⟩

/-- A test modification over an open extends across the complement.
Uniqueness of the canonical lift makes all the discrepancy tests use one divisor. -/
theorem onOpenKlt (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    (h : KltPair K B) : KltPair (divisor i K) (divisor i B) := by
  have hk := canonical i hi h.1.2.1
  have hr := onOpenReal i h.1.2.2
  rw [show divisor i (K+B) = divisor i K + divisor i B by ext; rfl] at hr
  refine ⟨⟨hy,hk,hr⟩,fun P => h.2.1 (prime i P),fun T ht a => ?_⟩
  obtain ⟨W,b,j,hw,hj,he⟩ := extend i hi a ht
  obtain ⟨M,hM,hpush,hh⟩ := h.2.2 W hw b
  obtain ⟨N,hn,hu⟩ := canonicalLift a hy ht _ hk
  refine ⟨N,hn.1,hn.2,fun E => ?_⟩
  obtain ⟨d,hd,hlt⟩ := hh (prime j E)
  have hD : LogDiscrepancy b K B (prime j E) (1 + M (prime j E) - d) :=
    ⟨M,hM,hpush,by rwa [sub_sub_cancel]⟩
  obtain ⟨N',hn',hp',hE⟩ := discrepancy a b i j hi he hD
  rw [hu N' ⟨hn',hp'⟩] at hE
  exact ⟨_,hE,by linarith⟩

theorem onOpenNef (hx : IsNormal X.S) (hy : IsNormal Y.S) (hπ : ProjectiveOver π)
    (hρ : ProjectiveOver ρ) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (j : V.S ⟶ U.S) (he : i ≫ π = ρ ≫ j)
    {D : Divisor X} (hd : Nef π D) : Nef ρ (divisor i D) := by
  refine (nefCurveCriterion _ hρ hy _ (onOpenReal i hd.1)).mpr fun C hv => ?_
  let E : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ i,
    by rw [Category.assoc,hi,C.overK],by
      obtain ⟨x,y,hxy⟩ := C.nonconstant
      exact ⟨x,y,fun h => hxy (i.isOpenEmbedding.injective h)⟩⟩
  have hv' : E.Vertical π := by
    intro x y
    change (i ≫ π) (C.f x) = (i ≫ π) (C.f y)
    rw [he]
    exact congrArg j (hv x y)
  have hpos := (nefCurveCriterion _ hπ hx D hd.1).mp hd E hv'
  suffices degree C (divisor i D) = degree E D from this.symm ▸ hpos
  have hres := restrict_real i hd.1
  generalize divisor i D = G at hres ⊢
  obtain ⟨n,c,A,L,h,rfl,rfl⟩ := hres
  choose F hF using fun r => Session1.restrictCartier_exists hx E.f (h r).1
  have h₁ : Restricts E.f (∑ r, c r • A r) (∑ r, c r • F r) := ⟨n,c,A,F,hF,rfl,rfl⟩
  have h₂ : Restricts C.f (∑ r, c r • L r) (∑ r, c r • F r) :=
    ⟨n,c,L,F,fun r => Session1.restrictCartierThrough hx (h r) (hF r),rfl,rfl⟩
  exact (Session1.degree_value hy C h₂).trans (Session1.degree_value hx E h₁).symm

theorem onOpenBig (i : Y.S ⟶ X.S) (j : V.S ⟶ U.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ π = ρ ≫ j) (hr : Set.range i = π ⁻¹' Set.range j)
    {D : Divisor X} (h : Big π D) : Big ρ (divisor i D) := by
  obtain ⟨A,ha,hle⟩ := h
  exact ⟨_,Session3.Open.ample i j he hr ha,fun P => hle (prime i P)⟩

theorem onOpenMargin (hy : IsNormal Y.S) (hπ : ProjectiveOver π) (hρ : ProjectiveOver ρ)
    (i : Y.S ⟶ X.S) (j : V.S ⟶ U.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (he : i ≫ π = ρ ≫ j)
    (hr : Set.range i = π ⁻¹' Set.range j) (h : Margin π K B L) :
    Margin ρ (divisor i K) (divisor i B) (divisor i L) := by
  obtain ⟨hk,⟨n,hn,hl⟩,hf,t,ht,hnf,hb⟩ := h
  have heq : n • divisor i L = divisor i (n • L) := by ext; rfl
  refine ⟨onOpenKlt i hi hy hk,⟨n,hn,by rw [heq];exact cartier i hl⟩,
    onOpenNef hk.1.1 hy hπ hρ i hi j he hf,t,ht,?_⟩
  rw [show t • divisor i L - (divisor i K + divisor i B) = divisor i (t • L - (K+B))
      by ext; rfl]
  exact ⟨onOpenNef hk.1.1 hy hπ hρ i hi j he hnf,onOpenBig i j he hr hb⟩

end BCHM.Session4
end
end
