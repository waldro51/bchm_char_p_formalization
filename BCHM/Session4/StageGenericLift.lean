module

public import BCHM.Session4.StageAmpleOpen
public import BCHM.Session4.StageDescend
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session1.BBRestriction
import BCHM.Session1.CurveBounds

import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Chow
open scoped Classical
universe u
namespace BCHM.BPF
open Session3.Open Session1
variable {k : Type u} [Field k] {X Y W U V : Variety k}

theorem pulledDivisorOnOpen (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (j : Y.S ⟶ W.S) [IsOpenImmersion j]
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (he : i = j ≫ a.f)
    {D : Divisor X} {M : Divisor W} (hM : PullsTo a D M) :
    divisor j M = divisor i D := by
  ext Q
  rw [coeff,coeff]
  have hp : a.f (prime j Q).val = (prime i Q).val := by
    change (j ≫ a.f) Q.val = i Q.val
    rw [he]
  obtain ⟨O,n,c,s,hO,_,hD,hcoeff⟩ := hM (prime j Q)
  rw [hcoeff]
  rw [hp] at hO
  rw [hD (prime i Q) hO]
  exact Finset.sum_congr rfl fun r _ => congrArg (fun z : ℤ => c r * (z : ℝ))
    (a.ord_pull hx hw (prime j Q) (prime i Q) hp (s r))

/-- The test on horizontal prime divisors only uses the preimage of an
open subset of the base containing its generic point. -/
theorem genericTrivialOnOpen (b : W.S ⟶ Y.S) (f : X.S ⟶ V.S)
    (i : X.S ⟶ W.S) (j : V.S ⟶ Y.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ b = f ≫ j) (ho : Set.range i = b ⁻¹' Set.range j)
    {D : Divisor W} (h : GenericTrivial f (divisor i D)) :
    GenericTrivial b D := by
  have := dominant i
  have := dominant j
  obtain ⟨n,t,hn,ht,hord⟩ := h
  obtain ⟨s,rfl⟩ := (open_bijective i).2 t
  refine ⟨n,s,hn,fun hs => ht (by rw [hs,map_zero]),fun P hP => ?_⟩
  have hη : genericPoint Y.S ∈ Set.range j :=
    ⟨genericPoint V.S,genericPoint_eq_of_isOpenImmersion j⟩
  have hPi : P.val ∈ Set.range i := by
    rw [ho]
    change b P.val ∈ Set.range j
    rwa [hP]
  obtain ⟨Q,rfl⟩ := prime_of_image i P hPi
  have hQ : f Q.val = genericPoint V.S := j.isOpenEmbedding.injective (by
    rw [genericPoint_eq_of_isOpenImmersion]
    exact (congrArg (fun m : X.S ⟶ Y.S => m Q.val) he).symm.trans hP)
  specialize hord Q hQ
  rwa [coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at hord

def curveOnOpen (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (C : Curve Y) : Curve X :=
  ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ i,
    by rw [Category.assoc,hi,C.overK],by
      obtain ⟨x,y,hxy⟩ := C.nonconstant
      exact ⟨x,y,fun h => hxy (i.isOpenEmbedding.injective h)⟩⟩

theorem degreeOnOpen [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (C : Curve Y) {D : Divisor X} (hd : RCartier D) :
    degree C (divisor i D) = degree (curveOnOpen i hi C) D := by
  let E := curveOnOpen i hi C
  change _ = degree E D
  have hres := restrict_real i hd
  generalize divisor i D = G at hres ⊢
  obtain ⟨n,c,A,L,h,rfl,rfl⟩ := hres
  choose F hF using fun r => Session1.restrictCartier_exists hx E.f (h r).1
  have h₁ : Restricts E.f (∑ r, c r • A r) (∑ r, c r • F r) := ⟨n,c,A,F,hF,rfl,rfl⟩
  have h₂ : Restricts C.f (∑ r, c r • L r) (∑ r, c r • F r) :=
    ⟨n,c,L,F,fun r => Session1.restrictCartierThrough hx (h r) (hF r),rfl,rfl⟩
  exact (Session1.degree_value hy C h₂).trans (Session1.degree_value hx E h₁).symm

end BCHM.BPF
end
