module
public import BCHM.Adjunction
import BCHM.Session2.AdjunctionIndex
import BCHM.Session2.AdjunctionResidue
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session1.SystemsOrders
import BCHM.Session1.Linear
import BCHM.Session3.Frames
import BCHM.Session3.Exterior
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session2.ResolutionStalk

/-! Nonnegativity of the different for an effective boundary.
The estimate only uses the local equations and the residue frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

private theorem normalization_data {P : Prime X} (N : PrimeNormalization P) :
    N.ν ≫ X.toSpec = N.T.toSpec ∧ N.ν (genericPoint N.T.S) = P.val ∧
      Function.Surjective (N.ν.stalkMap (genericPoint N.T.S)) := by
  have hi := N.closed
  refine ⟨by rw [PrimeNormalization.ν, Category.assoc, N.overK, N.n.projective.2], ?_, ?_⟩
  · have hmem : N.ν (genericPoint N.T.S) ∈ P.locus := by
      rw [← N.image]
      exact ⟨_,rfl⟩
    have hP : P.val ∈ Set.range N.i := by rw [N.image]; exact subset_closure rfl
    obtain ⟨x,hx⟩ := hP
    obtain ⟨y,hy⟩ := Resolution.surjective N.n x
    have h : N.ν (genericPoint N.T.S) ⤳ N.ν y :=
      (genericPoint_specializes y).map N.ν.continuous
    have he : N.ν y = P.val := (congrArg N.i hy).trans hx
    exact ((he ▸ h : N.ν (genericPoint N.T.S) ⤳ P.val).antisymm
      (specializes_iff_mem_closure.mpr hmem)).eq
  · rw [PrimeNormalization.ν, Scheme.Hom.stalkMap_comp]
    have := N.n.birational.isIso_stalkMap (genericPoint N.T.S)
      (by rw [genericPoints_eq_singleton]; exact rfl)
    exact (ConcreteCategory.bijective_of_isIso
      (N.n.f.stalkMap (genericPoint N.T.S))).surjective.comp
      (N.i.stalkMap_surjective (N.n.f (genericPoint N.T.S)))

/-- The residue estimate on a normal branch applies to an effective
marking once the residue frame and local restriction are fixed. -/
theorem different_effective [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (P : Prime X) (K B : Divisor X) (hk : IsCanonical K)
    (hB : 0 ≤ B) (hP0 : B P = 0) (hc : QCartier (K + P.divisor + B))
    (N : PrimeNormalization P) :
    ∃ L Θ, IsDifferent N K B L Θ ∧ 0 ≤ Θ := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ho, hP, hf⟩ := normalization_data N
  obtain ⟨_, hd'⟩ := N.T.differentialDimension
  let d := Module.finrank N.T.F (KaehlerDifferential k N.T.F)
  obtain ⟨s, hs⟩ := exists_nonzero_wedge (fun x : N.T.F => x)
    (KaehlerDifferential.span_range_derivation k N.T.F) (N.T.topLine d hd')
  choose a ha using fun i => hf (s i)
  let t (i : Fin d) := algebraMap (X.S.presheaf.stalk (N.ν (genericPoint N.T.S)))
    X.S.functionField (a i)
  have ht (i) : RestrictsFunction N.ν (t i) (s i) := ⟨_,rfl,ha i⟩
  have := primeStalkDVR hx P
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let e := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField b
  have he : ord P e = 1 := Scheme.ord_algebraMap_irreducible hb
  obtain ⟨hX, hw, hmin⟩ := Adjunction.residueFrameOrder N.ν ho hf P hP hx s hd' hs e he t ht
  have hw' : (1 / e : X.F) • Adjunction.wedge X (Fin.cons e t) ≠ 0 :=
    smul_ne_zero (div_ne_zero one_ne_zero (Scheme.algebraMap_functionField_ne_zero hb.ne_zero)) hw
  have hs' : (1 : N.T.F) • Adjunction.wedge N.T s ≠ 0 := by simpa using hs
  obtain ⟨K', hK'⟩ := canonicalFromFrame hx hX _ hw'
  obtain ⟨L, hL⟩ := canonicalFromFrame N.normal hd' _ hs'
  have hlin := canonicalRatio K' K ⟨_,hX,_,hw',hK'⟩ hk
  have hneg : K' P = -1 := by
    obtain ⟨m,hm,hleast⟩ := hK' P
    have he0 := Scheme.algebraMap_functionField_ne_zero hb.ne_zero
    have h_eq := hleast.unique
      (frameLeast_smul P _ (1/e) (div_ne_zero one_ne_zero he0) hmin)
    unfold ord at h_eq he
    rw [Scheme.ord_div _ one_ne_zero he0, Scheme.ord_one, he] at h_eq
    simp only [Pi.zero_apply] at h_eq
    rw [hm,show m = -1 by omega]
    simp
  have hzero : (K'+P.divisor+B) P = 0 := by simp [Prime.divisor,hneg,hP0]
  have hreal : RCartier (K'+P.divisor+B) := by
    obtain ⟨z, hz⟩ := hlin
    have h := Session1.realAdd (Session1.realCartier (Adjunction.principalCartier hz))
      (Bounded.qCartierReal hc)
    rw [← add_assoc, ← add_assoc,sub_add_cancel] at h
    exact h
  obtain ⟨G,hG⟩ := Adjunction.properReal hx hP _ hreal hzero
  have hr : ProperRestriction N.ν (K'+P.divisor+B) (L + (G-L)) := by
    rw [add_sub_cancel]
    exact hG
  have hu : RestrictsFunction N.ν 1 1 := ⟨1,map_one _,map_one (N.ν.stalkMap _).hom⟩
  refine ⟨L,G-L,⟨hP0,K',hlin,⟨d,e,1,1,t,s,he,hu,one_ne_zero,ht,
    ⟨hX,hw',hK'⟩,⟨hd',hs',hL⟩⟩,hr⟩,?_⟩
  have := N.closed
  have := N.finite
  let ν : Comparison.Normalization P N.T :=
    ⟨N.ν,by unfold PrimeNormalization.ν; infer_instance,N.normal,ho,hP,fun f => by
      obtain ⟨z,hz⟩ := hf f
      exact ⟨_,z,rfl,hz⟩⟩
  let D : Comparison.Frame X (d+1) :=
    ⟨hX,(1/e) • Adjunction.wedge X (Fin.cons e t),hw',K',hK'⟩
  let R : Comparison.Frame N.T d :=
    ⟨hd',1 • Adjunction.wedge N.T s,hs',L,hL⟩
  have hres : Comparison.Residue ν D R :=
    ⟨hneg,e,1,t,1,s, Scheme.algebraMap_functionField_ne_zero hb.ne_zero,he,hu,ht,rfl,rfl⟩
  intro Q
  obtain ⟨r,c,A,-,hA,hcoeff⟩ := hr
  exact Adjunction.passedZero p ν hx D R hres Q B (G-L)
    (Adjunction.LocalRestriction.ofReal ν hx Q A c hA hcoeff) hB

end BCHM.Graphs
end
