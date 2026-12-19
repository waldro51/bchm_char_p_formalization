module

public import BCHM.Session4.Mobile
import BCHM.Session1.BaseEquations
import BCHM.Session1.ProjectiveAmple
public import BCHM.Session3.GStepsPolytope
import BCHM.Session4.DirMarked
import BCHM.Session4.FibreDimensions
import BCHM.Session4.DirRestart
import BCHM.Session4.ExStepGeometry
import BCHM.Session4.ExKltComparison
import BCHM.Session4.DirRestricts
import BCHM.Session4.DirWall
import BCHM.Session5.Twists
import BCHM.Session5.MovMulti
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import BCHM.Session4.DirMovable
import BCHM.Session4.ExGraph
import BCHM.Session4.ExDimension
import BCHM.Session4.TrivialTransform
import BCHM.Session1.BoundedAmple
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Abel
public import BCHM.Bridge
import BCHM.Session3.GStepsFiniteMarkings
import BCHM.Session5.Box
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Hull

/-!
# Geography near a semiample centre on a cut

This is the argument of Session4.DirCentre with the short-curve estimate
passed from the program in the dimension of the cut. In particular
the estimate on a small modification of the cut uses the same dimension.
Importing the general geography theorem here would import the termination
theorem whose proof still needs the horizontal cut argument.
-/

/-! A local moving section is effective over the generic image. The
remaining poles are cleared by twists numerically trivial over the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.LocalGeo
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {D : Divisor X}

private theorem mobile_coord (hx : IsNormal X.S) (b : CartierCoordinates π)
    (h : IsMobile π D) : ∃ E : Divisor X, 0 ≤ E ∧ b.coord E = b.coord D := by
  by_cases hp : Nonempty (Prime X)
  swap
  · exact ⟨D,fun P => (hp ⟨P⟩).elim,rfl⟩
  obtain ⟨P⟩ := hp
  obtain ⟨_,m,hm,_,h⟩ := h
  obtain ⟨V,hv,s,hs,hn,_⟩ := h P
  have hη : π (genericPoint X.S) ∈ V.val :=
    ((genericPoint_specializes P.val).map π.continuous).mem_open V.val.isOpen hv
  obtain ⟨F,hF,_⟩ := principalExists s hn
  obtain ⟨G,hG,hpos⟩ := dominate_vertical hx π (m • D + F) (by
    intro Q hneg e
    have hQ : π Q.val ∈ V.val := by rwa [e]
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hF.2,add_comm] at hneg
    exact hneg.not_ge ((unroundedSectionTest _ _ _ _ hn).mp hs Q hQ))
  have hz : TrivialOnCurves π (F+G) := (TrivialOnCurves.of_principal hF).add hG
  have hnum : NumEq π (F+G) 0 := by
    rw [NumEq,sub_zero]
    exact ⟨realCartier hz.1,hz.degree_eq_zero hx⟩
  have he := (b.detects _ _ (realCartier hz.1) realZero).mp hnum
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨(m : ℝ)⁻¹ • (m • D + F + G),smul_nonneg (inv_pos.mpr hm').le hpos,?_⟩
  rw [add_assoc,map_smul,map_add,he,map_zero,add_zero,map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne']

theorem movable_pseudo (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    (h : Movable π D) : PseudoEffective π D := by
  obtain ⟨b⟩ := numericalLattice π hπ hx
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hπ
  have hcont : Continuous (fun r : ℝ => b.coord (D + r • H)) := by
    simp only [map_add,map_smul]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hm : (0 : ℝ) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  have hs : Set.MapsTo (fun r : ℝ => b.coord (D + r • H)) (Set.Ioi 0)
      (b.coord '' {E | RCartier E ∧ 0 ≤ E}) := by
    intro r hr
    obtain ⟨n,c,F,hF,hnum⟩ := h.2 _ (ampleScale (ampleOfCartier hH) hr)
    choose E hE he using fun i => mobile_coord hx b (hF i).2
    refine ⟨∑ i, c i • E i,⟨realCartierOfFactorial hf _,
      Finset.sum_nonneg fun i _ => smul_nonneg (hF i).1 (hE i)⟩,?_⟩
    change _ = b.coord (D + r • H)
    rw [(b.detects _ _ (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)).mp hnum]
    simp only [map_sum,map_smul,he]
  apply (effectiveClosure π hπ hx b D h.1).mpr
  simpa only [zero_smul,add_zero] using hs.closure hcont hm

end BCHM.Graphs.LocalGeo
end

/-! A semiample centre on the chosen model. The finite covers of radial
endpoint polytopes are taken over the contraction of the centre. Their
small models work over the original base on a uniformly short segment. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.LocalGeo
open Session1 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z : Variety k}
  {π : X.S ⟶ U.S} {f : X.S ⟶ Z.S} {q : Z.S ⟶ U.S}
  {D A : Divisor X} {H : Divisor Z}

private theorem big_relative (hπ : ProjectiveOver π) (hf : ProjectiveOver f)
    (he : f ≫ q = π) (hx : IsNormal X.S) (hb : Big π D) : Big f D := by
  obtain ⟨G,hG,hGD⟩ := hb
  refine ⟨G,(ampleConeCriterion f hf hx G (ampleReal hG)).mpr ?_,hGD⟩
  intro α hα hn
  apply (ampleConeCriterion π hπ hx G (ampleReal hG)).mp hG α _ hn
  refine closure_mono ?_ hα
  rintro β ⟨n,C,r,hC,hβ⟩
  refine ⟨n,C,r,fun i => ⟨?_,(hC i).2⟩,hβ⟩
  rw [← he]
  exact fun x y => congrArg q ((hC i).1 x y)

private theorem central_degree (hπ : ProjectiveOver π) (hf : ProjectiveOver f)
    (he : f ≫ q = π) (hx : IsNormal X.S) (hz : IsNormal Z.S)
    (hA : Restricts f H A) (hlin : RelLinEq π D A)
    {c : ℝ} (hc : 0 < c) (hH : Ample q H)
    (hgap : ∀ R : Curve Z, R.Vertical q → c ≤ degree R H) :
    Nef π D ∧ NumEq f D 0 ∧
      ∀ C : Curve X, C.Vertical π → ¬ C.Vertical f → c ≤ degree C D := by
  have hd := numericalOfLinear π hπ hx D A hlin
  have ha : RCartier A := by
    obtain ⟨n,b,P,Q,h,_,rfl⟩ := hA
    exact ⟨n,b,Q,fun i => (h i).2.1,rfl⟩
  have hD : RCartier D := by
    simpa using realAdd hd.1 ha
  have hdegree (C : Curve X) (hv : C.Vertical π) : degree C D = degree C A :=
    degree_eq hx hD ha hd hv
  have htriv (C : Curve X) (hv : C.Vertical f) : degree C D = 0 := by
    rw [hdegree C (by rw [← he]; exact fun x y => congrArg q (hv x y))]
    exact Directed.contract_degree f hf hx hz hA C hv
  have hbound (C : Curve X) (hv : C.Vertical π) (hne : ¬ C.Vertical f) : c ≤ degree C D := by
    have hn : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y := by
      by_contra! h
      exact hne h
    let R : Curve Z := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ f,
      by rw [Category.assoc,hf.2,C.overK],hn⟩
    obtain ⟨G,hG⟩ := (degreeRestriction C A ha hx).1
    have hR : Restricts R.f H G := compose_restrictions hz hx hA hG
    rw [hdegree C hv,(degreeRestriction C A ha hx).2 _ hG,
      ← (degreeRestriction R H (ampleReal hH) hz).2 _ hR]
    apply hgap
    rw [← he] at hv
    exact hv
  refine ⟨(nefCurveCriterion _ hπ hx D hD).mpr (fun C hv => ?_),?_,hbound⟩
  · by_cases h : C.Vertical f
    · exact (htriv C h).ge
    exact hc.le.trans (hbound C hv h)
  · rw [NumEq,sub_zero]
    exact ⟨hD,htriv⟩

private def enlarge (hq : ProjectiveOver q) (he : f ≫ q = π)
    (φ : BirationalContraction f) : BirationalContraction π where
  Y := φ.Y
  normal := φ.normal
  ρ := φ.ρ ≫ q
  projective := ⟨IsProjectiveMorphism.comp φ.projective.1 hq.1,
    by rw [Category.assoc,hq.2,φ.projective.2]⟩
  W := φ.W
  normalW := φ.normalW
  a := φ.a
  b := φ.b
  overBase := by rw [← he,← Category.assoc,φ.overBase,Category.assoc]
  noExtraction := φ.noExtraction

private theorem central_transform (hq : ProjectiveOver q) (he : f ≫ q = π)
    (hx : IsNormal X.S) (hz : IsNormal Z.S)
    (hA : Restricts f H A) (hlin : RelLinEq π D A) (φ : BirationalContraction f) :
    ∃ L G : Divisor φ.Y, TransformsTo φ D L ∧ Restricts φ.ρ H G ∧ RelLinEq (φ.ρ ≫ q) L G := by
  have ha : RCartier A := by
    obtain ⟨n,b,P,Q,h,_,rfl⟩ := hA
    exact ⟨n,b,Q,fun i => (h i).2.1,rfl⟩
  obtain ⟨M,hM,_,hpush⟩ := pullbackExists hx φ.normalW φ.a A ha
  have h := compose_restrictions hz hx hA (restrictsOfPull φ.a hx φ.normalW ha hM)
  rw [φ.overBase] at h
  obtain ⟨G,hG,hG'⟩ := descend_restriction hz φ.b h
  have hg : RCartier G := by
    obtain ⟨n,b,P,Q,h,_,rfl⟩ := hG
    exact ⟨n,b,Q,fun i => (h i).2.1,rfl⟩
  have ht : TransformsTo φ A G := by
    intro E P Q hP hQ
    exact (pullPush φ.b φ.normal φ.normalW hg hG' Q E hQ).symm.trans (hpush P E hP)
  obtain ⟨L,hL,_⟩ := transformUnique hx φ D
  exact ⟨L,G,hL,hG,(Session5.transportRelation hx (enlarge hq he φ) hlin hL ht).1⟩

theorem klt_nef_transform (hf : ProjectiveOver f) (hfac : QFactorial X)
    (φ : BirationalContraction f) (hs : SmallFactorial φ) (K B : Divisor X)
    (hk : KltPair K B) {E : Divisor φ.Y} (ht : TransformsTo φ (K+B) E) (hn : Nef φ.ρ E) :
    ∃ L G, KltPair L G ∧ TransformsTo φ K L ∧ TransformsTo φ B G ∧ L+G = E := by
  have hx := hk.1.1
  obtain ⟨R,⟨hR,hK⟩,_⟩ := canonicalLift φ.a hx φ.normalW K hk.1.2.1
  obtain ⟨L,hL,hP⟩ := Scaling.canonical_down φ.b φ.normalW φ.normal hR
  have htr : TransformsTo φ K L := fun E P Q hp hq => (hP Q E hq).symm.trans (hK P E hp)
  let G := E-L
  have hg : TransformsTo φ B G := by
    intro F P Q hp hq
    rw [show G = E-L from rfl,Finsupp.sub_apply,ht F P Q hp hq,htr F P Q hp hq,
      Finsupp.add_apply,add_sub_cancel_left]
  have hgraph : SmallGraph f φ.ρ φ.a φ.b :=
    ⟨hf,φ.projective,φ.overBase,φ.normalW,hx,φ.normal,hfac,hs.2,fun E => ⟨hs.1 E,φ.noExtraction E⟩⟩
  have he : L+G = E := add_sub_cancel _ _
  have hc := realCartierOfFactorial hs.2 (L+G)
  refine ⟨L,G,⟨⟨φ.normal,hL,hc⟩,transform_nonneg φ hg hk.2.1,?_⟩,htr,hg,he⟩
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx φ.normalW φ.a _ hk.1.2.2
  obtain ⟨N,hN,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b _ hc
  refine kltFromComparison φ K B hk L G hL htr hc M N hM hN ?_
  rw [he] at hN
  exact Directed.compare_nef hgraph ht hM hN hn

end BCHM.Graphs.LocalGeo
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.LocalGeo
open Session1 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z : Variety k}
  {π : X.S ⟶ U.S} {f : X.S ⟶ Z.S} {q : Z.S ⟶ U.S}

/-- The case where the central adjoint is semiample on the source model.
The polarization on the central quotient gives a uniform gap in the
degrees outside contracted fibres, independent of the endpoint model. -/
theorem nearCentreOnModel (hlen : ∀ d : ℕ, topologicalKrullDim X.S = d → LengthIn k d)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (K B : Divisor X) (P : Finset (Divisor X))
    (h : ∀ D ∈ convexHull ℝ (P : Set (Divisor X)), KltPair K D ∧ Big π D)
    (hb : B ∈ convexHull ℝ (P : Set (Divisor X)))
    (hc : Contraction f) (hq : ProjectiveOver q) (he : f ≫ q = π)
    (A : Divisor X) (H : Divisor Z) (hh : Ample q H)
    (hA : Restricts f H A) (hlin : RelLinEq π (K+B) A)
    (ih : ∀ (T V : Variety k) (g : T.S ⟶ V.S), ProjectiveOver g → QFactorial T →
      topologicalKrullDim T.S = topologicalKrullDim X.S → ∀ L (Q : Finset (Divisor T)),
      rank Q < rank P → (∀ G ∈ convexHull ℝ (Q : Set (Divisor T)), KltPair L G ∧ Big g G) →
      Covered g L (convexHull ℝ (Q : Set (Divisor T)))) :
    ∃ ε : ℝ, 0 < ε ∧ Covered π K {G | G ∈ convexHull ℝ (P : Set (Divisor X)) ∧ Near B G ε} := by
  have hx := (h B hb).1.1.1
  obtain ⟨c,hc₀,hgap⟩ := positiveDegree hc.2.1 H hh
  obtain ⟨hnef,hzero,_⟩ := central_degree hπ hc.1 he hx hc.2.1 hA hlin hc₀ hh hgap
  obtain ⟨n,hn⟩ := dimensionNatural X
  obtain ⟨F,hF,hext⟩ := radial P B hb 1 one_pos
  have hsub (Q : Finset (Divisor X)) (hq : Q ∈ F) :
      convexHull ℝ (Q : Set (Divisor X)) ⊆ convexHull ℝ (P : Set (Divisor X)) :=
    convexHull_min (fun G hg => ((hF Q hq).2 G hg).1) (convex_convexHull ℝ _)
  have covers (Q : F) : Covered f K (convexHull ℝ (Q.val : Set (Divisor X))) := by
    refine ih X Z f hc.1 hf rfl K Q.val (hF _ Q.property).1 ?_
    intro G hg
    have hG := h G (hsub _ Q.property hg)
    exact ⟨hG.1,big_relative hπ hc.1 he hx hG.2⟩
  unfold Covered at covers
  choose S hs hS using covers
  let e : BirationalContraction π := ⟨X,hx,π,hπ,X,hx,Modification.identity X,
    Modification.identity X,rfl,fun _ h => h⟩
  have hid : SmallFactorial e := ⟨fun _ h => h,hf⟩
  have h₀ : 0 < 2 * (n : ℝ) + c := by positivity
  obtain ⟨η,hη,hη'⟩ := hext (min 1 (c/(2*n+c))) (lt_min one_pos (div_pos hc₀ h₀))
  let T := Finset.univ.biUnion S
  refine ⟨η,hη,insert e (T.image (enlarge hq he)),fun φ hφ => ?_,fun D hD hm => ?_⟩
  · rcases Finset.mem_insert.mp hφ with rfl|h'
    · exact hid
    obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp h'
    obtain ⟨Q,_,hψ⟩ := Finset.mem_biUnion.mp hψ
    exact hs Q ψ hψ
  by_cases heq : D = B
  · subst D
    refine ⟨e,Finset.mem_insert_self _ _,K+B,fun E P Q hp hq => ?_,hnef⟩
    rw [show P = Q from Subtype.ext (hp.symm.trans hq)]
  obtain ⟨Q,hQ,G,hg,t,ht,ht',rfl⟩ := hη' D hD.1 heq hD.2
  have ht₁ := (lt_min_iff.mp ht').1
  have hb' : 2 * (n : ℝ) * t ≤ (1-t)*c := by
    have hm := (lt_div_iff₀ h₀).mp (lt_min_iff.mp ht').2
    linarith
  have ht' : K + ((1-t) • B + t • G) = (1-t) • (K+B) + t • (K+G) := by module
  rw [ht'] at hm ⊢
  have hmg := movableEndpoint f hc q hq he hx hf (K+B) (K+G) hzero t ht hm
  obtain ⟨φ,hφ,E,hE,hne⟩ := hS ⟨Q,hQ⟩ G hg hmg
  have hsmall := hs ⟨Q,hQ⟩ φ hφ
  have hdim : topologicalKrullDim φ.Y.S = topologicalKrullDim X.S :=
    (dimensionOfModification φ.b).symm.trans (dimensionOfModification φ.a)
  obtain ⟨L,I,hk,_,_,hEI⟩ :=
    klt_nef_transform hc.1 hf φ hsmall K G (h G (hsub Q hQ hg)).1 hE hne
  obtain ⟨R,J,hR,hJ,hlin'⟩ := central_transform hq he hx hc.2.1 hA hlin φ
  let ψ := enlarge hq he φ
  obtain ⟨hnef',_,hdeg⟩ := central_degree (π := φ.ρ ≫ q) ψ.projective φ.projective
    rfl φ.normal hc.2.1 hJ hlin' hc₀ hh hgap
  refine ⟨ψ,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨φ,?_,rfl⟩),
    (1-t) • R + t • E,?_,?_⟩
  · exact Finset.mem_biUnion.mpr ⟨⟨Q,hQ⟩,Finset.mem_univ _,hφ⟩
  · change TransformsTo φ ((1-t) • (K+B) + t • (K+G)) ((1-t) • R + t • E)
    intro F P Q hp hq
    simp only [Finsupp.add_apply,Finsupp.smul_apply,hR F P Q hp hq,hE F P Q hp hq]
  · change Nef (φ.ρ ≫ q) ((1-t) • R + t • E)
    rw [← hEI]
    refine nefSegment (hlen n hn) hsmall.2 (hdim.trans hn) ψ.projective L I R hk hnef' c ?_ t
      ⟨ht.le,ht₁.le⟩ hb'
    intro C hv hneg
    apply hdeg C hv
    intro hv'
    rw [hEI] at hneg
    exact hneg.not_ge ((nefCurveCriterion _ φ.projective φ.normal _ hne.1).mp hne C hv')

end BCHM.Graphs.LocalGeo
end

/-! A linear transformation of divisors preserves movability. After
pushing a mobile divisor, clear the Cartier index on the target. For a
movable divisor first reserve a sufficiently small ample perturbation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.LocalGeo
open Session1 Session4 Directed
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {φ : BirationalContraction π}

theorem transform_linear (hx : IsNormal X.S) (φ : BirationalContraction π) :
    ∃ T : Divisor X →ₗ[ℝ] Divisor φ.Y, ∀ D, TransformsTo φ D (T D) := by
  choose T hT using fun D => (transformUnique hx φ D).exists
  refine ⟨⟨⟨T,?_⟩,?_⟩,hT⟩
  · intro D G
    refine (transformUnique hx φ _).unique (hT _) ?_
    intro E P Q hp hq
    rw [Finsupp.add_apply,Finsupp.add_apply,hT D E P Q hp hq,hT G E P Q hp hq]
  intro a D
  change T (a • D) = a • T D
  refine (transformUnique hx φ _).unique (hT _) ?_
  intro E P Q hp hq
  rw [Finsupp.smul_apply,Finsupp.smul_apply,hT D E P Q hp hq]

private theorem strict_order (hx : IsNormal X.S) (φ : BirationalContraction π)
    (t : X.F) (Q : Prime φ.Y) :
    ∃ P : Prime X, π P.val = φ.ρ Q.val ∧
      ord Q (φ.b.pull.symm (φ.a.pull t)) = ord P t ∧
      ∀ D G, TransformsTo φ D G → G Q = D P := by
  obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
  have hb : Order.coheight (φ.b.f E.val) = 1 := by rw [hE,Q.property]
  have ha := φ.noExtraction E hb
  let P : Prime X := ⟨φ.a.f E.val,ha⟩
  refine ⟨P,?_,?_,fun D G h => h E P Q rfl hE⟩
  · change (φ.a.f ≫ π) E.val = _
    rw [φ.overBase,Scheme.Hom.comp_apply,hE]
  have e := congrArg (fun z => ord E z) (φ.b.pull.apply_symm_apply (φ.a.pull t))
  dsimp only [ord] at e
  rw [Resolution.ord_pull φ.b φ.normal _ hb,hE,Resolution.ord_pull φ.a hx _ ha] at e
  exact e

theorem mobile_transform (hx : IsNormal X.S) (hy : QFactorial φ.Y)
    {D : Divisor X} {G : Divisor φ.Y} (h : TransformsTo φ D G)
    (hm : IsMobile π D) : IsMobile φ.ρ G := by
  obtain ⟨_,m,hm,hc,hs⟩ := hm
  obtain ⟨n,hn,hcart⟩ := transform_multiple hy h hc
  have hnm := mul_pos hn hm
  rw [← mul_smul] at hcart
  refine ⟨⟨_,hnm,hcart⟩,_,hnm,hcart,fun Q => ?_⟩
  obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
  have hb : Order.coheight (φ.b.f E.val) = 1 := by rw [hE,Q.property]
  let P : Prime X := ⟨φ.a.f E.val,φ.noExtraction E hb⟩
  obtain ⟨V,hV,t,ht,ht',O,hO,he⟩ := hs P
  let u := φ.b.pull.symm (φ.a.pull t)
  have hu : u ≠ 0 := by simp [u,ht']
  have hv : φ.ρ Q.val ∈ V.1 := by
    change (φ.a.f ≫ π) E.val ∈ V.1 at hV
    rwa [φ.overBase,Scheme.Hom.comp_apply,hE] at hV
  have heq (R : Prime φ.Y) :
      (ord R (u^n) : ℝ) + (↑(n*m) : ℝ) * G R = n * ((ord R u : ℝ) + m * G R) := by
    rw [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    unfold ord
    ring
  refine ⟨V,hv,u^n,(unroundedSectionTest _ _ _ _ (pow_ne_zero n hu)).mpr ?_,
    Bounded.generatesAtPrime (pow_ne_zero n hu) ?_⟩
  · intro R hR
    obtain ⟨S,hS,ho,hd⟩ := strict_order hx φ t R
    rw [heq,hd _ _ h,show ord R u = ord S t from ho]
    exact mul_nonneg (Nat.cast_nonneg _) ((unroundedSectionTest _ _ _ _ ht').mp ht S
      (show π S.val ∈ V.1 by rw [hS]; exact hR))
  have ho : ord Q u = ord P t := by
    have e := congrArg (fun z => ord E z) (φ.b.pull.apply_symm_apply (φ.a.pull t))
    dsimp only [ord] at e
    rw [Resolution.ord_pull φ.b φ.normal _ hb,hE,
      Resolution.ord_pull φ.a hx _ (φ.noExtraction E hb)] at e
    exact e
  rw [heq,h E P Q rfl hE,ho,he P hO,mul_zero]

variable [IsAlgClosed k]

theorem movable_transform (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (hy : QFactorial φ.Y)
    {T : Divisor X →ₗ[ℝ] Divisor φ.Y} (ht : ∀ D, TransformsTo φ D (T D))
    {D : Divisor X} (hm : Movable π D) : Movable φ.ρ (T D) := by
  obtain ⟨H,hH⟩ := ample_exists hπ hx
  refine ⟨realCartierOfFactorial hy _,fun A hA => ?_⟩
  obtain ⟨ε,hε,ho⟩ := ampleOpen φ.ρ φ.projective φ.normal A (T H) hA
    (realCartierOfFactorial hy _)
  let b := ε/2
  have hb : 0 < b := half_pos hε
  obtain ⟨m,d,L,hL,hA'⟩ := ho (-b) (by rw [abs_neg,abs_of_pos hb]; exact half_lt_self hε)
  obtain ⟨n,c,F,hF,hnum⟩ := hm.2 _ (ampleScale hH hb)
  let R := D+b • H - ∑ i, c i • F i
  have hzero : NumEq π R 0 := by rwa [NumEq,sub_zero]
  obtain ⟨G,hG,hz⟩ := Geography.trivialTransform hx hf φ hy R hzero
  obtain rfl := (transformUnique hx φ R).unique hG (ht R)
  refine ⟨n+(m+1),Fin.append c d,Fin.append (T ∘ F) L,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using And.intro (hF j).1 (mobile_transform hx hy (ht _) (hF j).2)
    · intro j
      simpa using And.intro (hL j).1.le (mobileAmple φ.normal (hL j).2)
  have heq : T D + A - ∑ i, Fin.append c d i • Fin.append (T ∘ F) L i = T R := by
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Function.comp_apply,
      R,map_sub,map_add,map_smul,map_sum,← hA',neg_smul]
    abel
  rw [NumEq,heq]
  rwa [NumEq,sub_zero] at hz

theorem compose_small (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (hφ : SmallFactorial φ)
    (ψ : BirationalContraction φ.ρ) (hψ : SmallFactorial ψ) :
    ∃ θ : BirationalContraction π, SmallFactorial θ ∧
      ∀ D G, TransformsTo φ D G → NefOn ψ G → NefOn θ D := by
  obtain ⟨T,a,b,hT,he⟩ := commonModel φ.normal φ.b ψ.a
  let u := composeModification a φ.a
  let d := composeModification b ψ.b
  have he' (F : Prime T) : φ.b.f (a.f F.val) = ψ.a.f (b.f F.val) :=
    congrArg (fun f : T.S ⟶ φ.Y.S => f F.val) he
  have left (F : Prime T) (hF : Order.coheight (u.f F.val) = 1) :
      Order.coheight (φ.b.f (a.f F.val)) = 1 :=
    hφ.1 ⟨_,Resolution.coheight_one φ.a hx _ hF⟩ hF
  have right (F : Prime T) (hF : Order.coheight (d.f F.val) = 1) :
      Order.coheight (ψ.a.f (b.f F.val)) = 1 :=
    ψ.noExtraction ⟨_,Resolution.coheight_one ψ.b ψ.normal _ hF⟩ hF
  have hgraph : SmallGraph π ψ.ρ u d := by
    refine ⟨hπ,ψ.projective,?_,hT,hx,ψ.normal,hf,hψ.2,?_⟩
    · change (a.f ≫ φ.a.f) ≫ π = (b.f ≫ ψ.b.f) ≫ ψ.ρ
      rw [Category.assoc,Category.assoc,φ.overBase,← ψ.overBase,← Category.assoc,
        ← Category.assoc,he]
    intro F
    constructor
    · intro hF
      have h' := left F hF
      rw [he' F] at h'
      exact hψ.1 ⟨_,Resolution.coheight_one ψ.a φ.normal _ h'⟩ h'
    · intro hF
      have h' := right F hF
      rw [← he' F] at h'
      exact φ.noExtraction ⟨_,Resolution.coheight_one φ.b φ.normal _ h'⟩ h'
  refine ⟨hgraph.contraction,⟨fun F => (hgraph.small F).mp,hψ.2⟩,?_⟩
  rintro D G h₁ ⟨H,h₂,hn⟩
  refine ⟨H,?_,hn⟩
  intro F P Q hP hQ
  change u.f F.val = P.val at hP
  change d.f F.val = Q.val at hQ
  have hp : Order.coheight (u.f F.val) = 1 := by rw [hP,P.property]
  have hq : Order.coheight (d.f F.val) = 1 := by rw [hQ]; exact Q.property
  let R : Prime φ.Y := ⟨_,left F hp⟩
  exact (h₂ ⟨_,Resolution.coheight_one ψ.b ψ.normal _ hq⟩ R Q (he' F).symm hQ).trans
    (h₁ ⟨_,Resolution.coheight_one φ.a hx _ hp⟩ P R hP rfl)

end BCHM.Graphs.LocalGeo
end

/-! Shrink the boundary polytope about the centre before transforming
it. A single klt margin for the sum of all transformed vertices suffices.
Radial extension shows that this smaller polytope still contains every
sufficiently close original boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical Pointwise
universe u
namespace BCHM.Graphs.LocalGeo
open Session1 Session4 Directed
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
    {φ : BirationalContraction π}

private def shrink (T : Divisor X →ₗ[ℝ] Divisor Y) (B : Divisor X) (d : ℝ) :
    Divisor X →ᵃ[ℝ] Divisor Y where
  toFun D := (1-d) • T B + d • T D
  linear := d • T
  map_vadd' _ _ := by
    simp only [vadd_eq_add,map_add,LinearMap.smul_apply,smul_add]
    abel

private theorem rank_shrink (T : Divisor X →ₗ[ℝ] Divisor Y) (B : Divisor X) (d : ℝ)
    (P : Finset (Divisor X)) : rank (P.image (shrink T B d)) ≤ rank P := by
  let S := {D : Divisor X | ∃ A ∈ P, ∃ G ∈ P, D = A-G}
  let V := Submodule.span ℝ S
  have he : S = (P : Set (Divisor X)) -ᵥ (P : Set (Divisor X)) := by
    ext D
    exact ⟨fun ⟨A,hA,G,hG,he⟩ => ⟨A,hA,G,hG,he.symm⟩,
      fun ⟨A,hA,G,hG,he⟩ => ⟨A,hA,G,hG,he.symm⟩⟩
  have : Module.Finite ℝ V := by
    unfold V
    rw [he,← vectorSpan_def]
    exact finite_vectorSpan_of_finite ℝ P.finite_toSet
  unfold rank
  refine (Submodule.finrank_mono (t := V.map T) ?_).trans (Submodule.finrank_map_le _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨A,hA,G,hG,rfl⟩
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hG
  refine ⟨d • (D-E),V.smul_mem d (Submodule.subset_span ⟨D,hD,E,hE,rfl⟩),?_⟩
  change T _ = (1-d) • T B + d • T D - ((1-d) • T B + d • T E)
  rw [map_smul,map_sub,smul_sub]
  abel

private theorem nearby_shrunk (T : Divisor X →ₗ[ℝ] Divisor Y) (B : Divisor X)
    (P : Finset (Divisor X)) (hb : B ∈ convexHull ℝ (P : Set (Divisor X)))
    {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D ∈ convexHull ℝ (P : Set (Divisor X)), Near B D ε →
      T D ∈ convexHull ℝ ((P.image (shrink T B d)) : Set (Divisor Y)) := by
  obtain ⟨F,hF,hext⟩ := radial P B hb 1 one_pos
  obtain ⟨ε,hε,hε'⟩ := hext d hd
  refine ⟨ε,hε,fun D hD hNear => ?_⟩
  rw [Finset.coe_image,← AffineMap.image_convexHull]
  by_cases hDB : D = B
  · subst D
    refine ⟨B,hb,?_⟩
    change (1-d) • T B + d • T B = T B
    rw [← add_smul,sub_add_cancel,one_smul]
  obtain ⟨Q,hQ,G,hG,t,ht,ht',rfl⟩ := hε' D hD hDB hNear
  have hg : G ∈ convexHull ℝ (P : Set (Divisor X)) := by
    refine (convexHull_min ?_ (convex_convexHull ℝ (P : Set (Divisor X)))) hG
    exact fun A hA => ((hF Q hQ).2 A hA).1
  have hle := (div_le_one hd).mpr ht'.le
  refine ⟨(1-t/d) • B + (t/d) • G,
    (convex_convexHull ℝ _) hb hg (sub_nonneg.mpr hle) (div_pos ht hd).le (sub_add_cancel _ _),?_⟩
  change (1-d) • T B + d • T ((1-t/d) • B + (t/d) • G) = _
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul,
    ← add_assoc,← add_smul,show 1-d+d*(1-t/d) = 1-t by field_simp; ring,
    mul_div_cancel₀ _ hd.ne']

variable [IsAlgClosed k]

theorem centre_polytope {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hy : QFactorial φ.Y)
    {T : Divisor X →ₗ[ℝ] Divisor φ.Y} (ht : ∀ D, TransformsTo φ D (T D))
    (K B : Divisor X) (P : Finset (Divisor X))
    (h : ∀ D ∈ convexHull ℝ (P : Set (Divisor X)), KltPair K D ∧ Big π D)
    (hb : B ∈ convexHull ℝ (P : Set (Divisor X))) (hk : KltPair (T K) (T B)) :
    ∃ (Q : Finset (Divisor φ.Y)) (ε : ℝ), rank Q ≤ rank P ∧ 0 < ε ∧
      (∀ D ∈ convexHull ℝ (Q : Set (Divisor φ.Y)), KltPair (T K) D ∧ Big φ.ρ D) ∧
      T B ∈ convexHull ℝ (Q : Set (Divisor φ.Y)) ∧
      ∀ D ∈ convexHull ℝ (P : Set (Divisor X)), Near B D ε →
        T D ∈ convexHull ℝ (Q : Set (Divisor φ.Y)) := by
  have hx := (h B hb).1.1.1
  let M := ∑ G ∈ P, T G
  have hpos (G : Divisor X) (hG : G ∈ P) : 0 ≤ T G :=
    transform_nonneg φ (ht G) (h G (subset_convexHull ℝ _ hG)).1.2.1
  have hM : 0 ≤ M := Finset.sum_nonneg hpos
  obtain ⟨d,hd,hk'⟩ := kltSmallAddition hp _ _ M hk (realCartierOfFactorial hy _) hM
  let b := min 1 d
  have hb' : 0 < b := lt_min one_pos hd
  have hle : 0 ≤ 1-b := sub_nonneg.mpr (min_le_left _ _)
  let Q := P.image (shrink T B b)
  obtain ⟨ε,hε,hnear⟩ := nearby_shrunk T B P hb hb'
  refine ⟨Q,ε,rank_shrink T B b P,hε,?_,hnear B hb (fun _ => by simpa using hε),hnear⟩
  let S := {G : Divisor φ.Y | KltPair (T K) G} ∩ {G : Divisor φ.Y | Big φ.ρ G}
  have hS : Convex ℝ S := (SmallModels.klt_convex hy _).inter (SmallModels.big_convex φ.projective φ.normal)
  suffices (Q : Set (Divisor φ.Y)) ⊆ S from fun G hG => convexHull_min this hS hG
  intro D hD
  obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hD
  change KltPair (T K) ((1-b) • T B + b • T G) ∧ Big φ.ρ ((1-b) • T B + b • T G)
  refine ⟨Session5.kltDown hy (hk' b hb'.le (min_le_right _ _))
    (add_nonneg (smul_nonneg hle hk.2.1) (smul_nonneg hb'.le (hpos G hG))) ?_,?_⟩
  · exact add_le_add (smul_le_of_le_one_left hk.2.1 (sub_le_self _ hb'.le))
      (smul_le_smul_of_nonneg_left (Finset.single_le_sum hpos hG) hb'.le)
  have hbig (R) (hR : R ∈ convexHull ℝ (P : Set (Divisor X))) : Big φ.ρ (T R) :=
    bigTransform hπ hx φ R (T R) (h R hR).2 (ht R)
  exact SmallModels.big_convex φ.projective φ.normal (hbig B hb) (hbig G (subset_convexHull ℝ _ hG))
    hle hb'.le (sub_add_cancel _ _)

end BCHM.Graphs.LocalGeo
end

/-! Transport the relative argument across the strict good model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.LocalGeo
open Session1 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S}

theorem nearCentreOfGoodModel {p : ℕ} [CharP k p] (hp : p.Prime)
    (hlen : ∀ d : ℕ, topologicalKrullDim X.S = d → LengthIn k d)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (K B : Divisor X) (P : Finset (Divisor X))
    (h : ∀ D ∈ convexHull ℝ (P : Set (Divisor X)), KltPair K D ∧ Big π D)
    (hb : B ∈ convexHull ℝ (P : Set (Divisor X))) (hm : Movable π (K+B))
    (ih : ∀ (T V : Variety k) (g : T.S ⟶ V.S), ProjectiveOver g → QFactorial T →
      topologicalKrullDim T.S = topologicalKrullDim X.S → ∀ L (Q : Finset (Divisor T)),
      rank Q < rank P → (∀ G ∈ convexHull ℝ (Q : Set (Divisor T)), KltPair L G ∧ Big g G) →
      Covered g L (convexHull ℝ (Q : Set (Divisor T))))
    (hg : ∃ φ : BirationalContraction π, GoodModel φ K B) :
    ∃ ε : ℝ, 0 < ε ∧ Covered π K {G | G ∈ convexHull ℝ (P : Set (Divisor X)) ∧ Near B G ε} := by
  obtain ⟨φ,hLT,D,hD,hs⟩ := hg
  have hk := (h B hb).1
  have hx := hk.1.1
  have hsmall : SmallFactorial φ :=
    ⟨small_of_movable hπ hf K B hk hm φ hLT,hLT.1⟩
  obtain ⟨hy,L,G,hL,hLK,hG,hG',hk',_,_⟩ := hLT
  obtain ⟨T,ht⟩ := transform_linear hx φ
  obtain rfl := (transformUnique hx φ K).unique hLK (ht K)
  obtain rfl := (transformUnique hx φ B).unique hG (ht B)
  obtain rfl := (transformUnique hx φ (K+B)).unique hD (ht (K+B))
  rw [map_add] at hs
  have hkY : KltPair (T K) (T B) :=
    ⟨⟨φ.normal,hL,realCartierOfFactorial hy _⟩,hG',hk'⟩
  obtain ⟨Q,ε,hq,hε,hQ,hb',hnear⟩ := centre_polytope hp hπ hy ht K B P h hb hkY
  obtain ⟨Z,f,q,hc,hproj,he,⟨H,A,hH,hA,hlin⟩,_⟩ := jointContraction φ.projective φ.normal _ hs
  have hdim : topologicalKrullDim φ.Y.S = topologicalKrullDim X.S :=
    (dimensionOfModification φ.b).symm.trans (dimensionOfModification φ.a)
  obtain ⟨δ,hδ,S,hS,hcov⟩ := nearCentreOnModel
    (fun d h => hlen d (hdim.symm.trans h)) φ.projective hy (T K) (T B)
    Q hQ hb' hc hproj he A H hH hA hlin
    (fun Y V g hg hfac hd J R hl => ih Y V g hg hfac (hd.trans hdim) J R (hl.trans_le hq))
  choose θ hθ hθ' using fun ψ : S => compose_small hπ hx hf hsmall ψ.val (hS _ ψ.property)
  refine ⟨min ε δ,lt_min hε hδ,Finset.univ.image θ,fun χ hχ => ?_,fun F hF hmov => ?_⟩
  · obtain ⟨ψ,_,rfl⟩ := Finset.mem_image.mp hχ
    exact hθ ψ
  have hnear' : Near (T B) (T F) δ := by
    intro R
    obtain ⟨J,_,_,hJ⟩ := strict_order hx φ 1 R
    rw [hJ _ _ (ht B),hJ _ _ (ht F)]
    exact (lt_min_iff.mp (hF.2 J)).2
  have hf' := hnear F hF.1 (fun R => (lt_min_iff.mp (hF.2 R)).1)
  have hm' := movable_transform hπ hx hf hy ht hmov
  rw [map_add] at hm'
  obtain ⟨ψ,hψ,hnef⟩ := hcov (T F) ⟨hf',hnear'⟩ hm'
  let i : S := ⟨ψ,hψ⟩
  refine ⟨θ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hθ' i _ _ (ht (K+F)) ?_⟩
  rwa [map_add]

end BCHM.Graphs.LocalGeo
end
