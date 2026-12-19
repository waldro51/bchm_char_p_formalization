module

public import BCHM.Basic
public import BCHM.Session2.AdjunctionBranches
public import BCHM.Session2.AdjunctionMarkers
public import BCHM.Session2.AdjunctionSmall
public import BCHM.Session2.AdjunctionResidue
public import BCHM.Session2.AdjunctionRestriction
public import BCHM.Session2.AdjunctionRatio
public import BCHM.Session2.AdjunctionRelation
public import BCHM.Session2.AdjunctionTransport
public import BCHM.Session2.AdjunctionNormal
public import BCHM.Session2.AdjunctionBoundary
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import BCHM.Session2.ResolutionGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

/-- The reduced prime with its closed immersion and a finite normal birational cover. -/
structure PrimeNormalization (P : Prime X) where
  S : Variety k
  T : Variety k
  i : S.S ⟶ X.S
  closed : IsClosedImmersion i
  overK : i ≫ X.toSpec = S.toSpec
  image : Set.range i = P.locus
  n : Modification T S
  finite : AlgebraicGeometry.IsFinite n.f
  normal : IsNormal T.S

abbrev PrimeNormalization.ν {P : Prime X} (N : PrimeNormalization P) := N.n.f ≫ N.i

/-- The divisor of the form u dt₁ ∧ ... ∧ dtₙ, computed in a rational frame. -/
def FormDivisor {n : ℕ} (t : Fin n → X.F) (u : X.F) (K : Divisor X) : Prop :=
  letI := X.scalars
  let wedge := fun z : Fin n → X.F =>
    exteriorPower.ιMulti X.F n (fun i => KaehlerDifferential.D k X.F (z i))
  topologicalKrullDim X.S = n ∧ u • wedge t ≠ 0 ∧
  ∀ P : Prime X, ∃ m : ℤ, K P = (m : ℝ) ∧
    IsLeast {j : ℤ | ∃ (z : Fin n → X.F) (f : X.F),
      (∀ i, z i ∈ Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField)) ∧
      f ≠ 0 ∧ wedge z = f • (u • wedge t) ∧ j = ord P f} (-m)

/-- The form with simple pole e⁻¹ u de ∧ dt restricts by taking its residue. -/
def ResiduePair {P : Prime X} (N : PrimeNormalization P) (K : Divisor X) (L : Divisor N.T) :
    Prop :=
  ∃ (d : ℕ) (e u : X.F) (v : N.T.F) (t : Fin d → X.F) (s : Fin d → N.T.F),
    ord P e = 1 ∧ RestrictsFunction N.ν u v ∧ v ≠ 0 ∧
    (∀ i, RestrictsFunction N.ν (t i) (s i)) ∧
    FormDivisor (Fin.cons e t) (u / e) K ∧ FormDivisor s v L

/-- Actual restriction of Cartier equations when the image is not contained in
the support. Unlike line bundle restriction this retains the rational section. -/
def ProperRestriction (f : Y.S ⟶ X.S) (D : Divisor X) (G : Divisor Y) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X),
    (∀ i, Cartier (A i)) ∧ D = ∑ i, c i • A i ∧
    ∀ Q : Prime Y, ∃ (a : Fin r → X.F) (b : Fin r → Y.F),
      (∀ i, LocalEquation (A i) (f Q.val) (a i) ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0) ∧
      G Q = ∑ i, c i * (ord Q (b i) : ℝ)

/-- Θ is the different on the normalization of P for the pair (X,P+B).
Replace K by a linearly equivalent divisor with a simple pole on P. -/
def IsDifferent {P : Prime X} (N : PrimeNormalization P) (K B : Divisor X)
    (L Θ : Divisor N.T) : Prop :=
  B P = 0 ∧ ∃ K' : Divisor X, LinEq K' K ∧ ResiduePair N K' L ∧
    ProperRestriction N.ν (K' + P.divisor + B) (L + Θ)

theorem PrimeNormalization.data {P : Prime X} (N : PrimeNormalization P) :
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

attribute [local instance] Variety.scalars

namespace Adjunction
private theorem formRatio {d : ℕ} {s t : Fin d → X.F} {u v f : X.F} {D H : Divisor X}
    (h : FormDivisor t u D) (h' : FormDivisor s v H)
    (he : v • wedge X s = f • (u • wedge X t)) :
    Principal (H-D) f := by
  obtain ⟨_,hw,hd⟩ := h
  obtain ⟨_,hw',hd'⟩ := h'
  have hf : f ≠ 0 := fun hz => hw' (he.trans (by rw [hz,zero_smul]))
  refine ⟨hf,fun P => ?_⟩
  obtain ⟨m,hm,hl⟩ := hd P
  obtain ⟨n,hn,hl'⟩ := hd' P
  change IsLeast (frameOrders P (v • wedge X s)) (-n) at hl'
  rw [he] at hl'
  have heq := hl'.unique (frameLeast_smul P _ f hf hl)
  rw [Finsupp.sub_apply, hm, hn, ← Int.cast_sub]
  exact congrArg (Int.cast : ℤ → ℝ) (by omega)

private theorem residueProper [PerfectField k] {P : Prime X} (N : PrimeNormalization P)
    (hx : IsNormal X.S) {D E : Divisor X} {G H : Divisor N.T}
    (h : ResiduePair N D G) (h' : ResiduePair N E H) :
    ProperRestriction N.ν (E-D) (H-G) := by
  obtain ⟨ho,hP,hf⟩ := N.data
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,hD,hG⟩ := h
  obtain ⟨d',e',u',v',t',s',he',hu',hv',ht',hE,hH⟩ := h'
  obtain rfl : d = d' := by exact_mod_cast hG.1.symm.trans hH.1
  have hs : wedge N.T s ≠ 0 := fun hz => hG.2.1 (by
    change v • wedge N.T s = 0
    rw [hz,smul_zero])
  obtain ⟨r,y,hy,h₁,h₂⟩ := changeRatio N.ν ho hf P hP hx s hG.1 hs e he t ht s' e' he' t' ht'
  have he0 : e ≠ 0 := by intro hz; simp [ord,hz] at he
  have he'0 : e' ≠ 0 := by intro hz; simp [ord,hz] at he'
  have hu0 : u ≠ 0 := fun hz => hD.2.1 (by simp [hz])
  have hfX := formRatio (f := u'/u*r) hD hE (by
    rw [h₁, smul_smul, smul_smul]
    congr 1
    field_simp)
  have hfY := formRatio (f := v'/v*y) hG hH (by
    rw [h₂, smul_smul, smul_smul]
    congr 1
    field_simp)
  have hres : RestrictsFunction N.ν (u'/u*r) (v'/v*y) := by
    simp only [div_eq_mul_inv]
    exact Session1.restrict_mul (Session1.restrict_mul hu' (Session1.restrict_inv hu hv)) hy
  exact ⟨1, fun _ => 1, fun _ => E-D, fun _ => principalCartier hfX, by simp,
    fun Q => ⟨fun _ => _,fun _ => _,fun _ => ⟨⟨⊤,trivial,hfX.1,fun R _ => hfX.2 R⟩,hres,hfY.1⟩,
      by simpa using hfY.2 Q⟩⟩

variable {f : Y.S ⟶ X.S} {D E : Divisor X} {G H : Divisor Y}

theorem properLinear (hd : ProperRestriction f D G)
    (he : ProperRestriction f E H) (t : ℝ) :
    ProperRestriction f (D + t • E) (G + t • H) := by
  obtain ⟨m,c,A,ha,rfl,h⟩ := hd
  obtain ⟨n,b,B,hb,rfl,g⟩ := he
  refine ⟨m+n,Fin.append c (fun i => t*b i),Fin.append A B,?_,?_,fun Q => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ha,hb]
  · simp [Fin.sum_univ_add, Finset.smul_sum,mul_smul]
  obtain ⟨a,s,hs,hG⟩ := h Q
  obtain ⟨a',s',hs',hH⟩ := g Q
  refine ⟨Fin.append a a',Fin.append s s',?_,?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using hs _
    · simpa using hs' _
  · rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hG,hH,Fin.sum_univ_add,Finset.mul_sum]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]

theorem properSub (hd : ProperRestriction f D G) (he : ProperRestriction f E H) :
    ProperRestriction f (D-E) (G-H) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using properLinear hd he (-1)

private theorem sumRestriction (B : Divisor X) (V : Prime X → Divisor Y)
    (h : ∀ P ∈ B.support, ProperRestriction f P.divisor (V P)) :
    ProperRestriction f B (∑ P ∈ B.support, B P • V P) := by
  have hs (S : Finset (Prime X)) (hh : S ⊆ B.support) :
      ProperRestriction f (∑ P ∈ S, B P • P.divisor) (∑ P ∈ S, B P • V P) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp,
        fun _ => ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩⟩
    | @insert P S hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp, add_comm, add_comm (B P • V P)]
      exact properLinear (ih (Finset.subset_insert _ _ |>.trans hh))
        (h P (hh (Finset.mem_insert_self _ _))) _
  have he : (∑ P ∈ B.support, B P • P.divisor) = B := by
    ext Q
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Prime.divisor,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hq : Q ∈ B.support
    · simp [hq]
    simp [hq, Finsupp.notMem_support_iff.mp hq]
  have h' := hs B.support (Finset.Subset.refl _)
  rwa [he] at h'

theorem properUnique (hx : IsNormal X.S) (hd : ProperRestriction f D G)
    (he : ProperRestriction f D H) : G = H := by
  have h := properSub hd he
  rw [sub_self] at h
  obtain ⟨r,c,A,_,ha,h⟩ := h
  apply sub_eq_zero.mp
  ext Q
  obtain ⟨a,b,hab,heq⟩ := h Q
  exact heq.trans (properZero hx _ _ ha Q a b hab)

end Adjunction

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] {P : Prime X}
include alg ch

omit ch in
theorem simpleFrame (K : Divisor X)
    (hx : IsNormal X.S) (hk : IsCanonical K) (N : PrimeNormalization P) :
    ∃ K' L, LinEq K' K ∧ ResiduePair N K' L ∧ IsCanonical L := by
  obtain ⟨ho, hP, hf⟩ := N.data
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
  obtain ⟨hX, hw, _⟩ := Adjunction.residueFrameOrder N.ν ho hf P hP hx s hd' hs e he t ht
  have hw' : (1 / e : X.F) • Adjunction.wedge X (Fin.cons e t) ≠ 0 :=
    smul_ne_zero (div_ne_zero one_ne_zero (Scheme.algebraMap_functionField_ne_zero hb.ne_zero)) hw
  have hs' : (1 : N.T.F) • Adjunction.wedge N.T s ≠ 0 := by simpa using hs
  obtain ⟨K', hK'⟩ := canonicalFromFrame hx hX _ hw'
  obtain ⟨L, hL⟩ := canonicalFromFrame N.normal hd' _ hs'
  exact ⟨K',L, canonicalRatio K' K ⟨_,hX,_,hw',hK'⟩ hk,
    ⟨d,e,1,1,t,s,he, ⟨1,map_one _,map_one (N.ν.stalkMap _).hom⟩, one_ne_zero,ht,
      ⟨hX,hw',hK'⟩,⟨hd',hs',hL⟩⟩, ⟨d,hd',_,hs',hL⟩⟩

-- @supports pre:lcAdjunction
-- @proof adj:residueFrame | 535 | hard
/-- Choose a canonical form with simple pole along the unit prime.
Its residue supplies the canonical divisor on the normalization. -/
theorem chooseResidueFrame (hp : p.Prime) (hd : InRange p X) (K : Divisor X)
    (hx : IsNormal X.S) (hk : IsCanonical K) (N : PrimeNormalization P) :
    ∃ K' L, LinEq K' K ∧ ResiduePair N K' L ∧ IsCanonical L := by
  exact simpleFrame K hx hk N

theorem adjointOrder (hx : IsNormal X.S) (B : Divisor X) (hb : B P = 0)
    (N : PrimeNormalization P) (K' : Divisor X) (L : Divisor N.T) (hr : ResiduePair N K' L) :
    (K'+P.divisor+B) P = 0 := by
  obtain ⟨ho, hP, hf⟩ := N.data
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,⟨_, hw, hK⟩, ⟨hd', hs, _⟩⟩ := hr
  have hs' : Adjunction.wedge N.T s ≠ 0 := fun hz => hs (by change v • Adjunction.wedge N.T s = 0; rw [hz, smul_zero])
  obtain ⟨_, _, hmin⟩ := Adjunction.residueFrameOrder N.ν ho hf P hP hx s hd' hs' e he t ht
  obtain ⟨m, hm, hleast⟩ := hK P
  have hu' := Adjunction.orderOfRestriction hx hP hu hv
  have hu0 : u ≠ 0 := fun he' => hw (by simp [he'])
  have he0 : e ≠ 0 := fun he' => hw (by simp [he'])
  have h_eq := hleast.unique (frameLeast_smul P _ (u/e) (div_ne_zero hu0 he0) hmin)
  unfold ord at h_eq hu' he
  rw [Scheme.ord_div _ hu0 he0, hu', he] at h_eq
  simp [hm, show m = -1 by omega, Prime.divisor, hb]

private theorem adjointRestriction (K B : Divisor X)
    (h : LC K (P.divisor+B)) (hb : B P = 0) (N : PrimeNormalization P)
    (K' : Divisor X) (L : Divisor N.T) (hl : LinEq K' K) (hr : ResiduePair N K' L) :
    ∃ Θ : Divisor N.T, ProperRestriction N.ν (K'+P.divisor+B) (L+Θ) := by
  have hx := h.2.1.1
  have hP := N.data.2.1
  have hzero := adjointOrder hx B hb N K' L hr
  obtain ⟨z, hz⟩ := hl
  have hc := Session1.realAdd (Session1.realCartier (Adjunction.principalCartier hz)) h.2.1.2.2
  rw [← add_assoc, sub_add_cancel, ← add_assoc] at hc
  obtain ⟨G,hG⟩ := Adjunction.properReal hx hP _ hc hzero
  refine ⟨G-L, ?_⟩
  rw [add_sub_cancel]
  exact hG

-- @supports pre:lcAdjunction
-- @proof adj:restriction | 537 | hard
/-- In the chosen frame the adjoint has a well-defined restriction with
no pole along the generic point of the unit prime. -/
theorem restrictAdjoint (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (hb : B P = 0) (N : PrimeNormalization P)
    (K' : Divisor X) (L : Divisor N.T) (hl : LinEq K' K) (hr : ResiduePair N K' L) :
    ∃ Θ : Divisor N.T, ProperRestriction N.ν (K'+P.divisor+B) (L+Θ) := by
  exact adjointRestriction K B h hb N K' L hl hr

private theorem differentCentres (hp : p.Prime) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (N : PrimeNormalization P) (L Θ : Divisor N.T)
    (he : IsDifferent N K B L Θ)
    (U : X.S.Opens) (huGen : genericPoint X.S ∈ U)
    (hzero : Adjunction.ContainsZeroCentres K (P.divisor+B) U) :
    SubLC L Θ ∧ Adjunction.ContainsZeroCentres L Θ (N.ν ⁻¹ᵁ U) := by
  obtain ⟨hb,K',hl,hr,hg⟩ := he
  obtain ⟨hc,hc'⟩ := Adjunction.lcPrincipal h.2 hl U hzero
  have hx := hc.1.1
  obtain ⟨ho,hP,hf⟩ := N.data
  have hz := adjointOrder hx B hb N K' L hr
  rw [add_assoc] at hz hg
  obtain ⟨r,c,A,H,hA,ha,hH⟩ := Adjunction.properFrames hx hP _ hc.1.2.2 hz
  have hh : L + Θ = ∑ i, c i • H i := by
    refine Adjunction.properUnique hx hg ⟨r,c,A,hA,ha,fun Q => ?_⟩
    choose t s ht hs hu using hH Q.val
    choose V hv heq using hu
    refine ⟨t,s,fun i => ⟨ht i,hs i,(heq i).1⟩,?_⟩
    rw [Finset.sum_apply']
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finsupp.smul_apply,smul_eq_mul,(heq i).2 Q (hv i)]
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hr
  let F : Comparison.Frame X (d+1) :=
    ⟨hX,(u/e) • Adjunction.wedge X (Fin.cons e t),hw,K',hK⟩
  let G : Comparison.Frame N.T d := ⟨hY,v • Adjunction.wedge N.T s,hs,L,hL⟩
  exact Adjunction.branchSubLc hp N.ν ho hf P hP N.normal F G e u v t s he hu hv ht rfl rfl
    (P.divisor+B) Θ (by simp [Prime.divisor,hb]) hc U huGen hc' c A H ha hh hH

-- @supports pre:lcAdjunction
-- @proof adj:upper | 539 | research
/-- Restriction of the crepant subboundary on the resolved strict
transform gives the discrepancy bound on the normalization. -/
theorem subLcDifferent (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (N : PrimeNormalization P) (L Θ : Divisor N.T)
    (he : IsDifferent N K B L Θ) : SubLC L Θ := by
  exact (differentCentres hp K B h N L Θ he ⊤ trivial (fun _ _ _ _ _ => trivial)).1

def PrimeNormalization.comparison (N : PrimeNormalization P) :
    Comparison.Normalization P N.T where
  ι := N.ν
  finite := by
    have := N.closed
    have := N.finite
    unfold PrimeNormalization.ν
    infer_instance
  normal := N.normal
  overK := N.data.1
  generic := N.data.2.1
  birational := fun s => by
    obtain ⟨a,ha⟩ := N.data.2.2 s
    exact ⟨_,a,rfl,ha⟩

private theorem differentFrame (N : PrimeNormalization P)
    (hx : IsNormal X.S) {K B : Divisor X} {L Θ : Divisor N.T}
    (h : IsDifferent N K B L Θ) (Q : Prime N.T) :
    ∃ (d : ℕ) (F : Comparison.Frame X (d+1)) (G : Comparison.Frame N.T d),
      Comparison.Residue N.comparison F G ∧ G.K = L ∧
      ProperRestriction N.ν (F.K+P.divisor+B) (L+Θ) ∧
      Adjunction.LocalRestriction N.comparison (N.ν Q.val) (F.K+P.divisor+B) (G.K+Θ) := by
  obtain ⟨hb,K',_,hr,hg⟩ := h
  have hzero := adjointOrder hx B hb N K' L hr
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hr
  let F : Comparison.Frame X (d+1) := ⟨hX,(u/e) • Adjunction.wedge X (Fin.cons e t),hw,K',hK⟩
  let G : Comparison.Frame N.T d := ⟨hY,v • Adjunction.wedge N.T s,hs,L,hL⟩
  have hK' : K' P = -1 := by
    simp [Prime.divisor,hb] at hzero
    linarith
  refine ⟨d,F,G,⟨hK',e,u,t,v,s,?_,he,hu,ht,rfl,rfl⟩,rfl,hg,?_⟩
  · intro hz; simp [hz,ord] at he
  · obtain ⟨r,c,A,_,hA,h⟩ := hg
    exact Adjunction.LocalRestriction.ofReal N.comparison hx Q A c hA h

theorem rationalProper {ν : Y.S ⟶ X.S} {A : Divisor X} {G : Divisor Y}
    (h : Comparison.Restriction ν A G) : ProperRestriction ν A G := by
  obtain ⟨m,hm,hc,_,h⟩ := h
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  refine ⟨1,fun _ => (m:ℝ)⁻¹,fun _ => m • A,fun _ => hc,?_,fun Q => ?_⟩
  · simp only [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm']
  · obtain ⟨a,b,ha,hb,hb',he⟩ := h Q
    exact ⟨fun _ => a,fun _ => b,fun _ => ⟨ha,hb,hb'⟩,by
      rw [Fin.sum_univ_one,← he,inv_mul_cancel_left₀ hm']⟩

private theorem differentStrict (hp : p.Prime) (hd : InRange p X) (K : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (N : PrimeNormalization P)
    (L Θ : Divisor N.T) (he : IsDifferent N K 0 L Θ) (Q : Prime N.T) : Θ Q < 1 := by
  have hx := h.1.2.1.1
  obtain ⟨_,F,G,_,_,_,_⟩ := differentFrame N hx he Q
  obtain ⟨hc,hP⟩ := Adjunction.codimensionOfPrime N.comparison F G Q
  have hn : N.ν Q.val ≠ P.val := fun hq => by
    change Order.coheight (N.ν Q.val) = 2 at hc
    rw [hq,P.property] at hc
    norm_num at hc
  obtain ⟨R,hR,hr⟩ := Adjunction.throughPoint hx P _ (specializes_iff_mem_closure.mpr hP) hn
  have hRP : R.divisor P = 0 := by simp [Prime.divisor,hR]
  obtain ⟨D,hD,_⟩ := Comparison.restrictionExists hx N.comparison
    (hf _ (Comparison.primeIntegral R)) hRP
  have hpos : 0 < D Q := (Adjunction.meetsRestriction N.comparison hx hD
    (Comparison.primeEffective R) Q).2.mpr (Set.mem_iUnion₂.mpr
      ⟨R,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),hr⟩)
  obtain ⟨ε,hε,hlc⟩ := Adjunction.pltPerturb hp h hf (Comparison.primeEffective R) hRP
  obtain ⟨K',hl,hs,hg⟩ := he.2
  rw [add_zero] at hg
  have hdiff : IsDifferent N K (ε • R.divisor) L (Θ + ε • D) :=
    ⟨by simp [hRP],K',hl,hs,by rw [← add_assoc]; exact Adjunction.properLinear hg (rationalProper hD) ε⟩
  have hb := (subLcDifferent hp hd K _ hlc N L _ hdiff).bound Q
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hb
  exact (lt_add_of_pos_right _ (mul_pos hε hpos)).trans_le hb

-- @supports Wal3 adj:marks
-- @proof adj:branchIndex | 545 | research
/-- For a plt unit prime the local surface calculation gives one positive
index for the bare different and the restrictions of all other primes
on a rationally factorial source. -/
theorem branchIndex (hp : p.Prime) (hd : InRange p X) (K : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (N : PrimeNormalization P)
    (L Θ : Divisor N.T) (he : IsDifferent N K 0 L Θ) (Q : Prime N.T) :
    ∃ m : ℕ, 0 < m ∧ Θ Q = 1 - 1 / (m : ℝ) ∧
      ∀ R : Prime X, R ≠ P → ∃ (D : Divisor N.T) (l : ℕ),
        ProperRestriction N.ν R.divisor D ∧ D Q = (l : ℝ) / m ∧
        (0 < l ↔ N.ν Q.val ∈ R.locus) := by
  have : Fact p.Prime := ⟨hp⟩
  have hx := h.1.2.1.1
  obtain ⟨_,F,G,hr,hG,hg,hrest⟩ := differentFrame N hx he Q
  have hc := (Adjunction.codimensionOfPrime N.comparison F G Q).1
  obtain ⟨z,hz,_⟩ := G.coeff Q
  rw [hG] at hz
  rw [add_zero] at hg
  have hfrac (A : Divisor X) (D : Divisor N.T) (hA : IntegralDiv A) (hAP : A P = 0)
      (hD : ProperRestriction N.ν A D) (a : ℤ) :
      D Q + a*(z+Θ Q) - (⌊D Q + a*(z+Θ Q)⌋ : ℝ) ≤ Θ Q := by
    let J := A + (a:ℝ) • (F.K + P.divisor)
    have hj : IntegralDiv J := Adjunction.divisorIntegral F P hA a
    have hj' : J P = 0 := by simp [J,hr.1,Prime.divisor,hAP]
    obtain ⟨V,hv,_⟩ := Comparison.restrictionExists hx N.comparison (hf J hj) hj'
    have hs : V = D + (a:ℝ) • (L + Θ) :=
      Adjunction.properUnique hx (rationalProper hv) (Adjunction.properLinear hD hg a)
    have hfr : Comparison.FractionBound J 0 := by
      intro T
      obtain ⟨u,hu⟩ := hj T
      simp [hu]
    have hb := Adjunction.fractionBound p N.comparison hx F G hr Q hc 0 J Θ V hrest hfr hj' hv
    rw [hs,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,hz] at hb
    exact hb
  have hzero : ProperRestriction N.ν 0 0 := by
    simpa using Adjunction.properSub hg hg
  obtain ⟨m,hm,heq⟩ := Adjunction.reciprocal _ (differentStrict hp hd K h hf N L Θ he Q) z
    (fun a => by simpa using hfrac 0 0 (fun _ => ⟨0,by simp⟩) rfl hzero a)
  refine ⟨m,hm,heq,fun R hR => ?_⟩
  have hRI := Comparison.primeIntegral R
  have hRP : R.divisor P = 0 := by simp [Prime.divisor,hR]
  obtain ⟨D,hD,_⟩ := Comparison.restrictionExists hx N.comparison (hf _ hRI) hRP
  have hsign := Adjunction.meetsRestriction N.comparison hx hD (Comparison.primeEffective R) Q
  obtain ⟨l,hl⟩ := Adjunction.multiple _ _ m hm heq z hsign.1
    (hfrac _ D hRI hRP (rationalProper hD))
  refine ⟨D,l,rationalProper hD,hl,?_⟩
  have hs : support R.divisor = R.locus := by simp [support,Prime.divisor]
  have hsign' := hsign.2
  change (0 < D Q ↔ N.ν Q.val ∈ support R.divisor) at hsign'
  rw [hl,hs,div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm),Nat.cast_pos] at hsign'
  exact hsign'

-- @supports Wal3 adj:marks
-- @proof adj:additive | 555 | hard
/-- With one fixed residue frame, changing the effective marking adds
the weighted sum of the proper restrictions of its components. -/
theorem markedVariation (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (hb : 0 ≤ B) (hP : B P = 0)
    (N : PrimeNormalization P) (L Θ Θ' : Divisor N.T)
    (h0 : IsDifferent N K 0 L Θ) (h1 : IsDifferent N K B L Θ')
    (G : Prime X → Divisor N.T)
    (hg : ∀ R ∈ B.support, ProperRestriction N.ν R.divisor (G R)) :
    Θ' = Θ + ∑ R ∈ B.support, B R • G R := by
  obtain ⟨K₀,_,hr₀,h₀⟩ := h0.2
  obtain ⟨K₁,_,hr₁,h₁⟩ := h1.2
  have hx := h.1.2.1.1
  have hdiff := Adjunction.properSub (Adjunction.properSub h₁ h₀)
    (Adjunction.residueProper N hx hr₀ hr₁)
  rw [show K₁ + P.divisor + B - (K₀ + P.divisor + 0) - (K₁-K₀) = B by abel,
      show L + Θ' - (L + Θ) - (L-L) = Θ'-Θ by abel] at hdiff
  exact (sub_eq_iff_eq_add'.mp
    (Adjunction.properUnique hx hdiff (Adjunction.sumRestriction B G hg)))

-- @proof Wal3 | 545 | hard
/-- Each coefficient of the different is one or (m − 1 + ∑ lᵢ bᵢ)/m for a
positive integer m and nonnegative integer weights on the boundary primes.
In the Q-factorial case a prime meeting the branch has positive weight. -/
theorem differentCoefficient (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : LC K (P.divisor + B)) (N : PrimeNormalization P)
    (L Θ : Divisor N.T) (hΘ : IsDifferent N K B L Θ) (Q : Prime N.T) :
    Θ Q = 1 ∨ ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧
      Θ Q = 1 - (1 - ∑ R ∈ B.support, (l R : ℝ) * B R) / m ∧
      (QFactorial X → ∀ R ∈ B.support, N.ν Q.val ∈ R.locus → 0 < l R) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases ((subLcDifferent hp hd K B h N L Θ hΘ).bound Q).eq_or_lt with he | ht
  · exact .inl he
  obtain ⟨_,F,G,hr,_,_,hrest⟩ := differentFrame N h.2.1.1 hΘ Q
  have hb : 0 ≤ B := by
    intro R
    by_cases hR : R = P
    · subst R
      exact hΘ.1.ge
    simpa [Prime.divisor,Finsupp.single_apply,hR,Ne.symm hR] using h.1 R
  obtain ⟨m,l,hm,h₁,h₂⟩ := Adjunction.Duality.markedFormula p h.2.1.1 N.comparison F G hr Q
    (Adjunction.codimensionOfPrime N.comparison F G Q).1 B hb hΘ.1 Θ hrest ht
  exact .inr ⟨m,l,hm,h₁,fun _ => h₂⟩

-- @supports pre:lcAdjunction
-- @proof adj:lower | 540 | hard
/-- At one codimension-one point of the normalization the local duality
comparison gives the lower bound on the different coefficient. -/
theorem differentNonnegative (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (N : PrimeNormalization P) (L Θ : Divisor N.T)
    (he : IsDifferent N K B L Θ) (Q : Prime N.T) : 0 ≤ Θ Q := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,F,G,hr,_,_,hrest⟩ := differentFrame N h.2.1.1 he Q
  have hb : 0 ≤ B := by
    intro R
    by_cases hR : R = P
    · subst R
      exact he.1.ge
    · simpa [Prime.divisor, Finsupp.single_apply, hR, Ne.symm hR] using h.1 R
  exact Adjunction.passedZero p N.comparison h.2.1.1 F G hr Q B Θ hrest hb

-- @proof pre:lcAdjunction | 535 | research
/-- Normalized adjunction along a unit prime of an lc boundary exists and gives
an effective lc different in the residue frame. -/
theorem lcAdjunction (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : LC K (P.divisor + B)) (hB : B P = 0) (N : PrimeNormalization P) :
    ∃ L Θ, IsDifferent N K B L Θ ∧ LC L Θ := by
  obtain ⟨K', L, hlin, hres, _⟩ := chooseResidueFrame hp hd K h.2.1.1 h.2.1.2.1 N
  obtain ⟨Θ, hrest⟩ := restrictAdjoint hp hd K B h hB N K' L hlin hres
  have he : IsDifferent N K B L Θ := ⟨hB, K', hlin, hres, hrest⟩
  exact ⟨L, Θ, he, differentNonnegative hp hd K B h N L Θ he,
    subLcDifferent hp hd K B h N L Θ he⟩

/-- Sections on the normalized unit branch lift through codimension two. -/
theorem unitLiftInTwo (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : Dlt K (P.divisor + B)) (hB : B P = 0) (N : PrimeNormalization P) :
    Adjunction.LiftInTwo N.comparison := by
  have : Fact p.Prime := ⟨hp⟩
  have hP' : (P.divisor + B) P = 1 := by simp [Prime.divisor,hB]
  have hbe : 0 ≤ B := by
    intro R
    by_cases hR : R = P
    · subst R; exact hB.ge
    simpa [Prime.divisor,hR,Ne.symm hR] using h.1.1 R
  obtain ⟨V,hs,hv⟩ := h.2
  have hV := (genericPoint_specializes P.val).mem_open V.isOpen
    (Adjunction.unitInOpen h.1.2.1 P hP' hv)
  obtain ⟨L,Θ,he,_⟩ := lcAdjunction hp hd K B h.1 hB N
  obtain ⟨hc,hc'⟩ := differentCentres hp K B h.1 N L Θ he V hV hv
  have hx := h.1.2.1.1
  have hin : Adjunction.LiftInTwo N.comparison := by
    intro x hp' hcod z hz
    by_cases hz0 : z = 0
    · exact ⟨0,.inl rfl,0,map_zero _,(map_zero (N.ν.stalkMap _).hom).trans hz0.symm⟩
    by_cases hq : ∃ Q : Prime N.T, N.comparison.ι Q.val = x
    case neg =>
      obtain ⟨b,_,hb⟩ := Adjunction.localConductor N.comparison hx x hcod hp' 0 rfl
      exact hb z hz0 fun Q hQ => (hq ⟨Q,hQ⟩).elim
    obtain ⟨Q,rfl⟩ := hq
    by_cases hgood : N.comparison.ι Q.val ∈ V
    · exact Adjunction.liftByStalk N.comparison Q
        (Adjunction.surjectiveOnCrossing N.n N.finite N.i N.closed N.image Q.val
          (hP'.trans_ne one_ne_zero) (hs _ hgood)) z (hz Q rfl)
    obtain ⟨_,F,G,hres,_,_,hrest⟩ := differentFrame N hx he Q
    have hzero : Adjunction.LocalRestriction N.comparison (N.comparison.ι Q.val) 0 0 :=
      ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
        fun _ _ => by simp,fun _ _ => by simp⟩
    refine Adjunction.surfaceLift p N.comparison hx F G hres _ hcod hp' B 0 _ (hzero.sub hrest)
      (fun R => by simpa using hbe R) z (fun R hR => ?_) rfl
    have hlt : Θ R < 1 := (hc.bound R).lt_of_ne fun hR' => hgood
      (hR ▸ (show N.comparison.ι R.val ∈ V from Adjunction.unitInOpen hc.1 R hR' hc'))
    simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply]
    linarith only [hlt,show (0:ℝ) ≤ ord R z by exact_mod_cast hz R hR]
  exact hin

-- @proof HW4.2.1 | 519 | research
/-- In the manuscript range the normalization of a rational Cartier unit prime of
a dlt pair is universally injective, hence a universal homeomorphism since it is
finite and surjective. -/
theorem unitNormalization (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : Dlt K (P.divisor + B)) (hB : B P = 0) (hP : QCartier P.divisor)
    (N : PrimeNormalization P) : UniversallyInjective N.n.f ∧ Function.Surjective N.n.f := by
  have hx := h.1.2.1.1
  have hin := unitLiftInTwo hp hd K B h hB N
  have hν := Adjunction.universalOfLift hp hx N.comparison hP hin
  refine ⟨((tfae_universallyInjective N.n.f).out 2 1).mp ?_,Resolution.surjective N.n⟩
  intro F hF g₁ g₂ hg
  change g₁ ≫ N.n.f = g₂ ≫ N.n.f at hg
  have hinj : ∀ (F : Type u) [Field F],
      Function.Injective (fun g : Spec (.of F) ⟶ N.T.S => g ≫ N.comparison.ι) :=
    ((tfae_universallyInjective N.comparison.ι).out 1 2).mp hν
  apply hinj F
  change g₁ ≫ N.n.f ≫ N.i = g₂ ≫ N.n.f ≫ N.i
  rw [← Category.assoc,← Category.assoc,hg]

-- @proof adj:marks | 5890 | hard
/-- On a Q-factorial plt pair, at each branch the bare different is one
minus the reciprocal of a positive integer. Every effective marked prime
meeting the branch contributes a positive integral multiple of that reciprocal,
even before the enlarged pair is known to be log canonical. -/
theorem markedDifferent (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (hb : 0 ≤ B) (hP : B P = 0)
    (N : PrimeNormalization P) (L Θ Θ' : Divisor N.T)
    (h0 : IsDifferent N K 0 L Θ) (h1 : IsDifferent N K B L Θ') (Q : Prime N.T) :
    ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧ Θ Q = 1 - 1 / (m : ℝ) ∧
      Θ' Q = Θ Q + (∑ R ∈ B.support, (l R : ℝ) * B R) / m ∧
      ∀ R ∈ B.support, (0 < l R ↔ N.ν Q.val ∈ R.locus) := by
  obtain ⟨m, hm, hΘ, hrestr⟩ := branchIndex hp hd K h hf N L Θ h0 Q
  have haux : ∀ R : Prime X, ∃ (D : Divisor N.T) (l : ℕ), R ∈ B.support →
      ProperRestriction N.ν R.divisor D ∧ D Q = (l : ℝ) / m ∧
        (0 < l ↔ N.ν Q.val ∈ R.locus) := by
    intro R
    by_cases hR : R ∈ B.support
    · have hne : R ≠ P := fun he => (Finsupp.mem_support_iff.mp hR) (he ▸ hP)
      obtain ⟨D, l, hl⟩ := hrestr R hne
      exact ⟨D, l, fun _ => hl⟩
    · exact ⟨0, 0, fun h' => (hR h').elim⟩
  choose G l hg using haux
  refine ⟨m, l, hm, hΘ, ?_, fun R hR => (hg R hR).2.2⟩
  rw [markedVariation hp hd K B h hf hb hP N L Θ Θ' h0 h1 G
    (fun R hR => (hg R hR).1), Finsupp.add_apply, Finset.sum_apply',
    Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro R hR
  rw [Finsupp.smul_apply, smul_eq_mul, (hg R hR).2.1, ← mul_div_assoc, mul_comm]

omit alg ch in
theorem reducedPrime (P : Prime X) : ∃ N : PrimeNormalization P, Set.range N.ν = P.locus := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({P.val} : Set X.S))
  let i := I.subschemeι
  have e : Set.range i = closure {P.val} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (e.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have hi := Resolution.finiteProjective (X := X) i
  let R : Variety k := ⟨I.subscheme,i ≫ X.toSpec,Resolution.quasiProjective_comp i hi⟩
  obtain ⟨T,n,hn,hf⟩ := Resolution.normalization R
  let N : PrimeNormalization P := ⟨R,T,i,inferInstance,rfl,e,n,hf,hn⟩
  refine ⟨N,?_⟩
  change Set.range (n.f ≫ i) = P.locus
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
    (Resolution.surjective n),Set.image_univ]
  exact e

theorem doubleInOpenPositive (hp : p.Prime) {K A : Divisor X}
    (h : LC K A) {V : X.S.Opens} (hv : Adjunction.ContainsZeroCentres K A V)
    (x : X.S) (hc : Order.coheight x = 2) (P R : Prime X)
    (hP : A P = 1) (hR : A R = 1) (hp' : x ∈ P.locus) (hr : x ∈ R.locus)
    (hne : P ≠ R) : x ∈ V := by
  have : Fact p.Prime := ⟨hp⟩
  let B := A-P.divisor
  have he : A = P.divisor+B := by unfold B; abel
  have hb : B P = 0 := by simp [B,Prime.divisor,hP]
  have hbr : B R = 1 := by simp [B,Prime.divisor,hR,hne]
  have hB : 0 ≤ B := by
    intro T
    by_cases ht : P = T
    · subst T; exact hb.ge
    simpa [B,Prime.divisor,ht] using h.1 T
  have hV := (genericPoint_specializes P.val).mem_open V.isOpen
    (Adjunction.unitInOpen h.2.1 P hP hv)
  have hx := h.2.1.1
  rw [he] at h hv
  obtain ⟨N,hN⟩ := reducedPrime P
  obtain ⟨y,rfl⟩ := (show x ∈ Set.range N.ν by rwa [hN])
  obtain ⟨M,L,hl,hr',_⟩ := simpleFrame K hx h.2.1.2.1 N
  obtain ⟨Θ,hg⟩ := adjointRestriction K B h hb N M L hl hr'
  have hΘ : IsDifferent N K B L Θ := ⟨hb,M,hl,hr',hg⟩
  obtain ⟨hL,hv'⟩ := differentCentres hp K B h N L Θ hΘ V hV hv
  by_contra hn
  apply Adjunction.noUnitLift hx N.comparison y R hr
  by_cases hq : ∃ Q : Prime N.T, N.ν Q.val = N.ν y
  case neg =>
    obtain ⟨_,_,hl⟩ := Adjunction.localConductor N.comparison hx _ hc
      (specializes_iff_mem_closure.mpr hp') (-R.divisor) (by simp [Prime.divisor,Ne.symm hne])
    exact hl 1 one_ne_zero (fun Q hQ => (hq ⟨Q,hQ⟩).elim)
  obtain ⟨Q,hQ⟩ := hq
  obtain ⟨_,F,G,hres,_,_,hrest⟩ := differentFrame N hx hΘ Q
  rw [hQ] at hrest
  refine Adjunction.strictDisjoint p hx N.comparison _ hc hp' R hne.symm hr hB hbr F G hres Θ
    hrest (fun T hT => (hL.bound T).lt_of_ne (fun hT' => hn ?_))
  change N.ν T.val = N.ν y at hT
  rw [← hT]
  exact Adjunction.unitInOpen hL.1 T hT' hv'

theorem doubleInOpen (hp : p.Prime) (hd : InRange p X) {K A : Divisor X}
    (h : LC K A) {V : X.S.Opens} (hv : Adjunction.ContainsZeroCentres K A V)
    (x : X.S) (hc : Order.coheight x = 2) (P R : Prime X)
    (hP : A P = 1) (hR : A R = 1) (hp' : x ∈ P.locus) (hr : x ∈ R.locus)
    (hne : P ≠ R) : x ∈ V := by
  exact doubleInOpenPositive hp h hv x hc P R hP hR hp' hr hne

private theorem floorOnBranch (hp : p.Prime) (hd : InRange p X)
    {K B : Divisor X} (h : Dlt K (P.divisor+B)) (hb : B P = 0)
    (hf : QFactorial X) (N : PrimeNormalization P) {L Θ : Divisor N.T}
    (hΘ : IsDifferent N K B L Θ) (Q : Prime N.T) (R : Prime X)
    (hr : B R = 1) (hm : N.ν Q.val ∈ R.locus) : Θ Q = 1 := by
  have he : 0 ≤ B := by
    intro T
    by_cases hT : T = P
    · subst T; exact hb.ge
    simpa [Prime.divisor,hT,Ne.symm hT] using h.1.1 T
  have hplt := Comparison.Floors.plt hf h P.divisor (Comparison.primeEffective P)
    (le_add_of_nonneg_right he) P (fun T hT => by simp [Prime.divisor,Ne.symm hT])
  obtain ⟨K',hl,hr',_⟩ := hΘ.2
  obtain ⟨Θ₀,hrest⟩ := restrictAdjoint hp hd K 0 (by simpa using hplt.1) rfl N K' L hl hr'
  obtain ⟨m,l,hm',hθ,hθ',hpos⟩ := markedDifferent hp hd K B hplt hf he hb N L Θ₀ Θ
    ⟨rfl,K',hl,hr',hrest⟩ hΘ Q
  have hr' := Finsupp.mem_support_iff.mpr (hr.trans_ne one_ne_zero)
  have hlr : 1 ≤ (l R : ℝ) := by exact_mod_cast (hpos R hr').mpr hm
  have hlo : 1 ≤ ∑ T ∈ B.support,(l T : ℝ)*B T :=
    le_trans (by rw [hr,mul_one]; exact hlr)
      (Finset.single_le_sum (f := fun T => (l T : ℝ)*B T)
        (fun T _ => mul_nonneg (Nat.cast_nonneg _) (he T)) hr')
  refine le_antisymm ((subLcDifferent hp hd K B h.1 N L Θ hΘ).bound Q) ?_
  rw [hθ',hθ]
  linarith only [div_le_div_of_nonneg_right hlo (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

-- @proof HW4.2.2 | 522 | research
/-- On a Q-factorial dlt pair the normalized different is dlt, klt in the plt
case, and its strata are precisely the proper strata inside the unit prime. -/
theorem dltAdjunction (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : Dlt K (P.divisor + B)) (hB : B P = 0) (hf : QFactorial X)
    (N : PrimeNormalization P) (L Θ : Divisor N.T) (hΘ : IsDifferent N K B L Θ) :
    Dlt L Θ ∧ (Plt K (P.divisor + B) → KltPair L Θ) ∧
    (∀ Z : Set N.T.S, Stratum Θ Z ↔ Stratum (P.divisor + B) (N.ν '' Z) ∧
      N.ν '' Z ⊂ P.locus) ∧
    FloorLocus Θ = N.ν ⁻¹' FloorLocus B := by
  have hx := h.1.2.1.1
  have hqc : QCartier P.divisor := hf _ (Comparison.primeIntegral P)
  obtain ⟨hun,hsurj⟩ := unitNormalization hp hd K B h hB hqc N
  have hi := N.closed
  have hf' : AlgebraicGeometry.IsFinite N.ν := N.comparison.finite
  have hin' : Function.Injective N.n.f ∧ ∀ x, (N.n.f.residueFieldMap x).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective N.n.f).out 1 3).mp hun
  have hin : Function.Injective N.ν := N.i.isClosedEmbedding.injective.comp hin'.1
  have him : Set.range N.ν = P.locus := by
    rw [PrimeNormalization.ν,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      Set.range_eq_univ.mpr hsurj,Set.image_univ]
    exact N.image
  have hd' : InRange p N.T := by
    obtain ⟨_,_,_,⟨d,_,_,_,_,_,_,_,_,_,hX,hY⟩,_⟩ := hΘ
    refine ⟨hd.1,hY.1.trans_lt ?_⟩
    have hdim := hd.2
    rw [hX.1,Nat.cast_succ] at hdim
    exact (le_add_of_nonneg_right zero_le_one).trans_lt hdim
  obtain ⟨V,hV,hzero⟩ := h.2
  have hv := (genericPoint_specializes P.val).mem_open V.isOpen
    (Adjunction.unitInOpen h.1.2.1 P (by simp [Prime.divisor,hB]) hzero)
  obtain ⟨hc,hc'⟩ := differentCentres hp K B h.1 N L Θ hΘ V hv hzero
  have hlc : LC L Θ := ⟨differentNonnegative hp hd K B h.1 N L Θ hΘ,hc⟩
  have hcalc (Q : Prime N.T) (hq : N.ν Q.val ∈ V) :=
    show (Θ Q ≠ 0 → N.ν Q.val ∈ support B) ∧
        ∀ R : Prime X, B R ≠ 0 → N.ν Q.val ∈ R.locus → Θ Q = B R by
      obtain ⟨_,F,G,hres,_,_,hr⟩ := differentFrame N hx hΘ Q
      exact Adjunction.crossingValues N.n N.finite N.i N.closed N.image N.comparison rfl hx
        F G hres Q hB (hV _ hq) hr
  have hdlt : Dlt L Θ := by
    refine ⟨hlc,N.ν ⁻¹ᵁ V,fun y hy => ?_,hc'⟩
    exact Adjunction.crossingSnc N.n N.finite N.i N.closed N.image N.comparison rfl y hB
      (hV _ hy) (fun Q hQ hq => (hcalc Q (hq.mem_open (N.ν ⁻¹ᵁ V).isOpen hy)).1 hQ)
  have hk (hp' : Plt K (P.divisor+B)) : KltPair L Θ := by
    refine Adjunction.kltOfPositive hlc fun Y hy a E hE => ?_
    obtain ⟨U,hU,hz,hn⟩ := Adjunction.noZeroFromPlt N.comparison hin hp' a E
    exact hn ((differentCentres hp K B h.1 N L Θ hΘ U hU hz).2 Y hy a E hE)
  have hsep (R : Prime X) (hr : B R = 1) (Q T : Prime N.T)
      (hQ : N.ν Q.val ∈ R.locus) (hT : N.ν T.val ∈ R.locus) (y : N.T.S)
      (hq : y ∈ Q.locus) (ht : y ∈ T.locus) : Q = T := by
    have hne : R ≠ P := fun h => one_ne_zero (hr.symm.trans (h.symm ▸ hB))
    obtain ⟨D,hD,_⟩ := Comparison.restrictionExists hx N.comparison
      (hf _ (Comparison.primeIntegral R)) (by simp [Prime.divisor,hne])
    have hdR (S : Prime N.T) : 0 ≤ D S ∧ (D S ≠ 0 ↔ N.ν S.val ∈ R.locus) := by
      obtain ⟨he,he'⟩ := Adjunction.meetsRestriction N.comparison hx hD
        (Comparison.primeEffective R) S
      refine ⟨he,(ne_iff_lt_or_gt.trans (or_iff_right (not_lt_of_ge he))).trans (he'.trans ?_)⟩
      simp [support,Prime.divisor,PrimeNormalization.comparison]
    have hq' : QCartier D := by
      obtain ⟨m,hm,_,hm',_⟩ := hD
      exact ⟨m,hm,hm'⟩
    refine Adjunction.disjointOfNoDouble hp N.normal (fun S => (hdR S).1) hq' ?_ y Q T
      ((hdR Q).2.mpr hQ) ((hdR T).2.mpr hT) hq ht
    intro z hz Q' T' hq' ht' hzq hzt
    have h₁ := (hdR Q').2.mp hq'
    have h₂ := (hdR T').2.mp ht'
    by_cases he : Q' = T'
    · exact he
    have hv' : N.ν z ∈ V := doubleInOpen hp hd' hlc hc' z hz Q' T'
      (floorOnBranch hp hd h hB hf N hΘ Q' R hr h₁)
      (floorOnBranch hp hd h hB hf N hΘ T' R hr h₂) hzq hzt he
    exact Adjunction.crossingUnique N.n N.finite N.i N.closed N.image N.comparison rfl z
      hB (hV _ hv') R (hr.trans_ne one_ne_zero) Q' T' h₁ h₂ hzq hzt
  have hinc : Adjunction.BranchIncidence N.ν P B Θ := by
    refine ⟨hin,N.ν.isClosedMap,him,hB,fun Q hQ => ?_,fun R hR y hy => ?_,hsep⟩
    · have hv' : N.ν Q.val ∈ V := Adjunction.unitInOpen hc.1 Q hQ hc'
      obtain ⟨R,hR,hR'⟩ := Set.mem_iUnion₂.mp ((hcalc Q hv').1 (hQ.trans_ne one_ne_zero))
      exact ⟨R,((hcalc Q hv').2 R (Finsupp.mem_support_iff.mp hR) hR').symm.trans hQ,hR'⟩
    · have hne : P ≠ R := fun h => one_ne_zero (hR.symm.trans (h ▸ hB))
      obtain ⟨Q,hQ,hq⟩ := Adjunction.branchThrough hx N.normal P R hne
        (hf _ (Comparison.primeIntegral R)) N.ν him.ge y
        (him ▸ Set.mem_range_self y) hy
      exact ⟨Q,floorOnBranch hp hd h hB hf N hΘ Q R hR hQ,hQ,hq⟩
  exact ⟨hdlt,hk,hinc.strata,hinc.floor⟩

-- @proof adj:ambient | 5891 | standard
/-- Klt adjunction to a plt prime forces the coefficient of each marked
component meeting it to be strictly below one. -/
theorem meetingCoefficient (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (hb : 0 ≤ B) (hP : B P = 0)
    (N : PrimeNormalization P) (L Θ : Divisor N.T)
    (h1 : IsDifferent N K B L Θ) (hk : KltPair L Θ)
    (R : Prime X) (hm : (P.locus ∩ R.locus).Nonempty) : B R < 1 := by
  by_cases hz : B R = 0
  · rw [hz]; exact zero_lt_one
  have hn : P ≠ R := fun he => hz (he ▸ hP)
  have hR : QCartier R.divisor := by
    apply hf
    intro S
    by_cases he : R = S
    · exact ⟨1, by simp [Prime.divisor, he]⟩
    · exact ⟨0, by simp [Prime.divisor, he]⟩
  have hsurj : P.locus ⊆ Set.range N.ν := by
    rw [← N.image]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := Resolution.surjective N.n x
    exact ⟨y, rfl⟩
  obtain ⟨Q, hQR⟩ := Adjunction.branchMeetsPrime h.1.2.1.1 N.normal P R hn hR N.ν hsurj hm
  obtain ⟨K', hl, hr, _⟩ := h1.2
  obtain ⟨Θ₀, hΘ₀⟩ := restrictAdjoint hp hd K 0 (by simpa using h.1) rfl N K' L hl hr
  have h0 : IsDifferent N K 0 L Θ₀ := ⟨rfl, K', hl, hr, hΘ₀⟩
  obtain ⟨m, l, hm', hbare, hsum, hpos⟩ := markedDifferent hp hd K B h hf hb hP N L Θ₀ Θ h0 h1 Q
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm'
  have hlt := kltBelowOne L Θ hk Q
  rw [hsum, hbare] at hlt
  have hs : (∑ S ∈ B.support, (l S : ℝ) * B S) < 1 := by
    apply (div_lt_div_iff_of_pos_right hmpos).mp
    linarith
  have hrB := Finsupp.mem_support_iff.mpr hz
  have hpw : (1 : ℝ) ≤ l R := by exact_mod_cast (hpos R hrB).mpr hQR
  calc
    B R ≤ (l R : ℝ) * B R := le_mul_of_one_le_left (hb R) hpw
    _ ≤ ∑ S ∈ B.support, (l S : ℝ) * B S :=
      Finset.single_le_sum (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hb S)) hrB
    _ < 1 := hs

-- @proof adj:normal | 560 | research
/-- On a Q-factorial dlt source, normalization of a unit prime is an
isomorphism near each of its codimension-one points. -/
theorem normalAlongBranches (hp : p.Prime) (hd : InRange p X) (K B : Divisor X)
    (h : Dlt K (P.divisor+B)) (hb : B P = 0) (hf : QFactorial X)
    (N : PrimeNormalization P) (Q : Prime N.S) :
    ∃ V : N.S.S.Opens, Q.val ∈ V ∧ IsIso (N.n.f ∣_ V) := by
  have : Fact p.Prime := ⟨hp⟩
  have he : P.divisor ≤ P.divisor + B := le_add_of_nonneg_right (by
    intro R
    by_cases hR : R = P
    · subst R; exact hb.ge
    simpa [Prime.divisor,hR,Ne.symm hR] using h.1.1 R)
  have hplt := Comparison.Floors.plt hf h P.divisor (Comparison.primeEffective P) he P
    (fun R hR => by simp [Prime.divisor,Ne.symm hR])
  obtain ⟨K',L,hl,hr,_⟩ := chooseResidueFrame hp hd K h.1.2.1.1 h.1.2.1.2.1 N
  obtain ⟨Θ,hg⟩ := restrictAdjoint hp hd K 0 (by simpa using hplt.1) rfl N K' L hl hr
  have hdif : IsDifferent N K 0 L Θ := ⟨rfl,K',hl,hr,hg⟩
  obtain ⟨T,hT⟩ := Adjunction.primeAt N.n N.finite Q
  obtain ⟨_,F,G,hres,_,_,hrest⟩ := differentFrame N h.1.2.1.1 hdif T
  refine Adjunction.normalOfLift h.1.2.1.1 N.normal N.n N.finite N.i N.closed N.comparison rfl Q.val ?_
  have heq : N.comparison.ι T.val = N.i Q.val := congrArg N.i hT
  rw [← heq]
  exact Adjunction.regularFromStrict p N.comparison h.1.2.1.1 F G hres T Θ hrest
    (differentStrict hp hd K hplt hf N L Θ hdif)

omit ch in
-- @proof TanS | 857 | standard
/-- A small projective birational morphism of normal varieties is an isomorphism
near every point of codimension at most two and near every regular point. -/
theorem smallIsoAt (a : Modification W X) (hw : IsNormal W.S) (hx : IsNormal X.S)
    (h : Small a) (x : X.S)
    (hc : Order.coheight x ≤ 2 ∨ IsRegularLocalRing (X.S.presheaf.stalk x)) :
    ∃ V : X.S.Opens, x ∈ V ∧ IsIso (a.f ∣_ V) := by
  exact Adjunction.isoSmall a hx h x hc

end BCHM
end
end
