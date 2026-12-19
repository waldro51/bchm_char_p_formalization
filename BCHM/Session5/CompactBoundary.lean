module

public import BCHM.Session5.CompactPositive
import BCHM.Session3.Crossings
import BCHM.Session3.Frames
import BCHM.Session2.DilutionRegular
import BCHM.Session5.DesErrors
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Linarith

/-! A strict compactification carries an extension of the pair with
zero boundary coefficients at infinity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.NV.CompactPair.Model
variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {Z : Closeds X.S} (M : Model π Z)
attribute [local instance] Variety.scalars

theorem dimension : topologicalKrullDim M.T.S = topologicalKrullDim X.S := by
  have : IsDominant M.i :=
    ⟨M.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let e : M.T.F ≃ₐ[k] X.F := AlgEquiv.ofCommutes
    (RingEquiv.ofBijective (dominantFunctionFieldMap M.i)
      ⟨(dominantFunctionFieldMap M.i).injective,openField M.i⟩) (openConstants M.i M.scalars)
  rw [M.T.genericDimension.2,e.trdeg_eq,← X.genericDimension.2]

theorem extendCanonical [PerfectField k] {K : Divisor X} (hK : IsCanonical K) :
    ∃ L : Divisor M.T, IsCanonical L ∧ openDiv M.i L = K := by
  have : IsDominant M.i :=
    ⟨M.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  obtain ⟨L,hL⟩ := canonicalExists M.T M.normal
  obtain ⟨t,ht⟩ := canonicalRatio K (openDiv M.i L) hK (openCanonical M.i M.scalars hL)
  obtain ⟨s,rfl⟩ := openField M.i t
  have hs : s ≠ 0 := (map_ne_zero_iff _ (dominantFunctionFieldMap M.i).injective).mp ht.1
  obtain ⟨F,hF,_⟩ := principalExists s hs
  refine ⟨L+F,hL.changeFrame hF,?_⟩
  ext P
  have e := ht.2 P
  rw [Finsupp.sub_apply,openDiv_apply,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at e
  rw [openDiv_apply,Finsupp.add_apply,hF.2,add_comm]
  exact (sub_eq_iff_eq_add.mp e).symm

def extend (B : Divisor X) : Divisor M.T := Finsupp.embDomain (primeInclusion M.i) B

theorem restrict_extend (B : Divisor X) : openDiv M.i (M.extend B) = B :=
  Finsupp.ext fun P => Finsupp.embDomain_apply_self _ _ P

theorem extend_support {B : Divisor X} (hb : support B ⊆ Z) :
    support (M.extend B) ⊆ M.B := by
  simp only [support,Set.iUnion_subset_iff]
  intro P hP
  rw [extend,Finsupp.support_embDomain] at hP
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_map.mp hP
  exact closure_minimal (Set.singleton_subset_iff.mpr
    (M.contains Q.val (hb (Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure rfl⟩)))) M.B.isClosed

theorem extend_bounds {B : Divisor X} (hb : 0 ≤ B) (h : ∀ P, B P < 1) (P : Prime M.T) :
    0 ≤ M.extend B P ∧ M.extend B P < 1 := by
  by_cases hp : P ∈ Set.range (primeInclusion M.i)
  · obtain ⟨Q,rfl⟩ := hp
    rw [extend,Finsupp.embDomain_apply_self]
    exact ⟨hb Q,h Q⟩
  rw [extend,Finsupp.embDomain_of_notMem_range _ _ _ hp]
  exact ⟨le_rfl,zero_lt_one⟩

theorem klt [IsAlgClosed k] (hs : ∀ x, StrictAt X.S Z x)
    {K B : Divisor X} (h : KltPair K B) (hb : support B ⊆ Z)
    {L : Divisor M.T} (hL : IsCanonical L) : KltPair L (M.extend B) := by
  have hh := (kltOnResolution K B h.1 (Modification.identity X) h.1.1 K B h.1.2.1
    (fun _ _ he => congrArg K (Subtype.ext he)) (pullsIdentity h.1.1 h.1.2.2)
    (fun x => Session3.sncAtOfStrictAt finiteOrderSupport h.1.1 Z B hb x (hs x))).mp h.2.2
  have hs' : SubPair L (M.extend B) :=
    ⟨M.normal,hL,Dilution.realCartierOnRegular M.normal (fun x => (M.strict x).1) _⟩
  refine ⟨hs',fun P => (M.extend_bounds h.2.1 hh P).1,?_⟩
  exact (kltOnResolution _ _ hs' (Modification.identity M.T) M.normal L _ hL
    (fun _ _ he => congrArg L (Subtype.ext he)) (pullsIdentity M.normal hs'.2.2)
    (fun x => Session3.sncAtOfStrictAt finiteOrderSupport M.normal M.B _
      (M.extend_support hb) x (M.strict x))).mpr fun P => (M.extend_bounds h.2.1 hh P).2

end BCHM.NV.CompactPair.Model
end
