module

public import BCHM.Session5.StrictCompact
public import BCHM.Session5.FieldRational
public import BCHM.Session5.OpenBig
public import BCHM.Session5.DropClasses
import BCHM.Session1.ProjectiveAmple
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Abel

/-! Relative effectivity can be checked on a dense open of the base.
Testing it after an ample perturbation gives the comparison for bigness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.NV.CompactPair.Model
open Session1
variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {Z : Closeds X.S} (M : Model π Z)

theorem horizontal (Q : Prime X) :
    M.g (primeInclusion M.i Q).val = M.g (genericPoint M.T.S) ↔
      π Q.val = π (genericPoint X.S) := by
  have h (x : X.S) : M.g (M.i x) = M.j (π x) :=
    congrArg (fun f : X.S ⟶ M.V.S => f x) M.comm
  change M.g (M.i Q.val) = _ ↔ _
  rw [← genericPoint_eq_of_isOpenImmersion M.i,h,h,M.j.isOpenEmbedding.injective.eq_iff]

theorem generic_iff (A : Divisor M.T) :
    GenericEffective M.g A ↔ GenericEffective π (openDiv M.i A) := by
  have : IsDominant M.i :=
    ⟨M.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  constructor
  · rintro ⟨n,c,f,hf,h⟩
    refine ⟨n,c,fun l => dominantFunctionFieldMap M.i (f l),
      fun l => (map_ne_zero _).mpr (hf l),fun Q hQ => ?_⟩
    have he := h _ ((M.horizontal Q).mpr hQ)
    simp only [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact he
  · rintro ⟨n,c,f,hf,h⟩
    choose u hu using fun l => openField M.i (f l)
    refine ⟨n,c,u,fun l ht => hf l (by rw [← hu,ht,map_zero]),fun P hP => ?_⟩
    have hr : P.val ∈ Set.range M.i := by
      apply M.full
      refine ⟨π (genericPoint X.S),?_⟩
      rw [hP,← genericPoint_eq_of_isOpenImmersion M.i]
      exact (congrArg (fun f : X.S ⟶ M.V.S => f (genericPoint X.S)) M.comm).symm
    obtain ⟨Q,rfl⟩ := primeOnOpen M.i P hr
    have he := h Q ((M.horizontal Q).mp hP)
    simp only [← hu,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at he
    exact he

theorem effective_iff (hx : IsNormal X.S) (A : Divisor M.T) :
    EffectiveOver M.g A ↔ EffectiveOver π (openDiv M.i A) :=
  ⟨fun h => ((M.generic_iff A).mp h.generic).effective hx,
    fun h => ((M.generic_iff A).mpr h.generic).effective M.normal⟩

variable [IsAlgClosed k]

theorem big (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (A : Divisor M.T) (ha : Big π (openDiv M.i A)) : Big M.g A := by
  obtain ⟨H,hH,_⟩ := effectiveAmple M.normal M.projective
  obtain ⟨D,hD,hda⟩ := ha
  obtain ⟨ε,hε,hpert⟩ := ampleOpen π hπ hx D (openDiv M.i H) hD
    (realCartier (openCartier M.i hH.1).2.1)
  obtain ⟨t,ht,ht'⟩ := exists_between hε
  have hb : Big π (openDiv M.i (A - t • H)) := by
    refine ⟨_,hpert (-t) (by rw [abs_neg,abs_of_pos ht]; exact ht'),?_⟩
    rw [neg_smul,← sub_eq_add_neg]
    intro P
    simp only [openDiv_apply,Finsupp.sub_apply,Finsupp.smul_apply]
    exact sub_le_sub (hda P) le_rfl
  obtain ⟨E,hE,he⟩ := (M.effective_iff hx _).mpr (Session5.bigEffective hx hb)
  refine ⟨A-E,Session5.ampleTransfer M.projective M.normal
    (scalePositive (ampleOfCartier hH) ht) (he.congrDiff ?_),sub_le_self _ hE⟩
  abel

theorem pseudo (hx : IsNormal X.S) (A : Divisor M.T) (hc : RCartier A)
    (ha : PseudoEffective π (openDiv M.i A)) : PseudoEffective M.g A := by
  obtain ⟨H,hH,_⟩ := effectiveAmple M.normal M.projective
  have hh := ampleChartOpen M.i M.j M.comm M.full hH
  refine pseudoFromEffective M.projective M.normal hc (realCartier hH.1) (fun t ht =>
    (M.effective_iff hx _).mpr (Session5.bigEffective hx ?_))
  have e : openDiv M.i (A + t • H) = openDiv M.i A + t • openDiv M.i H := by
    ext P
    simp only [openDiv_apply,Finsupp.add_apply,Finsupp.smul_apply]
  rw [e]
  exact ha.2 _ (ampleOfCartier hh) t ht

end BCHM.NV.CompactPair.Model
end
