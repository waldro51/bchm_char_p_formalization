module

public import BCHM.Session5.Universal
public import BCHM.Session5.MovField
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Passing to the closure of a generic member after a change of parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y T B W : Variety k}
attribute [local instance] Variety.scalars

theorem finiteOnCurve (C : Curve X) (Z : Set C.T.S) (hz : IsClosed Z)
    (hne : Z ≠ Set.univ) : Z.Finite := by
  let O : C.T.S.Opens := ⟨Zᶜ,hz.isOpen_compl⟩
  have ho : genericPoint C.T.S ∈ O := by
    exact fun h => hne (Set.eq_univ_of_forall fun x => (genericPoint_specializes x).mem_closed hz h)
  have : Nonempty O := ⟨⟨_,ho⟩⟩
  have := C.T.compact
  have : AlgebraicGeometry.IsNoetherian C.T.S := {}
  refine (Stacks.Chow.finite_notMem_coheight_eq_one O).subset fun x hx => ⟨fun h => h hx,?_⟩
  have hd : Order.krullDim C.T.S = 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C.T.S))]
    exact C.dim
  refine le_antisymm (WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans hd.le))
    (Order.one_le_iff_ne_zero.mpr fun he => ?_)
  have h := Order.coheight_eq_zero.mp he (Scheme.le_iff_specializes.mpr (genericPoint_specializes x))
  exact ho ((Scheme.le_iff_specializes.mp h).mem_closed hz hx)

private theorem quasiFiniteStalk {P Q : Scheme.{u}} (f : P ⟶ Q) {x : P} {y : Q}
    (h : f x = y) (hq : f.QuasiFiniteAt x) :
    ∃ r : Q.presheaf.stalk y →+* P.presheaf.stalk x, r.QuasiFinite ∧
    Spec.map (CommRingCat.ofHom r) ≫ Q.fromSpecStalk y = P.fromSpecStalk x ≫ f := by
  subst y
  exact ⟨(f.stalkMap x).hom,hq,Scheme.SpecMap_stalkMap_fromSpecStalk f⟩

theorem infiniteMember {g : W.S ⟶ Y.S} (hg : ProjectiveOver g)
    {p : Y.F →ₐ[k] W.F} (hp : FieldMap g p)
    (t : W.F) (ht : ¬ IsAlgebraic p.fieldRange t) (y : Y.S) :
    (g ⁻¹' {y}).Infinite := by
  have := isProper_of_isProjectiveMorphism g hg.1
  have hc := g.isClosedMap.isClosed_range
  obtain ⟨x,rfl⟩ := (genericPoint_specializes y).mem_closed hc ⟨_,hp.generic⟩
  intro hf
  have : Finite (g.fiber (g x)) := by
    have : Finite (g ⁻¹' {g x}) := hf.to_subtype
    exact Finite.of_equiv _ (g.fiberHomeo (g x)).toEquiv.symm
  have : DiscreteTopology (g.fiber (g x)) := inferInstance
  have hq : g.QuasiFiniteAt x :=
    Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  have hη : g.QuasiFiniteAt (genericPoint W.S) :=
    (genericPoint_specializes x).mem_open g.isOpen_quasiFiniteAt hq
  obtain ⟨r,hr,he⟩ := quasiFiniteStalk g hp.generic hη
  have heq : r = p.toRingHom := by
    have h : CommRingCat.ofHom r = CommRingCat.ofHom p.toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono (Y.S.fromSpecStalk (genericPoint Y.S))).mp
      exact he.trans hp
    exact congrArg CommRingCat.Hom.hom h
  rw [heq] at hr
  let := p.toRingHom.toAlgebra
  have : Algebra.QuasiFinite Y.F W.F := hr
  have : Module.Finite Y.F W.F := Module.Finite.of_quasiFinite
  apply ht
  exact (Algebra.IsAlgebraic.isAlgebraic (R := Y.F) t).ringHom_of_comp_eq
    p.equivFieldRange.toRingEquiv.toRingHom (RingHom.id W.F) p.equivFieldRange.injective rfl

set_option maxHeartbeats 1000000 in
theorem liftParameterMember [IsAlgClosed k] {g : T.S ⟶ B.S} (hg : ProjectiveOver g)
    (d : Y.S ⟶ B.S) (hd : ProjectiveOver d) (i : W.S ⟶ pullback g d) [IsClosedImmersion i]
    (y : Y.S) (hy : IsClosed ({y} : Set Y.S))
    (hinf : ((i ≫ pullback.snd g d) ⁻¹' {y}).Infinite)
    (C : Curve T) (hc : Set.range C.f = g ⁻¹' {d y}) :
    ∃ l : C.T.S ⟶ W.S, l ≫ i ≫ pullback.fst g d = C.f ∧
      Set.range l = (i ≫ pullback.snd g d) ⁻¹' {y} := by
  let p := pullback.fst g d
  let q := pullback.snd g d
  have he : Set.range C.f = p '' (Set.univ ∩ (q ⁻¹' {y})) := by
    rw [hc,Set.univ_inter]
    ext z
    constructor
    · intro hz
      obtain ⟨w,h₁,h₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := d) z y hz
      exact ⟨w,h₂,h₁⟩
    · rintro ⟨w,hw,rfl⟩
      exact (congrArg (fun l : pullback g d ⟶ B.S => l w) pullback.condition).trans
        (congrArg d (show q w = y from hw))
  obtain ⟨j,hj,hr⟩ := overClosedParameter hg d hd.2 _ y hy C he
  rw [Set.univ_inter] at hr
  let Z := j ⁻¹' Set.range i
  have hz : Z = Set.univ := by
    by_contra hn
    have hf := finiteOnCurve C Z (i.isClosedEmbedding.isClosed_range.preimage j.continuous) hn
    apply hinf
    refine ((hf.image j).preimage i.isClosedEmbedding.injective.injOn).subset fun w hw => ?_
    obtain ⟨u,hu⟩ := hr.ge (show i w ∈ q ⁻¹' {y} from hw)
    exact ⟨u,show j u ∈ Set.range i from ⟨w,hu.symm⟩,hu⟩
  obtain ⟨l,hl⟩ := factorReduced i j (by
    rintro _ ⟨x,rfl⟩
    exact hz.ge (Set.mem_univ x))
  refine ⟨l,by rw [← Category.assoc,hl,hj],?_⟩
  have he' (u : C.T.S) : i (l u) = j u := congrArg (fun m : C.T.S ⟶ pullback g d => m u) hl
  ext w
  constructor
  · rintro ⟨u,rfl⟩
    change i (l u) ∈ q ⁻¹' {y}
    rw [he',← hr]
    exact Set.mem_range_self _
  · intro hw
    obtain ⟨u,hu⟩ := hr.ge (show i w ∈ q ⁻¹' {y} from hw)
    exact ⟨u,i.isClosedEmbedding.injective ((he' u).trans hu)⟩

end BCHM.NR
end
