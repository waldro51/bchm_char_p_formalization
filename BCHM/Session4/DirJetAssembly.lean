module

public import BCHM.Session4.StageThresholdAmple
public import BCHM.Session4.DirJetCompare
import BCHM.Session4.StageNefPull
import BCHM.Session4.RegularBlowup
import BCHM.Applications
import BCHM.Session2.ResolutionLocus
import BCHM.Session2.ResolutionIdeal
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] {W X Y Z U : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X}

/-- Pullback of ideal generators realizes the divisor pullback on
the common model. The two generators at each stalk are associates. -/
theorem jetPullIdeal (a : Modification W X)
    {I : X.S.IdealSheafData} {D : Divisor X} (h : IdealDivisor I D) :
    ∃ G, PullsTo a D G ∧ IdealDivisor (I.comap a.f) G := by
  have hi (x : X.S) : InvertibleAt I x := by
    obtain ⟨A,hx,t,ht,he⟩ := h x
    have : Nonempty A.val := ⟨⟨x,hx⟩⟩
    have : IsDomain Γ(X.S,A.val) := IsIntegral.component_integral _
    exact ⟨A,hx,t,mem_nonZeroDivisors_iff_ne_zero.mpr (fun hz => he.1
      (by rw [hz,map_zero,map_zero])),ht⟩
  obtain ⟨G,hG⟩ := idealDivisorExists _ (Resolution.invertible_pull a I hi)
  refine ⟨G,fun P => ?_,hG⟩
  obtain ⟨A,ha,t,hit,ht⟩ := h (a.f P.val)
  obtain ⟨B,hb,s,his,hs⟩ := hG P.val
  let t₀ := X.S.presheaf.germ A.val (a.f P.val) ha t
  let u := algebraMap (X.S.presheaf.stalk (a.f P.val)) X.F t₀
  have hu : Resolution.ExceptionalDivisor.equation (Y := W) (I.comap a.f) (a.pull u) P.val := by
    refine ⟨a.f.stalkMap P.val t₀,a.pull_stalk P.val t₀,?_⟩
    have he : IdealSheafData.stalk I (a.f P.val) = Ideal.span {t₀} :=
      IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span ha hit
    rw [stalk_comap,he,Ideal.map_span,Set.image_singleton]
  have he := Resolution.ExceptionalDivisor.ord_eq (J := I.comap a.f) P _ (a.pull u)
    hs.1 ((map_ne_zero a.pull).mpr ht.1)
    ⟨_,rfl,IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := B) hb his⟩ hu
  rw [hs.2 P hb,he]
  exact ht.pullCoeff a P ha

structure JetAssembly (R : Quotient π L) (q : Modification Z X) (E : Divisor Z) where
  T : Variety k
  W : Variety k
  a : Modification T R.Y
  t : Modification W Z
  d : Modification W R.W
  f : W.S ⟶ T.S
  graph : t.f ≫ q.f = d.f ≫ R.a.f
  factor : f ≫ a.f = d.f ≫ R.b
  projective : ProjectiveOver f
  surjective : Function.Surjective f
  normalT : IsNormal T.S
  normalW : IsNormal W.S
  blowup : BlowupOf (PointIdeal R) a.f
  divisorT : Divisor T
  divisorW : Divisor W
  idealT : IdealDivisor ((PointIdeal R).comap a.f) divisorT
  idealW : IdealDivisor ((R.I.comap q.f).comap t.f) divisorW
  pullE : PullsTo t E divisorW

theorem jetAssembly [IsAlgClosed k] (R : Quotient π L) (hx : IsNormal X.S)
    (q : Modification Z X) {E : Divisor Z}
    (hE : IdealDivisor (R.I.comap q.f) E) : Nonempty (JetAssembly R q E) := by
  obtain ⟨W,t,d,hw,hcomm⟩ := commonModel hx q R.a
  obtain ⟨F,hF,hFI⟩ := jetPullIdeal t hE
  let b := d.f ≫ R.b
  have hi : (PointIdeal R).comap b = (R.I.comap q.f).comap t.f := by
    rw [Scheme.IdealSheafData.comap_comp,PointIdeal,← R.fibre,
      ← Scheme.IdealSheafData.comap_comp,← hcomm,Scheme.IdealSheafData.comap_comp]
  have hη : genericPoint R.Y.S ∉ (PointIdeal R).support := by
    intro h
    have htop : (PointIdeal R).support = ⊤ := top_unique fun y _ =>
      (genericPoint_specializes y).mem_closed (PointIdeal R).support.isClosed h
    have hs := (idealSupport hw hFI).2
    rw [← hi,Scheme.IdealSheafData.support_comap,htop] at hs
    exact genericOutside F (hs.symm ▸ (show genericPoint W.S ∈ b ⁻¹' (Set.univ : Set R.Y.S) from trivial))
  obtain ⟨T,a,ha,_⟩ := Applications.blowupModification (PointIdeal R) hη
  have ht := normalPointBlowup R a ha
  have hInv (x : W.S) : InvertibleAt ((PointIdeal R).comap b) x := by
    rw [hi]
    obtain ⟨A,hxA,t',he,ht'⟩ := hFI x
    have : Nonempty A.val := ⟨⟨x,hxA⟩⟩
    have : IsDomain Γ(W.S,A.val) := IsIntegral.component_integral _
    exact ⟨A,hxA,t',mem_nonZeroDivisors_iff_ne_zero.mpr (fun hz => ht'.1 (by rw [hz,map_zero,map_zero])),he⟩
  obtain ⟨f,he,_⟩ := ha.2 W.S b hInv
  have hb : ProjectiveOver b := ⟨IsProjectiveMorphism.comp d.projective.1 R.contraction.1.1,
    by rw [Category.assoc,R.contraction.1.2,d.projective.2]⟩
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have hfp : ProjectiveOver f := ⟨IsProjectiveMorphism.of_comp f a.f (he.symm ▸ hb.1),
    by rw [← a.projective.2,← Category.assoc,he,hb.2]⟩
  have hf : Function.Surjective f := surjectiveToBlowup a hfp
    (he.symm ▸ (R.contraction.2.2.1.comp (Resolution.surjective d)))
  obtain ⟨E₀,hE₀⟩ := idealDivisorExists _ ha.1
  exact ⟨⟨T,W,a,t,d,f,hcomm,he,hfp,hf,ht,hw,ha,E₀,F,hE₀,hFI,hF⟩⟩

end BCHM.BPF
end
