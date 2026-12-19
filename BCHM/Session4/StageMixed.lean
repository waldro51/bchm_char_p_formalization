module

public import BCHM.Types.BasePointFree
public import BCHM.Intersection
import BCHM.Session4.DirRepresentative
import BCHM.Session4.StagePoint
import BCHM.Session4.StageFibreCurve
import BCHM.Session5.MovCovers
import BCHM.Session5.MovNef
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u

namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X U Z Y : Variety k} {π : X.S ⟶ U.S}
  {L : Divisor X}

private theorem finiteCurveNonconstant (q : Y.S ⟶ Z.S) [AlgebraicGeometry.IsFinite q]
    (hd : topologicalKrullDim Y.S = 1) : ∃ x y : Y.S, q x ≠ q y := by
  by_contra! hs
  let y := q (genericPoint Y.S)
  let φ : Y.S → q ⁻¹' {y} := fun v => ⟨v,hs v (genericPoint Y.S)⟩
  have hφ : Continuous φ := continuous_id.subtype_mk _
  have : DiscreteTopology (q ⁻¹' {y}) :=
    isDiscrete_iff_discreteTopology.mp (q.isDiscrete_preimage_singleton y)
  have one (v : Y.S) : φ v = φ (genericPoint Y.S) :=
    ((genericPoint_specializes v).map hφ).mem_closed isClosed_singleton (Set.mem_singleton _)
  have : Subsingleton Y.S := ⟨fun v w => congrArg Subtype.val ((one v).trans (one w).symm)⟩
  have hle := topologicalKrullDim_zero_of_discreteTopology Y.S
  rw [hd] at hle
  exact (not_le_of_gt zero_lt_one) hle

theorem positiveMixedProof [IsAlgClosed k] (R : Quotient π L) (H : Divisor R.Y)
    (ha : AmpleCartier R.v H) (hz : IsNormal Z.S) (hp : IsHProjective Z.toSpec)
    (g : Z.S ⟶ R.Y.S) (hg : IsFinite g) (hk : g ≫ R.Y.toSpec = Z.toSpec)
    (ht : R.z ∈ Set.range (⇑g)) (P A : Divisor Z)
    (hP : Restricts g R.P P) (hH : Restricts g H A)
    {n : ℕ} (I : IntersectionForm Z (n+1)) :
    0 < I.value (Fin.cons P (fun _ => A)) := by
  have hY := R.contraction.2.1
  have := hg
  have := pointSubsingleton R.point
  have := pointStructureIso R.point
  have hk' : (g ≫ R.v) ≫ U.toSpec = Z.toSpec := by rw [Category.assoc,R.projective.2,hk]
  have hProj : ProjectiveOver (g ≫ R.v) := ⟨IsProjectiveMorphism.of_comp _ U.toSpec
    (hk'.symm ▸ hp),hk'⟩
  obtain ⟨A',hA',ha'⟩ := Directed.ample_finite hY hz g (ampleOfCartier ha)
  have hRA : RCartier A := by
    obtain ⟨r,c,D,E,hE,_,he⟩ := hH
    exact ⟨r,c,E,fun i => (hE i).2.1,he⟩
  have hRA' := ampleReal ha'
  have hdegA (C : Curve Z) (_ : C.Vertical (g ≫ R.v)) : degree C A = degree C A' :=
    (NV.mapDegRestriction hz hz hY C C.overK hk hH).trans
      (NV.mapDegRestriction hz hz hY C C.overK hk hA').symm
  have hAamp : Ample (g ≫ R.v) A := by
    refine (ampleConeCriterion _ hProj hz _ hRA).mpr fun α hα hne => ?_
    rw [cone_eq hRA hRA' hdegA hα]
    exact (ampleConeCriterion _ hProj hz _ hRA').mp ha' α hα hne
  have hAabs : AbsAmple A := ⟨U,g ≫ R.v,inferInstance,hProj,hAamp⟩
  have hAnef : AbsNef A := by
    refine ⟨hRA,fun C => ?_⟩
    have hall : C.Vertical (g ≫ R.v) := fun _ _ => Subsingleton.elim _ _
    have h := (ampleConeCriterion _ hProj hz _ hRA).mp hAamp
    have hh : 0 ≤ C.cls A := by
      by_cases hC : C.cls = 0
      · simp [hC]
      exact (h C.cls (curve_mem hall) hC).le
    simpa [Curve.cls,hRA] using hh
  have hRP : RCartier P := by
    obtain ⟨r,c,D,E,hE,_,he⟩ := hP
    exact ⟨r,c,E,fun i => (hE i).2.1,he⟩
  have hPnef : AbsNef P := by
    refine ⟨hRP,fun C => ?_⟩
    rcases NV.restrictDegree hY hz g hk hP C with h0 | ⟨D,_,hdeg⟩
    · exact h0.ge
    rw [hdeg]
    exact (nefCurveCriterion R.v R.projective hY R.P R.nef.1).mp R.nef D
      (fun _ _ => Subsingleton.elim _ _)
  have hProps (i : Fin (n+1)) : AbsNef ((Fin.cons P (fun _ => A) : Fin (n+1) → Divisor Z) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hPnef
    · simpa using hAnef
  have hnonneg := mixedNef hz hp I _ hProps
  by_contra! hle
  have hv := nefMixedZero hz hp I A P hAabs hPnef (le_antisymm hle hnonneg)
  have := locallyOfFiniteTypeOfVariety Z
  have : JacobsonSpace Z.S := LocallyOfFiniteType.jacobsonSpace Z.toSpec
  have hclosed : IsClosed (g ⁻¹' ({R.z} : Set R.Y.S)) := R.closed.preimage g.continuous
  have hne : (g ⁻¹' ({R.z} : Set R.Y.S)).Nonempty := by
    obtain ⟨x,hx⟩ := ht
    exact ⟨x,by simpa only [Set.mem_preimage,Set.mem_singleton_iff] using hx⟩
  obtain ⟨x,hxz,hxc⟩ := nonempty_inter_closedPoints hne hclosed.isLocallyClosed
  have hdim : 0 < topologicalKrullDim Z.S := by
    rw [I.dimension]
    exact_mod_cast (show 0 < n+1 from Nat.succ_pos _)
  have : CompactSpace Z.S := Z.compact
  have : IsNoetherian Z.S := ⟨⟩
  obtain ⟨T,i,hT,hdT,hTp,hiK,hi,hm,_⟩ := exists_normal_projective_curve_meets Z.toSpec hp
    x hxc hdim ⊤ (by exact ⟨x,trivial⟩)
  have := hi
  have hNC := finiteCurveNonconstant (i ≫ g) hdT
  have hNC' : ∃ s t, i s ≠ i t := by
    obtain ⟨s,t,hst⟩ := hNC
    exact ⟨s,t,fun e => hst (congrArg g e)⟩
  let C : Curve Z := ⟨T,hT,hdT,hTp,i,hiK,hNC'⟩
  let C' : Curve R.Y := ⟨T,hT,hdT,hTp,i ≫ g,by rw [Category.assoc,hk,hiK],hNC⟩
  have hdeg : degree C P = degree C' R.P :=
    NV.mapDegRestriction hz hz hY C C.overK hk hP
  have hp' : 0 < degree C' R.P := by
    apply R.pos
    obtain ⟨t,ht'⟩ := hm
    exact ⟨t,(congrArg g ht').trans hxz⟩
  rw [← hdeg, hv.2 C] at hp'
  exact (lt_irrefl _ hp')

end BCHM.BPF
end
