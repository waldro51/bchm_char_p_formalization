module

public import BCHM.Session5.FibreIndex
public import BCHM.Session5.NormalBase
public import BCHM.Session5.DropProjective
public import BCHM.Session5.DesProper
import BCHM.Session1.CurveBounds
import BCHM.Session1.ProjectiveAmple
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Pull a closed point of the normalized curve back with its actual
multiplicities, so that its support is contained in the specified fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.FibreIndex
open NV Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

theorem primeOfClosed (hd : topologicalKrullDim Y.S = 1) {y : Y.S}
    (hy : IsClosed ({y} : Set Y.S)) : Order.coheight y = 1 := by
  have h : Order.krullDim Y.S = 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y.S))]
    exact hd
  refine le_antisymm (WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim y).trans h.le))
    (Order.one_le_iff_ne_zero.mpr fun he => ?_)
  have hmax := Order.coheight_eq_zero.mp he (Scheme.le_iff_specializes.mpr (genericPoint_specializes y))
  have hη := (Scheme.le_iff_specializes.mp hmax).mem_closed hy (Set.mem_singleton y)
  have hall (z : Y.S) : z = y := (genericPoint_specializes z).mem_closed hy hη
  obtain ⟨x,z,hxz⟩ := nonconstantIdentity hd
  exact hxz ((hall x).trans (hall z).symm)

theorem pointClass (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (f : X.S ⟶ Y.S) (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hd : topologicalKrullDim Y.S = 1) (y : Y.S) (hy : IsClosed ({y} : Set Y.S))
    (M : Curve X) (hm : Function.Surjective (M.f ≫ f)) :
    ∃ F : Divisor X, AbsNef F ∧ support F ⊆ f ⁻¹' {y} ∧
      (∀ C : Curve X, C.Vertical f → degree C F = 0) ∧
      0 < degree M F := by
  obtain ⟨B⟩ := normalBaseExists Y
  obtain ⟨g,he,_⟩ := B.lift X f hn hs
  have hg := B.onto hf hs he
  have hk : g ≫ B.V.toSpec = X.toSpec := by
    rw [← B.a.projective.2,← Category.assoc,he,hf.2]
  have hp' := B.projects (projectiveImage hf hs hp)
  have := isProper_of_isProjectiveMorphism _ B.a.projective.1
  have hd' := (B.a.birational.topologicalKrullDim_eq_of_isClosedMap B.a.f.isClosedMap).trans hd
  have := B.V.compact
  obtain ⟨z,hz,hc⟩ := (hy.preimage B.a.f.continuous).exists_closed_singleton
    (show (B.a.f ⁻¹' {y}).Nonempty from Resolution.surjective B.a y)
  let P : Prime B.V := ⟨z,primeOfClosed hd' hc⟩
  have hP := primeCartier hd' B.normal P
  obtain ⟨F,hF,hproper⟩ := properCartierExists hg B.normal hP
  have hr : Restricts g P.divisor F :=
    ⟨1,fun _ => 1,fun _ => P.divisor,fun _ => F,fun _ =>
      properRestricts hg B.normal hproper hP,by simp,by simp⟩
  have hdeg := pullDegree hn B.normal hp' hd' P hk hr
  have hsub : support F ⊆ f ⁻¹' {y} := by
    intro x hx
    obtain ⟨Q,hQ,hx'⟩ := Set.mem_iUnion₂.mp hx
    have hq : g Q.val = z := by
      by_contra h
      apply Finsupp.mem_support_iff.mp hQ
      apply properAtZero hg B.normal hproper Q ⟨_,hc.isOpen_compl⟩ h
      intro R hR
      have hne : P ≠ R := fun e => hR (congrArg Subtype.val e.symm)
      simp [Prime.divisor,hne]
    exact (specializes_iff_mem_closure.mpr hx').mem_closed (hy.preimage f.continuous)
      (show f Q.val = y by rw [← he,Scheme.Hom.comp_apply,hq]; exact hz)
  refine ⟨F,⟨realCartier hF,fun C => (hdeg C).elim (fun h => h.2.ge) (fun h => h.2.le)⟩,
    hsub,fun C hC => ?_,?_⟩
  · have hv := B.vertical he hC
    exact ((hdeg C).resolve_right (fun h => h.1 hv)).2
  · apply ((hdeg M).resolve_left _).2
    rintro ⟨hv,_⟩
    obtain ⟨p,q,hpq⟩ := nonconstantIdentity hd
    obtain ⟨u,rfl⟩ := hm p
    obtain ⟨v,rfl⟩ := hm q
    apply hpq
    rw [← he]
    exact congrArg B.a.f (hv u v)

theorem test (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (f : X.S ⟶ Y.S) (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hd : topologicalKrullDim Y.S = 1) (L : Divisor X) (hl : AbsNef L)
    (y : Y.S) (hy : IsClosed ({y} : Set Y.S))
    (hz : ∀ C : Curve X, Set.range C.f ⊆ f ⁻¹' {y} → degree C L = 0)
    (M : Curve X) (hm : Function.Surjective (M.f ≫ f))
    (slice : ∀ {n : ℕ} (I : IntersectionForm X (n+2)) {H F D : Divisor X},
      RCartier H → RCartier F → RCartier D →
      (∀ C : Curve X, Set.range C.f ⊆ support F → degree C D = 0) → I.pair H F D = 0) :
    (degree M L = 0 → AbsTrivial L) ∧ (∀ C : Curve X, C.Vertical f → degree C L = 0) := by
  have hdim := dimensionNat X
  generalize ((topologicalKrullDim X.S).unbotD 0).toNat = n at hdim
  match n with
  | 0 =>
    have := isProper_of_isProjectiveMorphism _ hf.1
    have h := Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      f f.continuous hs (Or.inl f.isClosedMap.specializingMap)
    rw [hd,hdim,Nat.cast_zero] at h
    exact (not_le_of_gt zero_lt_one h).elim
  | 1 =>
    have hd' : topologicalKrullDim X.S = 1 := by simpa using hdim
    refine ⟨one hn hp hd' hl.1 M,fun C hv => ?_⟩
    obtain ⟨_,hC⟩ := curveCoverOfNonconstant C (asCurve hp hd' hn) C.f C.overK C.nonconstant
    obtain ⟨p,q,hpq⟩ := nonconstantIdentity hd
    obtain ⟨p,rfl⟩ := hs p
    obtain ⟨q,rfl⟩ := hs q
    obtain ⟨p,rfl⟩ := hC p
    obtain ⟨q,rfl⟩ := hC q
    exact (hpq (hv p q)).elim
  | n+2 =>
    obtain ⟨I⟩ := intersectionExists hn hp (n+2) hdim
    obtain ⟨F,hF,hsub,hzero,hpos⟩ := pointClass hn hp f hf hs hd y hy M hm
    have hπ : ProjectiveOver (U := Dimension.CurveTheory.point k) X.toSpec :=
      ⟨hp,Category.comp_id _⟩
    obtain ⟨H,hH,_⟩ := effectiveAmple hn hπ
    have ha : AbsAmple H :=
      ⟨Dimension.CurveTheory.point k,_,inferInstanceAs (IsIso (𝟙 _)),hπ,ampleOfCartier hH⟩
    have hr := realCartier hH.1
    have hnef : AbsNef H := ⟨hr,fun C => (ample_degree hn hH (C := C)
      (fun _ _ => Subsingleton.elim (α := PrimeSpectrum k) _ _)).le⟩
    have hff : I.pair H F F = 0 := by
      apply slice I hr hF.1 hF.1
      intro C hC
      have he (u : C.T.S) : f (C.f u) = y := hsub (hC (Set.mem_range_self u))
      exact hzero C (fun u v => (he u).trans (he v).symm)
    obtain ⟨t,h⟩ := proportional hn hp I ha hH.1 hnef hF hl hff
      (slice I hr hF.1 hl.1 (fun C hC => hz C (hC.trans hsub))) M hpos
    refine ⟨fun h0 => ⟨hl.1,fun C => ?_⟩,fun C hv => ?_⟩
    · have ht := h M
      rw [h0,zero_add] at ht
      simpa only [(mul_eq_zero.mp ht).resolve_right hpos.ne',zero_mul,add_zero] using h C
    · simpa only [hzero C hv,mul_zero,add_zero] using h C

end BCHM.NR.FibreIndex
end
