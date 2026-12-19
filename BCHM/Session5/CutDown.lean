module

public import BCHM.Session5.AffineCut
public import BCHM.Session5.MovMulti
public import BCHM.Session5.DesFibreTransport
import BCHM.Session3.GStepsStein
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve

/-! Cutting through a fixed closed point while preserving the property
that the complement of the open has codimension at least two. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Cut
open NV NV.GeneralFibre
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ}

theorem nontrivial (hd : 0 < topologicalKrullDim X.S) {x : X.S}
    (hc : IsClosed ({x} : Set X.S)) : genericPoint X.S ≠ x := by
  intro h
  have he (y : X.S) : y = x := (show x ⤳ y from h ▸ genericPoint_specializes y).mem_closed hc rfl
  have : Subsingleton X.S := ⟨fun y z => (he y).trans (he z).symm⟩
  exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology _)

theorem imageDimension (j : Y.S ⟶ X.S) [IsClosedImmersion j] (y : Y.S) :
    topologicalKrullDim (closure ({j y} : Set X.S)) =
      topologicalKrullDim (closure ({y} : Set Y.S)) := by
  rw [← Set.image_singleton,j.isClosedEmbedding.closure_image_eq]
  exact (j.isClosedEmbedding.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq.symm

theorem step (hd : topologicalKrullDim X.S = ↑(n+1 : ℕ)) {x : X.S}
    (hc : IsClosed ({x} : Set X.S)) (U : X.S.Opens) (hx : x ∈ U)
    (hu : ∀ z : X.S, Order.coheight z ≤ 1 → z ∈ U) :
    ∃ (Y : Variety k) (j : Y.S ⟶ X.S) (y : Y.S), ProjectiveOver j ∧ IsClosedImmersion j ∧
      topologicalKrullDim Y.S = n ∧ IsClosed ({y} : Set Y.S) ∧ j y = x ∧
      ∀ z : Y.S, Order.coheight z ≤ 1 → j z ∈ U := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  obtain ⟨S,hs,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    U.isOpen.isClosed_compl
  have : Finite S := hs.to_subtype
  choose t ht using fun a : S => QuasiSober.sober (hir _ a.property) (hcl _ a.property)
  have ht' (a : S) : t a ∉ U := he.ge
    (Set.mem_sUnion.mpr ⟨a.val,a.property,(ht a).def.le (subset_closure (Set.mem_singleton _))⟩)
  let z : Option S → X.S
    | none => genericPoint X.S
    | some a => t a
  have hz (i) : z i ≠ x := by
    cases i with
    | none => exact nontrivial (by rw [hd]; exact_mod_cast Nat.succ_pos n) hc
    | some a => exact fun h => ht' a (by rwa [show t a = x from h])
  obtain ⟨V,hV,hV'⟩ := Graphs.affine_for_finite X ((Set.finite_range z).insert x)
  obtain ⟨p,hp,hpx,havoid⟩ := avoid hc z hz hV (hV' (Set.mem_insert _ _))
    (fun i => hV' (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  obtain ⟨Y,j,hj,hj',hr⟩ := pointClosure p
  obtain ⟨y,hy⟩ := hr.ge (specializes_iff_mem_closure.mp hpx)
  have hd' : topologicalKrullDim Y.S = n := by
    have h := codim (X := X) p
    rw [hd,hp,← hr,← j.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq,
      dimensionNat Y] at h
    rw [dimensionNat Y]
    generalize ((topologicalKrullDim Y.S).unbotD 0).toNat = m at h ⊢
    exact_mod_cast Nat.succ.inj (by exact_mod_cast h.symm : m+1 = n+1)
  refine ⟨Y,j,y,hj,hj',hd',j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    (by rw [Set.image_singleton,hy]; exact hc),hy,fun w hw => ?_⟩
  by_contra hout
  obtain ⟨A,hA,hw'⟩ := Set.mem_sUnion.mp (he.le hout)
  let a : S := ⟨A,hA⟩
  have hsp : t a ⤳ j w := (ht a).specializes hw'
  have hne : j w ≠ t a := by
    intro heq
    apply havoid (some a)
    exact specializes_iff_mem_closure.mpr (hr.le ⟨w,heq⟩)
  have hlt : j w < t a := ⟨Scheme.le_iff_specializes.mpr hsp,fun h =>
    hne (hsp.antisymm (Scheme.le_iff_specializes.mp h)).eq.symm⟩
  have h₂ : 2 ≤ Order.coheight (t a) := by
    exact (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr
      (lt_of_not_ge (fun h => ht' a (hu _ h)))
  have h₃ : 3 ≤ Order.coheight (j w) :=
    (add_le_add h₂ le_rfl).trans (Order.coheight_add_one_le hlt)
  have hle : ((n : ℕ) : WithBot ℕ∞) + 2 ≤ ((n+1 : ℕ) : WithBot ℕ∞) := by
    rw [← hd',← hd,codim (X := X) (j w),imageDimension j,codim (X := Y) w,add_assoc]
    exact add_le_add le_rfl ((add_le_add (show (Order.coheight w : WithBot ℕ∞) ≤ 1 by
      exact_mod_cast hw) le_rfl).trans (by
        have h' : (1+2 : ℕ∞) ≤ Order.coheight (j w) := h₃
        simpa only [WithBot.coe_add,WithBot.coe_one, WithBot.coe_ofNat] using
          (WithBot.coe_le_coe.mpr h')))
  exact Nat.not_succ_le_self (n+1) (by exact_mod_cast hle)

private theorem many (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = ↑(n+1 : ℕ))
    {x : X.S} (hc : IsClosed ({x} : Set X.S)) (U : X.S.Opens) (hx : x ∈ U)
    (hu : ∀ z : X.S, Order.coheight z ≤ 1 → z ∈ U) :
    ∃ C : Curve X, Meets C x ∧ ∀ t, C.f t ∈ U := by
  induction n generalizing X with
  | zero =>
    have hd' : topologicalKrullDim X.S = 1 := by simpa using hd
    obtain ⟨T,a,ht,_⟩ := Resolution.normalization X
    have := isProper_of_isProjectiveMorphism _ a.projective.1
    have hdim := (a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap).trans hd'
    have hpt : IsHProjective T.toSpec := by
      rw [← a.projective.2]
      exact IsProjectiveMorphism.comp a.projective.1 hp
    obtain ⟨u,hu'⟩ := Resolution.surjective a (genericPoint X.S)
    obtain ⟨v,hv⟩ := Resolution.surjective a x
    have hne : a.f u ≠ a.f v := by rw [hu',hv]; exact nontrivial (by rw [hd']; exact one_pos) hc
    refine ⟨⟨T,ht,hdim,hpt,a.f,a.projective.2,⟨u,v,hne⟩⟩,⟨v,hv⟩,fun t => hu _ ?_⟩
    have h : (Order.coheight (a.f t) : WithBot ℕ∞) ≤ 1 := by
      rw [← hd',topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.coheight_le_krullDim _
    exact_mod_cast h
  | succ n ih =>
    obtain ⟨Y,j,y,hj,hj',hd',hc',hy,hu'⟩ := step hd hc U hx hu
    have hpy : IsHProjective Y.toSpec := by
      rw [← hj.2]
      exact IsProjectiveMorphism.comp hj.1 hp
    obtain ⟨C,⟨t,ht⟩,hC⟩ := ih hpy hd' hc' (j ⁻¹ᵁ U) (show j y ∈ U by rwa [hy]) hu'
    obtain ⟨a,b,hab⟩ := C.nonconstant
    refine ⟨⟨C.T,C.normal,C.dim,C.proper,C.f ≫ j,by rw [Category.assoc,hj.2,C.overK],
      ⟨a,b,j.isClosedEmbedding.injective.ne hab⟩⟩,⟨t,(congrArg j ht).trans hy⟩,hC⟩

theorem curve (hp : IsHProjective X.toSpec) (hd : 0 < topologicalKrullDim X.S)
    {x : X.S} (hc : IsClosed ({x} : Set X.S)) (U : X.S.Opens) (hx : x ∈ U)
    (hu : ∀ z : X.S, Order.coheight z ≤ 1 → z ∈ U) :
    ∃ C : Curve X, Meets C x ∧ ∀ t, C.f t ∈ U := by
  have h := dimensionNat X
  generalize ((topologicalKrullDim X.S).unbotD 0).toNat = n at h
  cases n with
  | zero => simp [h] at hd
  | succ n => exact many hp h hc U hx hu

end BCHM.NR.Cut
end
