module

public import BCHM.Types.Graphs
public import BCHM.Session3.SpreadGeometry
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.HProjective.AmpleBase
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

/-! An extra affine-line coordinate separating two points in a generic fibre.
The coordinate vanishes at the specialization only. The constant term of
any polynomial relation would vanish generically on the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.ExtraBase
open Graphs
variable {k : Type u} [Field k] {W U : Variety k}

open Polynomial in
theorem no_relation {R B : Type u} [CommRing R] [CommRing B] (g : R →+* B)
    (x y : PrimeSpectrum B) (hxy : x ≤ y) (a : B) (hx : a ∉ x.asIdeal) (hy : a ∈ y.asIdeal)
    (h : ∀ r : R, g r ∈ y.asIdeal → r = 0) (p : Polynomial R)
    (hp : eval₂RingHom g a p ∈ x.asIdeal) : p = 0 := by
  induction p using Polynomial.recOnHorner with
  | M0 => rfl
  | MC p c h0 hc _ =>
    have he : eval₂RingHom g a p ∈ y.asIdeal := by
      obtain ⟨q,rfl⟩ := X_dvd_iff.mpr h0
      rw [map_mul,coe_eval₂RingHom,eval₂_X]
      exact Ideal.mul_mem_right _ _ hy
    rw [map_add,coe_eval₂RingHom,eval₂_C] at hp
    exact (hc (h _ ((y.asIdeal.add_mem_iff_right he).mp (hxy hp)))).elim
  | MX p _ ih =>
    rw [map_mul,coe_eval₂RingHom,eval₂_X] at hp
    rw [ih ((x.isPrime.mem_or_mem hp).resolve_right hx),zero_mul]

theorem coordinate {R B : CommRingCat.{u}} [IsDomain R]
    (f : Spec B ⟶ Spec R) (x y : Spec B) (hs : x ⤳ y) (hne : y ≠ x)
    (hy : f y = genericPoint (Spec R)) :
    ∃ g : Spec B ⟶ Spec (.of (Polynomial R)),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) = f ∧
      g x = genericPoint (Spec (.of (Polynomial R))) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  change PrimeSpectrum B at x y
  have hxy := (PrimeSpectrum.le_iff_specializes x y).mpr hs
  obtain ⟨a,ha,hx⟩ : ∃ a ∈ y.asIdeal, a ∉ x.asIdeal := by
    by_contra! h
    exact hne (PrimeSpectrum.ext (le_antisymm (show y.asIdeal ≤ x.asIdeal from h) hxy))
  let ψ := Polynomial.eval₂RingHom φ.hom a
  refine ⟨Spec.map (CommRingCat.ofHom ψ),?_,?_⟩
  · rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    exact Polynomial.eval₂_C _ _
  · rw [genericPoint_eq_bot_of_affine] at hy ⊢
    have hh : ∀ r : R, φ.hom r ∈ y.asIdeal → r = 0 := by
      intro r hr
      have hr' : r ∈ (Spec.map φ y).asIdeal := hr
      rw [hy] at hr'
      exact (Ideal.mem_bot.mp hr')
    change PrimeSpectrum.comap ψ x = (⊥ : PrimeSpectrum (Polynomial R))
    apply bot_unique
    intro q hq
    exact Ideal.mem_bot.mpr (no_relation φ.hom x y hxy a hx ha hh q hq)

theorem regular_ring (h : Regular U) (V : U.S.Opens) (hV : IsAffineOpen V) :
    IsRegularRing Γ(U.S,V) := by
  have : IsNoetherianRing Γ(U.S,V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  rw [isRegularRing_iff]
  intro p hp
  let q : Spec Γ(U.S,V) := ⟨p,hp⟩
  have := h (hV.fromSpec q)
  let e := (asIso (hV.fromSpec.stalkMap q)).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv
    (e.trans (StructureSheaf.stalkIso Γ(U.S,V) q).toRingEquiv.symm)

theorem regular_spec (R : CommRingCat.{u}) [IsRegularRing R] (x : PrimeSpectrum R) :
    IsRegularLocalRing ((Spec R).presheaf.stalk x) := by
  have hp : x.asIdeal.IsPrime := x.isPrime
  have := isRegularRing_iff.mp (inferInstance : IsRegularRing R) x.asIdeal
  let e := (StructureSheaf.stalkIso R x).toRingEquiv
  exact IsRegularLocalRing.of_ringEquiv e

theorem polynomial_base (W : Variety k) (R : CommRingCat.{u}) [IsDomain R] [IsRegularRing R]
    (p : Spec R ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (f : W.S ⟶ Spec (.of (Polynomial R)))
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) ≫ p = W.toSpec)
    (x : W.S) (hx : f x = genericPoint (Spec (.of (Polynomial R)))) :
    ∃ (T : Variety k) (g : W.S ⟶ T.S), g ≫ T.toSpec = W.toSpec ∧
      g x = genericPoint T.S ∧ Regular T ∧
      topologicalKrullDim T.S = topologicalKrullDim (Spec R) + 1 := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))
  have : LocallyOfFiniteType q := HasRingHomProperty.Spec_iff.mpr
    (show RingHom.FiniteType (algebraMap R (Polynomial R)) from
      RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType R (Polynomial R)))
  obtain ⟨M,hi,hM⟩ := exists_isAmple_of_isAffine (Spec (.of k))
  have hP := isHQuasiProjective_of_isAmple_base_of_isAffineHom
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform (q ≫ p) M hM
  let T : Variety k := ⟨Spec (.of (Polynomial R)),q ≫ p,hP⟩
  refine ⟨T,f,hf,hx,?_,?_⟩
  · intro t
    exact regular_spec (CommRingCat.of (Polynomial R)) t
  · change topologicalKrullDim (PrimeSpectrum (Polynomial R)) =
      topologicalKrullDim (PrimeSpectrum R) + 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing]

theorem dimension (X : Variety k) (V : X.S.Opens) (hv : (V : Set X.S).Nonempty) :
    topologicalKrullDim V.toScheme = topologicalKrullDim X.S := by
  have := X.locallyFiniteType
  exact (topologicalKrullDim_eq_of_isOpen k X.S X.toSpec V V.isOpen hv).symm

theorem extra (h : Regular U) (O : U.S.Opens) (ho : IsAffineOpen O)
    (hw : IsAffine W.S) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hr : Set.range f ⊆ O) (x y : W.S) (hs : x ⤳ y) (hne : y ≠ x)
    (hy : f y = genericPoint U.S) :
    ∃ (T : Variety k) (g : W.S ⟶ T.S), g ≫ T.toSpec = W.toSpec ∧
      g x = genericPoint T.S ∧ Regular T ∧
      topologicalKrullDim T.S = topologicalKrullDim U.S + 1 := by
  have := U.locallyFiniteType
  have hO : (O : Set U.S).Nonempty := ⟨f y,hr ⟨y,rfl⟩⟩
  have : Nonempty O := Set.nonempty_coe_sort.mpr hO
  have := regular_ring h O ho
  have hr' : Set.range f ⊆ Set.range ho.fromSpec := by
    change Set.range f ⊆ (ho.fromSpec.opensRange : Set U.S)
    rw [ho.opensRange_fromSpec]; exact hr
  let v := IsOpenImmersion.lift ho.fromSpec f hr'
  have hv : v ≫ ho.fromSpec = f := IsOpenImmersion.lift_fac _ _ _
  have hvy : v y = genericPoint (Spec Γ(U.S,O)) := by
    apply ho.fromSpec.isOpenEmbedding.injective
    rw [genericPoint_eq_of_isOpenImmersion ho.fromSpec]
    change (v ≫ ho.fromSpec) y = _
    rw [hv,hy]
  let e := W.S.isoSpec
  obtain ⟨g,eg,hg⟩ := coordinate (e.inv ≫ v) (e.hom x) (e.hom y)
    (hs.map e.hom.continuous) (fun he => hne (e.hom.isOpenEmbedding.injective he))
    (by rw [Scheme.Hom.comp_apply,show e.inv (e.hom y) = y from
          congrArg (fun z : W.S ⟶ W.S => z y) e.hom_inv_id]; exact hvy)
  obtain ⟨T,u,hu,ht,hr,hd⟩ := polynomial_base W Γ(U.S,O) (ho.fromSpec ≫ U.toSpec)
    (e.hom ≫ g) (by rw [Category.assoc,← Category.assoc g,eg,← Category.assoc,
      e.hom_inv_id_assoc,← Category.assoc,hv,hf]) x hg
  have hd' : topologicalKrullDim (Spec Γ(U.S,O)) = topologicalKrullDim U.S :=
    ho.isoSpec.inv.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans (dimension U O hO)
  exact ⟨T,u,hu,ht,hr,by rw [hd,hd']⟩

theorem finite (f : W.S ⟶ U.S) (Z : Set W.S) (hz : IsClosed Z)
    (h : ∀ x ∈ Z, f x = genericPoint U.S → ∀ y, x ⤳ y → f y = genericPoint U.S → y = x) :
    {x | f x = genericPoint U.S ∧ x ∈ Z}.Finite := by
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hz
  choose z hz' using fun s : S => QuasiSober.sober (hi s s.property) (hc s s.property)
  have := hs.to_subtype
  apply (Set.finite_range z).subset
  rintro y ⟨hy,hy'⟩
  obtain ⟨t,ht,hyt⟩ := Set.mem_sUnion.mp (he ▸ hy' : y ∈ ⋃₀ S)
  let s : S := ⟨t,ht⟩
  have hxy : z s ⤳ y := (hz' s).specializes hyt
  have hx : f (z s) = genericPoint U.S :=
    ((hxy.map f.continuous).trans (specializes_of_eq hy)).antisymm (genericPoint_specializes _)
      |>.eq
  have hx' : z s ∈ Z := by
    rw [he]
    exact Set.mem_sUnion.mpr ⟨t,ht,(hz' s).mem⟩
  exact ⟨s,(h _ hx' hx _ hxy hy).symm⟩

end BCHM.Session3.ExtraBase
end
