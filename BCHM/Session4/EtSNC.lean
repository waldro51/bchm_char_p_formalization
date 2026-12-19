module

public import BCHM.Session4.DirLow
public import BCHM.Session3.ValGeometry
public import BCHM.Session5.FieldLift
public import BCHM.Types.BasePointFree
import StacksFrontier.AlgebraicGeometry.Properties.ReducedSubschemeSmoothPullback
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4.EtaleChange

open BCHM.NV.ScalarExtension BCHM.BPF
variable {k : Type u} [Field k] {X Y : Variety k}
variable (f : Y.S ⟶ X.S) [Etale f]

theorem coheight (y : Y.S) : Order.coheight y = Order.coheight (f y) := by
  have h := ringKrullDim_stalk_eq_of_etale f y
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight] at h
  exact WithBot.coe_injective h

theorem mapMaximalIdeal (y : Y.S) :
    Ideal.map (f.stalkMap y).hom (IsLocalRing.maximalIdeal (X.S.presheaf.stalk (f y))) =
      IsLocalRing.maximalIdeal (Y.S.presheaf.stalk y) := by
  let R := X.S.presheaf.stalk (f y)
  let S := Y.S.presheaf.stalk y
  let : Algebra R S := (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap f y
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap f y
  exact Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)

theorem unramifiedPrime (hx : IsNormal X.S) (hy : IsNormal Y.S) : UnramifiedPrime f := by
  intro Q hp t ht
  let P : Prime X := ⟨f Q.val,hp⟩
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (f Q.val)) := primeStalkDVR hx P
  have : IsDiscreteValuationRing (Y.S.presheaf.stalk Q.val) := primeStalkDVR hy Q
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
  rw [← mapMaximalIdeal f Q.val,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht,
    Ideal.map_span,Set.image_singleton] <;> rfl

theorem pullDivisors (hx : IsNormal X.S) (hy : IsNormal Y.S) :
    ∃ τ : X.F →+* Y.F, BCHM.Graphs.InducedField f τ ∧
      ∃ T : Divisor X →ₗ[ℝ] Divisor Y, ExtendsDivisor f T ∧
        ∀ D, ExtendsEquation f τ D (T D) := by
  obtain ⟨τ,hτ⟩ := BCHM.Graphs.LocalChart.induced_etale (Y := Y) (X := X) f
  have hd : DenseRange f := by
    intro x
    have hr : genericPoint X.S ∈ Set.range f := ⟨genericPoint Y.S,hτ.generic⟩
    have hsub : {genericPoint X.S} ⊆ closure (Set.range f) :=
      Set.singleton_subset_iff.mpr (subset_closure hr)
    exact closure_minimal hsub isClosed_closure (specializes_iff_mem_closure.mp (genericPoint_specializes x))
  letI : IsDominant f := ⟨hd⟩
  exact ⟨τ,hτ,divisorMap hx hy hτ (unramifiedPrime f hx hy)⟩

theorem supportPull (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ExtendsDivisor f T)
    (B : Divisor X) : support (T B) = f ⁻¹' support B := by
  ext y
  simp only [Set.mem_preimage,support,Set.mem_iUnion,Finsupp.mem_support_iff]
  constructor
  · rintro ⟨Q,hQ,hy⟩
    let P : Prime X := ⟨f Q.val,(coheight f Q.val).symm.trans Q.property⟩
    exact ⟨P,(hT.prime B Q P rfl).symm.trans_ne hQ,
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hy).map f.continuous)⟩
  · rintro ⟨P,hP,hy⟩
    obtain ⟨z,hz,hfz⟩ := Flat.generalizingMap f (specializes_iff_mem_closure.mpr hy)
    let Q : Prime Y := ⟨z,(coheight f z).trans ((congrArg Order.coheight hfz).trans P.property)⟩
    exact ⟨Q,(hT.prime B Q P hfz).trans_ne hP,specializes_iff_mem_closure.mp hz⟩

/-- The reduced support of an étale pullback retains a local product
of distinct parameters. Using the whole support avoids assigning a
global prime to each branch of the étale map. -/
theorem strictPull (C : Closeds X.S) (y : Y.S)
    (h : StrictAt X.S C (f y)) :
    StrictAt Y.S ⟨f ⁻¹' (C : Set X.S),C.isClosed.preimage f.continuous⟩ y := by
  obtain ⟨hreg,A,hy,n,t,J,hdim,hspan,hprod⟩ := h
  obtain ⟨U,hU,hyU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let A' : Y.S.affineOpens := ⟨U,hU⟩
  let t' : Fin n → Y.S.presheaf.stalk y := fun i => f.stalkMap y (t i)
  let C' : Closeds Y.S := ⟨f ⁻¹' (C : Set X.S),C.isClosed.preimage f.continuous⟩
  have hV := Scheme.IdealSheafData.comap_vanishingIdeal_of_smooth f C C' rfl
  refine ⟨(isRegularLocalRing_stalk_iff_of_etale f y).mpr hreg,
    A',hyU,n,t',J,(ringKrullDim_stalk_eq_of_etale f y).trans hdim,?_,?_⟩
  · have h := congrArg (Ideal.map (f.stalkMap y).hom) hspan
    rw [Ideal.map_span,mapMaximalIdeal f y,← Set.range_comp] at h
    exact h
  · rw [← IdealSheafData.stalk_eq_map_germ _ _ A' hyU,← hV,
      AlgebraicGeometry.stalk_comap,IdealSheafData.stalk_eq_map_germ _ _ A hy,hprod,
      Ideal.map_span,Set.image_singleton,map_prod] <;> rfl

theorem sncPull (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ExtendsDivisor f T)
    (B : Divisor X) (y : Y.S) (h : SNCAt B (f y)) : SNCAt (T B) y := by
  let C : Closeds X.S := ⟨support B,supportClosed B⟩
  let C' : Closeds Y.S := ⟨f ⁻¹' (C : Set X.S),C.isClosed.preimage f.continuous⟩
  exact sncAtOfStrictAt hy C' (T B) (supportPull f T hT B).le y
    (strictPull f C y (BCHM.Directed.strict_of_snc hx B (f y) h))

theorem floorPull (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ExtendsDivisor f T)
    (B : Divisor X) : Floor (T B) = T (Floor B) := by
  ext Q
  let P : Prime X := ⟨f Q.val,(coheight f Q.val).symm.trans Q.property⟩
  rw [hT.prime (Floor B) Q P rfl]
  simp only [Floor,Finsupp.mapRange_apply,hT.prime B Q P rfl]

theorem floorSupport (B : Divisor X) : support (Floor B) = FloorLocus B := by
  ext y
  simp only [support,FloorLocus,Set.mem_iUnion,Finsupp.mem_support_iff,
    Floor,Finsupp.mapRange_apply]
  constructor
  · rintro ⟨P,hP,hy⟩
    by_cases he : B P = 1
    · exact ⟨P,he,hy⟩
    · simp [he] at hP
  · rintro ⟨P,hP,hy⟩
    exact ⟨P,by simp [hP],hy⟩

theorem floorLocusPull (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ExtendsDivisor f T)
    (B : Divisor X) : FloorLocus (T B) = f ⁻¹' FloorLocus B := by
  rw [← floorSupport,← floorSupport,floorPull f T hT B,supportPull f T hT]

theorem qCartierFloorPull {τ : X.F →+* Y.F}
    (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ExtendsDivisor f T)
    (he : ∀ D, ExtendsEquation f τ D (T D)) (B : Divisor X)
    (hB : QCartier (Floor B)) : QCartier (Floor (T B)) := by
  obtain ⟨m,hm,hCartier⟩ := hB
  refine ⟨m,hm,?_⟩
  rw [floorPull f T hT B,← map_nsmul]
  exact cartier (he _) hCartier

theorem rationalPull (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ExtendsDivisor f T)
    {B : Divisor X} (hB : RationalDiv B) : RationalDiv (T B) := by
  intro Q
  let P : Prime X := ⟨f Q.val,(coheight f Q.val).symm.trans Q.property⟩
  rw [hT.prime B Q P rfl]
  exact hB P


/-- Relative ampleness pulled through an affine étale morphism
commuting with the two projections. -/
theorem amplePull [IsAffineHom f] {U V : Variety k}
    {π : X.S ⟶ U.S} {q : Y.S ⟶ V.S} {j : V.S ⟶ U.S} (hsquare : f ≫ π = q ≫ j)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) {τ : X.F →+* Y.F}
    (hτ : BCHM.Graphs.InducedField f τ)
    (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ExtendsDivisor f T)
    (he : ∀ D, ExtendsEquation f τ D (T D)) {D : Divisor X} (hD : Ample π D) :
    Ample q (T D) := by
  have hr : genericPoint X.S ∈ Set.range f := ⟨genericPoint Y.S,hτ.generic⟩
  have hsub : {genericPoint X.S} ⊆ closure (Set.range f) :=
    Set.singleton_subset_iff.mpr (subset_closure hr)
  letI : IsDominant f := ⟨fun x =>
    closure_minimal hsub isClosed_closure (specializes_iff_mem_closure.mp (genericPoint_specializes x))⟩
  obtain ⟨r,c,A,hA,hEq⟩ := hD
  refine ⟨r,c,T ∘ A,fun i => ⟨(hA i).1,
    BCHM.NV.ScalarExtension.amplePull hx hy hτ hT (he _) (unramifiedPrime f hx hy)
      hsquare (hA i).2⟩,?_⟩
  rw [hEq,map_sum]
  simp only [map_smul,Function.comp_apply]

end BCHM.Session4.EtaleChange
end
