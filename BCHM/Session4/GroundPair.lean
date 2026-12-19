module

public import BCHM.Session4.GroundDivisor
public import BCHM.Session2.Subboundary
public import BCHM.Session5.FieldLift
public import BCHM.Session2.ResolutionBlowup
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.Ground
open BB.Line NV.ScalarExtension
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X W : Variety k} {Y T : Variety Ω}
attribute [local instance] Variety.scalars

theorem birational (a : Modification W X) (g : T.S ⟶ Y.S) (hg : ProjectiveOver g)
    (hs : Function.Surjective g) (C : Change X Y) (R : Change W T)
    (hp : IsPullback R.f g a.f C.f) : IsBirational g := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have : Finite (irreducibleComponents W.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents X.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V,hd,hi⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational a.f a.birational
    (Or.inl inferInstance) (Or.inl ⟨inferInstance,inferInstance⟩)
  let D := C.f ⁻¹ᵁ V
  have hd' : IsIso (g ∣_ D) := by
    have h := (isPullback_morphismRestrict g D).paste_vert hp.flip
    unfold D at h
    rw [← morphismRestrict_ι] at h
    exact (h.of_bot' (isPullback_morphismRestrict a.f V)).isIso_fst_of_isIso hi
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨y,hy,_⟩ := fibreGeneric C.square x
  obtain ⟨z,rfl⟩ := hs y
  have hz : g z ∈ D := by change C.f (g z) ∈ V; rwa [hy]
  apply isBirational_of_isIso_morphismRestrict g D hd'
  · rw [genericPoints_eq_singleton]
    rintro _ (rfl : _ = genericPoint _)
    exact (genericPoint_specializes z).mem_open (g ⁻¹ᵁ D).isOpen hz
  · rw [genericPoints_eq_singleton]
    rintro _ (rfl : _ = genericPoint _)
    exact (genericPoint_specializes (g z)).mem_open D.isOpen hz

/-- Transfer the klt test by extending a single resolution. The crepant
boundary on the extended model has exactly the original nonzero coefficients. -/
theorem klt {p : ℕ} [CharP k p] (hp : p.Prime)
    (C : Change X (extend Ω X)) (hC : C.f = proj Ω X)
    {K B : Divisor X} (h : KltPair K B) :
    KltPair (C.pull K) (C.pull B) := by
  obtain ⟨W,a,M,G,H,hw,hm,hpush,hpull,_,hs⟩ :=
    resolvePencil hp h.1 0 Session1.realZero
  have hsnc : ∀ x, SNCAt G x := by simpa using hs 0
  have hreg : NV.Regular W := fun x => (hsnc x).1
  obtain ⟨R,hR⟩ := extension Ω hw
  obtain ⟨g,hg,hgs,hpb⟩ := projectiveExtend Ω a.f a.projective (Resolution.surjective a)
  rw [← hR,← hC] at hpb
  obtain ⟨b,hb⟩ := Resolution.modification_of_birational (T := extend Ω W) (X := extend Ω X)
    g hg (birational a g hg hgs C R hpb)
  have he : R.f ≫ a.f = b.f ≫ C.f := by rw [hb];exact hpb.w
  have hG := pullback C R a b he h.1.2.2 hpull
  rw [map_add,map_add] at hG
  have hlt := (kltOnResolution K B h.1 a hw M G hm hpush hpull hsnc).mp h.2.2
  obtain ⟨n,hn,_⟩ := id hm
  have := C.flat
  have := C.surj
  have := R.flat
  have := R.surj
  have hM := NV.ScalarExtension.canonical R.sourceNormal R.normal R.square R.generic R.scalars
    R.dimension hsnc hm (R.frames M)
  have hpush' := push C R a b he hpush
  have hsub : SubPair (C.pull K) (C.pull B) :=
    ⟨C.normal,Comparison.canonicalPush b R.normal C.normal hM hpush',
      by rw [← map_add]; exact C.real h.1.2.2⟩
  have hs' := crossings R.divisors hw hreg (regularExtend Ω hreg) R.square R.generic R.scalars
    (fun D _ => R.frames D) hn (R.dimension.trans hn) hsnc
  exact ⟨hsub,C.divisors.nonneg h.2.1,
    (kltOnResolution _ _ hsub b R.normal _ _ hM hpush' hG hs').mpr (R.divisors.ltOne hlt)⟩

end BCHM.Session4.Ground
end
end
