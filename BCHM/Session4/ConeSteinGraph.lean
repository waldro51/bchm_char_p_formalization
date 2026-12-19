module

public import BCHM.Session4.ConeStein
public import BCHM.Session4.OrbitEdge
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Geometric edges on the affine Stein factor and finite images of proper schemes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.ConeStein

variable {K : Type u} [Field K] {E T : Scheme.{u}}

/-- The evaluation of all global functions at a geometric point. -/
def point (a : Spec (.of K) ⟶ E) : Γ(E,⊤) →+* K :=
  (a.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom

theorem point_comp (a : Spec (.of K) ⟶ E) (g : E ⟶ T) :
    point (a ≫ g) = (point a).comp g.appTop.hom := by
  unfold point
  rw [Scheme.Hom.comp_appTop, Category.assoc, CommRingCat.hom_comp]

theorem specMap_point (a : Spec (.of K) ⟶ E) :
    Spec.map (CommRingCat.ofHom (point a)) = a ≫ E.toSpecΓ := by
  unfold point
  rw [CommRingCat.ofHom_hom, Spec.map_comp, Scheme.toSpecΓ_naturality]
  simp

private def scalar (q : E ⟶ Spec (.of K)) : K →+* Γ(E,⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop).hom

private theorem point_scalar (q : E ⟶ Spec (.of K)) (a : Spec (.of K) ⟶ E) (ha : a ≫ q = 𝟙 _) :
    (point a).comp (scalar q) = RingHom.id K := by
  unfold point scalar
  rw [← CommRingCat.hom_comp, Category.assoc, ← Category.assoc q.appTop,
    ← Scheme.Hom.comp_appTop, ha, Scheme.Hom.id_appTop, Category.id_comp,
    Iso.inv_hom_id, CommRingCat.hom_id]

private theorem finiteScalar (q : E ⟶ Spec (.of K)) [IsProper q] : (scalar q).Finite := by
  have hq : q.appTop.hom.Finite :=
    Stacks.SteinFactorization.finite_app_of_isProper q ⊤ (isAffineOpen_top _)
  unfold scalar
  rw [CommRingCat.hom_comp]
  exact hq.comp (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2)

variable (q : E ⟶ Spec (.of K)) [IsProper q]

/-- The proper scheme has a finite-dimensional algebra of global functions.
Each rational point gives an algebra homomorphism from this algebra
to the ground field. There are only finitely many such homomorphisms. -/
theorem finitePoints :
    {x : Γ(E,⊤) →+* K | ∃ a : Spec (.of K) ⟶ E, a ≫ q = 𝟙 _ ∧ point a = x}.Finite := by
  let := (scalar q).toAlgebra
  have : Module.Finite K Γ(E,⊤) := RingHom.finite_algebraMap.mp (finiteScalar q)
  refine (Set.finite_range (fun t : Γ(E,⊤) →ₐ[K] K => t.toRingHom)).subset ?_
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨{ toRingHom := point a
           commutes' := fun r => DFunLike.congr_fun (point_scalar q a ha) r },rfl⟩

theorem finitePointImage (g : E ⟶ T) :
    {x : Γ(T,⊤) →+* K | ∃ a : Spec (.of K) ⟶ E, a ≫ q = 𝟙 _ ∧ point (a ≫ g) = x}.Finite := by
  refine ((finitePoints q).image (fun x => x.comp g.appTop.hom)).subset ?_
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨point a,⟨a,ha,rfl⟩,(point_comp a g).symm⟩

/-- The target need not have a structure morphism to the ground field. -/
theorem finiteImage (g : E ⟶ T) [IsAffine T] :
    {x : Spec (.of K) ⟶ T | ∃ a : Spec (.of K) ⟶ E, a ≫ q = 𝟙 _ ∧ a ≫ g = x}.Finite := by
  refine ((finitePointImage q g).image (fun x =>
    Spec.map (CommRingCat.ofHom x) ≫ inv T.toSpecΓ)).subset ?_
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨point (a ≫ g),⟨a,ha,rfl⟩,by
    dsimp only
    rw [specMap_point, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩

/-- Connectedness forces the kernels of two evaluations to coincide, since
the spectrum of a finite-dimensional algebra is discrete. Each evaluation
is the identity on the ground field, so it is determined by its kernel. -/
theorem point_eq [PreconnectedSpace E] (a a' : Spec (.of K) ⟶ E)
    (ha : a ≫ q = 𝟙 _) (ha' : a' ≫ q = 𝟙 _) :
    point a = point a' := by
  let := (scalar q).toAlgebra
  have : Module.Finite K Γ(E,⊤) := RingHom.finite_algebraMap.mp (finiteScalar q)
  have : IsArtinianRing Γ(E,⊤) := IsArtinianRing.of_finite K _
  have : DiscreteTopology (Spec Γ(E,⊤)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum Γ(E,⊤)))
  let z : PrimeSpectrum K := ⟨⊥,inferInstance⟩
  have he : Spec.map (CommRingCat.ofHom (point a)) z =
      Spec.map (CommRingCat.ofHom (point a')) z := by
    rw [specMap_point, specMap_point]
    exact (isPreconnected_range E.toSpecΓ.continuous).subsingleton
      (Set.mem_range_self (a z)) (Set.mem_range_self (a' z))
  have hk : RingHom.ker (point a) = RingHom.ker (point a') :=
    congrArg (PrimeSpectrum.asIdeal (R := Γ(E,⊤))) he
  refine RingHom.ext fun r => ?_
  have ht : r - scalar q (point a r) ∈ RingHom.ker (point a) := by
    rw [RingHom.mem_ker,map_sub,← RingHom.comp_apply,point_scalar q a ha]
    exact sub_self _
  rw [hk,RingHom.mem_ker,map_sub,← RingHom.comp_apply,point_scalar q a' ha'] at ht
  exact (sub_eq_zero.mp ht).symm

theorem image_eq [PreconnectedSpace E] (g : E ⟶ T) [IsAffine T]
    (a a' : Spec (.of K) ⟶ E) (ha : a ≫ q = 𝟙 _) (ha' : a' ≫ q = 𝟙 _) :
    a ≫ g = a' ≫ g := by
  apply (cancel_mono T.toSpecΓ).mp
  rw [← specMap_point, ← specMap_point, point_comp, point_comp, point_eq q a a' ha ha']

section Graph
variable {k : Type u} [Field k] {P : Scheme.{u}}
    (b : P ⟶ Spec (.of k)) [LocallyOfFiniteType b] [IsAffine P]
    (f : E ⟶ P) [IsProper f] (v : E ⟶ T) [IsFinite v]

def graph : Orbit.Graph Γ(E,⊤) Γ(pullback v v,⊤) where
  fst := (pullback.fst v v).appTop.hom
  snd := (pullback.snd v v).appTop.hom
  left := finiteFst b f v
  right := finiteSnd b f v
  flip := fun d => flip v d

theorem edge_iff [IsAlgClosed K] (x y : Γ(E,⊤) →+* K) :
    (graph b f v).Edge x y ↔ ∃ a a' : Spec (.of K) ⟶ E,
      a ≫ v = a' ≫ v ∧ point a = x ∧ point a' = y := by
  constructor
  · rintro ⟨d,rfl,rfl⟩
    obtain ⟨s,hs⟩ := lift b (pullback.fst v v ≫ f) d
    have h : point s = d := congrArg CommRingCat.Hom.hom hs
    exact ⟨s ≫ pullback.fst v v,s ≫ pullback.snd v v,by
      rw [Category.assoc,Category.assoc,pullback.condition],
      by rw [point_comp,h]; rfl,by rw [point_comp,h]; rfl⟩
  · rintro ⟨a,a',he,rfl,rfl⟩
    refine ⟨point (pullback.lift a a' he),?_,?_⟩
    · change (point _).comp (pullback.fst v v).appTop.hom = _
      rw [← point_comp, pullback.lift_fst]
    · change (point _).comp (pullback.snd v v).appTop.hom = _
      rw [← point_comp, pullback.lift_snd]

end Graph
end BCHM.BPF.ConeStein
end
