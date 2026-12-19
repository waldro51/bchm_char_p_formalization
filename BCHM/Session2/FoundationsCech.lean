module

public import BCHM.Session2.FoundationsSheaf
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechCohomologyIso
import StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedAlternatingComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From affine Čech cohomology to rational cochains

Restrict the explicit Čech complex to the base field and read the components
in the function field. The comparison for affine intersections identifies its
homology with proper coherent cohomology, independently of the chosen cover.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.HProjective Stacks.Cohomology.CechSheaf
open scoped Classical
universe u
namespace BCHM.Foundations.Rational

variable {k : Type u} [Field k] {X : Variety k} {r : ℕ}
attribute [local instance] Variety.scalars

private theorem representatives {M : Type u} [AddCommGroup M] [Module k M]
    (S : ShortComplex (ModuleCat.{u} k))
    (e : S.X₂ →ₗ[k] M) (he : Function.Injective e)
    (Z B : Set M) (hz : ∀ z, z ∈ Z ↔ ∃ x, e x = z ∧ S.g.hom x = 0)
    (hb : ∀ z, z ∈ B ↔ ∃ y, e (S.f.hom y) = z)
    (T : ModuleCat.{u} k) [Module.Finite k T] (iso : S.homology ≅ T) :
    ∃ w : Fin (Module.finrank k T) → M, (∀ i, w i ∈ Z) ∧
      (∀ z ∈ Z, ∃ c : Fin (Module.finrank k T) → k, z - ∑ i, c i • w i ∈ B) ∧
      ∀ c : Fin (Module.finrank k T) → k, (∑ i, c i • w i) ∈ B → ∀ i, c i = 0 := by
  let L := S.moduleCatToCycles.range
  let Q := S.g.hom.ker ⧸ L
  let E : Q ≃ₗ[k] T := (S.moduleCatHomologyIso.symm ≪≫ iso).toLinearEquiv
  let p : S.g.hom.ker →ₗ[k] T := E.toLinearMap.comp L.mkQ
  have surj : Function.Surjective p := E.surjective.comp L.mkQ_surjective
  have zero (x : S.g.hom.ker) : p x = 0 ↔ ∃ y, S.f.hom y = x.val := by
    have hh : p x = 0 ↔ L.mkQ x = 0 := by
      change E (L.mkQ x) = 0 ↔ _
      rw [← E.map_zero,E.injective.eq_iff]
    rw [hh,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y,hy⟩ => ⟨y,congrArg Subtype.val hy⟩,
      fun ⟨y,hy⟩ => ⟨y,Subtype.ext hy⟩⟩
  let b := Module.finBasis k T
  choose a ha using fun i => surj (b i)
  let A := e.comp S.g.hom.ker.subtype
  have sub (x : S.g.hom.ker) : A x ∈ B ↔ p x = 0 := by
    rw [hb,zero]
    exact exists_congr fun y => he.eq_iff
  refine ⟨fun i => A (a i),fun i => (hz _).mpr ⟨_,rfl,(a i).property⟩,?_,?_⟩
  · intro z h
    obtain ⟨x,rfl,hx⟩ := (hz _).mp h
    let y : S.g.hom.ker := ⟨x,hx⟩
    let c := b.repr (p y)
    refine ⟨c,?_⟩
    have h' : A (y - ∑ i, c i • a i) ∈ B := by
      rw [sub,map_sub,map_sum]
      simp only [map_smul,ha]
      exact sub_eq_zero.mpr (b.sum_repr (p y)).symm
    simp only [map_sub,map_sum,map_smul] at h'
    exact h'
  · intro c h
    have hs : A (∑ i, c i • a i) ∈ B := by simpa only [map_sum,map_smul] using h
    have h' := (sub _).mp hs
    simp only [map_sum,map_smul,ha] at h'
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h'

structure Atlas (X : Variety k) (r : ℕ) where
  U : Fin r → X.S.Opens
  aff : ∀ i, IsAffineOpen (U i)
  live : ∀ i, Nonempty (U i)
  cover : ∀ x : X.S, ∃ i, x ∈ U i

variable (hx : IsNormal X.S) (D : Divisor X) (V : Atlas X r)

private def ground (X : Variety k) : k →+* Γ(X.S,⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom

private theorem scalar_restrict (U : X.S.Opens) [Nonempty U] (c : k) :
    X.S.germToFunctionField U
      (X.S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (ground X c)) =
        algebraMap k X.F c := by
  exact X.S.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) (genericPoint X.S)
    (generic (X := X) inferInstance) (ground X c)

private abbrev opens (i : ULift.{u} (Fin r)) := V.U i.down

private theorem covered : (⊤ : X.S.Opens) = ⨆ i, opens V i := by
  symm
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := V.cover x
  exact Opens.mem_iSup.mpr ⟨⟨i⟩,hi⟩

private theorem live {n : ℕ} (i : Fin (n+1) → Fin r) :
    Nonempty (⨅ j, V.U (i j) : X.S.Opens) := by
  refine ⟨⟨genericPoint X.S,?_⟩⟩
  rw [← SetLike.mem_coe,Opens.coe_iInf,Set.mem_iInter]
  exact fun j => generic (V.live (i j))

private abbrev complex := cechModuleComplex ⊤ (opens V) (covered V) (sheaf hx D)

private abbrev term (n : ℕ) :=
  (ModuleCat.restrictScalars (ground X)).obj ((complex hx D V).X n)

private abbrev component {n : ℕ} (z : term hx D V n) (i : Fin (n+1) → Fin r) :
    space hx D (⨅ j, V.U (i j)) :=
  (show ∀ i : Fin (n+1) → ULift.{u} (Fin r), space hx D (⨅ j, opens V (i j)) from z)
    (ULift.up ∘ i)

private def read (n : ℕ) : term hx D V n →ₗ[k] ((Fin (n+1) → Fin r) → X.F) where
  toFun z i := (component hx D V z i).val ⟨live V i⟩
  map_add' _ _ := rfl
  map_smul' c z := by
    funext i
    have := live V i
    exact (congrArg (fun a : X.F => a * (component hx D V z i).val ⟨this⟩)
      (scalar_restrict (⨅ j, V.U (i j)) c)).trans (Algebra.smul_def _ _).symm

private theorem injective (n : ℕ) : Function.Injective (read hx D V n) := by
  intro y z h
  funext i
  exact Subtype.ext (funext fun _ => congrFun h (ULift.down ∘ i))

private theorem image (n : ℕ) (z : (Fin (n+1) → Fin r) → X.F) :
    (∀ i, IsSection D (⨅ j, V.U (i j)) 1 (z i)) ↔ ∃ y, read hx D V n y = z := by
  constructor
  · intro h
    let y (i : Fin (n+1) → ULift.{u} (Fin r)) : space hx D (⨅ j, opens V (i j)) :=
      ⟨fun _ => z (ULift.down ∘ i),fun _ => h _⟩
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩ i
    exact (component hx D V y i).property _

private abbrev diff (n : ℕ) :=
  (ModuleCat.restrictScalars (ground X)).map ((complex hx D V).d n (n+1))

private def val {U : X.S.Opens} (hu : Nonempty U) : space hx D U →+ X.F where
  toFun z := z.val ⟨hu⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem read_diff (n : ℕ) (z : term hx D V n) (i : Fin (n+2) → Fin r) :
    read hx D V (n+1) ((diff hx D V n).hom z) i =
      ∑ j : Fin (n+2), (-1:X.F)^j.val * read hx D V n z (i ∘ j.succAbove) := by
  unfold diff complex
  rw [cechModuleComplex_d]
  let U := ⨅ j, V.U (i j)
  let h (j : Fin (n+2)) : U ≤ ⨅ l, V.U ((i ∘ j.succAbove) l) :=
    le_iInf fun l => iInf_le (fun j => V.U (i j)) (j.succAbove l)
  change val hx D (live V i)
    (∑ j : Fin (n+2), (-1:ℤ)^j.val •
      restrict hx D (h j) (component hx D V z (i ∘ j.succAbove))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rfl

private abbrev triangle (n : ℕ) :=
  ((complex hx D V).sc' n (n+1) (n+2)).map (ModuleCat.restrictScalars (ground X))

private def comparison (hp : IsHProjective X.toSpec)
    (hqc : (sheaf hx D).IsQuasicoherent) (n : ℕ) :
    (triangle hx D V n).homology ≅ cohomologyOverField k X.toSpec (sheaf hx D) (n+1) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have : IsSeparated (terminal.from X.S) := by
    rw [← terminal.comp_from X.toSpec]
    infer_instance
  have ha (p : ℕ) (s : Fin (p+1) → ULift.{u} (Fin r)) :
      IsAffineOpen (⨅ j, opens V (s j)) :=
    IsAffineOpen.iInf (fun j => V.aff (s j).down)
  refine Iso.trans ?_ (eqToIso (cohomologyOverField_eq_restrictScalars_appTop k X.toSpec
    (sheaf hx D) (n+1)).symm)
  let F := ModuleCat.restrictScalars.{u} (ground X)
  have : F.PreservesHomology :=
    Stacks.Cohomology.CechAcyclic.preservesHomology_restrictScalars _
  let e := Stacks.Cohomology.CechIso.cechHomologyIsoRightDerived
    X.S ⊤ (opens V) (covered V) ha (sheaf hx D) (n+1)
  let e' := HomologicalComplex.homologyMapIso
    (cechComplexModuleIso ⊤ (opens V) (covered V) (sheaf hx D)) (n+1)
  let e'' := (complex hx D V).homologyIsoSc' n (n+1) (n+2) (by simp) (by simp)
  exact ((complex hx D V).sc' n (n+1) (n+2)).mapHomologyIso F ≪≫
    F.mapIso (e ≪≫ e' ≪≫ e'').symm

def dimension (p : ℕ) : ℕ := Module.finrank k (cohomologyOverField k X.toSpec (sheaf hx D) p)

theorem finite (hp : IsHProjective X.toSpec) (hc : Cartier D) (n : ℕ) :
    let Z := {z : (Fin (n+2) → Fin r) → X.F |
      (∀ i, IsSection D (⨅ j, V.U (i j)) 1 (z i)) ∧
      (fun i : Fin (n+3) → Fin r =>
        ∑ j : Fin (n+3), (-1:X.F)^j.val * z (i ∘ j.succAbove)) = 0}
    let B := {z : (Fin (n+2) → Fin r) → X.F |
      ∃ b : (Fin (n+1) → Fin r) → X.F, (∀ i, IsSection D (⨅ j, V.U (i j)) 1 (b i)) ∧
        (fun i : Fin (n+2) → Fin r =>
          ∑ j : Fin (n+2), (-1:X.F)^j.val * b (i ∘ j.succAbove)) = z}
    ∃ w : Fin (dimension hx D (n+1)) → ((Fin (n+2) → Fin r) → X.F), (∀ i, w i ∈ Z) ∧
      (∀ z ∈ Z, ∃ c : Fin (dimension hx D (n+1)) → k, z - ∑ i, c i • w i ∈ B) ∧
      ∀ c : Fin (dimension hx D (n+1)) → k, (∑ i, c i • w i) ∈ B → ∀ i, c i = 0 := by
  intro Z B
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := invertible hx D hc
  have := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X.S (sheaf hx D)
  have hqc := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (sheaf hx D)).1
  have := finiteDimensional_cohomologyOverField_of_isProper k X.toSpec (sheaf hx D) (n+1)
  refine representatives (triangle hx D V n) (read hx D V (n+1)) (injective hx D V _)
    Z B ?_ ?_ _ (comparison hx D V hp hqc n)
  · intro z
    constructor
    · rintro ⟨hz,h⟩
      obtain ⟨x,rfl⟩ := (image hx D V _ z).mp hz
      refine ⟨x,rfl,injective hx D V (n+2) ?_⟩
      rw [map_zero]
      exact (funext (read_diff hx D V (n+1) x)).trans h
    · rintro ⟨x,rfl,h⟩
      refine ⟨(image hx D V _ _).mpr ⟨x,rfl⟩,?_⟩
      change (diff hx D V (n+1)).hom x = 0 at h
      rw [← funext (read_diff hx D V (n+1) x),h,map_zero]
  · intro z
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨y,rfl⟩ := (image hx D V n b).mp hb
      exact ⟨y,funext (read_diff hx D V n y)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,(image hx D V n _).mpr ⟨y,rfl⟩,(funext (read_diff hx D V n y)).symm⟩

end BCHM.Foundations.Rational
