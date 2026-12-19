module

public import BCHM.Session3.RankFrames
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.SectionPowerOpen
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import Mathlib.Tactic.Linarith

/-! On a relative affine open a local section of a divisorial sheaf
has the nonvanishing locus in the definition of AmpleCartier.
Adapted from the global section calculation in FoundationsFormula. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.ModuleStalk Stacks.NonvanishingLocusRestrict Stacks.SectionPowerOpen
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational
variable {k : Type u} [Field k] {X W : Variety k} {π : X.S ⟶ W.S}

theorem locus_congr {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N)
    (U : Y.Opens) (s : Γ(M,U)) :
    nonvanishingLocusOn N U (e.hom.app U s) = nonvanishingLocusOn M U s := by
  ext x
  by_cases hx : x ∈ U
  · rw [mem_nonvanishingLocusOn_iff _ _ hx,mem_nonvanishingLocusOn_iff _ _ hx,
      ← mapFun_germ,mem_maximalSmul_mapFun_iff]
  · exact iff_of_false (fun h => hx (nonvanishingLocusOn_subset _ _ _ h))
      (fun h => hx (nonvanishingLocusOn_subset _ _ _ h))

variable (hx : IsNormal X.S) (D : Divisor X)

theorem basis_avoids {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (a : M)
    (h : Function.Bijective fun r : R => r • a) :
    a ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  intro hm
  let I := IsLocalRing.maximalIdeal R
  have ha : ∃ r ∈ I, r • a = a := by
    refine Submodule.smul_induction_on (p := fun x => ∃ r ∈ I, r • a = x) hm ?_ ?_
    · intro r hr x _
      obtain ⟨s,rfl⟩ := h.surjective x
      exact ⟨r*s,Ideal.mul_mem_right _ _ hr,(mul_smul r s a)⟩
    · rintro _ _ ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩
      exact ⟨r+s,I.add_mem hr hs,add_smul _ _ _⟩
  obtain ⟨r,hr,he⟩ := ha
  have : r = 1 := h.injective (he.trans (one_smul R a).symm)
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one (this ▸ hr)

def localSection {U : X.S.Opens} {z : X.F} (hz : IsSection D U 1 z) :
    (sheaf hx D).val.obj (op U) := (⟨fun _ => z,fun _ => hz⟩ : space hx D U)

theorem local_nonvanishing (hc : Cartier D) {U : X.S.Opens} {z : X.F}
    (hz : IsSection D U 1 z) (x : X.S) :
    x ∈ nonvanishingLocusOn (X := X.S) (sheaf hx D) U (localSection hx D hz) ↔
      x ∈ U ∧ GeneratesAt D 1 z x := by
  let M : X.S.Modules := sheaf hx D
  let s : Γ(M,U) := localSection hx D hz
  change x ∈ nonvanishingLocusOn M U s ↔ _
  by_cases hxU : x ∈ U
  · rw [mem_nonvanishingLocusOn_iff _ _ hxU,and_iff_right hxU]
    change M.presheaf.germ U x hxU s ∉ maximalSmul M x ↔ GeneratesAt D 1 z x
    constructor
    · intro hn
      obtain ⟨O,f,hxO,hf,hO⟩ := hc x
      let V := U ⊓ O
      have hxV : x ∈ V := ⟨hxU,hxO⟩
      have hV (P : Prime X) (hp : P.val ∈ V) : D P = (ord P f : ℝ) := hO P hp.2
      have hv : Nonempty V := ⟨⟨x,hxV⟩⟩
      let e : Γ(M,V) := frame hx D hf hV
      let i : V ⟶ U := homOfLE inf_le_left
      obtain ⟨c,hc⟩ := (trivial hx D hf hV V le_rfl).surjective (M.presheaf.map i.op s)
      have hce : c • e = M.presheaf.map i.op s := hc
      have hg : M.presheaf.germ U x hxU s =
          X.S.presheaf.germ V x hxV c • M.presheaf.germ V x hxV e := by
        rw [← M.presheaf.germ_res_apply i x hxV s,← hce,Scheme.Modules.germ_smul]
      have hunit : IsUnit (X.S.presheaf.germ V x hxV c) := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro h
        apply hn
        rw [hg]
        exact Submodule.smul_mem_smul h (Submodule.mem_top : M.presheaf.germ V x hxV e ∈
          (⊤ : Submodule (X.S.presheaf.stalk x) (M.presheaf.stalk x)))
      have hc0 : c ≠ 0 := by intro h; exact hunit.ne_zero (by rw [h,map_zero])
      have hcf : X.S.germToFunctionField V c * f⁻¹ = z :=
        congrArg (fun y : space hx D V => y.val ⟨hv⟩) hce
      have h₀ := (map_ne_zero_iff _ (X.S.germToFunctionField_injective V)).mpr hc0
      rw [← hcf]
      refine ⟨mul_ne_zero h₀ (inv_ne_zero hf),X.S.basicOpen c,
        (X.S.mem_basicOpen c x hxV).mpr hunit,fun P hp => ?_⟩
      have ho : ord P (X.S.germToFunctionField V c) = 0 :=
        Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,X.S.basicOpen_le c hp⟩ hp
      rw [hV P (X.S.basicOpen_le c hp)]
      unfold ord at *
      rw [Scheme.ord_mul h₀ (inv_ne_zero hf),ho,Scheme.ord_inv]
      simp
    · rintro ⟨h₀,O,hxO,hO⟩
      let V := U ⊓ O
      have hxV : x ∈ V := ⟨hxU,hxO⟩
      have he (P : Prime X) (hp : P.val ∈ V) : D P = (ord P z⁻¹ : ℝ) := by
        have h := hO P hp.2
        simp only [Nat.cast_one,one_mul] at h
        rw [ord,Scheme.ord_inv,Int.cast_neg]
        unfold ord at h
        linarith
      let e : Γ(M,V) := frame hx D (inv_ne_zero h₀) he
      let i : V ⟶ U := homOfLE inf_le_left
      have hs : M.presheaf.map i.op s = e := by
        refine Subtype.ext (funext fun _ => ?_)
        exact (inv_inv z).symm
      have hq := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul (X := X.S) (L := M)
        e (trivial hx D (inv_ne_zero h₀) he) x hxV
      rw [← M.presheaf.germ_res_apply i x hxV s,hs]
      exact basis_avoids (M.presheaf.germ V x hxV e) hq
  · exact iff_of_false (fun h => hxU (nonvanishingLocusOn_subset _ _ _ h)) (fun h => hxU h.1)


/-- Work with sections on the source instead of repeatedly changing
the ambient scheme to an open subscheme. -/
def PowerTest {Y : Scheme.{u}} (M : Y.Modules) [IsInvertibleModule Y M] (U : Y.Opens) : Prop :=
  ∀ x ∈ U, ∃ m : ℕ, 0 < m ∧ ∃ s : Γ(tensorPowModule Y M (m : ℤ),U),
    x ∈ nonvanishingOpenOn (tensorPowModule Y M (m : ℤ)) U s ∧
      IsAffineOpen (nonvanishingOpenOn (tensorPowModule Y M (m : ℤ)) U s)

open Stacks.AmpleLocallyClosed Stacks.AmplePullbackPart1 Stacks.NonvanishingOpen in
theorem power_test {Y : Scheme.{u}} (M : Y.Modules) [IsInvertibleModule Y M]
    (U : Y.Opens) [CompactSpace U] :
    IsAmple U.toScheme (Stacks.AmpleLocallyClosed.pullbackModule U.ι M) ↔ PowerTest M U := by
  let L := Stacks.AmpleLocallyClosed.pullbackModule U.ι M
  constructor
  · intro ha x hx
    obtain ⟨m,hm,s,V,he,hy,hV⟩ := ha.2 (⟨x,hx⟩ : U.toScheme)
    let N := tensorPowModule Y M (m : ℤ)
    let e : tensorPowModule U.toScheme L (m : ℤ) ≅
        Stacks.AmpleLocallyClosed.pullbackModule U.ι N :=
      (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso U.ι M m).symm
    let t := Scheme.Modules.Hom.app (X := U.toScheme) e.hom ⊤ s
    have ht : (nonvanishingOpen U.toScheme (Stacks.AmpleLocallyClosed.pullbackModule U.ι N)
        t : Set U.toScheme) = (V : Set U.toScheme) :=
      (nonvanishingLocus_congr e s).trans he.symm
    refine ⟨m,hm,sectionOfRestrictGlobalSection U N t,?_,?_⟩
    · apply (mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection U N t
        (⟨x,hx⟩ : U.toScheme)).mp
      change (⟨x,hx⟩ : U.toScheme) ∈ (nonvanishingOpen U.toScheme
        (Stacks.AmpleLocallyClosed.pullbackModule U.ι N) t : Set U.toScheme)
      rwa [ht]
    · rw [isAffineOpen_nonvanishingOpenOn_iff,restrictSection_sectionOfRestrictGlobalSection]
      exact (show nonvanishingOpen U.toScheme (Stacks.AmpleLocallyClosed.pullbackModule U.ι N)
        t = V from SetLike.coe_injective ht).symm ▸ hV
  · intro ht
    refine ⟨inferInstanceAs (CompactSpace U),fun x => ?_⟩
    obtain ⟨m,hm,t,hx,hA⟩ := ht x.val x.property
    let N := tensorPowModule Y M (m : ℤ)
    let e : Stacks.AmpleLocallyClosed.pullbackModule U.ι N ≅
        tensorPowModule U.toScheme L (m : ℤ) :=
      Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso U.ι M m
    let s := restrictSection U N t
    refine ⟨m,hm,Scheme.Modules.Hom.app (X := U.toScheme) e.hom ⊤ s,nonvanishingOpen U.toScheme
      (Stacks.AmpleLocallyClosed.pullbackModule U.ι N) s,(nonvanishingLocus_congr e s).symm,?_,?_⟩
    · exact (mem_nonvanishingLocus_restrictSection_iff U N t x).mpr hx
    exact (isAffineOpen_nonvanishingOpenOn_iff N U t).mp hA

end BCHM.Session3.Rank
end
