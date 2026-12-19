module

public import BCHM.Session4.StageBranchExtension
public import BCHM.Session4.StagePatchGluing
public import BCHM.Session4.StageUnionGenerator
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF
open Scheme.IdealSheafData
variable {X Y T R : Scheme.{u}}
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace PatchSection
variable {P : Line X} {Q : Line Y} {i : R ⟶ X} {g : R ⟶ Y} {p n : ℕ}
variable {I J : X.IdealSheafData}

theorem subChar (hp : IsInCharacteristic X p) (f : T ⟶ X) :
    IsInCharacteristic T p := by
  simpa only [map_natCast,map_zero] using congrArg f.appTop
    (cast_eq_zero_of_isInCharacteristic hp ⊤)

/-- Descend the new section from the normalization, then glue across the
scheme-theoretic intersection after killing its nilpotents. -/
theorem ontoUnion [IsLocallyNoetherian X] [CompactSpace X] [IsReduced J.subscheme]
    (hp : p.Prime) (hchar : IsInCharacteristic X p)
    (d : R ⟶ J.subscheme) [IsProper d] (hd : d ≫ J.subschemeι = i)
    (hsur : Function.Surjective d) (hconn : ConnectedOver d Set.univ)
    (a : T ⟶ R) (j : T ⟶ I.subscheme) (hj : j ≫ I.subschemeι = a ≫ i)
    (b : T ⟶ (I ⊔ J).subscheme) [QuasiCompact b] (hb : b ≫ (I ⊔ J).subschemeι = a ≫ i)
    (hbs : Function.Surjective b)
    (s : PatchSection P I.subschemeι n) (t : PatchSection P i n)
    (he : s.pull j hj = t.pull a rfl) :
    ∃ (m : ℕ) (z : PatchSection P (I ⊓ J).subschemeι m), 0 < n → 0 < m ∧
      (∀ x, s.NonzeroAt x → z.NonzeroAt (inclusion (inf_le_left : I ⊓ J ≤ I) x)) ∧
      (∀ y, t.NonzeroAt y → z.NonzeroAt (inclusion (inf_le_right : I ⊓ J ≤ J) (d y))) := by
  have : CompactSpace J.subscheme := QuasiCompact.compactSpace_of_compactSpace J.subschemeι
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have : AlgebraicGeometry.IsNoetherian J.subscheme := ⟨⟩
  obtain ⟨r,v,hr,hv⟩ := descend hp (subChar hchar J.subschemeι) d hd hsur hconn t
  have h₁ : b ≫ inclusion le_sup_left = j := by
    apply (cancel_mono I.subschemeι).mp
    rw [Category.assoc,inclusion_subschemeι,hb,hj]
  have h₂ : b ≫ inclusion le_sup_right = a ≫ d := by
    apply (cancel_mono J.subschemeι).mp
    rw [Category.assoc,inclusion_subschemeι,hb,Category.assoc,hd]
  have he' : (s.power r).pull (b ≫ inclusion le_sup_left)
      (g := b ≫ (I ⊔ J).subschemeι) (by rw [Category.assoc,inclusion_subschemeι]) =
      v.pull (b ≫ inclusion le_sup_right) (by rw [Category.assoc,inclusion_subschemeι]) := by
    have aux (u : T ⟶ X) (e : u = a ≫ i) :
        (s.power r).pull (g := u) j (hj.trans e.symm) =
        v.pull (g := u) (a ≫ d) (by rw [Category.assoc,hd,e]) := by
      subst u
      rw [pull_power,he,← pull_power,← hv,pull_comp]
    rw [pull_eq (s.power r) _ (hj.trans hb.symm) h₁,
      pull_eq v _ (show (a ≫ d) ≫ J.subschemeι = b ≫ (I ⊔ J).subschemeι by
        rw [Category.assoc,hd,hb]) h₂]
    exact aux _ hb
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,z,he,hz,hz'⟩ := glue I J (subChar hchar (I ⊔ J).subschemeι) b hbs (s.power r) v he'
  refine ⟨_,z,fun hn => ⟨Nat.mul_pos (Nat.mul_pos hn hr) he,?_,?_⟩⟩
  · intro x hx
    rw [← nonzero_pull z _ (inclusion_subschemeι inf_le_left),hz]
    exact (hx.power r).power e
  · intro y hy
    rw [← nonzero_pull z _ (inclusion_subschemeι inf_le_right),hz']
    apply NonzeroAt.power
    rw [← nonzero_pull v d hd,hv]
    exact hy.power r

theorem pull_zero {f : T ⟶ X} (a : R ⟶ T) (ha : a ≫ f = i) :
    (zero P f n).pull a ha = zero P i n := by
  apply ext
  intro j x hj
  rw [value_pull,value_zero,value_zero,map_zero]

/-- Sections from the old piece generate over the full fibres meeting
the overlap. The remaining closed points are separated from its image. -/
theorem newGenerator [IsLocallyNoetherian Y] [CompactSpace Y] [IsProper g]
    (hp : p.Prime) (hchar : IsInCharacteristic Y p) (hQ : Q.Extendible)
    (C : BranchComparison (P.pull i) (Q.pull g))
    (E : BranchComparison (Q.pull g) (P.pull i))
    (hCE : ∀ j l y hj hl, C.ratio j l y hj hl * E.ratio l j y hl hj = 1)
    [IsReduced T] (a : T ⟶ R) [IsClosedImmersion a]
    (hc : ConnectedOver g (Set.range a))
    (j : T ⟶ I.subscheme) (hj : j ≫ I.subschemeι = a ≫ i)
    (hn : 0 < n) (hgen : Generates P I.subschemeι n ⊤)
    (y : R) (hy : IsClosed ({y} : Set R)) :
    ∃ (m : ℕ) (s : PatchSection P I.subschemeι m) (t : PatchSection P i m),
      0 < m ∧ s.pull j hj = t.pull a rfl ∧ t.NonzeroAt y := by
  by_cases h : g y ∈ Set.range (a ≫ g)
  · obtain ⟨x,hx⟩ := h
    obtain ⟨s,hs⟩ := ofGenerator (hgen (j x) trivial)
    obtain ⟨r,v,hr,hv,hnv⟩ := moveExtend C E hCE a (s.pull j hj)
      (branchExtension hp hchar hQ a hc hn)
    refine ⟨_,s.power r,v,Nat.mul_pos hn hr,by rw [pull_power,hv],hnv x y hx ?_⟩
    rwa [nonzero_pull]
  have hy' : IsClosed ({g y} : Set Y) := by rw [← Set.image_singleton]; exact g.isClosedMap _ hy
  obtain ⟨r,u,hr,huy,hu⟩ := separate Q hQ (a ≫ g) _ hy' h
  have hzero : (u.pull g (Category.comp_id g)).pull a rfl = zero Q (a ≫ g) (1*r) := by
    rw [pull_comp]
    exact hu
  obtain ⟨t,ht,htn⟩ := moveZero E a _ hzero
  exact ⟨_,zero P _ _,t,Nat.mul_pos one_pos hr,by rw [pull_zero,ht],
    htn y ((nonzero_pull _ _ _ _).mpr huy)⟩

end PatchSection
end BCHM.BPF
end
