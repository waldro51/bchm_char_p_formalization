module

public import BCHM.Session4.FaceSupport
public import BCHM.Session4.StageRestrict
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U : Variety k} {p : ℕ} [CharP k p]

/-- Restrict both source and target to the closed support and its image. -/
theorem ConnectedOver.closedImage {R T V B : Scheme.{u}}
    {f : R ⟶ B} {F : Set R} (hc : ConnectedOver f F)
    (u : T ⟶ R) [IsClosedImmersion u] (hF : Set.range u = F)
    (i : V ⟶ B) [IsClosedImmersion i] (d : T ⟶ V) (hd : d ≫ i = u ≫ f) :
    ConnectedOver d Set.univ := by
  have hu : ConnectedOver u Set.univ := by
    intro K _ _ t
    have : Subsingleton (↥(pullback u t)) :=
      (pullback.snd u t).isClosedEmbedding.injective.subsingleton
    exact Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton
  have hh : ConnectedOver (u ≫ f) Set.univ := by
    apply ConnectedOver.backward (g := u) (h := 𝟙 R) (v := f) (G := F)
      inferInstance isClosed_univ _ hu
    · rwa [Category.id_comp]
    · rw [Set.image_univ,hF]
      change F = id '' F
      rw [Set.image_id]
  have hs : IsPullback (𝟙 T) d (u ≫ f) i :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp,hd]⟩
  exact hh.baseChange hs

set_option backward.isDefEq.respectTransparency false in
/-- The source floor need not be saturated over its image. Connectedness
on the floor suffices for passing a generated power across the step. -/
theorem semiOnAcross (hp : p.Prime) (hx : IsNormal X.S) (hz : IsNormal Z.S)
    (q : Z.S ⟶ U.S) (hq : ProjectiveOver q) (f : X.S ⟶ Z.S) (g : Y.S ⟶ Z.S)
    (hf : Contraction f) (hg : Contraction g)
    {M : Divisor X} {N : Divisor Y} {P : Divisor Z} (hM : QPull f M P) (hN : QPull g N P)
    (F : Set X.S) (G : Set Y.S) (hG : IsClosed G) (hsub : g '' G ⊆ f '' F)
    (hc : ConnectedOver f F) (hs : SemiOn (f ≫ q) M F) : SemiOn (g ≫ q) N G := by
  obtain ⟨r,A,T,u,hr,hA,hi,_,hrange,n,hn,hgen⟩ := hs
  obtain ⟨m,hm,hm'⟩ := hM.exact
  obtain ⟨e,he,he'⟩ := hN.exact
  have hm'' := restrict_nat hm' e
  have he'' := restrict_nat he' m
  rw [smul_comm m e P,← mul_smul m e N] at he''
  rw [← mul_smul e m M] at hm''
  obtain ⟨B,hB⟩ := lineOfCartier hz hm''.1
  have hB' := hB.pull hz hf.2.2.1 hm''
  have : IsProper f := isProper_of_isProjectiveMorphism _ hf.1.1
  have : IsProper q := isProper_of_isProjectiveMorphism _ hq.1
  have hF : IsClosed F := hrange ▸ u.isClosedMap.isClosed_range
  let E : Closeds Z.S := ⟨f '' F,f.isClosedMap F hF⟩
  let I := Scheme.IdealSheafData.vanishingIdeal E
  let i := I.subschemeι
  have hE : Set.range i = f '' F := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal E
  have huf : Set.range (u ≫ f) = Set.range i := by
    rw [hE,← hrange,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp]
  obtain ⟨d,hd⟩ := liftReduced i _ huf.le
  have : IsProper (d ≫ i) := by rw [hd]; infer_instance
  have := IsProper.of_comp d i
  have hsur : Function.Surjective d := by
    intro y
    obtain ⟨x,hx⟩ := huf.ge (Set.mem_range_self y)
    refine ⟨x,i.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,hd,hx]
  have hconn := hc.closedImage u hrange i d hd
  have hsB : SemiPull (i ≫ q) (B.pull i) d := by
    refine ⟨r*n,Nat.mul_pos hr hn,fun O => ?_⟩
    have h := generatesAcrossPresentations hx hA hB' (hgen O)
    rw [generatesPull] at h ⊢
    rw [hd,← Category.assoc,hd,Category.assoc]
    exact h
  obtain ⟨b,hb,hs'⟩ := connectedDescentCompact hp U.toSpec (finiteTypeStructure U) U.compact
    (i ≫ q) inferInstance d inferInstance hsur hconn _ hsB
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨G,hG⟩ : Closeds Y.S)
  let j := J.subschemeι
  have hj : Set.range j = G := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hjg : Set.range (j ≫ g) ⊆ Set.range i := by
    rwa [hE,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,hj]
  obtain ⟨a,ha⟩ := liftReduced i _ hjg
  refine ⟨m*e,B.pull g,J.subscheme,j,mul_pos hm he,hB.pull hz hg.2.2.1 he'',
    inferInstance,inferInstance,hj,b,hb,fun O => ?_⟩
  have h := (hs' O).pullOpen a
  rw [generatesPull]
  rw [generatesPull,Category.comp_id,Category.id_comp,← Scheme.Hom.comp_preimage,
    ← Category.assoc,ha,Category.assoc] at h
  exact h

end BCHM.BPF
end
