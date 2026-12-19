module

public import BCHM.Session5.NullResolutionFibre
public import BCHM.Session5.DesMixed
import BCHM.Session5.DesNef
import BCHM.Session5.DesGraph
import BCHM.Session5.DesModels
import BCHM.Session5.MovNef
import BCHM.Session5.SteinBase
import BCHM.Session1.Restriction
import BCHM.Session1.Linear
import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! All moving graphs admit models over the same very general fibre.
Their polarizations restrict to nef divisors because the whole fibre
lies over a single point of the original base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.NullResolution
open NR Session1
variable {k : Type u} [Field k] {X Y T W U F : Variety k}
attribute [local instance] Variety.scalars
variable {π : X.S ⟶ U.S} {G : ℕ → Polarized π}

lemma restrictTo (hn : IsNormal X.S) (f : W.S ⟶ X.S)
    {L : Divisor X} (hl : RCartier L) : ∃ N, Restricts f L N := by
  obtain ⟨n,c,A,hA,rfl⟩ := hl
  choose B hB using fun i => restrictCartier_exists hn f (hA i)
  exact ⟨_,n,c,A,B,hB,rfl,rfl⟩

lemma graph (q : F.S ⟶ X.S) (hq : ProjectiveOver q) (P : Polarized π)
    (hη : IsoAt P.a.f (q (genericPoint F.S))) :
    ∃ (T : Variety k) (a : Modification T F) (h : T.S ⟶ P.W.S),
      IsNormal T.S ∧ h ≫ P.a.f = a.f ≫ q := by
  obtain ⟨V,b,r,_,hr⟩ := graphOpen q hq P.a hη
  obtain ⟨T,u,ht,_⟩ := Resolution.normalization V
  refine ⟨T,chainMod u b,u.f ≫ r,ht,?_⟩
  change (u.f ≫ r) ≫ P.a.f = (u.f ≫ b.f) ≫ q
  rw [Category.assoc,hr,Category.assoc]

variable [IsAlgClosed k]

lemma nef (hπ : ProjectiveOver π) (P : Polarized π) {q : F.S ⟶ X.S}
    (hq : q ≫ X.toSpec = F.toSpec) (hv : ∀ x y, π (q x) = π (q y))
    (a : Modification T F) (u : T.S ⟶ P.W.S)
    (ht : IsNormal T.S) (hu : u ≫ P.a.f = a.f ≫ q)
    {N : Divisor T} (hN : Restricts (u ≫ P.b) P.L N) : AbsNef N := by
  have he : (u ≫ P.b) ≫ P.ρ = a.f ≫ q ≫ π := by
    rw [Category.assoc,P.compatible,← Category.assoc,hu,Category.assoc]
  have hf : (u ≫ P.b) ≫ P.Y.toSpec = T.toSpec := by
    rw [← P.projective.2,← Category.assoc,he,Category.assoc,Category.assoc,hπ.2,hq,a.projective.2]
  have hg (x y : T.S) : P.ρ ((u ≫ P.b) x) = P.ρ ((u ≫ P.b) y) := by
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,he]
    exact hv _ _
  refine ⟨?_,fun C => ?_⟩
  · obtain ⟨n,c,_,B,h,_,e⟩ := hN
    exact ⟨n,c,B,fun i => (h i).2.1,e⟩
  · rcases restrictDegree P.normalY ht _ hf hN C with h|⟨D,hd,h'⟩
    · exact h.ge
    rw [h']
    refine (amplePositiveDegree P.normalY D P.ample ?_).le
    intro x y
    obtain ⟨r,hr⟩ := hd.le (Set.mem_range_self x)
    obtain ⟨s,hs⟩ := hd.le (Set.mem_range_self y)
    rw [← hr,← hs]
    exact hg _ _

lemma pullNef (hf : IsNormal F.S) (ht : IsNormal T.S) (a : Modification T F)
    {H : Divisor F} (hh : AbsAmple H) {A : Divisor T} (ha : PullsTo a H A)
    (hc : RCartier A) : AbsNef A := by
  have hn := Increment.absNef hf hh
  obtain ⟨V,g,hi,_,_⟩ := hh
  have : Subsingleton V.S := V.toSpec.homeomorph.injective.subsingleton
  refine ⟨hc,fun C => ?_⟩
  rcases degreeAlong a hf ht (a.f ≫ g) g (𝟙 _) (Category.comp_id _)
      hn.1 ha C (fun _ _ => Subsingleton.elim _ _) with h|⟨D,_,h⟩
  · exact h.ge
  exact (hn.2 D).trans_eq h.symm

lemma degreeOfGraph (hπ : ProjectiveOver π) (q : F.S ⟶ X.S) (hq : ProjectiveOver q)
    (hv : ∀ x y, π (q x) = π (q y)) (P : Polarized π)
    (hη : IsoAt P.a.f (q (genericPoint F.S))) (hf : IsNormal F.S)
    (hp : IsHProjective F.toSpec) {n : ℕ} (hd : topologicalKrullDim F.S = ↑(n+1 : ℕ))
    (H : Divisor F) (hh : AbsAmple H) : ∃ d : ℝ, MixedDegree P q H d ∧ 0 ≤ d := by
  obtain ⟨T,a,u,ht,hu⟩ := graph q hq P hη
  have pt : IsHProjective T.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hp
  obtain ⟨N,hN⟩ := restrictTo P.normalY (u ≫ P.b) (ampleReal P.ample)
  obtain ⟨A,hA,hc,_⟩ := pullbackExists hf ht a H (Increment.absReal hh)
  obtain ⟨I⟩ := intersectionExists ht pt (n+1)
    ((modelDimension a).trans hd)
  refine ⟨_,⟨T,a,u,N,A,n,I,ht,hu,hη,hN,hA,rfl⟩,?_⟩
  apply mixedNef ht pt I
  intro i
  cases i using Fin.cases with
  | zero => exact nef hπ P hq.2 hv a u ht hu hN
  | succ i => exact pullNef hf ht a hh hA hc

variable [Uncountable k]

theorem degrees (hπ : ProjectiveOver π) (_hx : IsNormal X.S)
    (G : ℕ → Polarized π) (h : NullFamily G) (Q : MapGraph π)
    (e : Q.Y.F →ₐ[k] X.F) (a : X.F →ₐ[k] Q.W.F) (ha : FieldMap Q.a.f a)
    (hb : FieldMap Q.b (a.comp e)) (hl : ChainField G e.fieldRange)
    (c : Modification W X) (g : W.S ⟶ Q.Y.S) (hw : IsNormal W.S)
    (hc : Resolves Q c g) (O : ℕ → X.S.Opens) (ho : ∀ i, genericPoint X.S ∈ O i) :
    VeryGeneral Q.Y fun y => ∃ F : NormalizedFibre g y,
      (∀ i, (F.a.f ≫ F.i ≫ c.f) (genericPoint F.F.S) ∈ O i) ∧
      ∀ H : Divisor F.F, AbsAmple H → ∃ d : ℕ → ℝ,
        (∀ i, MixedDegree (G i) (F.a.f ≫ F.i ≫ c.f) H (d i)) ∧ ∀ i, 0 ≤ d i := by
  have hg := contraction hπ Q e a ha hb hl c g hw hc
  choose D hD hi using fun i => Resolution.iso_generic (G i).a
  refine (fibres hw c g hg (fun i => O i ⊓ D i) (fun i => ⟨ho i,hD i⟩)).imp ?_
  rintro y ⟨F,hd,hF⟩
  obtain ⟨n,hn⟩ := positive hπ h Q e hl (F := F.F) hd
  refine ⟨F,fun i => (hF i).1,fun H hH => ?_⟩
  choose d hd' hp using fun i => degreeOfGraph hπ _ (fibreProjective c F)
    (fibreVertical Q c hc F) (G i) ⟨D i,(hF i).2,hi i⟩ F.normal F.proper hn H hH
  exact ⟨d,hd',hp⟩

end BCHM.NV.NullResolution
end
