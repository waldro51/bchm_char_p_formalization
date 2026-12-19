module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirSecondJoin
public import BCHM.Session4.DirSecondPuncture
import BCHM.Session5.MovNef
import BCHM.Session5.Ample
import BCHM.Session5.MovContractions
import BCHM.Session5.Vertices
import BCHM.Session3.FlipOpen

/-! Assemble the polarized local replacement, with the markings needed
to glue the full adjoint and the canonical divisor. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y : Variety k}
    {π : X.S ⟶ U.S} {K Δ L : Divisor X} {R : Quotient π L}
    {p : ℕ} [InductionBound.{u} p] [CharP k p]

namespace Second
variable {A : LocalStart R} {M : LoweredModel A} {r : M.φ.Y.S ⟶ Y.S}

set_option maxHeartbeats 1800000 in
theorem assemble (hy : 0 < topologicalKrullDim R.Y.S) (g : Modification Y A.U)
    (he : r ≫ g.f = M.φ.ρ) {P : Divisor Y}
    (hp : Ample g.f (-P)) (hs : support P = g.f ⁻¹' {A.z})
    {H : Divisor X} {H₀ : Divisor A.X₀} {H₁ : Divisor A.X₁} {H₂ : Divisor M.φ.Y}
    (ha : AmpleCartier π H) (hc : Cartier H₀) (ha₀ : Ample A.f H₀)
    (h₀ : ∀ (P : Prime X) (Q : Prime A.X₀), A.i Q.val = P.val → H P = H₀ Q)
    (h₁ : PullsTo A.extract H₀ H₁) (h₂ : TransformsTo M.φ H₁ H₂)
    (T : PolarModel r M.K M.B H₂ M.S.divisor P) :
    ∃ Z : LocalReplacement A, Nonempty (ReplacementGraph Z) := by
  have := A.openBase.2.2
  have hg := NV.contractionOfModification g A.original.1.2.1
  have hv := NV.contractionComp T.contraction hg
  have hT := T.φ.normal
  obtain ⟨ht,hpos,hf,hr⟩ := T.fibre
  have hsup : support T.S = (T.φ.ρ ≫ g.f) ⁻¹' {A.z} := by rw [hf,hs]; rfl
  have hn : Restricts T.φ.ρ (-P) (-T.S) := by simpa using restrictScale hr (-1)
  have hnef := NV.nefOfRestriction T.contraction.2.1 hT hv.1 g.projective T.φ.ρ rfl
    (nefOfAmple hp) hn
  have htail : ∃ m₀ : ℕ, ∀ m ≥ m₀,
      Ample (T.φ.ρ ≫ g.f) (T.H'-m • T.S) := by
    simpa only [sub_eq_add_neg,smul_neg] using
      ampleTail hT T.contraction g.projective hv.1 hp hn T.ample T.index
  obtain ⟨W,u,v,hw,hu⟩ := commonModel M.φ.normal M.φ.b T.φ.a
  let J : Joint M T.φ := ⟨W,hw,u,v,hu⟩
  obtain ⟨D,hD,_,hDp⟩ := pullbackExists A.originalNormal J.normal J.source H₀ (realCartier hc)
  obtain ⟨G,hG,_,hGp⟩ := pullbackExists hT J.normal J.b T.H' (realOfQ T.index)
  obtain ⟨hup,hdown⟩ := polarizationComparison T J g he hsup hc h₁ h₂ hD hG
  have hover : J.source.f ≫ A.f = J.b.f ≫ T.φ.ρ ≫ g.f := by
    change (J.a.f ≫ A.extract.f) ≫ A.f = _
    rw [Category.assoc,J.overBase g he]
  have hq : QCartier H₀ := ⟨1,one_pos,by simpa using hc⟩
  obtain ⟨O,i,j,hi,hj,hij,hI,hJ,hw₀,hW⟩ :=
    markedOpen A.originalNormal hT J.normal A.original.1 hv.1 hover A.z A.closed
      (A.notGeneric hy) ht hpos hsup hq ha₀ T.index htail hD hG hup hdown
  have hcoeff (P : Prime X) (Q : Prime T.φ.Y) (E : Prime O)
      (hP : A.i (i E.val) = P.val) (hQ : j E.val = Q.val) : H P = T.H' Q := by
    let F := Session3.Open.prime i E
    obtain ⟨I,hF⟩ := (J.source.primeOver A.originalNormal F).exists
    have hIq : J.b.f I.val = Q.val := (hw₀ I.val E.val hF).trans hQ
    rw [h₀ P F hP,← hDp F I hF,← hGp Q I hIq]
    exact hup I (by rw [hIq,Q.property])
  let Z : LocalReplacement A :=
    ⟨T.φ.Y,T.φ.ρ ≫ g.f,hv,T.S,⟨ht,hpos,hsup,hnef⟩,T.K',T.B',T.pair,O,i,j,
      ⟨hi,hj,hij,hI,hJ⟩,H,T.H',⟨ha,T.index,hcoeff,htail⟩⟩
  refine ⟨Z,⟨⟨J.W,J.a,J.b,J.normal,J.overBase g he,hw₀,?_,J.noExtraction,
    J.coefficient M.marked T.vertical,J.canonical T.canonical,adjointComparison T J⟩⟩⟩
  obtain ⟨V,w,l,hi',hw',hl⟩ := hW
  exact ⟨V,w,l,hi',hw',hl⟩

theorem steinPositive (A : LocalStart R) (hy : 0 < topologicalKrullDim R.Y.S)
    (g : Modification Y A.U) : 0 < topologicalKrullDim Y.S := by
  rw [dimensionOfModification g]
  obtain ⟨n,hU⟩ := dimensionNatural A.U
  by_cases h : n = 0
  · have := pointSubsingleton (U := A.U) (by rw [PointBase,hU,h,Nat.cast_zero])
    exact (A.notGeneric hy (Subsingleton.elim _ _)).elim
  rw [hU]
  exact_mod_cast Nat.pos_of_ne_zero h

end Second

set_option maxHeartbeats 1200000 in
/-- The second program with the extraction fixed. All uses of freeness
are over a positive-dimensional base, in dimension at most that of X. -/
theorem secondProgramAtOfFree (hp : p.Prime)
    (free : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {K B : Divisor T},
      topologicalKrullDim T.S ≤ topologicalKrullDim X.S →
      InScope p T → Contraction f → 0 < topologicalKrullDim V.S → KltPair K B →
      QCartier (K+B) → Big f B → Nef f (K+B) → SemiampleQ f (K+B))
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (A : LocalStart R)
    (hy : 0 < topologicalKrullDim R.Y.S) :
    ∃ Z : LocalReplacement A, Nonempty (ReplacementGraph Z) := by
  obtain ⟨M⟩ := loweredModelBounded hp free A (A.inRange hd) hy
  obtain ⟨Y,r,g,P,hr,hcomp,_,he,hq,ha,hS,hS',hs⟩ :=
    verticalSteinExact A M.φ.ρ M.contraction M.φ.normal M.S M.fibre M.semi
  obtain ⟨H,H₀,H₁,H₂,hH,hc,ha₀,h₀,h₁,h₂,hq₂,he₂,hb₂⟩ :=
    Second.choosePolarization h.2.2.2.1.1.1 h.2.1.1 M hr g hcomp
  have hd' : InScope p M.φ.Y := ⟨hd.1,M.dimension_le.trans_lt hd.2⟩
  obtain ⟨T⟩ := Second.polarModel hp hd' (fun hT => free (hT.trans M.dimension_le))
    M.factorial hr (Second.steinPositive A hy g) M.pair (ratOfQC M.index)
    M.relation hq he hS hS' hq₂ he₂ hb₂
  exact Second.assemble hy g hcomp ha hs hH hc ha₀ h₀ h₁ h₂ T

end BCHM.BPF
end
