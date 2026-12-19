module

public import BCHM.Session3.GStepsLimitReserve
public import BCHM.Session3.GStepsRetainedCuts
import BCHM.Session4.DirRepresentative
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session5.MovNef
import BCHM.Session5.Relative
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Abel

/-!
# The big klt representative on a retained cut

Lower the ambient boundary by its ample fractional summand. In the
same residue frames the new different is the old one minus the proper
restriction of this summand. Effectivity of the new different gives
bigness of the old one. Only numerical equivalence must be compared
over the unchanged base.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Directed Inversion
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X Y V W : Variety k} {s : Stage V} {P : Prime s.X} {N : PrimeNormalization P}
    {x : ℝ}

theorem restrict_num (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {π : X.S ⟶ V.S} {f : Y.S ⟶ X.S} (hf : f ≫ X.toSpec = Y.toSpec)
    {D E : Divisor X} {G H : Divisor Y} (hd : Restricts f D G)
    (he : Restricts f E H) (h : NumEq π D E) : NumEq (f ≫ π) G H := by
  have hr : Restricts f (D-E) (G-H) := by
    simpa only [neg_one_smul,← sub_eq_add_neg] using restrictLinear hd he (-1)
  refine ⟨?_,fun C hc => ?_⟩
  · obtain ⟨n,c,_,B,hB,_,e⟩ := hr
    exact ⟨n,c,B,fun i => (hB i).2.1,e⟩
  rcases NV.restrictDegree hx hy f hf hr C with hz|⟨F,hF,hg⟩
  · exact hz
  exact hg.trans (h.2 F (by
    intro a b
    obtain ⟨u,hu⟩ := show F.f a ∈ Set.range (C.f ≫ f) from hF ▸ Set.mem_range_self a
    obtain ⟨v,hv⟩ := show F.f b ∈ Set.range (C.f ≫ f) from hF ▸ Set.mem_range_self b
    rw [← hu,← hv]
    exact hc u v))

theorem cut_projective (N : PrimeNormalization P) : ProjectiveOver N.ν := by
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.ν := by unfold PrimeNormalization.ν; infer_instance
  exact ⟨Resolution.finiteProjective _,by rw [PrimeNormalization.ν,Category.assoc,N.overK,N.n.projective.2]⟩

theorem over_base (j : V.S ⟶ W.S) [IsOpenImmersion j]
    {π : Y.S ⟶ V.S} (hπ : ProjectiveOver π) (hπ' : ProjectiveOver (π ≫ j)) (hy : IsNormal Y.S)
    {B : Divisor Y} (hb : Big π B) : Big (π ≫ j) B := by
  obtain ⟨A,ha,hA⟩ := hb
  have hv (C : Curve Y) : C.Vertical (π ≫ j) ↔ C.Vertical π :=
    ⟨fun h u v => j.isOpenEmbedding.injective (h u v),fun h u v => congrArg j (h u v)⟩
  have he : Cone (π ≫ j) = Cone π := by simp only [Cone,ConeOn,hv]
  refine ⟨A,?_,hA⟩
  rw [ampleConeCriterion _ hπ' hy _ (ampleReal ha),he]
  exact (ampleConeCriterion _ hπ hy _ (ampleReal ha)).mp ha

theorem Reserve.big (F : Reserve s P x) (hp : p.Prime) (hd : InRange p s.X)
    {L Θ : Divisor N.T} (he : IsDifferent N s.K (F.B-P.divisor) L Θ) :
    Big (N.ν ≫ s.π) Θ := by
  have hx := s.pair.1.2.1.1
  obtain ⟨A,ha,hA,hf⟩ := F.ample
  have h₀ : A P = 0 := le_antisymm (by simpa [Fraction,F.unit] using hf P) (ha P)
  have hle := hf.trans (fraction_le F.pair.1.1)
  have h := dlt_lower F.pair (realCartierOfFactorial s.fac _) (sub_nonneg.mpr hle)
    (sub_le_self _ ha)
  have h₁ : (F.B-A-P.divisor) P = 0 := by simp [F.unit,Prime.divisor,h₀]
  have h₂ : Dlt s.K (P.divisor+(F.B-A-P.divisor)) := by rw [add_sub_cancel]; exact h
  obtain ⟨H,hH⟩ := Adjunction.properReal hx (generic_prime N).1 A (ampleReal hA) h₀
  have hH : ProperRestriction N.ν A H := hH
  have hl : IsDifferent N s.K (F.B-A-P.divisor) L (Θ-H) := by
    obtain ⟨_,J,hj,hr,hs⟩ := he
    refine ⟨h₁,J,hj,hr,?_⟩
    rw [show F.B-A-P.divisor = F.B-P.divisor-A by abel,
      ← add_sub_assoc (J+P.divisor) (F.B-P.divisor),← add_sub_assoc L Θ]
    exact subtract_proper hs hH
  have hn := (dltAdjunction hp hd _ _ h₂ h₁ s.fac N L _ hl).1.1.1
  have := N.closed
  have := N.finite
  have : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  obtain ⟨G,hg,hG⟩ := ample_finite hx N.normal N.ν hA
  have hp' : ProjectiveOver (N.ν ≫ s.π) :=
    ⟨IsProjectiveMorphism.comp (cut_projective N).1 s.proj.1,
      by rw [Category.assoc,s.proj.2,(cut_projective N).2]⟩
  have hnum := restrict_num hx N.normal (cut_projective N).2 hg (restrictProper hx hH)
    (numericalOfLinear _ s.proj hx _ _ (RelLinEq.refl s.π A))
  obtain ⟨D,hD,hDH⟩ := bigOfNumerical _ hp' N.normal G H hnum ⟨G,hG,le_rfl⟩
  exact ⟨D,hD,hDH.trans (sub_nonneg.mp hn)⟩

theorem Reserve.on_cut (F : Reserve s P x) (hp : p.Prime) (hd : InRange p s.X)
    {A : OpenReplacement s P} (Y : Scaled A N) (j : V.S ⟶ W.S) [IsOpenImmersion j]
    (hπ : ProjectiveOver (N.ν ≫ s.π ≫ j)) :
    ∃ L Θ : Divisor N.T, KltPair L Θ ∧ Big (N.ν ≫ s.π ≫ j) Θ ∧
      NumEq (N.ν ≫ s.π ≫ j) (L+Θ) (Y.L+Y.Θ+x • Y.C) := by
  obtain ⟨T⟩ := cut_exists (s := altered s F.B F.pair) (P := P) hp hd F.repl N
  have hf := cut_projective N
  have hp' : ProjectiveOver (N.ν ≫ s.π) :=
    ⟨IsProjectiveMorphism.comp hf.1 s.proj.1,by rw [Category.assoc,s.proj.2,hf.2]⟩
  have h : RelLinEq s.π (s.K+F.B) (s.K+A.B+x • s.C) := by
    rw [add_assoc]
    exact (RelLinEq.refl s.π s.K).add (F.rel.trans (A.rel.add (RelLinEq.refl _ _)).symm)
  have hn := restrict_num s.pair.1.2.1.1 N.normal hf.2 T.restrict
    (restrictLinear Y.toCut.restrict (restrictProper s.pair.1.2.1.1 Y.scale) x)
    (numericalOfLinear _ s.proj s.pair.1.2.1.1 _ _ h)
  rw [← Category.assoc] at hπ ⊢
  refine ⟨T.L,T.Θ,T.klt,over_base j hp' hπ N.normal (F.big hp hd T.diff),
    hn.1,fun C hc => hn.2 C ?_⟩
  exact fun u v => j.isOpenEmbedding.injective (hc u v)

end BCHM.Graphs.Cuts
end
