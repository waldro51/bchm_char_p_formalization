module
public import BCHM.Session3.GroundFlip
public import BCHM.Session3.LargeConstants
import BCHM.Session3.GMainShrink
import BCHM.Session3.ExtraBase
import BCHM.Session3.NegativeOpen
import BCHM.Session3.GStepsFractions
import BCHM.Session2.ChartOpen
import BCHM.Session5.FieldLift
import BCHM.Session5.DimCurve

/-! Reduction to prime floors over large constant fields. The numerical
descent input is applied on the original rationally factorial source. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch

/-- The affine reduction only calls flips in the given total dimension. -/
theorem shrinking_at {d : WithBot ℕ∞} {X W U : Variety k}
    (affine : ∀ {Y T : Variety k}, topologicalKrullDim Y.S = d → InRange p Y →
      ∀ (b : Modification Y T), IsAffine T.S → ∀ (L G : Divisor Y) (P : Prime Y),
        NegativeFloor b L P G → FlipExists b L (P.divisor+G))
    (hd : InRange p X) (hn : topologicalKrullDim X.S = d)
    (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hdom : DenseRange f) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V) := by
  apply glueOverOpen a S K B h f hf hdom
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨V,hv,hxV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let t : V.toScheme := ⟨x,hxV⟩
  obtain ⟨hpre,c,L,G,P,hc,hfail⟩ := Session3.Open.restrict_failure a K S B h V t hx.2
  have he := Session3.ExtraBase.dimension X _ hpre
  exact hfail ⊤ trivial (flip_on_top c hc.1 L (P.divisor+G)
    (affine (he.trans hn) ⟨hd.1,he.trans_lt hd.2⟩ c hv L G P hc))

theorem prime_flips_of_affine {d : WithBot ℕ∞}
    (affine : ∀ {Y T : Variety k}, topologicalKrullDim Y.S = d → InRange p Y → ∀ (b : Modification Y T),
      IsAffine T.S → ∀ (L G : Divisor Y) (P : Prime Y), NegativeFloor b L P G →
        FlipExists b L (P.divisor+G)) : PrimeFlips k p d := by
  intro X W hd hn a S K B h
  let U := Dimension.CurveTheory.point k
  let f : W.S ⟶ U.S := W.toSpec
  have hf : f ≫ U.toSpec = W.toSpec := Category.comp_id _
  have : Subsingleton U.S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsIso U.toSpec := inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of k))))
  have he := shrinking_at affine hd hn a S K B h f hf
    (Function.surjective_to_subsingleton f).denseRange
  exact point_flip_of_shrinking a h.2.2.2.2.2.2.1.2.1 K _ f he

theorem floors_of_large (hp : p.Prime) {X W U : Variety k}
    (large : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [CharP Ω p],
      LargeConstants Ω → GraphWallInput Ω p (topologicalKrullDim X.S) ∧
        PrimeFlips Ω p (topologicalKrullDim X.S))
    (descent : ∀ {Y V : Variety k}, topologicalKrullDim Y.S = topologicalKrullDim X.S →
      InRange p Y → QFactorial Y →
      ∀ b : Modification Y V, Contraction b.f → RankOne b.f →
      ∀ L G : Divisor Y, Dlt L G → Ample b.f (-(L+G)) →
      ∀ P : Prime Y, G P = 1 → Ample b.f (-P.divisor) →
      ∀ D, QCartier D → NumEq b.f D 0 → Descends b.f D)
    (hd : InRange p X) (a : Modification X W)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  obtain ⟨Ω,hΩ,halg,hcl,hu⟩ := NV.ScalarExtension.largeField k
  have : CharP Ω p := charP_of_injective_ringHom (algebraMap k Ω).injective p
  obtain ⟨wall,flips⟩ := large Ω (large_of_uncountable Ω)
  have affine {Y V : Variety k} (hn : topologicalKrullDim Y.S = topologicalKrullDim X.S)
      (hr : InRange p Y) (b : Modification Y V)
      (hv : IsAffine V.S) (L G : Divisor Y) (P : Prime Y) (ha : NegativeFloor b L P G) :
      FlipExists b L (P.divisor+G) := by
    have hYdim : GraphWallInput Ω p (topologicalKrullDim Y.S) ∧
        PrimeFlips Ω p (topologicalKrullDim Y.S) := by rw [hn];exact ⟨wall,flips⟩
    apply affine_flip_of_extended Ω hp hYdim.1 hYdim.2 hr b hv P L G ha
    obtain ⟨hY,hplt,_,hG,_,_,hc,hrank,hP,hneg⟩ := ha
    have hpair := SystemGap.plt_dlt hplt
      (fun Q => Comparison.Refinement.snc_at_prime hp hplt.1.2.1.1 Q _)
    rw [add_assoc] at hneg
    exact descent hn hr hY b hc hrank L _ hpair hneg P (by simp [Prime.divisor,hG]) hP
  have he := shrinking_at affine hd rfl a S K B h f hf hdom
  exact ⟨he,fun _ => point_flip_of_shrinking a h.2.2.2.2.2.2.1.2.1 K _ f he⟩

end BCHM.Graphs
end
