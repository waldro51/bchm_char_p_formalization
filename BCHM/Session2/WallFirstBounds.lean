module

public import BCHM.Session2.WallBoundAbove
public import BCHM.Session2.WallUpper
import BCHM.Session2.WallLift
import BCHM.Session2.BundlePositive
import BCHM.Session2.SourceWeight
import BCHM.Session2.Residues
import BCHM.Session2.Sections
import BCHM.Session2.ResolutionStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! At the first step both bounds are computed on the old side target.
The adjacent label excludes the pole at the marked cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {S : Side C D.S} {G : Cut C} {B : View R i Y}
  {μ : Normalization (U.E i.castSucc) Z} {L : Divisor U.Y} {σ : S.U.F ≃+* Z.F}

theorem firstUpper (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
    (hi : i.val = 0) (M : Marked S G) (A : Polar B C)
    (hσ : ∀ f s, RestrictsFunction S.ν.ι f s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) : WallCompare.Upper μ σ S.field (L+n • wall F U.E i) S.H := by
  intro l s t _ hs ht ht0
  obtain ⟨f,rfl⟩ := (image U D).surjective s
  have hf := (map_ne_zero _).mp (nonzeroSource ht ((map_ne_zero _).mpr ht0))
  obtain ⟨h,he,hn,_⟩ := hl.adjacent a tr hf hs
  have h' := he
  rw [show i.castSucc = 0 from Fin.ext hi,ord,Resolution.ord_pull p D.dlt.1.2.1.1 _
    (by rw [a.zero,D.S.property]),a.zero] at h'
  have := primeDVR D.dlt.1.2.1.1 D.S
  obtain ⟨u,hu⟩ := restrictOfReg S.ν ((Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr h')
  have heq := σ.injective (restrictUnique ht (hσ _ _ hu))
  rw [heq,← natCast_zsmul]
  apply upper A a hi M _ hu
  intro y
  refine .inr fun Q _ => ?_
  by_cases hE : B.E = Q
  · rw [← hE,B.leftValue a,Finsupp.smul_apply,(A.avoids a).1,smul_zero,add_zero]
    exact_mod_cast he
  by_cases hN : B.N = Q
  · rw [← hN,B.rightValue a,Finsupp.smul_apply,(A.avoids a).2.2.1,smul_zero,add_zero]
    exact_mod_cast hn
  obtain ⟨P,hP,hP',hv⟩ := B.oldValue a Q hE hN
  rw [hv,Finsupp.smul_apply,(A.old a hE hN hP hP' hv).1,← Finsupp.smul_apply]
  exact h P hP hP'

theorem firstLower (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
    (hs : S.Valid)
    (hσ : ∀ f s, RestrictsFunction S.ν.ι f s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) : WallCompare.Lower μ σ S.field (L+n • wall F U.E i) S.H := by
  intro x
  have := D.affine
  obtain ⟨l,hl',ha⟩ := finiteSpans hs.2.1 hs.1
  obtain ⟨_,r,s,hsec,hgen⟩ := ha l (dvd_refl l)
  obtain ⟨j,hj⟩ := hgen x
  obtain ⟨u,hu⟩ := S.field.surjective (s j)
  obtain ⟨e,b,hb,hpow⟩ := boundedCost hs hl'
  refine ⟨l,e*l,s j,S.field b,hl',hj.1,(map_ne_zero _).mpr hb,
    (Bundle.generator_iff hj.1 (hsec j x)).mp hj,fun z => ?_⟩
  obtain ⟨f,hf,hr⟩ := hpow u (by rw [hu];exact hsec j) z
  rw [← mul_smul,add_mul] at hf
  refine ⟨image U D f,_,hl.oldSection a tr i n hf,hσ _ _ hr,?_⟩
  rw [map_mul,map_pow,hu]

end BCHM.Comparison.WallChart
end
