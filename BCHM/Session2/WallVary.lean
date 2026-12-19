module

public import BCHM.Session2.WallFirstBounds
public import BCHM.Session2.WallVaryLift
import BCHM.Session2.WallAffine
public import BCHM.Session2.WallUpper
import BCHM.Session2.WallLift
import BCHM.Session2.BundlePositive
import BCHM.Session2.SourceWeight
import BCHM.Session2.Residues
import BCHM.Session2.Sections
import BCHM.Session2.ResolutionStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! When the total weight is nef the comparison can also be applied
to the systems with a fixed wall and growing old polarization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {S : Side C D.S} {G : Cut C} {B : View R i Y}
  {μ : Normalization (U.E i.castSucc) Z} {L : Divisor U.Y} {σ : S.U.F ≃+* Z.F}


theorem OldFrame.varyAdjacent (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
    {n l : ℕ} {f : X.F} (hf : f ≠ 0)
    (hs : image U D f ∈ Sections (l • (C.h • wall F U.E i + n • L))) :
    (∀ P, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f : ℝ) + (((l*n:ℕ):ℤ) • C.P) P) ∧
      0 ≤ ord (R.E i.castSucc) (p.pull f) ∧ 0 ≤ ord (R.E i.succ) (p.pull f) ∧
      ∀ j : Fin m, j.succ = i.castSucc → -((l*C.h:ℕ):ℤ) ≤ ord (R.E j.castSucc) (p.pull f) := by
  have hoff (P) (hp : P ∉ Set.range U.E) :
      (l • (C.h • wall F U.E i+n • L)) P = (((l*n:ℕ):ℤ) • L) P := by
    rw [natCast_zsmul,mul_smul]
    simp [wallOff U i P hp]
  obtain ⟨h,hh⟩ := (hl.test a tr hoff hf).mp hs
  have hi : i.castSucc ≤ i.succ := Nat.le_succ _
  refine ⟨h,?_,?_,fun j hj => ?_⟩
  · have h' := hh i.castSucc
    simp only [Finsupp.smul_apply,Finsupp.add_apply,wallZero U i _ le_rfl hi,hl.zero a tr,
      smul_zero,add_zero] at h'
    exact_mod_cast h'
  · have h' := hh i.succ
    simp only [Finsupp.smul_apply,Finsupp.add_apply,wallZero U i _ hi le_rfl,hl.zero a tr,
      smul_zero,add_zero] at h'
    exact_mod_cast h'
  have h' := hh j.castSucc
  simp only [Finsupp.smul_apply,Finsupp.add_apply,wallBefore U i j hj,hl.zero a tr,
    smul_zero,add_zero,nsmul_eq_mul,mul_one] at h'
  exact_mod_cast neg_le_iff_add_nonneg.mpr h'

theorem varyFirstUpper (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
    (hi : i.val = 0) (M : Marked S G) (A : Polar B C)
    (hσ : ∀ f s, RestrictsFunction S.ν.ι f s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) : WallCompare.Upper μ σ S.field (C.h • wall F U.E i + n • L) (0+n • S.H) := by
  intro l s t _ hs ht ht0
  obtain ⟨f,rfl⟩ := (image U D).surjective s
  have hf := (map_ne_zero _).mp (nonzeroSource ht ((map_ne_zero _).mpr ht0))
  obtain ⟨h,he,hn,_⟩ := hl.varyAdjacent a tr hf hs
  have h' := he
  rw [show i.castSucc = 0 from Fin.ext hi,ord,Resolution.ord_pull p D.dlt.1.2.1.1 _
    (by rw [a.zero,D.S.property]),a.zero] at h'
  have := primeDVR D.dlt.1.2.1.1 D.S
  obtain ⟨u,hu⟩ := restrictOfReg S.ν ((Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr h')
  have heq := σ.injective (restrictUnique ht (hσ _ _ hu))
  rw [heq,zero_add,← mul_smul,← natCast_zsmul]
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

theorem varyFirstLower (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
    (hs : S.Valid)
    (hσ : ∀ f s, RestrictsFunction S.ν.ι f s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) (hn : 0 < n) : WallCompare.Lower μ σ S.field (C.h • wall F U.E i + n • L) (0+n • S.H) := by
  intro x
  have := D.affine
  obtain ⟨l,hl',ha⟩ := finiteSpans hs.2.1 hs.1
  obtain ⟨_,r,s,hsec,hgen⟩ := ha (l*n) (dvd_mul_right _ _)
  obtain ⟨j,hj⟩ := hgen x
  obtain ⟨u,hu⟩ := S.field.surjective (s j)
  obtain ⟨e,b,hb,hpow⟩ := boundedCost hs (Nat.mul_pos hl' hn)
  rw [zero_add]
  refine ⟨l,e*l,s j,S.field b,hl',hj.1,(map_ne_zero _).mpr hb,
    by rw [← mul_smul]; exact (Bundle.generator_iff hj.1 (hsec j x)).mp hj,fun z => ?_⟩
  obtain ⟨f,hf,hr⟩ := hpow u (by rw [hu];exact hsec j) z
  rw [← mul_smul,← Nat.mul_assoc,add_mul] at hf
  refine ⟨image U D f,_,?_,hσ _ _ hr,?_⟩
  · intro y
    apply localMono (D := ((z*l+e*l)*n) • L)
    · rw [smul_add,mul_smul]
      exact le_add_of_nonneg_left (smul_nonneg (Nat.zero_le _) (smul_nonneg (Nat.zero_le _) (effective U i)))
    simpa using hl.oldSection a tr i 0 hf y
  rw [map_mul,map_pow,hu]


variable {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
theorem Joint.Coordinates.varyAbove [IsAlgClosed k] (A : Coordinates G T ν)
    (hc : Retained C) (hg : G.Valid) {j : Fin m} (hj : j.succ = i.castSucc)
    (tr : Tracks R U) (hl : OldFrame C U L) {σ : Y.F ≃+* Z.F}
    (hσ : ∀ f s, RestrictsFunction ν.ι (p.pull f) s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) :
    WallCompare.Upper μ σ A.e (C.h • wall F U.E i+n • L) (C.h • A.U.Zᵢ.divisor+n • A.H) := by
  intro l s t _ hs ht ht0
  obtain ⟨f,rfl⟩ := (image U D).surjective s
  have hf := (map_ne_zero _).mp (nonzeroSource ht ((map_ne_zero _).mpr ht0))
  obtain ⟨h,he,hn,hp⟩ := hl.varyAdjacent T.start tr hf hs
  obtain ⟨u,hu,hs'⟩ := A.fullUpper hc hg hj ((l*n:ℕ):ℤ) ((l*C.h:ℕ):ℤ) 0 f h he
    (by simpa using hn) (hp j hj)
  have heq := σ.injective (restrictUnique ht (hσ _ _ hu))
  rw [heq,smul_add,← mul_smul,← mul_smul,add_comm]
  simpa only [natCast_zsmul,zero_smul,add_zero] using hs'

end BCHM.Comparison.WallChart
end
