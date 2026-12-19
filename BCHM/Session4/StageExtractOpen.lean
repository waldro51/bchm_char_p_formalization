module

public import BCHM.Session4.StageLocalQuotient
public import BCHM.Session4.ReplaceLocal
import BCHM.Session4.StagePoint
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.OpenModel
import BCHM.Session5.Tilt
import BCHM.Session5.Vertices
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import BCHM.Session4.ExPullback
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Chow
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U W T : Variety k} {π : X.S ⟶ U.S}

private theorem qLinRestrictOpen (i : T.S ⟶ W.S) [IsOpenImmersion i]
    {D G : Divisor W} (h : QLin D G) : QLin (divisor i D) (divisor i G) := by
  have := dominant i
  obtain ⟨m,hm,t,ht,he⟩ := h
  refine ⟨m,hm,dominantFunctionFieldMap i t,(map_ne_zero _).mpr ht,fun P => ?_⟩
  change (m • divisor i D - m • divisor i G) P =
    (Scheme.ord (dominantFunctionFieldMap i t) P.val : ℝ)
  rw [ord_dominantFunctionFieldMap_of_isOpenImmersion]
  exact he (prime i P)

theorem qLinZeroAfterPull {D : Divisor X} {G : Divisor W} (a : Modification W X)
    (hx : IsNormal X.S) (hG : PullsTo a D G) (hD : QLin D 0) : QLin G 0 := by
  obtain ⟨m,hm,t,ht,ht'⟩ := hD
  have hs : EquationOn (m • D) ⊤ t := ⟨ht,fun P _ => by simpa only [smul_zero,sub_zero] using ht' P⟩
  have hM : PullsTo a (m • D) (m • G) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul a hG (m : ℝ)
  refine ⟨m,hm,a.pull t,(map_ne_zero_iff _ a.pull.injective).mpr ht,fun P => ?_⟩
  rw [smul_zero,sub_zero]
  exact (hM P).unique (hs.pullCoeff a P trivial) hx

private theorem qLinThroughZero {D G : Divisor W} {r : ℕ}
    (h : QLin D (r • G)) (h' : QLin G 0) : QLin D 0 := by
  obtain ⟨n,hn,s,hs,he⟩ := h
  obtain ⟨m,hm,t,ht,he'⟩ := h'
  refine ⟨m*n,Nat.mul_pos hm hn,s^m*t^(n*r),
    mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht),fun P => ?_⟩
  have e := he P
  have f := he' P
  simp only [smul_zero,sub_zero,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul] at e f ⊢
  simp only [ord,Scheme.ord_mul (pow_ne_zero _ hs) (pow_ne_zero _ ht),Scheme.ord_pow,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] at e f ⊢
  linear_combination (m : ℝ) * e + (n : ℝ) * r * f

set_option maxHeartbeats 1600000 in
theorem localizeExtractedPlaceWithData {L : Divisor X} (R : Quotient π L)
    (Q : LocalQuotientData R) (a : Modification W X) (hw : IsNormal W.S) (hfac : QFactorial W)
    (S : Prime W) (hS : ∀ E, Exceptional a E ↔ E = S)
    (hcentre : a.f S.val ∈ R.I.support)
    {K G M : Divisor W} (hG : Plt K G) (hGS : G S = 1)
    (hGlt : ∀ E ≠ S, G E < 1) (hGr : RationalDiv G)
    (hB : Big (a.f ≫ π) (G-S.divisor)) (hM : PullsTo a L M) (r : ℕ)
    (hlin : QLin (K+G) (r • M)) : ∃ A : LocalStart R,
      ∀ K₀ Θ, PushesTo a K K₀ → PullsTo a (K₀+Θ) (K+G) → Patch.CompatiblePlace A K₀ Θ := by
  let : IsOpenImmersion Q.i := Q.openSource.1
  let : IsOpenImmersion Q.j := Q.openBase.1
  let V := Q.i.opensRange
  have hmem : a.f S.val ∈ R.a.f '' (R.b ⁻¹' {R.z}) := by
    obtain ⟨w,hw⟩ := Resolution.surjective R.a (a.f S.val)
    refine ⟨w,?_,hw⟩
    have hs : R.a.f w ∈ R.I.support := hw.symm ▸ hcentre
    have hh : w ∈ (R.I.comap R.a.f).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hs
    rw [R.fibre,Scheme.IdealSheafData.support_comap] at hh
    change R.b w ∈ (↑(Scheme.IdealSheafData.vanishingIdeal ⟨{R.z},R.closed⟩).support : Set R.Y.S) at hh
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hh
  have hVa : a.f S.val ∈ V := by
    change a.f S.val ∈ Set.range Q.i
    rw [Q.image]
    obtain ⟨w,hw,he⟩ := hmem
    exact ⟨w,⟨Q.z,Q.centre.trans (show R.b w = R.z from hw).symm⟩,he⟩
  have hVne : (V : Set X.S).Nonempty := ⟨a.f S.val,hVa⟩
  have hWne : ((a.f ⁻¹ᵁ V) : Set W.S).Nonempty := ⟨S.val,hVa⟩
  let W' := openPart W (a.f ⁻¹ᵁ V) hWne
  let j : W'.S ⟶ W.S := (a.f ⁻¹ᵁ V).ι
  let e := Q.i.isoOpensRange
  let f : W'.S ⟶ Q.T.S := (a.f ∣_ V) ≫ e.inv
  obtain ⟨b,hb⟩ := openModel a V hVne hWne
  have he' : e.inv ≫ Q.i = V.ι := by
    calc
      e.inv ≫ Q.i = e.inv ≫ e.hom ≫ V.ι := congrArg (fun f => e.inv ≫ f)
        Q.i.isoOpensRange_hom_ι.symm
      _ = V.ι := by simp
  have he : j ≫ a.f = f ≫ Q.i := by
    change (a.f ⁻¹ᵁ V).ι ≫ a.f = ((a.f ∣_ V) ≫ e.inv) ≫ Q.i
    rw [Category.assoc,he',morphismRestrict_ι]
  have hp : ProjectiveOver f := by
    refine ⟨?_,?_⟩
    · change IsProjectiveMorphism ((a.f ∣_ V) ≫ e.inv)
      exact IsProjectiveMorphism.of_iso (Iso.refl _) e.symm
        (by simp [hb]) b.projective.1
    · rw [← Q.openSource.2,← Category.assoc,← he,Category.assoc,a.projective.2]
  obtain ⟨a',ha'⟩ := Resolution.modification_of_birational f hp (by
    change IsBirational ((a.f ∣_ V) ≫ e.inv)
    exact (a.birational.morphismRestrict V).comp
      (birational (Y := openPart X V hVne) (X := Q.T) e.inv))
  have he : j ≫ a.f = a'.f ≫ Q.i := ha'.symm ▸ he
  have ht : IsNormal W'.S := normalOpenPart W hw _
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (a.f ⁻¹ᵁ V).ι)
  have hf : QFactorial W' := factorial j hfac
  let s' : W'.S := ⟨S.val,show S.val ∈ a.f ⁻¹ᵁ V from hVa⟩
  have hs' : Order.coheight s' = 1 := by
    rw [← coheight_eq_of_isOpenImmersion j]
    exact S.property
  let S' : Prime W' := ⟨s',hs'⟩
  have hjS : prime j S' = S := Subtype.ext rfl
  have hE (F : Prime W') : Exceptional a' F ↔ F = S' := by
    have hval : a.f (prime j F).val = Q.i (a'.f F.val) :=
      congrArg (fun l : W'.S ⟶ X.S => l F.val) he
    have hE' : Exceptional a' F ↔ Exceptional a (prime j F) := by
      change Order.coheight (a'.f F.val) ≠ 1 ↔ Order.coheight (a.f (prime j F).val) ≠ 1
      rw [hval,coheight_eq_of_isOpenImmersion Q.i]
    rw [hE',hS,← hjS]
    exact ⟨fun h => Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h)),congrArg (prime j)⟩
  have hC : Q.f (a'.f S'.val) = Q.z := by
    have hval : a.f S.val = Q.i (a'.f S'.val) :=
      congrArg (fun l : W'.S ⟶ X.S => l S'.val) he
    obtain ⟨w,hw,hw'⟩ := hmem
    exact Q.j.isOpenEmbedding.injective ((Q.agrees w (a'.f S'.val) (hw'.trans hval)).symm.trans
      ((show R.b w = R.z from hw).trans Q.centre.symm))
  let K' := divisor j K
  let G' := divisor j G
  let Λ := G'-S'.divisor
  have hΛ : S'.divisor + Λ = G' := by dsimp [Λ]; abel
  have hG'S : G' S' = 1 := by rw [show G' S' = G (prime j S') from rfl,hjS]; exact hGS
  have hG'lt (F : Prime W') (hF : F ≠ S') : G' F < 1 := by
    apply hGlt
    intro heq
    apply hF
    have hsub := heq.trans hjS.symm
    exact Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val hsub))
  have hplt : Plt K' G' := plt j rfl ht hf hG
  have hhalf : KltPair K' ((1/2:ℝ) • S'.divisor + Λ) := by
    rw [show (1/2:ℝ) • S'.divisor + Λ = G'-(1/2:ℝ) • S'.divisor by dsimp [Λ]; module]
    apply NV.kltUnderPlt hplt hf
    · intro P
      by_cases h : P = S'
      · subst P
        norm_num [Prime.divisor,hG'S]
      simpa [Prime.divisor,Finsupp.single_apply,Ne.symm h] using hplt.1.1 P
    · apply sub_le_self
      intro P
      simp [Prime.divisor,Finsupp.single_apply]
      split <;> norm_num
    · intro P
      by_cases h : P = S'
      · subst P
        norm_num [Prime.divisor,hG'S]
      simpa [Prime.divisor,Finsupp.single_apply,Ne.symm h] using hG'lt P h
  have hdiv : divisor j S.divisor = S'.divisor := by
    ext F
    simp only [coeff,Prime.divisor,Finsupp.single_apply]
    have e : S = prime j F ↔ S' = F := by
      rw [← hjS]
      exact ⟨fun h => Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h)),
        congrArg (prime j)⟩
    simp only [e]
  have hbig : Big (a'.f ≫ Q.f) Λ := by
    let : IsAffine Q.V.S := Q.openBase.2.2
    obtain ⟨J,hJ,hle⟩ := hB
    refine ⟨_,ampleOnOpenAffine hw (pointStructureIso R.point) j hJ,fun F => ?_⟩
    have hl : divisor j (G-S.divisor) = Λ := by rw [show divisor j (G-S.divisor) = G'-divisor j S.divisor by ext; rfl,hdiv]
    rw [← hl,coeff,coeff]
    exact hle (prime j F)
  have hM' : PullsTo a' (divisor Q.i L) (divisor j M) :=
    fun F => Patch.coeffOnOpen a' a Q.i j he (hM (prime j F))
  have htr : QLin (K'+G') 0 := qLinThroughZero
    (show QLin (K'+G') (r • divisor j M) from qLinRestrictOpen j hlin)
    (qLinZeroAfterPull a' Q.normal hM' Q.trivial)
  have havoids : Λ S' = 0 ∧ RationalDiv Λ := by
    refine ⟨by simp [Λ,Finsupp.sub_apply,Prime.divisor,hG'S],fun F => ?_⟩
    obtain ⟨q,hq⟩ := hGr (prime j F)
    by_cases h : F = S'
    · subst F
      exact ⟨0,by simp [Λ,Finsupp.sub_apply,Prime.divisor,hG'S]⟩
    · exact ⟨q,by simpa [Λ,G',Finsupp.sub_apply,Prime.divisor,Finsupp.single_apply,Ne.symm h,coeff] using hq⟩
  refine ⟨⟨Q.V,Q.j,Q.openBase,Q.sub,Q.z,Q.centre,Q.T,Q.normal,Q.i,Q.openSource,Q.image,Q.f,
    ⟨Q.contraction,Q.agrees⟩,W',a',hf,S',⟨hE,hC⟩,K',Λ,havoids,⟨hΛ.symm ▸ hplt,hhalf⟩,hbig,by rw [add_assoc,hΛ]; exact htr⟩,?_⟩
  intro K₀ Θ hpull hfull
  have hu : PullsTo a' (divisor Q.i (K₀+Θ)) (K' + (S'.divisor + Λ)) := by
    rw [hΛ]
    exact fun F => Patch.coeffOnOpen a' a Q.i j he (hfull (prime j F))
  exact ⟨Patch.pushOpen a' a Q.i j he hpull,hu⟩

theorem localizeExtractedPlace {L : Divisor X} (R : Quotient π L)
    (Q : LocalQuotientData R) (a : Modification W X) (hw : IsNormal W.S) (hfac : QFactorial W)
    (S : Prime W) (hS : ∀ E, Exceptional a E ↔ E = S)
    (hcentre : a.f S.val ∈ R.I.support)
    {K G M : Divisor W} (hG : Plt K G) (hGS : G S = 1)
    (hGlt : ∀ E ≠ S, G E < 1) (hGr : RationalDiv G)
    (hB : Big (a.f ≫ π) (G-S.divisor)) (hM : PullsTo a L M) (r : ℕ)
    (hlin : QLin (K+G) (r • M)) : Nonempty (LocalStart R) := by
  obtain ⟨A,_⟩ := localizeExtractedPlaceWithData R Q a hw hfac S hS hcentre hG hGS hGlt hGr hB hM r hlin
  exact ⟨A⟩

end BCHM.BPF
end
