module
public import BCHM.Session2.AdjunctionPole
public import BCHM.Session2.AdjunctionSeparate
public import BCHM.Session2.AdjunctionTame
import Mathlib.Algebra.CharP.Defs

/-! Double loci are zero-discrepancy centres in any characteristic.
In characteristic zero, a normalized blowup separates the two strict
transforms. If the centre were outside the prescribed open, logarithmic
forms would transform with at most one simple pole near the first
strict transform. The complementary trace on that branch rules out
the residue with an extra pole supplied by the second prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X W : Variety k}
variable {Y : Variety k} {P : Prime X} {d : ℕ} [IsAlgClosed k]

theorem multiplePole [CharZero k] (hx : IsNormal X.S) (ν : Normalization P Y)
    (K : Frame X (d+1)) (R : Frame Y d) (hr : Residue ν K R)
    (A : Prime X) (hne : P ≠ A) (Q : Prime Y) (hA : ν.ι Q.val ∈ A.locus)
    (S : Finset Y.F) (hS : ∀ b ∈ S, 0 ≤ ord Q b) :
    ∃ z : Y.F, z ≠ 0 ∧ (ord Q z:ℝ)+R.K Q < 0 ∧
      ∀ b ∈ S, z*b ∈ LocalImage ν (K.K+P.divisor+A.divisor) (ν.ι Q.val) := by
  have hG : IntegralDiv R.K := fun T => by obtain ⟨i,hi,_⟩ := R.coeff T;exact ⟨i,hi⟩
  obtain ⟨z,hz,ho,h⟩ := choosePole ν _ hG Q S hS
  obtain ⟨hc,hP⟩ := codimensionOfPrime ν K R Q
  refine ⟨z,hz,ho,fun b hb => ?_⟩
  have hi : IntegralDiv (-A.divisor) := fun T => by
    obtain ⟨i,hi⟩ := primeIntegral A T
    exact ⟨-i,by rw [Finsupp.neg_apply,hi,Int.cast_neg]⟩
  simpa only [sub_neg_eq_add] using Tame.liftCriterion hx ν K R hr _ hc
    (specializes_iff_mem_closure.mpr hP) _ hi (by simp [Prime.divisor,hne.symm])
    (z*b) (poleProduct hx ν R.K hG A Q hA z b (h b hb))

set_option maxHeartbeats 800000 in
theorem doubleInOpenZero [CharZero k] {K B : Divisor X}
    (h : LC K B) {V : X.S.Opens} (hv : ContainsZeroCentres K B V)
    (x : X.S) (hc : Order.coheight x = 2) (P A : Prime X)
    (hP : B P = 1) (hA : B A = 1) (hp : x ∈ P.locus) (ha : x ∈ A.locus)
    (hne : P ≠ A) : x ∈ V := by
  have hx := h.2.1.1
  have hle : P.divisor+A.divisor ≤ B := by
    intro T
    by_cases ht : P = T
    · subst T; simp [Prime.divisor,hP,hne.symm]
    by_cases ht' : A = T
    · subst T; simp [Prime.divisor,hA,hne]
    simpa [Prime.divisor,ht,ht'] using h.1 T
  obtain ⟨N,hN⟩ := reducedPrime P
  obtain ⟨y,rfl⟩ := (show x ∈ Set.range N.ν by rwa [hN])
  let ν := N.comparison
  obtain ⟨Q,hq⟩ : ∃ Q : Prime N.T, ν.ι Q.val = N.ν y := by
    by_contra hq
    obtain ⟨_,_,hl⟩ := localConductor ν hx _ hc (specializes_iff_mem_closure.mpr hp)
      (-A.divisor) (by simp [Prime.divisor,hne.symm])
    exact noUnitLift hx ν y A ha (hl 1 one_ne_zero (fun Q hQ => (hq ⟨Q,hQ⟩).elim))
  obtain ⟨d,K',R,hl,hr⟩ := simpleResidue hx K h.2.1.2.1 N
  obtain ⟨h',hv'⟩ := lcPrincipal h.2 hl V hv
  obtain ⟨W,a,hw,hs⟩ := separatedModel hx P A hne
  obtain ⟨E,T,b,μ,F,L,G,hE,hF,hsq,hL,hG,hres⟩ := strictBranch hx hw a ν K' R hr Q
  have hf : a.f (μ.ι F.val) = N.ν y := by
    rw [← Scheme.Hom.comp_apply,hsq,Scheme.Hom.comp_apply,hF,hq]
  have he : E.val ⤳ μ.ι F.val :=
    μ.generic ▸ (genericPoint_specializes F.val).map μ.ι.continuous
  have hsep (J : Prime W) (hJ : a.f J.val = A.val) (h : J.val ⤳ μ.ι F.val) : False :=
    hs E.val J.val _ hE hJ he h
  have hcodim := (codimensionOfPrime μ L G F).1
  by_contra hn
  apply (Tame.localDuality hw μ L G hres _ hcodim he).2 F rfl
  intro S hS
  have hS' : ∀ c ∈ S.image b.pull.symm, 0 ≤ ord Q c := by
    intro c hh
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hh
    rw [← b.ord_pull ν.normal μ.normal F Q hF,b.pull.apply_symm_apply]
    exact hS z hz
  obtain ⟨z,hz,ho,hu⟩ := multiplePole hx ν K' R hr A hne Q (hq ▸ ha) _ hS'
  refine ⟨b.pull z,(map_ne_zero _).mpr hz,?_,fun c hC => ?_⟩
  · rwa [b.ord_pull ν.normal μ.normal F Q hF,hG Q F hF]
  obtain ⟨t,ht,hr'⟩ := hu _ (Finset.mem_image_of_mem b.pull.symm hC)
  rw [hq] at ht
  refine ⟨a.pull t,transformedSection hw h' hv' hc hn _ hf P A hle hE hsep L hL ht,?_⟩
  have hsq' := restrictionSquare b a hsq hr'
  rwa [map_mul,b.pull.apply_symm_apply] at hsq'

theorem doubleInOpenAny {K B : Divisor X}
    (h : LC K B) {V : X.S.Opens} (hv : ContainsZeroCentres K B V)
    (x : X.S) (hc : Order.coheight x = 2) (P A : Prime X)
    (hP : B P = 1) (hA : B A = 1) (hp : x ∈ P.locus) (ha : x ∈ A.locus)
    (hne : P ≠ A) : x ∈ V := by
  obtain ⟨p,hp'⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hh | rfl
  · exact doubleInOpenPositive hh h hv x hc P A hP hA hp ha hne
  have : CharZero k := CharP.charP_to_charZero k
  exact doubleInOpenZero h hv x hc P A hP hA hp ha hne

theorem doubleInOpenAll (D : TwoFloors X W)
    (x : X.S) (hx : Order.coheight x = 2)
    (hc : D.S.locus ∩ D.A.locus = closure {x}) :
    SNCAt (D.S.divisor + D.A.divisor + D.B) x := by
  have hm : x ∈ D.S.locus ∩ D.A.locus := by rw [hc];exact subset_closure rfl
  obtain ⟨h,V,hV,hv⟩ := D.dlt
  apply hV
  exact doubleInOpenAny h hv x hx D.S D.A
    (by simp [Prime.divisor,D.distinct.symm,D.floor.2.1])
    (by simp [Prime.divisor,D.distinct,D.floor.2.2.1]) hm.1 hm.2 D.distinct

end BCHM.Adjunction
end
