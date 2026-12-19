module
public import BCHM.Session2.AdjunctionDepth
public import BCHM.Session2.AdjunctionReflexive
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Tactic.Ring

/-! In a normal affine domain an element over a set-theoretic hypersurface
which lifts away from codimension three descends after Frobenius. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Patch
variable {S A B : Type u} [CommRing S] [IsDomain S] [IsRegularRing S]
  [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [CommRing B] [Nontrivial B] [Algebra S A] [Module.Finite S A] [FaithfulSMul S A]

theorem descend (p : ℕ) [Fact p.Prime] [CharP A p]
    (ρ : A →+* B) (f : A) (hf : f ≠ 0) (hρ : ρ f = 0)
    (hk : RingHom.ker ρ ≤ (Ideal.span {f}).radical) (z : B)
    (J : Ideal S) (hJ : ∀ P : PrimeSpectrum S, J ≤ P.asIdeal → 3 ≤ P.asIdeal.height)
    (h0 : ∃ a ∈ J, ∀ n : ℕ, Function.Injective (fun b : B => ρ (algebraMap S A a)^n * b))
    (hl : ∀ a ∈ J, ∃ x : A, ρ x = ρ (algebraMap S A a)*z) :
    ∃ e : ℕ, ∃ u : A, ρ u = z^(p^e) := by
  obtain ⟨n,hn⟩ := patchMultiplication (S := S) f hf
  obtain ⟨k,hk'⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hk
    (IsNoetherian.noetherian (RingHom.ker ρ))
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (k*(n+1)) (Fact.out : p.Prime).one_lt
  have hle : RingHom.ker ρ ^ (p^e) ≤ Ideal.span {f^(n+1)} := by
    rw [← Ideal.span_singleton_pow]
    refine (Ideal.pow_le_pow_right he.le).trans ?_
    rw [pow_mul]
    exact Ideal.pow_right_mono hk' _
  obtain ⟨a,ha,ha'⟩ := h0
  have ha0 : a ≠ 0 := by
    intro h
    apply one_ne_zero (α := B)
    apply ha' 1
    simp [h]
  obtain ⟨b,hb,c,hc,hs⟩ := regularPowers J hJ (p^e) a ha ha0
  obtain ⟨x,hx⟩ := hl a ha
  obtain ⟨y,hy⟩ := hl b hb
  obtain ⟨w,hw⟩ := hl c hc
  have hdiff (r s : S) (x y : A) (hx : ρ x = ρ (algebraMap S A r)*z)
      (hy : ρ y = ρ (algebraMap S A s)*z) :
      ∃ u, r^(p^e) • y^(p^e) - s^(p^e) • x^(p^e) = f^(n+1)*u := by
    have hm : r • y - s • x ∈ RingHom.ker ρ := by
      rw [RingHom.mem_ker,Algebra.smul_def,Algebra.smul_def,map_sub,map_mul,map_mul,hx,hy]
      ring
    have hd := Ideal.mem_span_singleton.mp (hle (Ideal.pow_mem_pow hm _))
    rw [sub_pow_char_pow,smul_pow,smul_pow] at hd
    exact hd
  obtain ⟨r,hr⟩ := hdiff _ _ _ _ hx hy
  obtain ⟨s,hss⟩ := hdiff _ _ _ _ hx hw
  obtain ⟨t,ht⟩ := hdiff _ _ _ _ hy hw
  obtain ⟨u,v,hu⟩ := hn _ _ _ hs _ _ _ _ _ _ hr hss ht
  refine ⟨e,u,ha' (p^e) ?_⟩
  have hh := congrArg ρ hu
  rw [map_pow,hx,mul_pow,map_add,Algebra.smul_def,map_mul,map_mul,hρ,zero_mul,add_zero,
    map_pow,map_pow] at hh
  exact hh.symm


/-- Noether normalization reduces the codimension condition to the depth
of a polynomial ring. No choice of regular parameters on the original
normal domain is needed. -/
theorem affineDescentOfPrimes (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    (p : ℕ) [Fact p.Prime] [CharP A p]
    (ρ : A →+* B) (f : A) (hf : f ≠ 0) (hρ : ρ f = 0)
    (hk : RingHom.ker ρ ≤ (Ideal.span {f}).radical) {ι : Type u}
    [Fintype ι] (i₀ : ι) (V : ι → Ideal A) (hV : ∀ i, (V i).IsPrime)
    (hc : ∀ i, (V i).height = 1)
    (hr : ∀ a, (∀ i, a ∉ V i) → ∀ n : ℕ, Function.Injective (fun b : B => ρ a ^ n * b)) (z : B)
    (hl : ∀ P : Ideal A, P.IsPrime → P.height < 3 →
      ∃ a ∉ P, ∃ x, ρ x = ρ a*z) :
    ∃ e : ℕ, ∃ u : A, ρ u = z^(p^e) := by
  obtain ⟨s,g,hg,hg'⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin s) k
  let := g.toRingHom.toAlgebra
  have : Module.Finite R A := hg'
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  let I : Ideal A :=
    { carrier := {a | ∃ x, ρ x = ρ a*z}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro a b ⟨x,hx⟩ ⟨y,hy⟩
        exact ⟨x+y,by rw [map_add,hx,hy,map_add,add_mul]⟩
      smul_mem' := by
        rintro a b ⟨x,hx⟩
        exact ⟨a*x,by rw [smul_eq_mul,map_mul,hx,map_mul,mul_assoc]⟩ }
  let J := I.under R
  have hJ (P : PrimeSpectrum R) (hP : J ≤ P.asIdeal) : 3 ≤ P.asIdeal.height := by
    obtain ⟨Q,hQ,hQ',hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ I hP
    have hQ'' : 3 ≤ Q.height := by
      by_contra! hlt
      obtain ⟨a,ha,x,hx⟩ := hl Q hQ' hlt
      exact ha (hQ (show a ∈ I from ⟨x,hx⟩))
    let H := PrimeSpectrum.comap (algebraMap R A)
    have hm : StrictMono H := by
      intro A' B' h
      exact Ideal.IsIntegral.under_lt_under (R := R) (I := A'.asIdeal) (J := B'.asIdeal) h
    have e : H ⟨Q,hQ'⟩ = P := PrimeSpectrum.ext hq
    rw [← e,PrimeSpectrum.height_eq_orderHeight]
    rw [← show (⟨Q,hQ'⟩ : PrimeSpectrum A).asIdeal = Q from rfl, PrimeSpectrum.height_eq_orderHeight] at hQ''
    exact hQ''.trans (Order.height_le_height_apply_of_strictMono H hm ⟨Q,hQ'⟩)
  have h0 (i : ι) : ¬ J ≤ (V i).under R := by
    let P := V i
    have : P.IsPrime := hV i
    intro he
    have h3 : 3 ≤ (P.under R).height :=
      hJ ⟨P.under R,Ideal.IsPrime.comap (K := P) _⟩ he
    have hle : (P.under R).height ≤ P.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R) P]
      exact le_add_of_nonneg_right bot_le
    have h31 := h3.trans (hle.trans (hc i).le)
    norm_num at h31
  let W := fun i => (V i).under R
  have hw (i : ι) : (W i).IsPrime := by
    have := hV i
    exact Ideal.IsPrime.comap (K := V i) _
  have hn : ¬ (J : Set R) ⊆ ⋃ i ∈ (↑(Finset.univ : Finset ι) : Set ι), (W i : Set R) := by
    rw [Ideal.subset_union_prime i₀ i₀ (fun i _ _ _ => hw i)]
    rintro ⟨i,_,hi⟩
    exact h0 i hi
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp hn
  have hv (i : ι) : algebraMap R A a ∉ V i :=
    fun h => ha' (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,h⟩)
  exact descend p ρ f hf hρ hk z J hJ ⟨a,ha,hr _ hv⟩ (fun _ h => h)

theorem affineDescent [IsDomain B] (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    (p : ℕ) [Fact p.Prime] [CharP A p]
    (ρ : A →+* B) (f : A) (hf : f ≠ 0) (hρ : ρ f = 0)
    (hk : RingHom.ker ρ ≤ (Ideal.span {f}).radical) (hc : (RingHom.ker ρ).height = 1) (z : B)
    (hl : ∀ P : Ideal A, P.IsPrime → P.height < 3 →
      ∃ a ∉ P, ∃ x, ρ x = ρ a*z) :
    ∃ e : ℕ, ∃ u : A, ρ u = z^(p^e) := by
  refine affineDescentOfPrimes k p ρ f hf hρ hk (PUnit.unit : PUnit.{u+1})
    (fun _ => RingHom.ker ρ) (fun _ => RingHom.ker_isPrime ρ) (fun _ => hc) ?_ z hl
  intro a ha n b c h
  exact mul_left_cancel₀ (pow_ne_zero n (show ρ a ≠ 0 from ha PUnit.unit)) h

end BCHM.Adjunction.Patch
end
