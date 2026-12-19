module
public import BCHM.Session2.AdjunctionKoszul
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Tactic.Ring

/-! A finite normal domain over a Noetherian domain is reflexive over
the smaller ring. Evaluation of a functional in the double dual yields
a fraction with uniformly bounded denominators for all its powers.
This gives reflexivity directly from integral closedness. -/
@[expose] public noncomputable section
open Module LinearMap
open scoped Classical
universe u
namespace BCHM.Adjunction.Patch
variable {S A : Type u} [CommRing S] [IsDomain S] [CommRing A] [IsDomain A]
  [Algebra S A] [Module.Finite S A] [FaithfulSMul S A]

private theorem frame (S A : Type u) [CommRing S] [IsDomain S] [CommRing A] [IsDomain A]
    [Algebra S A] [Module.Finite S A] :
    ∃ (d : S) (ι : Type) (_ : Fintype ι) (v : ι → A) (w : ι → Dual S A),
      d ≠ 0 ∧ ∀ t, d • t = ∑ i, w i t • v i := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := S) (M := A)
  obtain ⟨I,hI,d,hd,h⟩ := exists_linearIndepOn_smul_mem_span hg
  let L := Submodule.span S (Set.range (g ∘ Subtype.val : I → A))
  let b : Basis I S L := Basis.span hI
  have hh (x : A) : d • x ∈ L := by
    exact Submodule.span_mono (Set.image_eq_range g I).subset (h x)
  let l : A →ₗ[S] L := (LinearMap.lsmul S A d).codRestrict L hh
  refine ⟨d,I,inferInstance,fun i => b i,fun i => (b.coord i).comp l,hd,fun t => ?_⟩
  have he := congrArg L.subtype (b.sum_repr (l t))
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he.symm

theorem reflexive (S A : Type u) [CommRing S] [IsDomain S] [CommRing A] [IsDomain A]
    [Algebra S A] [Module.Finite S A] [FaithfulSMul S A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] : Module.IsReflexive S A := by
  obtain ⟨d,I,hI,v,w,hd,h⟩ := frame S A
  have hd' : algebraMap S A d ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective S A)).mpr hd
  constructor
  constructor
  · intro x y he
    have hxy (i) : w i x = w i y := DFunLike.congr_fun he (w i)
    apply mul_left_cancel₀ hd'
    rw [← Algebra.smul_def,← Algebra.smul_def,h,h]
    simp only [hxy]
  intro x
  let a := ∑ i, x (w i) • v i
  have ha (φ : Dual S A) : φ a = d * x φ := by
    have he : d • φ = ∑ i, φ (v i) • w i := by
      ext y
      have hy := congrArg φ (h y)
      simp only [map_smul,map_sum,smul_eq_mul] at hy
      simp only [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,mul_comm (φ _)]
      exact hy
    rw [← smul_eq_mul,← map_smul,he,map_sum x,map_sum φ]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  have hpow (n : ℕ) (φ : Dual S A) : d^n ∣ φ (a^n) := by
    induction n generalizing φ with
    | zero => simp
    | succ n ih =>
      let ψ : Dual S A := x.comp ((LinearMap.mul S A).compr₂ φ)
      obtain ⟨b,hb⟩ := ih ψ
      have he : φ (a^n*a) = d * ψ (a^n) := ha (((LinearMap.mul S A).compr₂ φ) (a^n))
      exact ⟨b,by rw [pow_succ,he,hb,pow_succ];ring⟩
  let K := FractionRing A
  let ι := algebraMap A K
  let D := algebraMap S A d
  have hn : ι D ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective A K)).mpr hd'
  have hi : IsAlmostIntegral A (ι a / ι D) := by
    refine ⟨D,mem_nonZeroDivisors_of_ne_zero hd',fun n => ?_⟩
    choose b hb using fun i => hpow n (w i)
    have he : D*a^n = D^n * (∑ i, b i • v i) := by
      unfold D
      rw [← Algebra.smul_def,h,← map_pow,← Algebra.smul_def,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hb, mul_smul]
    refine ⟨∑ i, b i • v i,?_⟩
    rw [Algebra.smul_def,div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hn)]
    change ι _ * ι D ^ n = ι D * ι a ^ n
    rw [← map_pow ι,← map_mul ι,← map_pow ι,← map_mul ι,mul_comm,he]
  obtain ⟨u,hu⟩ := (isIntegrallyClosed_iff K).mp inferInstance hi.isIntegral
  have hu' : D*u = a := by
    apply IsFractionRing.injective A K
    rw [map_mul,hu]
    exact mul_div_cancel₀ _ hn
  refine ⟨u,?_⟩
  ext φ
  apply mul_left_cancel₀ hd
  change d * φ u = d * x φ
  rw [← ha,← hu',show D*u = d • u from (Algebra.smul_def _ _).symm,map_smul,smul_eq_mul]

/-- A fixed equation controls all regular triples in the coefficient ring. -/
theorem patchMultiplication [IsNoetherianRing S] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (f : A) (hf : f ≠ 0) :
    ∃ n : ℕ, ∀ (a b c : S), Regular a b c → ∀ x y z r s t : A,
      a • y - b • x = f^(n+1) * r → a • z - c • x = f^(n+1) * s →
      b • z - c • y = f^(n+1) * t → ∃ u v, x = a • u + f * v := by
  have := reflexive S A
  let F := LinearMap.mul S A f
  let e := Module.Dual.eval S A
  have he : Function.Bijective e := Module.bijective_dual_eval S A
  have hc (x : A) : e (f*x) = F.dualMap.dualMap (e x) := rfl
  have hp (n : ℕ) (x : A) : e (f^n*x) = (F.dualMap.dualMap^n) (e x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,hc,ih,pow_succ',Module.End.mul_apply]
  have hd : Function.Injective F.dualMap.dualMap := by
    intro x y hxy
    obtain ⟨x,rfl⟩ := he.surjective x
    obtain ⟨y,rfl⟩ := he.surjective y
    rw [← hc,← hc] at hxy
    rw [mul_left_cancel₀ hf (he.injective hxy)]
  obtain ⟨n,hn⟩ := dualPatch F.dualMap hd
  refine ⟨n,fun a b c h x y z r s t hxy hxz hyz => ?_⟩
  obtain ⟨u,v,hv⟩ := hn a b c h (e x) (e y) (e z) (e r) (e s) (e t)
    (by rw [← map_smul,← map_smul,← map_sub,hxy,hp])
    (by rw [← map_smul,← map_smul,← map_sub,hxz,hp])
    (by rw [← map_smul,← map_smul,← map_sub,hyz,hp])
  obtain ⟨u,rfl⟩ := he.surjective u
  obtain ⟨v,rfl⟩ := he.surjective v
  exact ⟨u,v,he.injective (by rw [map_add,map_smul,hc];exact hv)⟩

end BCHM.Adjunction.Patch
end
