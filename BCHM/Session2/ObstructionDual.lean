module
public import BCHM.Session2.ObstructionAlgebra
public import BCHM.Session2.AdjunctionReflexive
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.Submodule

/-! Testing saturation against a family of maps to a reflexive module.
In the geometric case these maps are multiplication by sections of
the opposite divisor, with values in the affine coordinate ring. -/
@[expose] public noncomputable section
open Module LinearMap
open scoped Classical
universe u
namespace BCHM.Comparison.Obstruction
variable {S M A : Type u} [CommRing S] [IsDomain S]
  [AddCommGroup M] [Module S M] [AddCommGroup A] [Module S A]

theorem finiteFrame [Module.Finite S M] :
    ∃ (d : S) (ι : Type) (_ : Fintype ι) (v : ι → M) (w : ι → Dual S M),
      d ≠ 0 ∧ ∀ t, d • t = ∑ l, w l t • v l := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := S) (M := M)
  obtain ⟨I,hI,d,hd,h⟩ := exists_linearIndepOn_smul_mem_span hg
  let L := Submodule.span S (Set.range (g ∘ Subtype.val : I → M))
  let b : Basis I S L := Basis.span hI
  have hh (x : M) : d • x ∈ L := (Submodule.span_mono (Set.image_eq_range g I).subset (h x))
  let l := (LinearMap.lsmul S M d).codRestrict L hh
  refine ⟨d,I,inferInstance,fun i => b i,fun i => (b.coord i).comp l,hd,fun t => ?_⟩
  have he := congrArg L.subtype (b.sum_repr (l t))
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he.symm

theorem byMultiplication [IsNoetherianRing S] [Module.Finite S A] [Module.IsReflexive S A]
    [IsTorsionFree S A] (f : M →ₗ[S] A) (hf : Function.Injective f)
    (ht : ∀ (d : S), d ≠ 0 → ∀ a : M, (∀ φ : M →ₗ[S] A, ∃ b, φ a = d • b) →
      ∃ m, a = d • m) : Module.IsReflexive S M ∧ Module.Finite S M := by
  have : Module.Finite S M := Module.Finite.of_injective f hf
  obtain ⟨d,I,hI,v,w,hd,h⟩ := finiteFrame (S := S) (M := M)
  have hx : Function.Injective (Module.Dual.eval S M) := by
    intro x y he
    have hxy (i) : w i x = w i y := DFunLike.congr_fun he (w i)
    apply hf
    apply smul_right_injective A hd
    change d • f x = d • f y
    rw [← map_smul,← map_smul,h,h]
    simp only [hxy]
  refine ⟨⟨⟨hx,?_⟩⟩,this⟩
  intro x
  let a := ∑ i, x (w i) • v i
  have ha (φ : Dual S M) : φ a = d * x φ := by
    have he : d • φ = ∑ i, φ (v i) • w i := by
      ext y
      have hy := congrArg φ (h y)
      simp only [map_smul,map_sum,smul_eq_mul] at hy
      simp only [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,mul_comm (φ _)]
      exact hy
    rw [← smul_eq_mul,← map_smul,he,map_sum x,map_sum φ]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  obtain ⟨m,hm⟩ := ht d hd a (by
    intro φ
    obtain ⟨b,hb⟩ := (Module.bijective_dual_eval S A).surjective (φ.dualMap.dualMap x)
    refine ⟨b,(Module.bijective_dual_eval S A).injective ?_⟩
    rw [map_smul,hb]
    exact LinearMap.ext fun ψ => ha (φ.dualMap ψ))
  refine ⟨m,LinearMap.ext fun φ => mul_left_cancel₀ hd ?_⟩
  change d * φ m = d * x φ
  rw [← ha,hm,map_smul,smul_eq_mul]

variable {C Z : Type u} [AddCommGroup C] [AddCommGroup Z]
  [Module S C] [Module S Z] [IsRegularRing S] [IsTorsionFree S Z]

theorem ofReflexive (d : C →ₗ[S] Z) [Module.Finite S (ker d)] [Module.IsReflexive S (ker d)]
    (hc : Saturated S C) (L : Submodule S Z) (clear : ∀ z ∈ L, ∃ J : Ideal S,
      (∀ P : PrimeSpectrum S, J ≤ P.asIdeal → 3 ≤ P.asIdeal.height) ∧
      ∀ a ∈ J, a • z ∈ range d) :
    ∃ (n : ℕ) (w : Fin n → Z), (∀ l, w l ∈ L) ∧
      ∀ z ∈ L, ∃ c : Fin n → S, z - ∑ l, c l • w l ∈ range d := by
  obtain ⟨m,i,hi⟩ := Module.Finite.exists_fin' S (Dual S (ker d))
  obtain ⟨l,k,hk⟩ := Module.Finite.exists_fin' S (ker i)
  let j := (ker i).subtype.comp k
  let e := Module.Dual.eval S (ker d)
  have he : Function.Bijective e := Module.bijective_dual_eval S _
  apply generators d (i.dualMap.comp e) j.dualMap
    ((dualMap_injective_of_surjective hi).comp he.injective) _ _ hc L clear
  · intro x
    apply LinearMap.ext
    intro u
    change e x (i (k u)) = 0
    rw [mem_ker.mp (k u).property,map_zero]
  · intro y hy
    have hle : ker i ≤ ker y := by
      intro x hx
      obtain ⟨u,hu⟩ := hk ⟨x,hx⟩
      have h0 : y (k u) = 0 := DFunLike.congr_fun hy u
      rw [hu] at h0
      exact mem_ker.mpr h0
    obtain ⟨x,hx⟩ := he.surjective (i.liftOfSurjective hi ⟨y,hle⟩)
    refine ⟨x,?_⟩
    rw [LinearMap.comp_apply,hx]
    apply LinearMap.ext
    intro u
    simp

end BCHM.Comparison.Obstruction
end
