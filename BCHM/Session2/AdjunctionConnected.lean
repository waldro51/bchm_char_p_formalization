module
public import BCHM.Session2.AdjunctionCrossing
import Mathlib.Algebra.CharP.Algebra
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import Mathlib.Tactic.NormNum

/-! An effective rational Cartier divisor on a normal variety has no
component meeting the others only in codimension three or larger.
Such a partition would give a nonconstant idempotent on the punctured
divisor that descends by affine patching. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X : Variety k} {p : ℕ}

private theorem splitComponents {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    (p : ℕ) [Fact p.Prime] [CharP A p]
    {ι : Type u} [Fintype ι] (V : ι → Ideal A)
    (hV : ∀ i, (V i).IsPrime) (hc : ∀ i, (V i).height = 1)
    (f : A) (hf : f ≠ 0) (hf' : ∀ i, f ∈ V i)
    (hf'' : ∀ b, (∀ i, b ∈ V i) → b ∈ (Ideal.span {f}).radical)
    (q : ι) (hsep : ∀ J : Ideal A, J.IsPrime → J.height < 3 →
      V q ≤ J → ∀ i, V i ≤ J → i = q) :
    ∀ J : Ideal A, J.IsPrime → V q ≤ J → ∀ i, V i ≤ J → i = q := by
  let B (i : ι) := A ⧸ V i
  have hdom (i) : IsDomain (B i) := (Ideal.Quotient.isDomain_iff_prime _).mpr (hV i)
  have : Nonempty ι := ⟨q⟩
  let ρ : A →+* (∀ i, B i) := RingHom.pi fun i => Ideal.Quotient.mk (V i)
  let z : ∀ i, B i := fun i => if i = q then 1 else 0
  have hz : ρ f = 0 := funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hf' i)
  have hk : RingHom.ker ρ ≤ (Ideal.span {f}).radical := by
    intro b hb
    exact hf'' b (fun i => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (RingHom.mem_ker.mp hb) i))
  have hreg (a : A) (ha : ∀ i, a ∉ V i) (n : ℕ) :
      Function.Injective (fun b : ∀ i, B i => ρ a ^ n * b) := by
    intro b c h
    funext i
    have h0 : ρ a i ≠ 0 := fun e => ha i (Ideal.Quotient.eq_zero_iff_mem.mp e)
    apply mul_left_cancel₀ (pow_ne_zero n h0)
    simpa only [Pi.mul_apply,Pi.pow_apply] using congrFun h i
  have hl (J : Ideal A) (hJ : J.IsPrime) (hj : J.height < 3) :
      ∃ a ∉ J, ∃ x, ρ x = ρ a*z := by
    by_cases hq : V q ≤ J
    case neg =>
      obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp hq
      refine ⟨a,ha',0,?_⟩
      rw [map_zero]
      funext i
      by_cases hi : i = q
      · subst i
        change (0 : B q) = ρ a q * z q
        rw [show ρ a q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_mul]
      simp [z,hi]
    let F := Finset.univ.erase q
    have hh (i : ι) : ∃ a, i ∈ F → a ∈ V i ∧ a ∉ J := by
      by_cases hi : i ∈ F
      · obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp
          (show ¬ V i ≤ J from fun h => (Finset.mem_erase.mp hi).1 (hsep J hJ hj hq i h))
        exact ⟨a,fun _ => ⟨ha,ha'⟩⟩
      exact ⟨0,fun h => (hi h).elim⟩
    choose a ha using hh
    let r := ∏ i ∈ F, a i
    have hr : r ∉ J := by
      intro h
      obtain ⟨i,hi,h⟩ := Ideal.IsPrime.prod_mem_iff.mp h
      exact (ha i hi).2 h
    refine ⟨r,hr,r,?_⟩
    funext i
    by_cases hi : i = q
    · simp [z,hi]
    have hi' : i ∈ F := Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
    have he : ρ r i = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((V i).prod_mem hi' (ha i hi').1)
    rw [Pi.mul_apply,he,zero_mul]
  have : Nontrivial (∀ i, B i) := ⟨0,1,fun h => zero_ne_one (α := B q) (congrFun h q)⟩
  obtain ⟨e,u,hu⟩ := Patch.affineDescentOfPrimes k p ρ f hf hz hk q V hV hc hreg z hl
  intro J hJ hq i hi
  by_contra hn
  have hu' : u ∈ J := hi (Ideal.Quotient.eq_zero_iff_mem.mp (show ρ u i = 0 from by
    rw [hu,Pi.pow_apply]
    simp [z,hn,zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]))
  have hu'' : u-1 ∈ J := hq (Ideal.Quotient.eq_zero_iff_mem.mp (show ρ (u-1) q = 0 from by
    rw [map_sub,map_one,hu,Pi.sub_apply,Pi.pow_apply]
    simp [z]))
  exact hJ.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using J.sub_mem hu' hu''))

theorem disjointOfNoDouble [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    {D : Divisor X} (hd : 0 ≤ D) (hc : QCartier D)
    (hsep : ∀ x : X.S, Order.coheight x = 2 →
      ∀ Q R : Prime X, D Q ≠ 0 → D R ≠ 0 → x ∈ Q.locus → x ∈ R.locus → Q = R)
    (x : X.S) (Q R : Prime X) (hq : D Q ≠ 0) (hr : D R ≠ 0)
    (hxq : x ∈ Q.locus) (hxr : x ∈ R.locus) : Q = R := by
  obtain ⟨m,hm,hc⟩ := hc
  obtain ⟨W,t,hxw,ht,ho⟩ := hc x
  obtain ⟨U,hu,hxu,huw⟩ := exists_isAffineOpen_mem_and_subset hxw
  have : Nonempty U := ⟨⟨x,hxu⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have := X.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp e.hom).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  have : IsNoetherianRing Γ(X.S,U) := Algebra.FiniteType.isNoetherianRing k _
  have : IsIntegrallyClosed Γ(X.S,U) :=
    (isNormal_iff_forall_affineOpen_normal _).mp hx ⟨U,hu⟩ (inferInstance : Nonempty U)
  have : CharP Γ(X.S,U) p := CharP.of_ringHom_of_ne_zero (algebraMap k Γ(X.S,U)) p hp.ne_zero
  obtain ⟨f,hf,hf',hf''⟩ := affineSupport hx D hd hu m hm t ht (fun P hP => ho P (huw hP))
  let I := D.support.filter (fun T => T.val ∈ U)
  have hI (T : Prime X) : T ∈ I ↔ D T ≠ 0 ∧ T.val ∈ U := by
    simp [I,Finsupp.mem_support_iff]
  let b (i : I) : U := ⟨i.val.val,((hI _).mp i.property).2⟩
  let V (i : I) := (hu.primeIdealOf (b i)).asIdeal
  have hv (i : I) : (V i).IsPrime := (hu.primeIdealOf (b i)).isPrime
  have hc' (i : I) : (V i).height = 1 :=
    (affineHeight hu _ (b i).property).trans i.val.property
  let q : I := ⟨Q,(hI Q).mpr ⟨hq,(specializes_iff_mem_closure.mpr hxq).mem_open U.isOpen hxu⟩⟩
  let r : I := ⟨R,(hI R).mpr ⟨hr,(specializes_iff_mem_closure.mpr hxr).mem_open U.isOpen hxu⟩⟩
  have hspec (i : I) (y : U) : V i ≤ (hu.primeIdealOf y).asIdeal ↔ i.val.val ⤳ y.val := by
    constructor
    · intro h
      have hs : hu.primeIdealOf (b i) ⤳ hu.primeIdealOf y := (PrimeSpectrum.le_iff_specializes _ _).mp h
      have hs' := hs.map hu.fromSpec.continuous
      rw [hu.fromSpec_primeIdealOf,hu.fromSpec_primeIdealOf] at hs'
      exact hs'
    intro h
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr
      (((subtype_specializes_iff (b i) y).mpr h).map (Scheme.homeoOfIso hu.isoSpec).continuous)
  have hlow (J : Ideal Γ(X.S,U)) (hJ : J.IsPrime) (hj : J.height < 3)
      (hle : V q ≤ J) (i : I) (hi : V i ≤ J) : i = q := by
    obtain ⟨y,h⟩ := hu.isoSpec.hom.surjective (⟨J,hJ⟩ : PrimeSpectrum Γ(X.S,U))
    have hj' : (hu.primeIdealOf y).asIdeal = J := congrArg PrimeSpectrum.asIdeal h
    rw [← hj'] at hle hi hj
    have h₁ := specializes_iff_mem_closure.mp ((hspec q y).mp hle)
    have h₂ := specializes_iff_mem_closure.mp ((hspec i y).mp hi)
    by_cases he : y.val = Q.val
    · rw [he] at h₂
      exact Subtype.ext (samePrime h₂)
    have hlt := Order.coheight_add_one_le (show y.val < Q.val from
      lt_of_le_not_ge (Scheme.le_iff_specializes.mpr ((hspec q y).mp hle)) (fun h' => he
        ((Scheme.le_iff_specializes.mp h').antisymm ((hspec q y).mp hle)).eq))
    rw [Q.property] at hlt
    have hj : Order.coheight y.val < 3 := (affineHeight hu y.val y.property).symm.trans_lt hj
    have he' : Order.coheight y.val = 2 := by
      norm_num at hlt
      have : Order.coheight y.val < 2+1 := by norm_num; exact hj
      exact le_antisymm ((ENat.lt_add_one_iff (by simp)).mp this) hlt
    exact Subtype.ext (hsep y.val he' _ _ ((hI _).mp i.property).1 hq h₂ h₁)
  have h := splitComponents k p V hv hc' f hf
    (fun i => hf' i.val (b i).property ((hI _).mp i.property).1)
    (fun z hz => hf'' z fun P hP hP' => hz ⟨P,(hI P).mpr ⟨hP',hP⟩⟩) q hlow
  exact (congrArg Subtype.val (h _ (hu.primeIdealOf ⟨x,hxu⟩).isPrime
    ((hspec q _).mpr (specializes_iff_mem_closure.mpr hxq)) r
    ((hspec r _).mpr (specializes_iff_mem_closure.mpr hxr)))).symm

end BCHM.Adjunction
end
