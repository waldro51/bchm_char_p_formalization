module

public import BCHM.Session3.ValBadPrime
public import BCHM.Session3.ZeroShift
import BCHM.Session3.CharacterCharts
import BCHM.Session5.Residues
import BCHM.Session2.ResolutionPolar
import BCHM.Session3.CharacterLocalization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! # A marked prime forces failure on every neighbourhood

On a principal open of the base, evaluating the section algebra of the
floor at one gives the localized complement algebra. Thus finite generation
even on one neighbourhood of the marked prime would contradict its choice.
The induction on base dimension then gives closedness in the generic fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3.Descent
variable {k : Type u} [Field k] {T U W : Variety k} {Ω : Type u} [Field Ω]

private theorem clear_orders (hw : IsNormal W.S) {t : Γ(W.S,⊤)} (ht : t ≠ 0)
    (I : Set (Prime W)) (y : W.F)
    (h : ∀ P ∈ I, P.val ∈ W.S.basicOpen t → 0 ≤ ord P y) :
    ∃ n : ℕ, ∀ P ∈ I, 0 ≤ ord P ((W.S.germToFunctionField ⊤ t)^n*y) := by
  by_cases hy : y = 0
  · exact ⟨0, fun P _ => by simp [hy,ord]⟩
  let S := (finiteOrderSupport y).toFinset
  let n := S.sup fun P => (-ord P y).toNat
  let r := W.S.germToFunctionField ⊤ t
  have hr : r ≠ 0 := (map_ne_zero_iff _ (W.S.germToFunctionField_injective ⊤)).mpr ht
  refine ⟨n,fun P hp => ?_⟩
  rw [ord,Scheme.ord_mul (pow_ne_zero _ hr) hy,Scheme.ord_pow]
  change 0 ≤ (n:ℤ) * ord P r + ord P y
  have h0 : 0 ≤ ord P r :=
    Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ ht
  rcases le_or_gt 0 (ord P y) with h'|h'
  · exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) h0) h'
  have hS : P ∈ S := (finiteOrderSupport y).mem_toFinset.mpr h'.ne
  have := primeStalkDVR hw P
  have h₁ : 1 ≤ ord P r := (Scheme.one_le_ord_iff_notMem_basicOpen (U := ⊤)
    ⟨P.val,trivial⟩ ht).mpr (fun he => h'.not_ge (h P hp he))
  have h₂ : (-ord P y).toNat ≤ n :=
    Finset.le_sup (f := fun P => (-ord P y).toNat) hS
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg n)
  omega

private theorem monomial_of_complement (Z : Graphs.Chart T) (V : Z.W.S.Opens)
    (x : T.F) (hx : x ∈ Z.C) :
    ∃ p ∈ SectionAlgebra (X := Z.W) (U := Z.W) (𝟙 Z.W.S) Z.D.divisor V,
      (Z.a.pull.trans Z.ι.symm) (p.eval 1) = x := by
  let e := Z.a.pull.trans Z.ι.symm
  let y := e.symm x
  let n := (-ord Z.D y).toNat
  refine ⟨Polynomial.monomial n y,fun m => ?_,?_⟩
  · by_cases hm : m = n
    · subst m
      rw [Polynomial.coeff_monomial_same]
      refine .inr fun P _ => ?_
      by_cases hp : P = Z.D
      · subst P
        have : -ord Z.D y ≤ (n:ℤ) := Int.self_le_toNat _
        simp only [Prime.divisor,Finsupp.single_eq_same,mul_one,Int.floor_natCast]
        omega
      have h : 0 ≤ ord P y := by
        rcases hx with hz|hx
        · change 0 ≤ ord P (Z.a.pull.symm (Z.ι x))
          simp [hz,ord]
        exact hx P hp
      simpa [Prime.divisor,Ne.symm hp] using h
    exact .inl (by simp [Polynomial.coeff_monomial,hm,Ne.symm hm])
  · rw [Polynomial.eval_monomial,one_pow,mul_one]
    exact e.apply_symm_apply x

/-- One affine basic open carrying finite generation of the section algebra
is already enough to witness finite type of the corresponding localization. -/
theorem finite_of_generation (Z : Graphs.Chart T) (t : Γ(Z.W.S,⊤)) (ht : t ≠ 0)
    [Nonempty (Z.W.S.basicOpen t)] [Nonempty (𝟙 Z.W.S ⁻¹ᵁ Z.W.S.basicOpen t)]
    (hfg : Session3.Glue.AtOpen (X := Z.W) (W := Z.W) (𝟙 Z.W.S) Z.D.divisor
      (Z.W.S.basicOpen t)) :
    FiniteType T (Invert Z.C (Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ t)))) := by
  have := Z.affine
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  let e := Z.a.pull.trans Z.ι.symm
  let j := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.toSpec.appTop ≫ T.S.germToFunctionField ⊤
  have hj (a : k) : e (scalar Z.W a) = j.hom a :=
    Z.ι.symm_apply_eq.mpr ((Z.a.pull_constants a).trans (Z.const a).symm)
  obtain ⟨C,hC,h,_⟩ := complement_charts hw e j.hom hj Z.D
  have he : (C : Set T.F) = Z.C := by
    rw [hC]
    ext x
    change (x = 0 ∨ _) ↔ (Z.ι x = 0 ∨ _)
    rw [map_eq_zero_iff _ Z.ι.injective]
    rfl
  let f := coord e
  let s := f t
  let V := Z.W.S.basicOpen t
  let r := Z.W.S.germToFunctionField ⊤ t
  have hs : s ≠ 0 := (map_ne_zero e).mpr
    ((map_ne_zero_iff _ (Z.W.S.germToFunctionField_injective ⊤)).mpr ht)
  have hsc : s ∈ C := h.contains (show s ∈ f.range from ⟨t,rfl⟩)
  let B := invert C s hsc
  have hcb : C ≤ B := fun x hx => ⟨0,by simpa using hx⟩
  obtain ⟨F,hF⟩ := h.finite
  obtain ⟨G,hG,hsub,hspan⟩ := hfg
  let φ := e.toRingHom.comp (Polynomial.evalRingHom (1 : Z.W.F))
  let E := insert s⁻¹ (F ∪ hG.toFinset.image φ)
  let R := Subring.closure (Set.range j.hom ∪ (E : Set T.F))
  have hr : f.range ≤ R := by
    rw [SetLike.coe_injective hF]
    apply Subring.closure_mono
    exact Set.union_subset_union Set.Subset.rfl (fun _ hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hi : s⁻¹ ∈ R := Subring.subset_closure (.inr (Finset.mem_insert_self ..))
  have cancel (x : T.F) (n : ℕ) (hx : s^n*x ∈ R) : x ∈ R := by
    have hh := R.mul_mem (R.pow_mem hi n) hx
    rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hs)] at hh
  have hbase (z : Γ(Z.W.S,V)) : e (Z.W.S.germToFunctionField V z) ∈ R := by
    let y := Z.W.S.germToFunctionField V z
    obtain ⟨n,hn⟩ := clear_orders hw ht Set.univ y (by
      intro P _ hp
      by_cases hz : z = 0
      · simp [y,hz,ord]
      exact Scheme.ord_algebraMap_section_nonneg (U := V) ⟨P.val,hp⟩ hz)
    obtain ⟨a,ha,_⟩ := regularInCodimensionOne hw ⊤ (r^n*y) (fun P _ => hn P trivial)
    apply cancel _ n
    apply hr
    refine ⟨a,?_⟩
    change e (Z.W.S.germToFunctionField ⊤ a) = (e r)^n*e y
    rw [ha,map_mul,map_pow]
  have hc : C ≤ R := by
    intro x hx
    have hspan' : SectionAlgebra (X := Z.W) (U := Z.W) (𝟙 Z.W.S) Z.D.divisor V ⊆
        R.comap φ := by
      rw [hspan]
      apply Subring.closure_le.mpr
      rintro p (⟨z,rfl⟩|hp)
      · change e ((Polynomial.C (Z.W.S.germToFunctionField V z)).eval 1) ∈ R
        rw [Polynomial.eval_C]
        exact hbase z
      exact Subring.subset_closure (.inr (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hG.mem_toFinset.mpr hp,rfl⟩))))
    obtain ⟨p,hp,he'⟩ := monomial_of_complement Z V x (he.subset hx)
    exact (show φ p = x from he') ▸ (show φ p ∈ R from hspan' hp)
  have hcoeff (p : Polynomial Z.W.F) (hp : p ∈ G) (n : ℕ) :
      e (p.coeff n) ∈ B := by
    have hsec : IsSection Z.D.divisor V n (p.coeff n) := hsub hp n
    obtain ⟨m,hm⟩ := clear_orders hw ht {P | P ≠ Z.D} (p.coeff n) (by
      intro P hP hv
      change P ≠ Z.D at hP
      rcases hsec with hz|hsec
      · simp [hz,ord]
      simpa [Prime.divisor,Ne.symm hP] using hsec P hv)
    refine ⟨m,?_⟩
    change (e r)^m * e (p.coeff n) ∈ (C : Set T.F)
    rw [hC,← map_pow,← map_mul]
    refine .inr fun P hP => ?_
    rw [e.symm_apply_apply]
    exact hm P hP
  refine ⟨E,Set.Subset.antisymm ?_ ?_⟩
  · rw [← he]
    rintro x ⟨n,hn⟩
    exact cancel _ n (hc hn)
  rw [← he]
  change R ≤ B
  apply Subring.closure_le.mpr
  rintro x (hx|hx)
  · apply hcb
    apply h.contains
    change x ∈ (f.range : Set T.F)
    rw [hF]
    exact Subring.subset_closure (.inl hx)
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨1,by rw [pow_one,mul_inv_cancel₀ hs]; exact C.one_mem⟩
  rcases Finset.mem_union.mp hx with hx|hx
  · apply hcb
    apply h.contains
    change x ∈ (f.range : Set T.F)
    rw [hF]
    exact Subring.subset_closure (.inr hx)
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  change e (p.eval 1) ∈ B
  simp only [Polynomial.eval_eq_sum,Polynomial.sum,one_pow,mul_one,map_sum]
  exact B.sum_mem (fun n _ => hcoeff p (hG.mem_toFinset.mp hp) n)

open Session3 Session3.Glue Session3.Zero Session5

variable [IsAlgClosed k] {Z : Graphs.Chart T} {A : Subring T.F} {χ : T.F → Ω} {x : Z.W.S}

theorem Mark.failure (hx : Mark Z χ x) (h : Bad A Z.C χ) :
    FailsAt Z.a Z.K Z.S.divisor x := by
  have := Z.affine
  have hw := Z.data.2.2.2.2.2.2.1.2.1
  have hy := Z.data.2.1.1.2.1.1
  obtain ⟨m,hm,hM⟩ := qcOfRat Z.data.1
    (ratAdd (ratOfCanonical Z.data.2.1.1.2.1.2.1) (rat_prime Z.S))
  obtain ⟨D,hd,hD⟩ := Resolution.push_integral Z.a hw _ hM
  have hF : PushesTo Z.a Z.S.divisor Z.D.divisor := by
    intro P Q hQ
    have he : Z.S = Q ↔ Z.D = P := by
      refine ⟨fun e => Subtype.ext (Z.image.symm.trans
        ((congrArg (fun R : Prime Z.Y => Z.a.f R.val) e).trans hQ)),?_⟩
      intro e
      exact (Z.a.primeOver hw P).unique (Z.image.trans (congrArg Subtype.val e)) hQ
    simp [Prime.divisor,Finsupp.single_apply,he]
  have hq : Comparison.QPrincipal (Z.K + Z.S.divisor - (Z.q:ℝ) • Z.S.divisor) := by
    obtain ⟨n,hn,s,hs⟩ := Z.slope.2
    exact ⟨n,s,hn,by simpa only [add_zero] using hs⟩
  have hshift := shift_base Z.a hy hw hD hF hq
  have hi : Open.divisor (Y := Z.W) (𝟙 Z.W.S) D = D := by
    ext P; exact congrArg D (Subtype.ext rfl)
  rw [← hi] at hshift
  have hI : IntegralDiv Z.D.divisor := by
    intro P
    by_cases hp : Z.D = P
    · exact ⟨1,by simp [Prime.divisor,hp]⟩
    exact ⟨0,by simp [Prime.divisor,hp]⟩
  have hid : PushesTo (Modification.identity Z.W) Z.D.divisor Z.D.divisor :=
    fun P Q e => congrArg Z.D.divisor (Subtype.ext e)
  intro V hv hflip
  obtain ⟨t,ht,hxt⟩ := (isAffineOpen_top Z.W.S).exists_basicOpen_le (V := V) ⟨x,hv⟩ trivial
  have ht0 : t ≠ 0 := by intro he; simp [he] at hxt
  have : Nonempty (Z.W.S.basicOpen t) := ⟨⟨x,hxt⟩⟩
  have : Nonempty (𝟙 Z.W.S ⁻¹ᵁ Z.W.S.basicOpen t) := inferInstanceAs (Nonempty (Z.W.S.basicOpen t))
  let s := Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ t))
  have hs : s ∈ Z.C := by
    change Z.ι s = 0 ∨ _
    right
    intro P _
    unfold s
    rw [Z.ι.apply_symm_apply,Z.a.pull.symm_apply_apply]
    exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ ht0
  apply h.bad s hs (fun he => (hx.basic _).mp he hxt)
  apply finite_of_generation Z t ht0
  have : Nonempty ((Modification.identity Z.W).f ⁻¹ᵁ Z.W.S.basicOpen t) := ⟨⟨x,hxt⟩⟩
  exact local_generation Z.a hy hw Z.K Z.S.divisor hm hd hD (Modification.identity Z.W)
    hw (fun P => P.property) (𝟙 Z.W.S) (Category.id_comp _) hI hid
    (mul_pos (Nat.cast_pos.mpr hm) (Rat.cast_pos.mpr Z.slope.1)) hshift
    (V : Set Z.W.S) (fun _ hv' hf => hf V hv' hflip)
    ⟨Z.W.S.basicOpen t,(isAffineOpen_top _).basicOpen t⟩ ht

theorem Mark.closed [IsAffine U.S] {p : ℕ} [CharP k p] (hx : Mark Z χ x) (h : Bad A Z.C χ)
    (g : Z.W.S ⟶ U.S) (hg : DenseRange g)
    (hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ (g.appTop t))))
    (hp : p.Prime) (hd : InRange p Z.Y) (he : g ≫ U.toSpec = Z.W.toSpec) (hu : Regular U)
    (n b : ℕ) (hn : topologicalKrullDim Z.Y.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) :
    ∀ y ∈ closure ({x} : Set Z.W.S), g y = genericPoint U.S → y = x := by
  apply (finiteFailures hp hd Z.a Z.S Z.K 0 Z.data g he hu hg n b hn hb hi).2 x
  exact ⟨hx.generic h g hg hA,by simpa only [add_zero] using hx.failure h⟩

end BCHM.Graphs.Generic
end
