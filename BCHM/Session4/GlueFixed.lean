module

public import BCHM.Session4.GluePoles
public import BCHM.Session3.OpenDiscrepancy
import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session3.Open
variable {k K : Type u} [Field k] [Field K] {X Y : Variety k}

@[simp] theorem map_ratio {E F : Type u} [Field E] [Field F] (f : E →+* F)
    (n : ℕ) (x : E) : f (ratio n x) = ratio n (f x) := by
  simp [ratio,map_div₀,map_geo,map_pow]

abbrev value (X : Variety k) : Γ(X.S,⊤) →+* X.F := (X.S.germToFunctionField ⊤).hom

theorem map_value (i : Y.S ⟶ X.S) [IsDominant i] (s : Γ(X.S,⊤)) :
    value Y (i.appTop s) = dominantFunctionFieldMap i (value X s) := by
  let y := genericPoint Y.S
  have : Nonempty (i ⁻¹ᵁ ⊤) := ⟨⟨y,trivial⟩⟩
  change Y.S.germToFunctionField (i ⁻¹ᵁ ⊤) (i.app ⊤ s) =
    dominantFunctionFieldMap i (X.S.germToFunctionField ⊤ s)
  rw [← Y.S.algebraMap_germ_eq_germToFunctionField (show y ∈ i ⁻¹ᵁ ⊤ from trivial),
    ← X.S.algebraMap_germ_eq_germToFunctionField (show i y ∈ ⊤ from trivial),
    Graphs.dominant_stalk,i.germ_stalkMap_apply]

theorem geo_nonzero {z : Y.S} {a : Γ(Y.S,⊤)} (ha : Y.S.Γevaluation z a = 0)
    (n : ℕ) : geo n (value Y a) ≠ 0 := by
  have hb : geo n a ≠ 0 := by
    intro he
    have h := congrArg (Y.S.Γevaluation z) he
    rw [map_geo,ha,geo_zero,map_zero] at h
    exact one_ne_zero h
  rw [← map_geo]
  exact (map_ne_zero_iff _ (Y.S.germToFunctionField_injective ⊤)).mpr hb

theorem ratio_nonzero {z : Y.S} {a : Γ(Y.S,⊤)} (ha : Y.S.Γevaluation z a = 0)
    (n : ℕ) : ratio n (value Y a) ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (geo_nonzero ha n)) (geo_nonzero ha (2*n))

/-- A quotient with no poles on a proper variety gives a global section.
An open immersion suffices to specify its value in the function field. -/
theorem ratio_global (hx : IsNormal X.S) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    [IsDominant i] (e : Y.S ⟶ Y.S) [IsIso e] [IsDominant e] (he : ∀ y, e y = y)
    (x y : X.F) (hxy : dominantFunctionFieldMap e (dominantFunctionFieldMap i x) =
      dominantFunctionFieldMap i y)
    (hnz : ∀ n, ratio n (dominantFunctionFieldMap i x) ≠ 0 ∧
      ratio n (dominantFunctionFieldMap i y) ≠ 0) :
    ∃ (n : ℕ) (c : Γ(X.S,⊤)), 0 < n ∧ value X c = ratio n x / ratio n y := by
  have : Nonempty i.opensRange := ⟨⟨_,Set.mem_range_self (genericPoint Y.S)⟩⟩
  obtain ⟨n,hn,hN⟩ := common_period hx i.opensRange x y
  have h₁ : ratio n x ≠ 0 := by
    intro h
    have H := congrArg (dominantFunctionFieldMap i) h
    rw [map_ratio,map_zero] at H
    exact (hnz n).1 H
  have h₂ : ratio n y ≠ 0 := by
    intro h
    have H := congrArg (dominantFunctionFieldMap i) h
    rw [map_ratio,map_zero] at H
    exact (hnz n).2 H
  obtain ⟨c,hc,_⟩ := regularInCodimensionOne hx ⊤ (ratio n x / ratio n y) (by
    intro P _
    rw [ord,Scheme.ord_div _ h₁ h₂]
    by_cases hp : P.val ∈ i.opensRange
    · obtain ⟨w,hw⟩ := hp
      rw [← hw,← ord_dominantFunctionFieldMap_of_isOpenImmersion i,
        ← ord_dominantFunctionFieldMap_of_isOpenImmersion i (ratio n y)]
      simp only [map_ratio]
      rw [← hxy,← map_ratio (dominantFunctionFieldMap e),ord_dominantFunctionFieldMap_of_isOpenImmersion e,he,sub_self]
    · obtain ⟨h,h'⟩ := hN P hp
      unfold ord at h h'
      rw [← h,← h',sub_self])
  exact ⟨n,c,hn,hc⟩

/-- An automorphism fixing the underlying points of an open subscheme
of a proper normal variety fixes its functions vanishing at a fixed point. -/
theorem fixedVanishing (q : X.S ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hx : IsNormal X.S) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (e : Y.S ⟶ Y.S) [IsIso e] (he : ∀ y, e y = y)
    (z : Y.S) (a : Γ(Y.S,⊤)) (ha : Y.S.Γevaluation z a = 0) :
    e.appTop a = a := by
  have := dominant i
  have := dominant e
  let b := e.appTop a
  have hb : Y.S.Γevaluation z b = 0 := by
    unfold b
    rw [← Scheme.Γevaluation_naturality_apply,show Y.S.Γevaluation (e z) a = 0 by
      rw [he,ha],map_zero]
  obtain ⟨x,hx'⟩ := (open_bijective i).2 (value Y a)
  obtain ⟨y,hy'⟩ := (open_bijective i).2 (value Y b)
  obtain ⟨n,c,hn,hc⟩ := ratio_global hx i e he x y (by
    rw [hx',hy']
    exact (map_value e a).symm) (fun n => by
      rw [hx',hy']; exact ⟨ratio_nonzero ha n,ratio_nonzero hb n⟩)
  have hc' := map_value i c
  rw [hc,map_div₀,map_ratio,map_ratio,hx',hy'] at hc'
  have heq : i.appTop c * (geo n b ^ 2 * geo (2*n) a) = geo n a ^ 2 * geo (2*n) b := by
    apply Y.S.germToFunctionField_injective ⊤
    change value Y _ = value Y _
    rw [map_mul,hc',map_mul,map_mul,map_pow,map_pow,map_geo,map_geo,map_geo,map_geo]
    unfold ratio
    have h₁ := geo_nonzero ha (2*n)
    have h₂ := geo_nonzero hb (2*n)
    have h₃ := geo_nonzero hb n
    field_simp
  have hunit : Y.S.Γevaluation z (i.appTop c) = 1 := by
    have ht := congrArg (Y.S.Γevaluation z) heq
    simpa only [map_mul,map_pow,map_geo,ha,hb,geo_zero,one_pow,mul_one] using ht
  have hc1 : c = 1 := by
    by_contra hne
    have hu := ((properUnit q (sub_ne_zero.mpr hne)).map i.appTop.hom).map (Y.S.Γevaluation z).hom
    have hz := hu.ne_zero
    change Y.S.Γevaluation z (i.appTop (c-1)) ≠ 0 at hz
    exact hz (by rw [map_sub,map_one,map_sub,map_one,hunit,sub_self])
  rw [hc1,map_one,one_mul] at heq
  exact geo_separates (Y.S.Γevaluation z).hom hb ha hn heq

end BCHM.BPF.Patch
end
