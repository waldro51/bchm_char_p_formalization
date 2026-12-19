module

public import BCHM.Session5.ProjectChart
public import BCHM.Session5.ProjectionDivisor
public import BCHM.Session5.AffineProjection
import BCHM.Session2.Sections
import Mathlib.Tactic.FieldSimp

/-! Separating the divisor from a closed point in one chart of the embedding. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded Bounded.GrowthBound NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k} {n d m : ℕ}
  {D : Divisor X} {s : Fin m → X.F}
attribute [local instance] Variety.scalars

theorem chartGen {U : X.S.Opens} [Nonempty U] (i : Fin m)
    (h : Set.range (fun t : Γ(X.S,U) => X.S.germToFunctionField U t) =
      ↑(Algebra.adjoin k (Set.range fun j => s j / s i))) :
    letI := (Row.scalar X U).toAlgebra
    ∃ z : Fin m → Γ(X.S,U), (∀ j, intoField X U (z j) = s j / s i) ∧
      Algebra.adjoin k (Set.range z) = ⊤ := by
  letI := (Row.scalar X U).toAlgebra
  have hz (j) : ∃ a, intoField X U a = s j / s i :=
    (Set.ext_iff.mp h _).mpr (Algebra.subset_adjoin (Set.mem_range_self j))
  choose z hz using hz
  refine ⟨z,hz,top_unique fun a _ => ?_⟩
  have ha : intoField X U a ∈ (Algebra.adjoin k (Set.range z)).map (intoField X U) := by
    rw [AlgHom.map_adjoin,← Set.range_comp,show intoField X U ∘ z = _ from funext hz]
    exact (Set.ext_iff.mp h _).mp ⟨a,rfl⟩
  obtain ⟨b,hb,e⟩ := ha
  rwa [X.S.germToFunctionField_injective U e] at hb

theorem projectClosed (hn : IsNormal X.S) (he : Embedding D s) (P : Prime X)
    {i : Y.S ⟶ X.S} [IsClosedImmersion i] (hk : i ≫ X.toSpec = Y.toSpec)
    (a : Modification W Y) (hw : IsNormal W.S)
    (hη : (a.f ≫ i) (genericPoint W.S) = P.val)
    (B : Divisor W) (hb : RestrictsCartier (a.f ≫ i) D B) (ha : AbsAmple B)
    (I : IntersectionForm W n) (hd : I.value (fun _ => B) = d)
    (hd' : 0 < I.value (fun _ => B))
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (hx : x ∉ closure ({P.val} : Set X.S)) :
    ∃ G, LinEq G (d • D) ∧ P.divisor ≤ G ∧ x ∉ support G := by
  obtain ⟨j,hj⟩ := he.2.2.1 x
  obtain ⟨U,hU,hA,hgen,hr⟩ := he.2.2.2 j
  have hxU := (hgen x).mpr hj
  have hs := he.2.1 j
  by_cases hp : GeneratesAt D 1 (s j) P.val
  case neg =>
    refine missingChart (Comparison.cartierNat he.1 d) (pow_ne_zero _ hs.1) (power hs.2 d)
      (powerGenerates hj d) ?_
    rintro ⟨_,V,hV,h⟩
    apply hp
    refine ⟨hs.1,V,hV,fun Q hQ => ?_⟩
    have heq := h Q hQ
    simp only [ord,Scheme.ord_pow,Nat.cast_one,one_mul,Finsupp.smul_apply,nsmul_eq_mul,
      Int.cast_mul,Int.cast_natCast,← mul_add] at heq
    have hd0 : (d : ℝ) ≠ 0 := (hd'.trans_eq hd).ne'
    simpa [ord] using (mul_eq_zero.mp heq).resolve_left hd0
  have hP := (hgen P.val).mpr hp
  let f := a.f ≫ i
  have hk' : f ≫ X.toSpec = W.toSpec := by rw [Category.assoc,hk,a.projective.2]
  have hy : f (genericPoint W.S) ∈ U := by rwa [show f _ = _ from hη]
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint W.S,hy⟩⟩
  letI := (Row.scalar X U).toAlgebra
  let α := intoField X U
  let ρ := onModel hk' U
  obtain ⟨z,hz,hz'⟩ := chartGen (s := s) j hr
  have ho : 1 ∈ Set.range z := by
    refine ⟨j,X.S.germToFunctionField_injective U ?_⟩
    change α (z j) = α 1
    rw [map_one]
    exact (hz j).trans (div_self hs.1)
  obtain ⟨φ,hφ⟩ := rationalValue hA hxU hc
  have hu : ∃ b, φ b ≠ 0 ∧ ρ b = 0 := by
    let V : X.S.Opens := ⟨(closure ({P.val} : Set X.S))ᶜ,isClosed_closure.isOpen_compl⟩
    obtain ⟨b,hb,hx'⟩ := hA.exists_basicOpen_le (V := V) ⟨x,hx⟩ hxU
    refine ⟨b,(hφ b).mpr hx',by_contradiction fun hn => ?_⟩
    have hη' := hb ((onModel_nonzero hk' hy b).mp hn)
    rw [show f _ = _ from hη] at hη'
    exact hη' (subset_closure (Set.mem_singleton _))
  have hg : GeneratesAt D 1 (s j) (f (genericPoint W.S)) := by rwa [show f _ = _ from hη]
  obtain ⟨t,ht,ht'⟩ := restrictedCoordinates hn hb (s j) hg
  have hzX (l) : IsSection D ⊤ 1 (s j * α (z l)) := by
    rw [show α (z l) = _ from hz l,mul_div_cancel₀ _ hs.1]
    exact (he.2.1 l).2
  have hzW (l) : IsSection B ⊤ 1 (t * ρ (z l)) := by
    apply ht' (s l) _ (he.2.1 l).1 (he.2.1 l).2
    rw [← hz l]
    exact onModel_restrict hk' hy _
  have htB : IsSection B ⊤ 1 t := by
    obtain ⟨l,hl⟩ := ho
    simpa [hl] using hzW l
  obtain ⟨r,hx',hp',h⟩ := separate hn hw I φ ρ (fractions hk a hA) hu z hz' ho α D (s j)
    hs.1 hs.2 hzX B hb.2.1 ha t ht htB hzW d hd hd'
  refine withEquation hn (powerGenerates hj d) (powerGenerates hp d) hP r
    ((hφ r).mp hx') ?_ h
  rw [← hη]
  exact fun h => (onModel_nonzero hk' hy _).mpr h hp'

end BCHM.NR.Projection
end
