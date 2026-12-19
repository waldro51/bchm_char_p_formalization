module

public import BCHM.Session5.PencilChart
public import BCHM.Session5.ProjectionSystem
public import BCHM.Session5.ProjectionPencil

/-! Bound the degree of the pencil restricted to any test curve on which
the parameter is defined at the generic point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded Bounded.GrowthBound NV NV.Increment
variable {k : Type u} [Field k] {W T C : Variety k} {U : W.S.Opens} {n m : ℕ}
  {H : Divisor W} {D J : Divisor T} {B : Divisor C} {c : C.S ⟶ W.S}
attribute [local instance] Variety.scalars

theorem shifted (hw : IsNormal W.S) (hc : IsNormal C.S)
    {s : Fin m → W.F} (he : Embedding H s) (j : Fin m) [Nonempty U]
    (hk : c ≫ W.toSpec = C.toSpec) (hb : RestrictsCartier c H B)
    [Nonempty (c ⁻¹ᵁ U)] (hx : c (genericPoint C.S) ∈ U)
    (hg : GeneratesAt H 1 (s j) (c (genericPoint C.S))) :
    letI := (Row.scalar W U).toAlgebra
    ∀ (z : Fin m → Γ(W.S,U)), (∀ i, intoField W U (z i) = s i / s j) →
    ∀ φ : Γ(W.S,U) →ₐ[k] k, ∃ t : C.F, t ≠ 0 ∧ t ∈ complete B 1 ∧
      ∀ i, t * onModel hk U (z i - algebraMap k _ (φ (z i))) ∈ complete B 1 := by
  letI := (Row.scalar W U).toAlgebra
  intro z hz φ
  let β := onModel hk U
  obtain ⟨t,ht,ht'⟩ := restrictedCoordinates hw hb (s j) hg
  have htB (i) : IsSection B ⊤ 1 (t * β (z i)) := by
    apply ht' (s i) _ (he.2.1 i).1 (he.2.1 i).2
    rw [← hz i]
    exact onModel_restrict hk hx _
  have hzj : z j = 1 := by
    apply W.S.germToFunctionField_injective U
    change intoField W U (z j) = intoField W U 1
    rw [hz,div_self hg.1,map_one]
  refine ⟨t,ht,?_,fun i => ?_⟩
  · change IsSection B ⊤ 1 t
    simpa [hzj] using htB j
  apply linearSection hc (β ∘ z) t htB
  rw [map_sub,AlgHom.commutes]
  have ho : (1 : C.F) ∈ Set.range (β ∘ z) := ⟨j,by simp [hzj]⟩
  have h := Submodule.smul_mem (Submodule.span k (Set.range (β ∘ z))) (φ (z i))
    (Submodule.subset_span ho)
  rw [Algebra.smul_def,mul_one] at h
  exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i)) h

theorem onCurve [IsAlgClosed k] (hw : IsNormal W.S) (ht : IsNormal T.S) (hc : IsNormal C.S)
    (hf : ∀ A : Divisor T, Module.Finite k (Submodule.span k (complete A 1)))
    (I : IntersectionForm T (n+1)) (a : Modification T W) (hh : VeryAmple H)
    (hd : RestrictsCartier a.f H D) (hj : RCartier J)
    (h₀ : Normalized I D) (h₁ : ∀ᶠ M : ℕ in atTop, Normalized I (M • D + J))
    (hk : c ≫ W.toSpec = C.toSpec) (hb : RestrictsCartier c H B)
    (y : W.F) (hy : Transcendental k (a.pull y)) (h1 : (1 : T.F) ∈ complete J 1)
    (hy' : a.pull y ∈ complete J 1) (r : C.F) (hr : RestrictsFunction c y r) :
    ∃ d : ℕ, (d : ℝ) ≤ q I J D ∧
      ∃ z : C.F, z ≠ 0 ∧ IsSection (d • B) ⊤ 1 z ∧ IsSection (d • B) ⊤ 1 (z*r) := by
  obtain ⟨h,m,s,hs⟩ := hh
  have he : Embedding H s := ⟨h,hs⟩
  obtain ⟨j,hj'⟩ := he.2.2.1 (c (genericPoint C.S))
  obtain ⟨V,hV,hA,hgen,hrange⟩ := he.2.2.2 j
  have hx := (hgen _).mpr hj'
  have : Nonempty (c ⁻¹ᵁ V) := ⟨⟨genericPoint C.S,hx⟩⟩
  letI := (Row.scalar W V).toAlgebra
  obtain ⟨z,hz,hz'⟩ := chartGen (s := s) j hrange
  obtain ⟨φ,b,d,heq,hd',hv,hp⟩ := pencilChart a hk hA hx hr
  let u : Fin m → Γ(W.S,V) := fun i => z i - algebraMap k _ (φ (z i))
  have hu : Algebra.adjoin k (Set.range u) = ⊤ := by
    apply top_unique
    nth_rw 1 [← hz']
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact sub_add_cancel (z i) (algebraMap k _ (φ (z i))) ▸
      (Algebra.adjoin k (Set.range u)).add_mem (Algebra.subset_adjoin (Set.mem_range_self i))
        ((Algebra.adjoin k (Set.range u)).algebraMap_mem (φ (z i)))
  have ha : a.f (genericPoint T.S) = genericPoint W.S := by
    let e : W.F →ₐ[k] T.F :=
      { toRingHom := a.pull.toRingHom, commutes' := fieldCompatibility a.projective.2 a.generic }
    exact FieldMap.generic (a := e) a.generic
  have hx' : a.f (genericPoint T.S) ∈ V := ha.symm ▸
    (genericPoint_specializes _).mem_open V.isOpen hx
  have : Nonempty (a.f ⁻¹ᵁ V) := ⟨⟨genericPoint T.S,hx'⟩⟩
  obtain ⟨t,ht₀,ht₁,ht₂⟩ := shifted hw hc he j hk hb hx hj' z hz φ
  obtain ⟨v,hv₀,hv₁,hv₂⟩ := shifted hw ht he j a.projective.2 hd hx'
    ((hgen _).mp hx') z hz φ
  apply pencil ht hc hf I (Session1.realCartier hd.2.1) hj h₀ h₁ (pullChart a V)
    (onModel hk V) φ (pullFractions a hA) hv u hu (fun i => by simp [u]) v hv₀ hv₁ _
    t ht₀ ht₁ ht₂ (a.pull y) hy h1 hy' b d heq hd' r hp
  intro i
  have hh : pullChart a V (u i) = onModel a.projective.2 V (u i) :=
    fieldRestriction (f := a.f) (e := a.pull.toRingHom) a.generic _
  rw [hh]
  exact hv₂ i

end BCHM.NR.Projection
end
