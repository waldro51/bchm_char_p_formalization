module

public import BCHM.Session5.MatrixComponent
public import BCHM.Session5.MatrixOpen
public import BCHM.Session5.MovPoint
import BCHM.Session1.JetLength
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite type parameters for the rank-one equations of a sequence. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open NV
variable {k : Type u} [Field k] {X W : Variety k} {n d : ℕ}
attribute [local instance] Variety.scalars

theorem basis (hn : IsNormal X.S) (D : Divisor X)
    (hd : Module.Finite k (Submodule.span k {z : X.F | IsSection D ⊤ 1 z}))
    (N : ℕ → Fin n → Fin n → X.F) (h : ∀ m, RankOneMatrix D (N m)) :
    ∃ (d : ℕ) (v : Fin d → X.F) (S : Subalgebra k (ℕ → k))
      (_ : Algebra.FiniteType k S) (r : Fin n → Fin n → Fin d → S),
        (∀ l, IsSection D ⊤ 1 (v l)) ∧ ∀ m i j, ∑ l, (r i j l).val m • v l = N m i j := by
  let V := Submodule.span k {z : X.F | IsSection D ⊤ 1 z}
  let d := Module.finrank k V
  let b := Module.finBasis k V
  let u (m i j) : V := ⟨N m i j,Submodule.subset_span ((h m).2.1 i j)⟩
  let e (x : Fin n × Fin n × Fin d) (m : ℕ) := b.repr (u m x.1 x.2.1) x.2.2
  let S := Algebra.adjoin k (Set.range e)
  have hf : Algebra.FiniteType k S := Algebra.FiniteType.adjoin_of_finite (Set.finite_range e)
  let r (i j l) : S := ⟨e (i,j,l),Algebra.subset_adjoin (Set.mem_range_self _)⟩
  refine ⟨d,fun l => (b l).val,S,hf,r,fun l =>
    Session1.section_span_mem hn D _ (b l).property,fun m i j => ?_⟩
  have hq := congrArg Subtype.val (b.sum_repr (u m i j))
  rw [Submodule.coe_sum] at hq
  exact hq

variable {R : Type u} [CommRing R] [Algebra k R] [IsDomain R] [Algebra.FiniteType k R]

private theorem evaluation (ρ : R →ₐ[k] k) :
    ∃ b : Spec (.of k) ⟶ (coefficientSpace k R).S, b ≫ (coefficientSpace k R).toSpec = 𝟙 _ ∧
      ∀ x : R, (Scheme.ΓSpecIso (.of k)).hom
        (b.appTop ((Scheme.ΓSpecIso (.of R)).inv x)) = ρ x := by
  let r := CommRingCat.ofHom ρ.toRingHom
  refine ⟨Spec.map r,?_,fun x => ?_⟩
  · change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = _
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ρ.commutes))
  · have hj : (Scheme.ΓSpecIso (.of k)).inv (ρ x) =
        (Spec.map r).appTop ((Scheme.ΓSpecIso (.of R)).inv x) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality r)) x
    change (Scheme.ΓSpecIso (.of k)).hom ((Spec.map r).appTop
      ((Scheme.ΓSpecIso (.of R)).inv x)) = _
    rw [← hj,← CommRingCat.comp_apply,Iso.inv_hom_id]
    rfl

private theorem pullCoefficients (g : W.S ⟶ (coefficientSpace k R).S)
    (hg : g ≫ (coefficientSpace k R).toSpec = W.toSpec) :
    ∃ φ : R →ₐ[k] W.F, ∀ x : R, φ x =
      W.S.germToFunctionField ⊤ (g.appTop ((Scheme.ΓSpecIso (.of R)).inv x)) := by
  let l : R →+* W.F :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop ≫ W.S.germToFunctionField ⊤).hom
  refine ⟨{toRingHom := l, commutes' := fun y => ?_},fun _ => rfl⟩
  let a := CommRingCat.ofHom (algebraMap k R)
  have e : (Scheme.ΓSpecIso (.of R)).inv (algebraMap k R y) =
      (Spec.map a).appTop ((Scheme.ΓSpecIso (.of k)).inv y) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality a)) y
  change W.S.germToFunctionField ⊤ (g.appTop ((Scheme.ΓSpecIso (.of R)).inv
    (algebraMap k R y))) = W.S.germToFunctionField ⊤
      (W.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv y))
  rw [e,← hg]
  rfl

set_option maxHeartbeats 1200000 in
theorem parameters {D : Divisor X} (N : ℕ → Fin n → Fin n → X.F) (h : ∀ m, RankOneMatrix D (N m))
    (v : Fin d → X.F) (S : Subalgebra k (ℕ → k)) [Algebra.FiniteType k S]
    (r : Fin n → Fin n → Fin d → S) (hr : ∀ m i j, ∑ l, (r i j l).val m • v l = N m i j) :
    ∃ (i j : ℕ) (B : Variety k) (a b : Spec (.of k) ⟶ B.S)
      (c : Fin n → Fin n → Fin d → Γ(B.S,⊤)),
      i < j ∧ a ≫ B.toSpec = 𝟙 _ ∧ b ≫ B.toSpec = 𝟙 _ ∧
      expansion v c a (N i) ∧ expansion v c b (N j) ∧
      ∀ {W : Variety k} (g : W.S ⟶ B.S), g ≫ B.toSpec = W.toSpec →
      ∀ (σ : X.F →ₐ[k] W.F) u w x y,
        value g σ v (c u w) * value g σ v (c x y) =
        value g σ v (c u y) * value g σ v (c x w) := by
  obtain ⟨I,hI,i,j,a,b,hij,hc⟩ := component S
  let R := S ⧸ I
  let π := Ideal.Quotient.mkₐ k I
  let B := coefficientSpace k R
  let c (u w l) : Γ(B.S,⊤) := (Scheme.ΓSpecIso (.of R)).inv (π (r u w l))
  obtain ⟨s,hs,hs'⟩ := evaluation a
  obtain ⟨t,ht,ht'⟩ := evaluation b
  refine ⟨i,j,B,s,t,c,hij,hs,ht,?_,?_,?_⟩
  · intro u w
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (hr i u w)
    exact congrArg (fun z : k => z • v l) ((hs' _).trans (hc _).1)
  · intro u w
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (hr j u w)
    exact congrArg (fun z : k => z • v l) ((ht' _).trans (hc _).2)
  intro W g hg σ u w x y
  obtain ⟨φ,hφ⟩ := pullCoefficients g hg
  have m := minors v r (fun m u w x y => by
    simp only [hr]
    exact (h m).2.2.1 _ _ _ _) (φ.comp π) σ u w x y
  simp only [AlgHom.comp_apply,hφ] at m
  exact m

end BCHM.NR.Matrices
end
