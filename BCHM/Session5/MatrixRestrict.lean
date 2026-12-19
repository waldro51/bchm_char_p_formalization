module

public import BCHM.Session5.MatrixOpen
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.Stalk

/-! Specializing the rational entries of the matrix on a section. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open NV Session1
variable {k : Type u} [Field k] {X W B : Variety k} {p : X.S ⟶ W.S}
  {f : W.S ⟶ X.S} {g : W.S ⟶ B.S} {n d : ℕ}
attribute [local instance] Variety.scalars

private theorem sum_restrict {u : Fin d → W.F} {v : Fin d → X.F}
    (h : ∀ l, RestrictsFunction p (u l) (v l)) :
    RestrictsFunction p (∑ l, u l) (∑ l, v l) := by
  unfold RestrictsFunction at *
  choose a ha hb using h
  exact ⟨∑ l, a l,by rw [map_sum];exact Finset.sum_congr rfl fun l _ => ha l,
    by rw [map_sum];exact Finset.sum_congr rfl fun l _ => hb l⟩

theorem restrict_field {σ : X.F →ₐ[k] W.F} (hf : FieldMap f σ) (hp : p ≫ f = 𝟙 _)
    (t : X.F) : RestrictsFunction p (σ t) t := by
  let η := genericPoint X.S
  obtain ⟨U,hu,s,hs⟩ := X.S.presheaf.exists_germ_eq (x := η) t
  have hh : f (p η) ∈ U := by rw [← Scheme.Hom.comp_apply,hp];exact hu
  have : Nonempty U := ⟨⟨η,hu⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨p η,hh⟩⟩
  refine ⟨W.S.presheaf.germ (f ⁻¹ᵁ U) _ hh (f.app U s),?_,?_⟩
  · change algebraMap (W.S.presheaf.stalk (p η)) W.S.functionField
      (W.S.presheaf.germ (f ⁻¹ᵁ U) (p η) hh (f.app U s)) = σ t
    exact (W.S.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ U) (x := p η) hh _).trans
      ((fieldRestriction hf s).symm.trans (congrArg σ hs))
  refine (p.germ_stalkMap_apply _ η hh _).trans ?_
  have haux (i : X.S ⟶ X.S) (hi : i = 𝟙 _) (hm : i η ∈ U) :
      X.S.presheaf.germ (i ⁻¹ᵁ U) η hm (i.app U s) = t := by
    subst i
    exact hs
  exact haux _ hp hh

theorem restrict_coeff {b : Spec (.of k) ⟶ B.S} (he : p ≫ g = X.toSpec ≫ b) (c : Γ(B.S,⊤)) :
    RestrictsFunction p (W.S.germToFunctionField ⊤ (g.appTop c))
      (algebraMap k X.F ((Scheme.ΓSpecIso (.of k)).hom (b.appTop c))) := by
  let η := genericPoint X.S
  refine ⟨W.S.presheaf.germ ⊤ (p η) trivial (g.appTop c),?_,?_⟩
  · exact W.S.algebraMap_germ_eq_germToFunctionField _ _
  refine (p.germ_stalkMap_apply ⊤ η trivial _).trans ?_
  change X.S.germToFunctionField ⊤ ((p ≫ g).appTop c) =
    X.S.germToFunctionField ⊤ (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv
      ((Scheme.ΓSpecIso (.of k)).hom (b.appTop c))))
  rw [he,CategoryTheory.Iso.hom_inv_id_apply]
  rfl

theorem specialize_value {σ : X.F →ₐ[k] W.F} (hf : FieldMap f σ) (hp : p ≫ f = 𝟙 _)
    (h : f ≫ X.toSpec = g ≫ B.toSpec)
    {b : Spec (.of k) ⟶ B.S} (hb : b ≫ B.toSpec = 𝟙 _) (he : p ≫ g = X.toSpec ≫ b)
    {v : Fin d → X.F} {c : Fin n → Fin n → Fin d → Γ(B.S,⊤)} {N : Fin n → Fin n → X.F}
    (hn : IsNormal X.S) {D : Divisor X} (hv : ∀ l, IsSection D ⊤ 1 (v l))
    (hex : expansion v c b N) :
    SpecializesTo (fun i j => value g σ v (c i j)) p N D := by
  constructor
  · intro i j
    rw [← hex i j]
    apply sum_restrict
    intro l
    rw [Algebra.smul_def]
    exact restrict_mul (restrict_coeff he _) (restrict_field hf hp _)
  intro x i j hi
  have hpx : f (p x) = x := by rw [← Scheme.Hom.comp_apply,hp];rfl
  have hpg : g (p x) = b (genericPoint _) := by
    rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply]
    exact congrArg b (Subsingleton.elim _ _)
  obtain ⟨H,hH⟩ := nonvanish hn hv hb hex f g h (p x) hpg i j (by rw [hpx];exact hi)
  exact pivot_of_chart H f g hf c _ _ _ hH

end BCHM.NR.Matrices
end
