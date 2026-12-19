module

public import BCHM.Session2.LatticeDenominator
import Mathlib.RingTheory.Noetherian.Basic

/-! Relations among a finite family of rational vectors. On an affine open
the relations over the coordinate ring generate all the stalk relations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X : Variety k} {r n : ℕ} {U V : X.S.Opens}
    {x : X.S}

theorem tupleSection (hx : x ∈ V) (a : Fin n → X.F) (ha : ∀ i, Reg x (a i)) :
    ∃ (W : X.S.Opens) (_ : x ∈ W) (_ : W ≤ V) (hW : Nonempty W) (c : Fin n → Γ(X.S,W)),
      ∀ i, @Scheme.germToFunctionField X.S _ W hW (c i) = a i := by
  have hh (i) : ∃ (W : X.S.Opens) (_ : x ∈ W) (hW : Nonempty W) (s : Γ(X.S,W)),
      @Scheme.germToFunctionField X.S _ W hW s = a i := by
    obtain ⟨z,hz⟩ := ha i
    obtain ⟨W,hw,s,hs⟩ := X.S.presheaf.exists_germ_eq z
    have : Nonempty W := ⟨⟨x,hw⟩⟩
    rw [← hs,X.S.algebraMap_germ_eq_germToFunctionField hw] at hz
    exact ⟨W,hw,this,s,hz⟩
  choose W hw hne s hs using hh
  let T : X.S.Opens := V ⊓ ⨅ i, W i
  have ht : x ∈ T := ⟨hx,by rw [Opens.coe_iInf,Set.mem_iInter];exact hw⟩
  have hi (i) : T ≤ W i := inf_le_right.trans (iInf_le W i)
  have : Nonempty T := ⟨⟨x,ht⟩⟩
  refine ⟨T,ht,inf_le_left,this,fun i => X.S.presheaf.map (homOfLE (hi i)).op (s i),fun i => ?_⟩
  rw [← hs i]
  exact TopCat.Presheaf.germ_res_apply' _ _ _ _ _

theorem finiteRelations [Nonempty U] (hu : IsAffineOpen U) (b : Fin n → Fin r → X.F) :
    ∃ (l : ℕ) (t : Fin l → Fin n → Γ(X.S,U)),
      (∀ j, ∑ i, X.S.germToFunctionField U (t j i) • b i = 0) ∧
      ∀ y ∈ U, ∀ a : Fin n → X.F, (∀ i, Reg y (a i)) → (∑ i, a i • b i) = 0 →
        ∃ c : Fin l → X.F, (∀ j, Reg y (c j)) ∧
          ∀ i, (∑ j, c j * X.S.germToFunctionField U (t j i)) = a i := by
  have : IsNoetherianRing Γ(X.S,U) :=
    IsLocallyNoetherian.component_noetherian (⟨U,hu⟩ : X.S.affineOpens)
  let φ := (X.S.germToFunctionField U).hom
  let f (a : Fin n → Γ(X.S,U)) := ∑ i, φ (a i) • b i
  have ha (a c) : f (a+c) = f a + f c := by
    simp only [f,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
  have hm (t : Γ(X.S,U)) (a) : f (t • a) = φ t • f a := by
    simp only [f,Pi.smul_apply,smul_eq_mul,map_mul,Finset.smul_sum,smul_smul]
  let P : Submodule Γ(X.S,U) (Fin n → Γ(X.S,U)) := {
    carrier := {a | f a = 0}
    zero_mem' := by simp [f]
    add_mem' := fun {a c} h h' => by rw [Set.mem_ofPred_eq,ha,h,h',add_zero]
    smul_mem' := fun t a h => by rw [Set.mem_ofPred_eq,hm,h,smul_zero] }
  obtain ⟨l,t,ht⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian P)
  refine ⟨l,t,fun j => ?_,fun y hy a hreg hz => ?_⟩
  · change t j ∈ P
    rw [← ht]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨s,hs,hs'⟩ := clearTuple hu hy a hreg
  choose v hv using hs'
  change ∀ i, φ (v i) = φ s * a i at hv
  have hmem : v ∈ P := by
    change (∑ i, φ (v i) • b i) = 0
    simp only [hv,mul_smul,← Finset.smul_sum,hz,smul_zero]
  rw [← ht] at hmem
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun Γ(X.S,U)).mp hmem
  have hs0 : φ s ≠ 0 := by
    change X.S.germToFunctionField U s ≠ 0
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hy]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen s y hy).mp hs).ne_zero
  refine ⟨fun j => (φ s)⁻¹ * φ (d j),fun j =>
    (ringAt y).mul_mem (regInv hs) (regSection hy _),fun i => ?_⟩
  have hi := congrFun hd i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hi
  change (∑ j, (φ s)⁻¹ * φ (d j) * φ (t j i)) = a i
  simp only [mul_assoc,← Finset.mul_sum,← map_mul,← map_sum,hi,hv,inv_mul_cancel_left₀ hs0]

end BCHM.Comparison.Lattice
end
