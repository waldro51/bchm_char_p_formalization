module

public import BCHM.NefReductionSteps
public import BCHM.Session5.Conjugate
import BCHM.Session5.RelativeConstants
import BCHM.Session5.TensorDomain
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
public import BCHM.Session5.Constants
public import BCHM.Session5.MovProper

/-! Generic members with geometrically integral generic fibre. The
linear independence here is over the algebraic closure of the parameter
field, so that extending the parameter field does not collapse the pair. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Cardinal
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {X U : Variety k} {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
attribute [local instance] Variety.scalars

theorem conjugateOfLocus [IsAlgClosed Ω] (x y z : X.F →ₐ[k] Ω)
    (he : Locus x y = Locus x z) : ∃ σ : Ω ≃ₐ[k] Ω,
      z = act σ y ∧ ∀ c : Ω, IsAlgebraic x.fieldRange c → σ c = c := by
  have := functionFieldFinite X
  let K := (algebraicClosure x.fieldRange Ω).restrictScalars k
  have aux (u v : X.F →ₐ[k] Ω) (h : Locus x u = Locus x v) : Relations K u v := by
    have hv : v ∈ Locus x u := by rw [h]; exact fun _ _ _ _ h => h
    intro n w c hc
    simp only [Algebra.smul_def] at hc ⊢
    exact hv n w (fun i => c i) (fun i => mem_algebraicClosure_iff.mp (c i).property) hc
  obtain ⟨σ,hσ,h⟩ := Relations.conjugate K (aux y z he) (aux z y he.symm)
  exact ⟨σ,AlgHom.ext fun t => (h t).symm,fun c hc =>
    hσ c (mem_algebraicClosure_iff.mpr hc)⟩

private theorem genericMemberOfFresh [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω] (hΩ : Universal k Ω)
    (x y : X.F →ₐ[k] Ω) (hm : Maximum G x y) (F : Incidence G)
    (a : F.T.F →ₐ[k] Ω) (ha : a.comp F.pt = y) (hi : ∀ (b : F.T.F →ₐ[k] Ω) (D : IntermediateField k Ω),
      a.fieldRange ≤ D → PreservesRelations F.param a b D →
      a.comp F.param = b.comp F.param → GenericPair F a b) :
    ∃ (b : F.T.F →ₐ[k] Ω) (σ : Ω ≃ₐ[k] Ω), GenericPair F a b ∧
      b.comp F.pt = act σ y ∧ ∀ c : Ω, IsAlgebraic x.fieldRange c → σ c = c := by
  have := functionFieldFinite X
  have := functionFieldFinite F.T
  have := functionFieldFinite F.B
  obtain ⟨b,D,hx,hd,hp,h⟩ := freshMember (universalTrdeg hΩ) F.param a x
  have hpair : GenericPair F a b := hi b D hd h hp
  let z := b.comp F.pt
  have hz : Chain G x z :=
    .trans _ _ _ hm.1 (.rel _ _ ⟨F,a,b,ha,rfl,hpair⟩)
  have hy : y ∈ Locus x z := by
    intro n t c hc he
    rw [← ha]
    exact h n (F.pt ∘ t) (a ∘ F.pt ∘ t) (fun _ _ h => h)
      c (fun i => algebraicOfLe hx (hc i)) he
  have hh : Locus x y ⊆ Locus x z := fun _ hw n t c hc he =>
    hw n t c hc (hy n t c hc he)
  obtain ⟨σ,hb,hσ⟩ := conjugateOfLocus x y z ((locusDimension hΩ _ _ _ _ hh).2 (hm.2 _ hz))
  exact ⟨b,σ,hpair,hb,hσ⟩

/-- The geometric version of the second-member assertion. -/
theorem genericMemberGeometric [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω] (hΩ : Universal k Ω)
    (x y : X.F →ₐ[k] Ω) (hm : Maximum G x y) (F : Incidence G)
    (a : F.T.F →ₐ[k] Ω) (ha : a.comp F.pt = y) (hi : GeometricIndependence F.param a) :
    ∃ (b : F.T.F →ₐ[k] Ω) (σ : Ω ≃ₐ[k] Ω), GenericPair F a b ∧
      b.comp F.pt = act σ y ∧ ∀ c : Ω, IsAlgebraic x.fieldRange c → σ c = c := by
  exact genericMemberOfFresh hΩ x y hm F a ha
    (fun _ _ hd h hp => ⟨hp,h.independent hd hi⟩)

/-- Having just one independent pair on this incidence is both necessary
and sufficient. The first lift can then be arranged over any maximal endpoint,
and the second one can be taken in the required orbit. -/
theorem genericMemberCriterion [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω] (hΩ : Universal k Ω)
    (x y : X.F →ₐ[k] Ω) (hm : Maximum G x y) (F : Incidence G) :
    (∃ (a b : F.T.F →ₐ[k] Ω) (σ : Ω ≃ₐ[k] Ω), GenericPair F a b ∧
      a.comp F.pt = y ∧ b.comp F.pt = act σ y ∧
      ∀ c : Ω, IsAlgebraic x.fieldRange c → σ c = c) ↔
    ∃ a b : F.T.F →ₐ[k] Ω, GenericPair F a b := by
  constructor
  · rintro ⟨a,b,_,h,_⟩
    exact ⟨a,b,h⟩
  rintro ⟨a₀,b₀,hp,hi⟩
  have := functionFieldFinite X
  let v := a₀.comp F.pt
  have := finiteFieldRange v
  obtain ⟨τ,hτ⟩ := extendEmbedding v.fieldRange (y.comp v.equivFieldRange.symm.toAlgHom)
  let a := τ.toAlgHom.comp a₀
  let b' := τ.toAlgHom.comp b₀
  have ha : a.comp F.pt = y := by
    ext t
    have h := hτ (v.equivFieldRange t)
    rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] at h
    exact h
  have hp' : a.comp F.param = b'.comp F.param :=
    congrArg (τ.toAlgHom.comp ·) hp
  have hi' (b : F.T.F →ₐ[k] Ω) (D : IntermediateField k Ω) (hd : a.fieldRange ≤ D)
      (h : PreservesRelations F.param a b D) (hb : a.comp F.param = b.comp F.param) :
      GenericPair F a b := by
    refine ⟨hb,?_⟩
    intro n t ht c he
    apply hi n t ht c
    apply τ.injective
    rw [map_sum,map_zero]
    simp_rw [map_mul]
    exact h n t (b' ∘ t) (relationOverConstants F.param F.geom a b' hp' n t)
      (a ∘ c) (fun i => algebraicIn (hd (AlgHom.mem_fieldRange.mpr ⟨c i,rfl⟩))) he
  obtain ⟨b,σ,hs,hb,hσ⟩ := genericMemberOfFresh hΩ x y hm F a ha hi'
  exact ⟨a,b,σ,hs,ha,hb,hσ⟩

/-- The precise condition for the second-member assertion is that the
tensor square of the incidence field over the parameter field be a domain. -/
theorem genericMemberIffDomain [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω]
    (hΩ : Universal k Ω) (x y : X.F →ₐ[k] Ω) (hm : Maximum G x y) (F : Incidence G) :
    (∃ (a b : F.T.F →ₐ[k] Ω) (σ : Ω ≃ₐ[k] Ω), GenericPair F a b ∧
      a.comp F.pt = y ∧ b.comp F.pt = act σ y ∧
      ∀ c : Ω, IsAlgebraic x.fieldRange c → σ c = c) ↔
    IsDomain (TensorProduct F.param.fieldRange F.T.F F.T.F) := by
  rw [genericMemberCriterion hΩ x y hm F]
  constructor
  · rintro ⟨a,b,hp,hi⟩
    exact tensorDomainOfCopies F.param a b hp hi
  · have := functionFieldFinite F.T
    exact copiesOfTensorDomain (universalTrdeg hΩ) F.param

-- @supports nr:maximalLocus
-- @proof nr:genericMember | 11218 | research
/-- If the incidence field has integral tensor square over the parameter
field, a lift of a maximal endpoint admits an independent companion whose
image is conjugate over the algebraic closure of the starting field. -/
theorem genericMember [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω]
    (hΩ : Universal k Ω) (G : ℕ → Polarized π) (x y : X.F →ₐ[k] Ω)
    (hm : Maximum G x y) (F : Incidence G)
    (hdom : IsDomain (TensorProduct F.param.fieldRange F.T.F F.T.F)) :
    ∃ (a b : F.T.F →ₐ[k] Ω) (σ : Ω ≃ₐ[k] Ω), GenericPair F a b ∧
      a.comp F.pt = y ∧ b.comp F.pt = act σ y ∧
      ∀ c : Ω, IsAlgebraic x.fieldRange c → σ c = c :=
  (genericMemberIffDomain hΩ x y hm F).mpr hdom

/-- The four indicated functions become dependent in any two copies
with a common parameter point. Thus even a single independent pair is
impossible when these functions are independent over the parameter field. -/
theorem noGenericPairOfPowers (F : Incidence G) {p : ℕ} [ExpChar Ω p]
    (r s w : F.B.F) (t u v : F.T.F)
    (hu : u ^ p = F.param r * t ^ p + F.param s)
    (hv : v ^ p = F.param r * (t ^ p) ^ 2 + F.param w)
    (hi : ∀ c : Fin 4 → F.B.F,
      ∑ i, F.param (c i) * ![1,t,u,v-t*u] i = 0 → ∀ i, c i = 0) :
    ¬ ∃ a b : F.T.F →ₐ[k] Ω, GenericPair F a b := by
  rintro ⟨a,b,h,indep⟩
  have he (z) : a (F.param z) = b (F.param z) := DFunLike.congr_fun h z
  have hrel : b v - a v = (b t + a t) * (b u - a u) := by
    apply (frobenius Ω p).injective
    rw [map_sub,map_mul,map_add,map_sub]
    simp only [frobenius_def,← map_pow,hu,hv,map_add,map_mul,he]
    simp only [map_pow]
    ring
  have hzero := indep 4 ![1,t,u,v-t*u] hi ![t*u-v,u,-t,1] (by
    rw [Fin.sum_univ_four]
    change a (t*u-v) * b 1 + a u * b t + a (-t) * b u + a 1 * b (v-t*u) = 0
    rw [map_sub,map_mul,map_one,map_neg,map_one,map_sub,map_mul,
      sub_eq_iff_eq_add.mp hrel]
    ring) 3
  exact one_ne_zero (show (1 : F.T.F) = 0 from hzero)

theorem maximalRows [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω]
    (hΩ : Universal k Ω) (hs : SeparatingMembers G Ω)
    (L : IntermediateField k X.F) (hl : ChainField G L)
    (x y : X.F →ₐ[k] Ω) (hm : Maximum G x y)
    {n : ℕ} (f : Fin n → X.F) (g : X.F) (c : Fin n → Ω) (hr : Row x y f g c) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, ∃ t ∈ L, c i ^ m = y t := by
  obtain ⟨m,t,hm',ht⟩ := rowDescent x y (stableLocus hΩ G x y hm) f g c hr
  refine ⟨m,hm',fun i => ⟨t i,?_,ht i⟩⟩
  rw [hl,← constants_spec G]
  by_contra h
  obtain ⟨F,a,ha,hi,hv⟩ := hs y (t i) h
  obtain ⟨b,σ,hpair,hb,hσ⟩ := genericMemberGeometric hΩ x y hm F a ha hi
  apply hv
  apply pairConstants F a b hpair
  change (a.comp F.pt) (t i) = (b.comp F.pt) (t i)
  rw [ha,hb]
  change y (t i) = σ (y (t i))
  rw [← ht,map_pow,hσ _ (hr.1 i)]

end BCHM.NR
end
