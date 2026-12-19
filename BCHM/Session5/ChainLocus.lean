module

public import BCHM.Session5.Member
public import BCHM.Session5.ChainRows

/-! Maximal incidence chains connect arbitrary generic points over the
constant field. This includes nonseparably generated quotients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {X U : Variety k} {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
attribute [local instance] Variety.scalars

theorem Chain.agrees {L : IntermediateField k X.F} (hl : ChainField G L)
    {x y : X.F →ₐ[k] Ω} (hc : Chain G x y) (t : X.F) (ht : t ∈ L) : x t = y t := by
  induction hc with
  | rel x y h =>
    obtain ⟨F, a, b, rfl, rfl, hab, _⟩ := h
    obtain ⟨s, hs⟩ := AlgHom.mem_fieldRange.mp ((hl t).mp ht F)
    change a (F.pt t) = b (F.pt t)
    rw [← hs]
    exact DFunLike.congr_fun hab s
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

variable [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω]

/-- Each coordinate lies in the purely inseparable closure of the
constant field, so its value is unchanged when the endpoint moves. -/
theorem rowInvariant (hΩ : Universal k Ω) {L : IntermediateField k X.F} (hl : ChainField G L)
    {x y : X.F →ₐ[k] Ω} (hm : Maximum G x y) {n : ℕ} (f : Fin n → X.F)
    (g : X.F) (c : Fin n → Ω) (hr : Row x y f g c)
    (σ : Ω ≃ₐ[k] Ω) (he : ∀ t ∈ L, σ (y t) = y t) (i : Fin n) : σ (c i) = c i := by
  have hfix (τ : Ω ≃ₐ[y.fieldRange] Ω) : τ (c i) = c i := by
    let ρ := τ.restrictScalars k
    have hy : act ρ y = y := by
      ext a
      exact τ.commutes ⟨y a, AlgHom.mem_fieldRange.mpr ⟨a,rfl⟩⟩
    have hh : (fun j => ρ (c j)) = c := by
      apply hr.2.2
      intro z hz
      obtain ⟨w,hw,rfl⟩ := (show z ∈ act ρ '' Locus x y by
        rwa [stableLocus hΩ G x y hm ρ hy])
      change ρ (w g) = ∑ j, ρ (c j) * ρ (w (f j))
      simp only [hr.2.1 w hw, map_sum, map_mul]
    exact congrFun hh i
  obtain ⟨q,hq⟩ := ExpChar.exists Ω
  have : ExpChar y.fieldRange q :=
    (algebraMap y.fieldRange Ω).expChar (algebraMap y.fieldRange Ω).injective q
  obtain ⟨m,a,ha⟩ := fixedPower y.fieldRange q (c i) hfix
  obtain ⟨t,ht⟩ := AlgHom.mem_fieldRange.mp a.property
  have ht' : c i ^ q ^ m = y t := ha.symm.trans ht.symm
  have hmem : t ∈ L := by
    rw [hl,← constants_spec G]
    by_contra h
    obtain ⟨F,b,hb,hi,hv⟩ := separatingMembers G hΩ y t h
    obtain ⟨b',ρ,hpair,hb',hρ⟩ := genericMemberGeometric hΩ x y hm F b hb hi
    apply hv
    apply pairConstants F b b' hpair
    change (b.comp F.pt) t = (b'.comp F.pt) t
    rw [hb,hb']
    change y t = ρ (y t)
    rw [← ht',map_pow,hρ _ (hr.1 i)]
  apply iterateFrobenius_inj Ω q m
  rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,ht',he t hmem]

theorem Maximum.fills (hΩ : Universal k Ω) {L : IntermediateField k X.F} (hl : ChainField G L)
    {x y : X.F →ₐ[k] Ω} (hm : Maximum G x y) (z : X.F →ₐ[k] Ω)
    (hz : ∀ t ∈ L, x t = z t) : z ∈ Locus x y := by
  have := functionFieldFinite X
  have := finiteFieldRange y
  obtain ⟨σ,hσ⟩ := extendEmbedding y.fieldRange (z.comp y.equivFieldRange.symm.toAlgHom)
  have e (t) : σ (y t) = z t := by
    have ht := hσ (y.equivFieldRange t)
    rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] at ht
    exact ht
  have he (t) (ht : t ∈ L) : σ (y t) = y t := by
    rw [e,← hz t ht,Chain.agrees hl hm.1 t ht]
  intro n v c hc h
  let Z := (fun u : X.F →ₐ[k] Ω => (u : X.F → Ω)) '' Locus x y
  refine rowsDetermine Z z ?_ v c ?_
  · intro m f g d hd hu
    have h₁ (u) (h : u ∈ Locus x y) : u g = ∑ j, d j * u (f j) := hd u ⟨u,h,rfl⟩
    have h₂ (b : Fin m → Ω) (h : ∀ u ∈ Locus x y, u g = ∑ j, b j * u (f j)) :
        b = d := hu b (by rintro _ ⟨u,h',rfl⟩; exact h u h')
    have hrow : Row x y f g d := ⟨uniqueRowAlgebraic x y f g d h₁ h₂,h₁,h₂⟩
    have hh := congrArg σ (h₁ y (fun _ _ _ _ h => h))
    simp only [map_sum,map_mul,e,rowInvariant hΩ hl hm f g d hrow σ he] at hh
    exact hh
  · rintro _ ⟨u,hu,rfl⟩
    exact hu n v c hc h

/-- Two maximal loci with bases in the same quotient fibre admit a
common generic endpoint after freshening one of the chains. -/
theorem chainsOverField (hΩ : Universal k Ω) (hπ : ProjectiveOver π)
    (h : NullFamily G) {L : IntermediateField k X.F} (hl : ChainField G L)
    (x z : X.F →ₐ[k] Ω) (hz : ∀ t ∈ L, x t = z t) : Chain G x z := by
  obtain ⟨y,hy,_⟩ := chooseMaximum G x (positiveEdge hΩ hπ G h x)
  obtain ⟨w,hw,_⟩ := chooseMaximum G z (positiveEdge hΩ hπ G h z)
  obtain ⟨σ,hσ,hs⟩ := freshPoint hΩ x y z
  have hu := (conjugateChain G x y hy.1 σ).1
  rw [hσ] at hu
  have hw' : w ∈ Locus z (act σ y) := hs (hy.fills hΩ hl w fun t ht =>
    (hz t ht).trans (Chain.agrees hl hw.1 t ht))
  have hu' := hw.fills hΩ hl (act σ y) fun t ht =>
    (hz t ht).symm.trans (Chain.agrees hl hu t ht)
  have he : Locus z w = Locus z (act σ y) := Set.Subset.antisymm
    (fun _ hp n f c hc h => hp n f c hc (hw' n f c hc h))
    (fun _ hp n f c hc h => hp n f c hc (hu' n f c hc h))
  obtain ⟨τ,he',hτ⟩ := conjugateOfLocus z w _ he
  have ht : act τ z = z := by
    ext a
    exact hτ _ (algebraicIn (AlgHom.mem_fieldRange.mpr ⟨a,rfl⟩ : z a ∈ z.fieldRange))
  have hv := (conjugateChain G z w hw.1 τ).1
  rw [ht,← he'] at hv
  exact .trans _ _ _ hu (.symm _ _ hv)

end BCHM.NR
end
