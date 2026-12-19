module

public import BCHM.Session4.EtMarked
public import BCHM.Session4.EtCrepant
public import BCHM.Session4.EtCanonical
public import BCHM.Session4.EtDltCriterion
import BCHM.Session2.Subboundary
import BCHM.Session2.ResolutionLocus
import BCHM.Session2.DilutionRegular

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4.EtaleChange

open BCHM.Graphs BCHM.NV.ScalarExtension BCHM.BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

theorem realCartierPull {f : Y.S ⟶ X.S} {τ : X.F →+* Y.F}
    (T : Divisor X →ₗ[ℝ] Divisor Y)
    (he : ∀ D, ExtendsEquation f τ D (T D)) {D : Divisor X} (hD : RCartier D) :
    RCartier (T D) := by
  obtain ⟨r,c,A,hA,hEq⟩ := hD
  refine ⟨r,c,T ∘ A,fun i => cartier (he _) (hA i),?_⟩
  rw [hEq,map_sum]
  simp only [map_smul,Function.comp_apply]

/-- Dlt pulls back under an étale map of varieties. The positive
Cartier perturbation on the pulled-back resolution excludes zero
discrepancies off the inverse image of the original crossing open. -/
theorem dltPull {p : ℕ} [CharP k p] (hp : p.Prime)
    (f : Y.S ⟶ X.S) [Etale f] (hf : f ≫ X.toSpec = Y.toSpec)
    (hy : IsNormal Y.S) {τ : X.F →+* Y.F} (hτ : InducedField f τ)
    (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ExtendsDivisor f T)
    (he : ∀ D, ExtendsEquation f τ D (T D)) {K B : Divisor X} (h : Dlt K B) :
    Dlt (T K) (T B) := by
  have hx := h.1.2.1.1
  obtain ⟨V,W,a,L,G,F,ε,hV,hw,hL,hPush,hPull,hSNC,hGle,hFc,hFe,hFsupport,hε,hSNC',hGle'⟩ :=
    markedModel hp h
  have hWreg : Graphs.Regular W := fun x => (hSNC x).1
  obtain ⟨Z,b,g,hge,hZreg,hg,hsquare⟩ := baseChangeModification a hWreg f hf
  letI : Etale g := hge
  have hz := Resolution.normal_of_regular (X := Z) hZreg
  obtain ⟨σ,hσ,U,hU,hEq⟩ := pullDivisors g hw hz
  have hUL := canonicalPull g hg hw hz (dimension g hg) hSNC hL hσ (hEq L)
  have hPush' := push hsquare.w.symm hT hU hPush
  have hPull' := pullback hsquare.w.symm hT hU hτ hσ hx hy hw hz h.1.2.1.2.2 hPull
  rw [map_add,map_add] at hPull'
  have hTK := Comparison.canonicalPush b hz hy hUL hPush'
  have hUG : SubPair (U L) (U G) := ⟨hz,hUL,Dilution.realCartierOnRegular hz hZreg _⟩
  have hUG' : SubPair (U L) (U G+ε • U F) := ⟨hz,hUL,Dilution.realCartierOnRegular hz hZreg _⟩
  have hCoeff (P : Prime Z) :
      U G P ≤ 1 ∧ (U G+ε • U F) P ≤ 1 := by
    let Q : Prime W := ⟨g P.val,(coheight g P.val).symm.trans P.property⟩
    refine ⟨by rw [hU.prime G P Q rfl]; exact hGle Q,?_⟩
    rw [← map_smul,← map_add,hU.prime (G+ε • F) P Q rfl]
    exact hGle' Q
  have hSubLC : SubLC (U L) (U G) :=
    (sncSubLC _ _ hUG (fun z => sncPull g hw hz U hU G z (hSNC _))).mpr
      (fun P => (hCoeff P).1)
  have hSubLC' : SubLC (U L) (U G+ε • U F) := by
    apply (sncSubLC _ _ hUG' ?_).mpr (fun P => (hCoeff P).2)
    intro z
    rw [← map_smul,← map_add]
    exact sncPull g hw hz U hU _ z (hSNC' _)
  have hSub : SubPair (T K) (T B) := ⟨hy,hTK,by
    rw [← map_add]
    exact realCartierPull T he h.1.2.1.2.2⟩
  have nonneg {Z₀ W₀ : Variety k} (q : Z₀.S ⟶ W₀.S) [Etale q]
      (A : Divisor W₀ →ₗ[ℝ] Divisor Z₀) (hA : ExtendsDivisor q A)
      (J : Divisor W₀) (hJ : 0 ≤ J) : 0 ≤ A J := by
    intro P
    let Q : Prime W₀ := ⟨q P.val,(coheight q P.val).symm.trans P.property⟩
    rw [Finsupp.zero_apply,hA.prime J P Q rfl]
    exact hJ Q
  refine dltFromCrepantPerturbation b hSub (nonneg f T hT B h.1.1) hSubLC hPush' hPull'
    (f ⁻¹ᵁ V) (fun y hyV => sncPull f hx hy T hT B y (hV _ hyV))
    (cartier (hEq F) hFc) (nonneg g U hU F hFe) ?_ hε hSubLC'
  intro z hzV
  rw [supportPull g U hU F,hFsupport]
  have hcomm : a.f (g z) = f (b.f z) :=
    congrArg (fun i : Z.S ⟶ X.S => i z) hsquare.w.symm
  change a.f (g z) ∉ V
  rwa [hcomm]

/-- The dlt, rationality, floor and ampleness inputs descend to the same
étale chart used to split the fibre. -/
theorem pullPair {p : ℕ} [CharP k p] (hp : p.Prime)
    (f : Y.S ⟶ X.S) [Etale f] [IsAffineHom f] (hf : f ≫ X.toSpec = Y.toSpec)
    (hy : IsNormal Y.S) {S S' : Variety k} {π : X.S ⟶ S.S} {π' : Y.S ⟶ S'.S}
    {j : S'.S ⟶ S.S} (hsq : f ≫ π = π' ≫ j)
    {K B : Divisor X} (h : Dlt K B) (hr : RationalDiv B) (hQ : QCartier (Floor B))
    (hAmp : Ample π (-(K+B))) :
    ∃ (L G : Divisor Y), Dlt L G ∧ RationalDiv G ∧ QCartier (Floor G) ∧
      FloorLocus G = f ⁻¹' FloorLocus B ∧ Ample π' (-(L+G)) := by
  have hx := h.1.2.1.1
  obtain ⟨τ,hτ,T,hT,he⟩ := pullDivisors f hx hy
  refine ⟨T K,T B,dltPull hp f hf hy hτ T hT he h,rationalPull f T hT hr,
    qCartierFloorPull f T hT he B hQ,floorLocusPull f T hT B,?_⟩
  simpa only [map_neg,map_add] using amplePull f hsq hx hy hτ T hT he hAmp

end BCHM.Session4.EtaleChange
end
