module

public import BCHM.Session3.ValBadPrime
public import BCHM.Session3.GenericTypes
public import BCHM.Session3.GMainCoordinate
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # A marked coordinate open over an arbitrary bad prime

Use a valuation ring dominating the localization at the prime itself.
Its centre on a proper graph maps back to the chosen point, with no need
to specialize on the total space. This also records which coordinate
denominators still have nonzero residue at that point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T U : Variety k} {Ω : Type u} [Field Ω]

private theorem dominates {L : Type u} [Field L] (C : Subring L) (P : Ideal C) [P.IsPrime] :
    ∃ V : ValuationSubring L, C ≤ V.toSubring ∧
      ∀ x : C, x.val ∈ V.nonunits ↔ x ∈ P := by
  let R := LocalSubring.ofPrime C P
  obtain ⟨V,hV⟩ := R.exists_le_valuationSubring
  let i : R.toSubring →+* V := Subring.inclusion hV.1
  have : IsLocalHom i := hV.2
  refine ⟨V,(LocalSubring.le_ofPrime _ _).trans hV.1,fun x => ?_⟩
  let y := algebraMap C R.toSubring x
  change ((i y : V) : L) ∈ V.nonunits ↔ x ∈ P
  refine (V.coe_mem_nonunits_iff (a := i y)).trans ?_
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff R.toSubring P x,
    IsLocalRing.mem_maximalIdeal,IsLocalRing.mem_maximalIdeal]
  exact not_congr (isUnit_map_iff i y)

variable {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
  {A : Subring T.F} {χ : T.F → Ω}

private theorem base_member (Z : Chart T) (t : Γ(Z.W.S,⊤)) :
    Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ t)) ∈ Z.C := by
  refine .inr fun P _ => ?_
  rw [Z.ι.apply_symm_apply,Z.a.pull.symm_apply_apply]
  by_cases ht : t = 0
  · simp [ht,ord]
  exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ ht

theorem coordinate_centre (G : CoordinateGraph Z.a Z.D F) (h : Bad A Z.C χ) :
    ∃ (V : ValuationSubring G.Z.F) (z : G.Z.S),
      (∀ t : G.Z.S.presheaf.stalk z,
        germ G.Z z t ∈ V ∧ (germ G.Z z t ∈ V.nonunits ↔ ¬IsUnit t)) ∧
      (∀ f ∈ Z.C, G.fieldMap f ∈ V) ∧
      (∀ f ∈ Z.C, G.fieldMap f ∈ V.nonunits ↔ χ f = 0) := by
  have := Z.affine
  obtain ⟨C,he⟩ := h.ring
  have hχ : Bad A C χ := he.symm ▸ h
  let ψ : C →+* Ω := {
    toFun := fun t => χ t
    map_zero' := h.zero
    map_one' := h.one
    map_mul' := fun t u => hχ.mul _ t.property _ u.property
    map_add' := fun t u => hχ.add _ t.property _ u.property }
  let R := C.map G.fieldMap.toRingHom
  let i : C ≃+* R := G.fieldMap.subringMap
  let j := ψ.comp i.symm.toRingHom
  have : (RingHom.ker j).IsPrime := RingHom.ker_isPrime j
  obtain ⟨V,hR,hV⟩ := dominates R (RingHom.ker j)
  have hcod (f) (hf : f ∈ Z.C) : G.fieldMap f ∈ V :=
    hR (i ⟨f,he.symm.subset hf⟩).property
  obtain ⟨z,hz⟩ := CoordinateGraph.centre G.b V (fun t => by
    have h' := hcod _ (base_member Z t)
    change G.b.pull (Z.a.pull.symm (Z.ι (Z.ι.symm
      (Z.a.pull (algebraMap Γ(Z.W.S,⊤) Z.W.S.functionField t))))) ∈ V at h'
    simpa using h')
  refine ⟨V,z,hz,hcod,fun f hf => ?_⟩
  let t : C := ⟨f,he.symm.subset hf⟩
  refine (hV (i t)).trans ?_
  change ψ (i.symm (i t)) = 0 ↔ χ f = 0
  rw [i.symm_apply_apply]
  rfl

/-- The regular coordinates have exactly the given kernel at the selected
point. In particular they determine the original prime on the base. -/
private theorem image_of_values (hx : Mark Z.base χ Z.x) (z : G.Z.S)
    (h : ∀ f ∈ Z.C, ∀ t : G.Z.S.presheaf.stalk z,
      germ G.Z z t = G.fieldMap f → (¬ IsUnit t ↔ χ f = 0)) :
    G.b.f z = Z.x := by
  have := Z.affine
  have hm (t : Γ(Z.W.S,⊤)) : G.b.f z ∉ Z.W.S.basicOpen t ↔ Z.x ∉ Z.W.S.basicOpen t := by
    let u := Z.W.S.presheaf.germ ⊤ (G.b.f z) trivial t
    rw [← hx.basic t,Z.W.S.mem_basicOpen _ _ (Opens.mem_top _)]
    have he := h _ (base_member Z t) (G.b.f.stalkMap z u) (by
      rw [CoordinateGraph.fieldMap,RingEquiv.trans_apply,RingEquiv.trans_apply,
        Z.ι.apply_symm_apply,Z.a.pull.symm_apply_apply]
      exact (G.b.pull_stalk z u).trans (congrArg G.b.pull
        (Z.W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) t)))
    exact (not_congr (isUnit_map_iff (G.b.f.stalkMap z).hom u)).symm.trans he
  let O := isAffineOpen_top Z.W.S
  have he : O.primeIdealOf ⟨G.b.f z,trivial⟩ = O.primeIdealOf ⟨Z.x,trivial⟩ := by
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro t
    apply not_iff_not.mp
    rw [← O.mem_basicOpen_iff_notMem_primeIdealOf,← O.mem_basicOpen_iff_notMem_primeIdealOf]
    exact not_iff_not.mp (hm t)
  exact (O.fromSpec_primeIdealOf ⟨G.b.f z,trivial⟩).symm.trans
    ((congrArg O.fromSpec he).trans (O.fromSpec_primeIdealOf ⟨Z.x,trivial⟩))

structure MarkedOpen (Z : Chart T) {F : Finset Z.Y.F} (G : CoordinateGraph Z.a Z.D F)
    (χ : T.F → Ω) where
  z : G.Z.S
  image : G.b.f z = Z.x
  V : G.Z.S.Opens
  affine : IsAffineOpen V
  mem : z ∈ V
  noPole : ∀ P : Prime G.Z, P.val ∈ V → G.H P = 0
  regular : ∀ f : T.F, Z.ι f ∈ G.G → IsSection 0 V 1 (G.fieldMap f)
  values : ∀ f ∈ Z.C, ∀ t : G.Z.S.presheaf.stalk z,
    germ G.Z z t = G.fieldMap f → (¬IsUnit t ↔ χ f = 0)
  coordinate : ∀ s : Γ(G.Z.S,V), z ∈ G.Z.S.basicOpen s →
    ∃ a ∈ Z.C, χ a ≠ 0 ∧ a ≠ 0 ∧ G.Matches (G.Z.S.basicOpen s) a ∧
      ∃ b : G.Z.S.presheaf.stalk z, IsUnit b ∧ germ G.Z z b = G.fieldMap a
  obstruct : ∀ s : Γ(G.Z.S,V), z ∈ G.Z.S.basicOpen s →
    ¬FiniteType T {f | ∀ P : Prime G.Z, P.val ∈ G.Z.S.basicOpen s →
      Order.coheight (G.b.f P.val) = 1 → 0 ≤ ord P (G.fieldMap f)}

theorem marked_open (G : CoordinateGraph Z.a Z.D F)
    (h : Bad A Z.C χ) (hx : Mark Z.base χ Z.x) :
    Nonempty (MarkedOpen Z G χ) := by
  obtain ⟨V,z,hz,hv,hχ⟩ := coordinate_centre G h
  have hval (f) (hf : f ∈ Z.C) (t : G.Z.S.presheaf.stalk z)
      (ht : germ G.Z z t = G.fieldMap f) : ¬IsUnit t ↔ χ f = 0 := by
    rw [← (hz t).2,ht,hχ f hf]
  obtain ⟨U,hu,hH⟩ := CoordinateGraph.coordinate_open G hz hv
  obtain ⟨u,O,hc,hu',hO,hzO,hgen,t,ht,hte⟩ := G.affine_coordinate z U hu hH
  have hcoord (s : Γ(G.Z.S,O)) (hs : z ∈ G.Z.S.basicOpen s) :
      ∃ a ∈ Z.C, χ a ≠ 0 ∧ a ≠ 0 ∧ G.Matches (G.Z.S.basicOpen s) a ∧
        ∃ b : G.Z.S.presheaf.stalk z, IsUnit b ∧ germ G.Z z b = G.fieldMap a := by
    obtain ⟨a,ha,ha0,hm,b,hb,he⟩ :=
      G.principal_coordinate O u hc hu' (fun P _ => hgen P) z hzO t ht hte s hs
    exact ⟨a,ha,fun e => (hval a ha b he).mpr e hb,ha0,hm,b,hb,he⟩
  refine ⟨⟨z,image_of_values hx z hval,O,hO,hzO,fun P hp => ((hgen P).mp hp).1,
    ?_,hval,hcoord,?_⟩⟩
  · intro f hf
    rcases G.sections _ hf with h'|h'
    · exact .inl h'
    refine .inr fun P hp => ?_
    have hh := h' P trivial
    rw [((hgen P).mp hp).1] at hh
    exact hh
  · intro s hs
    obtain ⟨a,ha,hχ,ha0,hm,_⟩ := hcoord s hs
    have hh := h.bad a ha hχ
    rw [show Invert Z.C a = {f | ∀ P : Prime G.Z, P.val ∈ G.Z.S.basicOpen s →
        Order.coheight (G.b.f P.val) = 1 → 0 ≤ ord P (G.fieldMap f)} from
      Set.ext (G.prime_localization _ _ ha ha0 hm)] at hh
    exact hh

namespace MarkedOpen
variable (D : MarkedOpen Z G χ)

theorem over_higher_codimension : Order.coheight (G.b.f D.z) ≠ 1 := by
  intro he
  have hw := Z.data.2.2.2.2.2.2.1.2.1
  let P : Prime G.Z := ⟨D.z,Resolution.coheight_one G.b hw _ he⟩
  have he' : G.b.f D.z = Z.D.val := by
    rw [D.image] at he ⊢
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr Z.floor)
    by_contra hn
    have hlt := lt_of_le_not_ge hle (fun hge => hn
      ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq.symm)
    have := Order.coheight_add_one_le hlt
    rw [he,Z.D.property] at this
    norm_num at this
  exact (G.pole P he').ne' (D.noPole P D.mem)

theorem higher_of_specialization (w : G.Z.S) (hw : w ∈ closure {D.z}) :
    Order.coheight (G.b.f w) ≠ 1 := by
  intro he
  have hs := (specializes_iff_mem_closure.mpr hw).map G.b.f.continuous
  have ht := D.over_higher_codimension
  have hne : G.b.f D.z ≠ G.b.f w := fun e => ht (e.symm ▸ he)
  have hlt := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs) (fun hge =>
    hne (hs.antisymm (Scheme.le_iff_specializes.mp hge)).eq)
  have h₁ := Order.coheight_add_one_le hlt
  rw [he] at h₁
  have h₃ := Order.coheight_anti (Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr Z.floor))
  rw [Z.D.property,← D.image] at h₃
  have h₄ : (1:ℕ∞)+1 ≤ Order.coheight (G.b.f D.z) + 1 := add_le_add h₃ le_rfl
  exact (show ¬ (1:ℕ∞)+1 ≤ 1 by norm_num) (h₄.trans h₁)

def ideal : G.Z.S.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {D.z},isClosed_closure⟩

theorem ideal_support : D.ideal.support ≠ ⊤ := by
  intro he
  have hn : genericPoint G.Z.S ∈ D.ideal.support := by rw [he];trivial
  change genericPoint G.Z.S ∈ (D.ideal.support : Set G.Z.S) at hn
  rw [ideal,Scheme.IdealSheafData.coe_support_vanishingIdeal] at hn
  have hg := ((specializes_iff_mem_closure.mpr hn).antisymm
    (genericPoint_specializes D.z)).eq
  have hd : G.b.f D.z ∈ Z.D.locus := D.image.symm ▸ Z.floor
  have hgen := ((tfae_isDominant_of_isIntegral G.b.f).out 1 2).mp G.b.birational.isDominant
  rw [hg,hgen] at hd
  have hh := ((specializes_iff_mem_closure.mpr hd).antisymm (genericPoint_specializes Z.D.val)).eq
  have hh' := Z.D.property
  rw [hh,show Order.coheight (genericPoint Z.W.S) = 0 from Order.coheight_top _] at hh'
  exact zero_ne_one hh'

end MarkedOpen
end BCHM.Graphs.Generic
end
