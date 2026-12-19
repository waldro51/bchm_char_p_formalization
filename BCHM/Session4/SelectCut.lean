module

public import BCHM.Session4.FirstJet
public import BCHM.Session4.PrimeCut
public import BCHM.Session4.UniformSections
import BCHM.Session1.BoundedAmple
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4
open BB
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {H : Divisor X}
  {s : X.F} {U : X.S.Opens}

theorem selectCut (hx : IsNormal X.S) (hc : Cartier H) (hs : Chart H s U)
    [Nonempty U] (x : U) (hx' : IsClosed ({x.val} : Set X.S))
    (hr : IsRegularLocalRing (X.S.presheaf.stalk x.val))
    (Z : Set X.S) (hZ : ∀ P : Prime X, P.val ∉ Z ∧ P.val ≠ x.val)
    [Algebra k Γ(X.S,U)] [Algebra.FiniteType k Γ(X.S,U)]
    (hsc : ∀ c : k, X.S.germToFunctionField U (algebraMap k Γ(X.S,U) c) = algebraMap k X.F c)
    (S : Set Γ(X.S,U)) (hS : S.Finite)
    (hm : Ideal.span S = (hs.2.2.1.primeIdealOf x).asIdeal)
    (hh : 2 ≤ (hs.2.2.1.primeIdealOf x).asIdeal.height)
    {e a b : Γ(X.S,U)} (heS : e ∈ S) (haeS : a * e ∈ S) (hbeS : b * e ∈ S)
    (r : Ideal Γ(X.S,U)) (hr' : r ∈ (Ideal.span {a,b}).minimalPrimes)
    (her : e ∉ r) (hr2 : r.height = 2)
    (h : ∀ a ∈ S, IsSection H ⊤ 1 (X.S.germToFunctionField U a * s) ∧
      ∀ y ∈ Z, ¬ GeneratesAt H 1 (X.S.germToFunctionField U a * s) y)
    (hgen : ∀ y ∉ Z, y ≠ x.val → ∃ a ∈ S, GeneratesAt H 1 (X.S.germToFunctionField U a * s) y) :
    ∃ P : Prime X, LinEq P.divisor H ∧ Z ⊆ P.locus := by
  let R := Γ(X.S,U)
  let A := X.S.presheaf.stalk x.val
  let m := (hs.2.2.1.primeIdealOf x).asIdeal
  letI : Algebra R A := X.S.presheaf.algebra_section_stalk x
  have : m.IsMaximal := hs.2.2.1.primeIdealOf_isMaximal_of_isClosed x hx'
  have : IsLocalization.AtPrime A m := hs.2.2.1.isLocalization_stalk x
  let V := Submodule.span k S
  let φ : R →ₗ[k] X.F :=
    { toFun := fun a => X.S.germToFunctionField U a * s
      map_add' := by intro a b; rw [map_add,add_mul]
      map_smul' := by
        intro c a
        simp only [Algebra.smul_def,RingHom.id_apply,map_mul,mul_assoc]
        exact congrArg (· * (X.S.germToFunctionField U a * s)) (hsc c) }
  have hsec : V ≤ (sectionSpace hx H).comap φ :=
    Submodule.span_le.mpr fun a ha => (h a ha).1
  have hloc (y : X.S) : ∃ t, LocalEquation H y t := by
    obtain ⟨W,t,hW,ht⟩ := hc y
    exact ⟨t,W,hW,ht⟩
  choose t ht using hloc
  let van := fun y : X.S => (vanish X y (t y)).comap (φ.comp V.subtype)
  have hvan (y : X.S) (f : V) : f ∈ van y ↔ ¬ GeneratesAt H 1 (φ f.val) y :=
    vanish_iff hx (ht y) (hsec f.property)
  obtain ⟨D,hD,_⟩ := principalExists s hs.1
  let F := (D+H).support
  let B := fun P : F => van P.val.val
  have hB (P : F) : B P ≠ ⊤ := by
    obtain ⟨c,hc',hg⟩ := hgen _ (hZ P.val).1 (hZ P.val).2
    intro he
    exact (hvan P.val.val ⟨c,Submodule.subset_span hc'⟩).mp
      (show _ ∈ B P by rw [he]; trivial) hg
  obtain ⟨f,hf,hfm,hj,hi⟩ := selectWithJet (k:=k) hS heS haeS hbeS r hr' her hr2 m hm hh A B hB
  have hmf : algebraMap R A f.val ∈ maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m A]
    exact Ideal.mem_map_of_mem _ hfm
  have hp := primeOfFirstJet hmf hj
  have hn : f.val ≠ 0 := fun he => hp.ne_zero (by rw [he,map_zero])
  have hne : φ f.val ≠ 0 := mul_ne_zero
    ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U)).mpr hn) hs.1
  obtain ⟨E,hE,_⟩ := principalExists (φ f.val) hne
  have he : Principal (E+H-H) (φ f.val) := by rwa [add_sub_cancel_right]
  have hb (P : Prime X) (hP : P ∈ (E+H).support) : P.val ∈ U := by
    by_contra hu
    have hmem : P ∈ F := by
      apply Finsupp.mem_support_iff.mpr
      intro hz
      rw [Finsupp.add_apply,hD.2 P] at hz
      exact hu ((hs.2.2.2 _).mpr (Bounded.generatesAtPrime hs.1 (by simpa using hz)))
    apply hf ⟨P,hmem⟩
    rw [show B ⟨P,hmem⟩ = van P.val from rfl,hvan,← generationLocus he]
    exact not_not.mpr (Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure (Set.mem_singleton _)⟩)
  have hzero := affineZeroSet hx hs (a := f.val) rfl he hi
  have hg : algebraMap A X.S.functionField (algebraMap R A f.val) = s⁻¹ * φ f.val := by
    change algebraMap _ X.S.functionField (X.S.presheaf.germ U x.val x.property f.val) =
      s⁻¹ * (X.S.germToFunctionField U f.val * s)
    rw [X.S.algebraMap_germ_eq_germToFunctionField,mul_left_comm,inv_mul_cancel₀ hs.1,mul_one]
  obtain ⟨P,hP⟩ := reducedPrimeCut hx hs he _ x.property _ hp hg hb hzero
  refine ⟨P,⟨φ f.val,by rw [← hP]; exact he⟩,fun y hy => ?_⟩
  have hle : V ≤ (vanish X y (t y)).comap φ := Submodule.span_le.mpr fun c hcs =>
    (vanish_iff hx (ht y) (h c hcs).1).mpr ((h c hcs).2 y hy)
  have hy' : y ∈ support (E+H) := not_not.mp
    (fun hn => ((hvan y f).mp (hle f.property)) ((generationLocus he y).mp hn))
  rw [hP] at hy'
  simpa [support,Prime.divisor] using hy'

end BCHM.Session4
end
