module

public import BCHM.Types.Comparison
public import BCHM.Session3.Exterior
public import StacksFrontier.FieldTheory.PBasisRank
public import StacksFrontier.RingTheory.DeRham.Cartier.Coordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-! Trace on rational top forms. A nonzero coordinate wedge gives a
p-basis. The Euler projectors in the Stacks proof of the inverse Cartier
isomorphism single out the term with every exponent equal to p − 1. -/
@[expose] public noncomputable section
open AlgebraicGeometry KaehlerDifferential KaehlerDifferential.Cartier exteriorPower
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
variable {k F : Type u} [Field k] [Field F] {n p q : ℕ} {X : Variety k}
attribute [local instance] Variety.scalars

def evaluate (x : Fin n → F) (q : ℕ) (b : (Fin n → Fin q) → F) : F :=
  ∑ i, b i ^ q * ∏ j, x j ^ (i j).val

theorem coordinatesOfBasis [Algebra k F] [PerfectField k] [CharP k p] [CharP F p]
    [Fact p.Prime] (x : Fin n → F) (h : PBasis k x p) :
    IsFrobeniusCoordinates p F x := by
  let L := compositumFrobenius k F p
  let B := h.basis.reindex (boundedExpEquivPi p)
  have hb (i : Fin n → Fin p) : B i = ∏ j, x j ^ (i j).val := by
    rw [show B i = _ from Module.Basis.reindex_apply _ _ _, PBasis.basis_apply,
      monomialFamily_apply, monomialPow, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  let φ (z : F) : L := ⟨z^p, Subfield.subset_closure (.inr ⟨z,rfl⟩)⟩
  have hi : Function.Injective φ := fun _ _ he => frobenius_inj F p (congrArg Subtype.val he)
  have hs : Function.Surjective φ := by
    intro z
    let y : F := z.val
    have hz : y ∈ compositumFrobenius k F p := z.property
    rw [compositumFrobenius_eq_fieldRange_frobenius k F p] at hz
    obtain ⟨b,hb'⟩ := RingHom.mem_fieldRange.mp hz
    exact ⟨b,Subtype.ext hb'⟩
  have eq (c : (Fin n → Fin p) → F) : evaluate x p c = B.equivFun.symm (φ ∘ c) := by
    rw [B.equivFun_symm_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [hb]; rfl)
  change Function.Bijective (evaluate x p)
  constructor
  · intro c d he
    rw [eq,eq] at he
    exact funext fun i => hi (congrFun (B.equivFun.symm.injective he) i)
  · intro z
    choose c hc using fun i => hs (B.equivFun z i)
    exact ⟨c, by rw [eq, show φ ∘ c = B.equivFun z from funext hc, LinearEquiv.symm_apply_apply]⟩

theorem basisOfWedge [PerfectField k] (K : Frame X n) (x : Fin n → X.F)
    (a : X.F) (ha : K.ω = a • wedge X x) :
    ∃ b : Module.Basis (Fin n) X.F Ω[X.F⁄k], ∀ i, b i = D k X.F (x i) := by
  obtain ⟨hf, hdim⟩ := X.differentialDimension
  let v := fun i => D k X.F (x i)
  have hi : LinearIndependent X.F v := by
    by_contra h
    have hw : wedge X x = 0 := (ιMulti X.F n).map_linearDependent v h
    exact K.nz (by rw [ha, hw, smul_zero])
  have hc : Fintype.card (Fin n) = Module.finrank X.F Ω[X.F⁄k] := by
    rw [Fintype.card_fin]
    exact_mod_cast K.dim.symm.trans hdim
  exact ⟨Module.Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hc).ge,
    fun _ => Module.Basis.mk_apply _ _ _⟩

theorem baseCoordinates [PerfectField k] [CharP k p] [CharP X.F p] [Fact p.Prime]
    (K : Frame X n) (x : Fin n → X.F) (a : X.F) (ha : K.ω = a • wedge X x) :
    Function.Bijective (evaluate x p) := by
  obtain ⟨b,hb⟩ := basisOfWedge K x a ha
  apply coordinatesOfBasis (k := k)
  apply (pBasis_iff_basis_differentials (k := k) x p).mpr
  rw [← show (⇑b) = (fun i => D k X.F (x i)) from funext hb]
  exact ⟨b.linearIndependent,b.span_eq.ge⟩

theorem chooseCoordinates [PerfectField k] (K : Frame X n) :
    ∃ (x : Fin n → X.F) (a : X.F), K.ω = a • wedge X x := by
  obtain ⟨x,hx⟩ := exists_nonzero_wedge (fun t : X.F => t)
    (KaehlerDifferential.span_range_derivation k X.F) (X.topLine n K.dim)
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n K.dim) hx K.ω
  exact ⟨x,a,ha.symm⟩

section DegreeOne
variable [PerfectField k] [CharP k p] [CharP X.F p] [Fact p.Prime]

private theorem closedTop [Algebra k F] (b : Module.Basis (Fin n) F Ω[F⁄k])
    (z : ⋀[F]^n Ω[F⁄k]) : deRhamDifferential (A := k) n z = 0 := by
  have : Module.Finite F Ω[F⁄k] := Module.Finite.of_basis b
  have : Subsingleton (⋀[F]^(n+1) Ω[F⁄k]) := by
    apply (Module.finrank_zero_iff (R := F)).mp
    rw [exteriorPower.finrank_eq,Module.finrank_eq_card_basis b,Fintype.card_fin]
    exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
  exact Subsingleton.elim _ _

private theorem primeProjection (x : Fin n → X.F)
    (b : Module.Basis (Fin n) X.F Ω[X.F⁄k]) (hb : ∀ i, b i = D k X.F (x i))
    (c : (Fin n → Fin p) → X.F) (j : Fin p) (hj : j.val+1 = p) :
    projList p k x b (List.finRange n) n (evaluate x p c • wedge X x) =
      (c (fun _ => j))^p •
        ιMulti X.F n (fun i => x i ^ (p-1) • D k X.F (x i)) := by
  let J : Fin n → Fin p := fun _ => j
  have hproj (i : Fin n → Fin p) :
      (∀ l ∈ List.finRange n, p ∣ (i l).val + ∑ t : Fin n, if id t = l then 1 else 0) ↔ i = J := by
    simp only [id_eq, List.mem_finRange, forall_const, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    constructor
    · intro h
      funext l
      have hh := Nat.le_of_dvd (Nat.succ_pos _) (h l)
      exact Fin.ext (show (i l).val = j.val by omega)
    · rintro rfl l
      exact hj.symm ▸ dvd_refl _
  have he : evaluate x p c • wedge X x = ∑ i,
      spanForm p k x (c i) (fun l => (i l).val) id := by
    rw [evaluate, Finset.sum_smul]
    rfl
  rw [he, map_sum]
  simp only [projList_spanForm p hb,hproj]
  rw [Finset.sum_ite_eq' Finset.univ J, ite_eq_left (Finset.mem_univ _)]
  have hj' : j.val = p-1 := by omega
  have hm : ιMulti X.F n (fun i => x i ^ (p-1) • D k X.F (x i)) =
      (∏ i, x i ^ (p-1)) • wedge X x :=
    (ιMulti X.F n).toMultilinearMap.map_smul_univ (fun i => x i ^ (p-1))
      (fun i => D k X.F (x i))
  rw [hm, smul_smul]
  simp only [spanForm, monomial, J, hj', id_eq, wedge]

theorem primeEquation (K : Frame X n) {f g : X.F} (h : Trace K p f g) :
    ∃ w : closedForms p k X.F n, (w : twistedForms p k X.F n) = twist p (f • K.ω) ∧
      cohomologyMk p k X.F n w = inverseCartier p k X.F n (g • K.ω) := by
  obtain ⟨x,a,c,j,hj,ha,hf,hg⟩ := h
  obtain ⟨b,hb⟩ := basisOfWedge K x a ha
  have hd := closedTop b (f • K.ω)
  refine ⟨⟨twist p (f • K.ω), (twist_mem_closedForms _).mpr hd⟩,rfl,?_⟩
  have hex := (projList_closed p (List.finRange n) n _ hd (t := x) (b := b)).2
  have hf' : f • K.ω = evaluate x p c • wedge X x := by
    rw [ha,smul_smul,mul_comm, hf]; rfl
  have hg' : g • K.ω = c (fun _ => j) • wedge X x := by
    rw [ha,smul_smul,mul_comm,hg]
  rw [hg', map_smul (inverseCartier p k X.F n), wedge, inverseCartier_ιMulti_D,
    ← map_smul (cohomologyMk p k X.F n),
    cohomologyMk_eq_iff, Submodule.coe_smul, coe_wedgeClosed_cartierForm, smul_twist]
  rw [map_sub,hf',primeProjection x b hb c j hj] at hex
  rw [← hf'] at hex
  exact hex

theorem primeUnique (K : Frame X n) {f g h : X.F} (hg : Trace K p f g)
    (hh : Trace K p f h) : g = h := by
  obtain ⟨x,a,ha⟩ := chooseCoordinates K
  obtain ⟨b,hb⟩ := basisOfWedge K x a ha
  have hi := (inverseCartier_bijective_of_isFrobeniusCoordinates p hb
    (baseCoordinates K x a ha) n).1
  obtain ⟨z,hz,hz'⟩ := primeEquation K hg
  obtain ⟨w,hw,hw'⟩ := primeEquation K hh
  have he : z = w := Subtype.ext (hz.trans hw.symm)
  exact smul_left_injective X.F K.nz (hi (by rw [← hz',← hw', he]))

end DegreeOne
end BCHM.Comparison.Frobenius
end
