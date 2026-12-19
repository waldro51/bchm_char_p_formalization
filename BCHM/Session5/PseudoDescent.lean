module

public import BCHM.Session5.PsefIntegral
public import BCHM.Session5.Rational
public import BCHM.Session5.TwistDescent
public import BCHM.Session5.MovBases
public import BCHM.Session5.DropClasses
import BCHM.Session1.RealDegree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel

/-! Descend real effective perturbations by rationalizing a fixed
Cartier presentation. The perturbation on the base is uniform and tends
to zero, which suffices for pseudo-effectivity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X U Z : Variety k}
variable {g : X.S ⟶ Z.S} {ζ : Z.S ⟶ U.S}

private theorem effectiveCombine {D E : Divisor Z} {t s : ℝ} (hd : EffectiveOver ζ D)
    (he : EffectiveOver ζ E) (ht : 0 ≤ t) (hs : 0 ≤ s) : EffectiveOver ζ (t • D + s • E) := by
  obtain ⟨D',hd',h⟩ := hd
  obtain ⟨E',he',g⟩ := he
  exact ⟨_,add_nonneg (smul_nonneg ht hd') (smul_nonneg hs he'),(h.smul t).add (g.smul s)⟩

private theorem scaleIntegerCoeff {D : Divisor X} (hd : Cartier D) (P : Prime X)
    (f : ℝ →ₗ[ℚ] ℝ) (x : ℝ) : f (x * D P) = f x * D P := by
  obtain ⟨z,hz⟩ := coeff_integer hd P
  rw [hz,mul_comm,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_comm]

theorem SectionBound.real (B : SectionBound g) {M : Divisor Z} {D : Divisor X}
    (h : Restricts g M D) (he : 0 ≤ D+B.A) : EffectiveOver ζ (M+B.G) := by
  obtain ⟨n,c,A,L,hr,rfl,rfl⟩ := h
  let P := {x : Fin n → ℝ | EffectiveOver ζ ((∑ i, x i • A i) + B.G)}
  have hc : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    have h := effectiveCombine (D := (∑ i, x i • A i) + B.G)
      (E := (∑ i, y i • A i) + B.G) hx hy ha hb
    change EffectiveOver ζ ((∑ i, (a • x + b • y) i • A i) + B.G)
    have eq : a • B.G + b • B.G = B.G := by rw [← add_smul,hab,one_smul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib,
      ← smul_smul,← Finset.smul_sum]
    rw [smul_add,smul_add,add_add_add_comm,eq] at h
    exact h
  let E := (∑ i, c i • L i) + B.A
  suffices c ∈ convexHull ℝ P from (convexHull_min (Set.Subset.rfl : P ⊆ P) hc) this
  apply Session5.rationalHull c (E.support.image E)
  intro f hf hp hrat
  apply B.rational hr hrat
  intro Q
  have hpos : 0 ≤ f (E Q) := by
    rcases (show 0 ≤ E Q from he Q).eq_or_lt with ht | ht
    · simp [← ht]
    exact (hp _ (Finset.mem_image_of_mem E (Finsupp.mem_support_iff.mpr ht.ne')) ht).le
  have hA : f (B.A Q) = B.A Q := by
    simpa [hf] using scaleIntegerCoeff B.source.1 Q f 1
  simp only [E,Finsupp.add_apply,Finsupp.zero_apply,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,smul_eq_mul,map_add,map_sum,hA] at hpos ⊢
  convert hpos using 3
  rename_i i _
  exact (scaleIntegerCoeff (hr i).2.1 Q f (c i)).symm

theorem SectionBound.perturb (B : SectionBound g) {M : Divisor Z} {D : Divisor X}
    (hs : Function.Surjective g) (h : Restricts g M D)
    (he : EffectiveOver (g ≫ ζ) (D+B.A)) : EffectiveOver ζ (M+B.G) := by
  obtain ⟨E,hE,n,c,L,hL,he⟩ := he
  choose A ha hA using fun i => Session5.descendTwist g ζ hs (hL i)
  let H := ∑ i, c i • A i
  let G := ∑ i, c i • L i
  have hr : Restricts g H G := ⟨n,c,A,L,hA,rfl,rfl⟩
  have hr' : Restricts g (M-H) (D-G) := by
    simpa only [neg_one_smul,← sub_eq_add_neg] using restrictLinear h hr (-1)
  have eq : D-G+B.A = E := by
    unfold G
    rw [← he]
    abel
  obtain ⟨T,hT,ht⟩ := B.real (ζ := ζ) hr' (by rwa [eq])
  have hl : RelLinEq ζ H 0 := ⟨n,c,A,ha,sub_zero _⟩
  exact ⟨_,hT,(hl.congrDiff (show M+B.G-(M-H+B.G) = H-0 by abel)).trans ht⟩

theorem pseudoDescends [IsAlgClosed k] (hx : IsNormal X.S) (hg : Contraction g)
    (hζ : ProjectiveOver ζ) {M : Divisor Z} {D : Divisor X} (h : Restricts g M D)
    (hd : PseudoEffective (g ≫ ζ) D) : PseudoEffective ζ M := by
  obtain ⟨B⟩ := sectionBoundExists hx hg
  have hm : RCartier M := by
    obtain ⟨n,c,A,L,hA,he,_⟩ := h
    exact ⟨n,c,A,fun i => (hA i).1,he⟩
  refine pseudoFromEffective hζ hg.2.1 hm (realCartier B.target) ?_
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ht
  let m := n+1
  have hpos : 0 < (m : ℝ) := by unfold m; positivity
  have hlt : (m : ℝ)⁻¹ < t := by simpa [m] using hn
  have ha := Standard.affineSystemAmple B.source (g ≫ ζ)
  obtain ⟨E,hE,he⟩ := Session5.bigEffective hx (hd.2 B.A ha _ (inv_pos.mpr hpos))
  have hr : Restricts g ((m : ℝ) • M) ((m : ℝ) • D) := by
    have hz : Restricts g 0 0 := ⟨0,0,0,0,fun i => Fin.elim0 i,by simp,by simp⟩
    simpa using restrictLinear hz h (m : ℝ)
  have hpert : EffectiveOver (g ≫ ζ) ((m : ℝ) • D+B.A) := by
    refine ⟨_,smul_nonneg hpos.le hE,?_⟩
    simpa only [smul_add,smul_inv_smul₀ hpos.ne'] using he.smul (m : ℝ)
  obtain ⟨G,hG,hrel⟩ := B.perturb hg.2.2.1 hr hpert
  let T := (m : ℝ)⁻¹ • G + (t-(m : ℝ)⁻¹) • B.G
  refine ⟨T,add_nonneg (smul_nonneg (inv_nonneg.mpr hpos.le) hG)
    (smul_nonneg (sub_nonneg.mpr hlt.le) B.positive), (hrel.smul (m : ℝ)⁻¹).congrDiff ?_⟩
  unfold T
  rw [sub_smul,smul_add,inv_smul_smul₀ hpos.ne']
  abel

end BCHM.NV
end
