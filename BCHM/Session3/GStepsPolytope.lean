module

public import BCHM.Session4.TrivialTransform
import Mathlib.Tactic.Module

public import BCHM.Session4.Mobile

public import BCHM.Session1.BBDegree

public import BCHM.Session4.Radial

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.Abel

public import BCHM.Types.Induction
import BCHM.Session3.GStepsUpper
import BCHM.Session1.Linear
public import Mathlib.Tactic.Linarith

public import BCHM.Types.Strata

/-!
# Finite covers in the dimension of a cut

The polytope arguments of GeographySteps apply with a length estimate
only for klt pairs on small models of the cut. To use these arguments
inside the simultaneous induction we take this estimate from the lower
program, avoiding an invocation of the general cone decomposition.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical Pointwise
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Graphs.LocalGeo

variable {π : X.S ⟶ U.S}

def Near (B G : Divisor X) (ε : ℝ) : Prop := ∀ P, |B P - G P| < ε

def rank (P : Finset (Divisor X)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {D : Divisor X | ∃ B ∈ P, ∃ G ∈ P, D = B-G})

/-- Radial extension to the boundary of a box gives finitely many lower
dimensional endpoint polytopes with a uniformly small interpolation parameter. -/
theorem radial (P : Finset (Divisor X)) (B : Divisor X)
    (hb : B ∈ convexHull ℝ (P : Set (Divisor X))) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset (Finset (Divisor X)), (∀ Q ∈ F, rank Q < rank P ∧
      ∀ G ∈ Q, G ∈ convexHull ℝ (P : Set (Divisor X)) ∧ Near B G ε) ∧
      ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
        ∀ D ∈ convexHull ℝ (P : Set (Divisor X)), D ≠ B → Near B D η →
          ∃ Q ∈ F, ∃ G ∈ convexHull ℝ (Q : Set (Divisor X)),
            ∃ t : ℝ, 0 < t ∧ t < δ ∧ D = (1-t) • B + t • G := by
  have eq (T : Finset (Divisor X)) :
      rank T = Module.finrank ℝ (vectorSpan ℝ (T : Set (Divisor X))) := by
    have hs : {D : Divisor X | ∃ a ∈ T, ∃ b ∈ T, D = a-b} =
        (T : Set (Divisor X)) -ᵥ (T : Set (Divisor X)) := by
      ext D
      exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩,
        fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩⟩
    rw [rank, hs, vectorSpan_def]
  simp only [eq, Near]
  exact Session4.Radial.cover P B hb ε he

/-- Over the semiample base the central class is numerically zero.
Movability of a positive interpolation therefore implies endpoint movability. -/
theorem movableEndpoint [IsAlgClosed k] (f : X.S ⟶ Y.S) (hf : Contraction f)
    (ρ : Y.S ⟶ U.S) (hρ : ProjectiveOver ρ) (hc : f ≫ ρ = π)
    (hx : IsNormal X.S) (hq : QFactorial X) (D G : Divisor X) (hd : NumEq f D 0)
    (t : ℝ) (ht : 0 < t) (hm : Movable π ((1-t) • D + t • G)) : Movable f G := by
  exact Session4.interpolateMobile hf ρ hρ hc hx hq D G hd t ht hm

/-- One positive coefficient of an ample Cartier decomposition gives a
uniform positive lower bound on degrees along vertical curves. -/
theorem positiveDegree [IsAlgClosed k] (hx : IsNormal X.S) (A : Divisor X) (ha : Ample π A) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : Curve X, C.Vertical π → c ≤ degree C A := by
  obtain ⟨n, c, H, hH, rfl⟩ := ha
  refine ⟨c 0, (hH 0).1, fun C hv => ?_⟩
  have hd (i) := Session1.realCartier (hH i).2.1
  have hp (i) : 0 < degree C (H i) := by
    obtain ⟨G, hg⟩ := Session1.restrictCartier_exists hx C.f (hH i).2.1
    have hr : Restricts C.f (H i) G :=
      ⟨1, fun _ => 1, fun _ => H i, fun _ => G, fun _ => hg, by simp, by simp⟩
    rw [(degreeRestriction C (H i) (hd i) hx).2 _ hr]
    exact Session1.ampleCurveTotal hx (hH i).2 hv hg
  rw [Session1.degree_sum hx C _ _ (fun i => Session1.realSmul (hd i) (c i))]
  apply le_trans _ (Finset.single_le_sum (f := fun i => degree C (c i • H i))
    (fun i _ => by
      rw [Session1.degree_smul hx C (hd i)]
      exact mul_nonneg (hH i).1.le (hp i).le) (Finset.mem_univ 0))
  rw [Session1.degree_smul hx C (hd 0)]
  apply le_mul_of_one_le_right (hH 0).1.le
  obtain ⟨z,hz⟩ := integralDegree hx C _ (hH 0).2.1
  have hzpos : 0 < (z : ℝ) := hz ▸ hp 0
  have hz' : 0 < z := by exact_mod_cast hzpos
  rw [hz]
  exact_mod_cast (show 1 ≤ z by omega)

open Session1 in
/-- The length bound on negative rays gives nefness of the interpolated
adjoint as soon as the central degree dominates the possible loss. -/
theorem nefSegment [IsAlgClosed k] {n : ℕ} (hlen : LengthIn k n)
    (hf : QFactorial X) (hn : topologicalKrullDim X.S = n)
    (hπ : ProjectiveOver π) (K B D : Divisor X) (hk : KltPair K B)
    (hd : Nef π D) (c : ℝ)
    (hl : ∀ C : Curve X, C.Vertical π → degree C (K+B) < 0 → c ≤ degree C D)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hb : 2 * (n : ℝ) * t ≤ (1-t)*c) :
    Nef π ((1-t) • D + t • (K+B)) := by
  have hx := hk.1.1
  have hKB := hk.1.2.2
  have h₀ := realSmul hd.1 (1-t)
  have h₁ := realAdd h₀ (realSmul hKB t)
  refine (nefCurveCriterion π hπ hx _ h₁).mpr fun Z hv => ?_
  by_contra! hnegative
  obtain ⟨α,hα,hneg⟩ := negative_extremal hπ hx h₁ Z hv hnegative
  have ha : α (K+B) < 0 := by
    have hD := (nefCurveCriterion π hπ hx D hd.1).mp hd
    have hnon : 0 ≤ α ((1-t) • D) := by
      apply cone_nonneg h₀ _ hα.1
      intro C hvC
      rw [degree_smul hx C hd.1]
      exact mul_nonneg (sub_nonneg.mpr ht.2) (hD C hvC)
    rw [cone_linear hx h₀ hKB t hα.1] at hneg
    exact lt_of_not_ge fun h => hneg.not_ge (add_nonneg hnon (mul_nonneg ht.1 h))
  obtain ⟨C,hvC,⟨r,hr,he⟩,hnegC,hshort⟩ := hlen π hπ hn hf K B hk α hα ha
  have hr' : 0 < r := by
    refine hr.lt_of_ne fun eq => ?_
    have he' := congrFun he (K+B)
    simp only [Curve.cls, ite_eq_left hKB, Pi.smul_apply, smul_eq_mul, ← eq, zero_mul] at he'
    exact (neg_pos.mp hnegC).ne he'
  have htest : C.cls ((1-t) • D + t • (K+B)) < 0 := by
    rw [he]
    exact mul_neg_of_pos_of_neg hr' hneg
  simp only [Curve.cls, ite_eq_left h₁, linearDegree hx C _ _ _ h₀ hKB,
    degree_smul hx C hd.1] at htest
  have hlow := mul_le_mul_of_nonneg_left (hl C hvC (neg_pos.mp hnegC)) (sub_nonneg.mpr ht.2)
  have hhigh := mul_le_mul_of_nonneg_right hshort ht.1
  linarith

def Covered (π : X.S ⟶ U.S) (K : Divisor X) (L : Set (Divisor X)) : Prop :=
  ∃ S : Finset (BirationalContraction π), (∀ φ ∈ S, SmallFactorial φ) ∧
    ∀ B ∈ L, Movable π (K+B) → ∃ φ ∈ S, NefOn φ (K+B)

open Filter Session1
open scoped Topology

/-- A perturbation in finitely many Cartier directions stays ample. Splitting
the margin in half at each step avoids choosing a norm on all divisors. -/
private theorem eventuallyAmple [IsAlgClosed k] (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hf : QFactorial X) (P : Finset (Divisor X))
    (x : stdSimplex ℝ P) (A : Divisor X) (ha : Ample π A) :
    ∀ᶠ y in 𝓝 x, Ample π (A + ∑ i : P, (x.val i - y.val i) • i.val) := by
  suffices ∀ s : Finset P, ∀ H : Divisor X, Ample π H →
      ∀ᶠ y in 𝓝 x, Ample π (H + ∑ i ∈ s, (x.val i - y.val i) • i.val) from
    this Finset.univ A ha
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun H hH => Eventually.of_forall fun _ => by simpa using hH
  | @insert i s hi ih =>
    intro H hH
    let M := (1/2 : ℝ) • H
    have hM : Ample π M := by
      obtain ⟨n, c, F, hc, he⟩ := hH
      refine ⟨n, fun j => 1/2 * c j, F,
        fun j => ⟨mul_pos (by norm_num) (hc j).1, (hc j).2⟩, ?_⟩
      simp only [M, he, Finset.smul_sum, mul_smul]
    obtain ⟨ε, he, hopen⟩ := ampleOpen π hπ hx M i.val hM (realCartierOfFactorial hf _)
    have hc : Continuous (fun y : stdSimplex ℝ P => |x.val i - y.val i|) :=
      (continuous_const.sub ((continuous_apply i).comp continuous_subtypeVal)).abs
    have ht := hc.continuousAt.eventually (gt_mem_nhds
      (show |x.val i - x.val i| < ε by simpa))
    filter_upwards [ih M hM, ht] with y hy hxy
    have hi' := hopen (x.val i - y.val i) hxy
    have hadd : ∀ D E, Ample π D → Ample π E → Ample π (D+E) := by
      intro D E hD hE
      apply (ampleConeCriterion π hπ hx _ (realAdd (ampleReal hD) (ampleReal hE))).mpr
      intro α hα hne
      have hd := (ampleConeCriterion π hπ hx _ (ampleReal hD)).mp hD α hα hne
      have he' := (ampleConeCriterion π hπ hx _ (ampleReal hE)).mp hE α hα hne
      have hl := cone_linear hx (ampleReal hD) (ampleReal hE) 1 hα
      rw [one_smul, one_mul] at hl
      rw [hl]
      exact add_pos hd he'
    have hh : M + M = H := by
      dsimp [M]
      rw [← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
    rw [Finset.sum_insert hi, ← hh, add_add_add_comm]
    exact hadd _ _ hi' hy

private theorem eventuallyNear (P : Finset (Divisor X)) (x : stdSimplex ℝ P)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, Near (∑ i : P, x.val i • i.val) (∑ i : P, y.val i • i.val) ε := by
  let T := P.biUnion (fun D => D.support)
  let f (Q : Prime X) (y : stdSimplex ℝ P) := ∑ i : P, y.val i * i.val Q
  have hT : ∀ᶠ y in 𝓝 x, ∀ Q ∈ T, |f Q x - f Q y| < ε := by
    refine (eventually_all_finset T).mpr fun Q _ => ?_
    have hc : Continuous (f Q) := continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const
    exact (continuous_const.sub hc).abs.continuousAt.eventually
      (gt_mem_nhds (show |f Q x - f Q x| < ε by simpa))
  filter_upwards [hT] with y hy Q
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hQ : Q ∈ T
  · exact hy Q hQ
  have hz (i : P) : i.val Q = 0 := Finsupp.notMem_support_iff.mp
    (fun h => hQ (Finset.mem_biUnion.mpr ⟨i.val, i.property, h⟩))
  simpa [hz] using he

/-- The movable subset in a fixed finite support is compact. Take a
finite subcover and unite its finite lists of marked models. -/
theorem finiteCover [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    (K : Divisor X) (P : Finset (Divisor X))
    (h : ∀ B ∈ convexHull ℝ (P : Set (Divisor X)), Movable π (K+B) →
      ∃ ε : ℝ, 0 < ε ∧ Covered π K {G | G ∈ convexHull ℝ (P : Set (Divisor X)) ∧ Near B G ε}) :
    Covered π K (convexHull ℝ (P : Set (Divisor X))) := by
  let W := stdSimplex ℝ P
  let D (x : W) : Divisor X := ∑ i : P, x.val i • i.val
  have mem (x : W) : D x ∈ convexHull ℝ (P : Set (Divisor X)) :=
    mem_convexHull_of_exists_fintype x.val (fun i : P => i.val) x.property.1
      x.property.2 (fun i => i.property) rfl
  have loc (x : W) : ∃ S : Finset (BirationalContraction π), (∀ φ ∈ S, SmallFactorial φ) ∧
      ∀ᶠ y in 𝓝 x, Movable π (K + D y) → ∃ φ ∈ S, NefOn φ (K + D y) := by
    by_cases hm : Movable π (K + D x)
    · obtain ⟨ε, he, S, hs, hc⟩ := h (D x) (mem x) hm
      refine ⟨S, hs, ?_⟩
      filter_upwards [eventuallyNear P x ε he] with y hy
      exact hc (D y) ⟨mem y, hy⟩
    · have hbad := mt (fun h' => And.intro (realCartierOfFactorial hf (K + D x)) h') hm
      obtain ⟨A, ha, hfail⟩ := not_forall.mp hbad |>.imp fun _ => not_imp.mp
      refine ⟨∅, by simp, ?_⟩
      filter_upwards [eventuallyAmple hπ hx hf P x A ha] with y hy
      intro hmy
      obtain ⟨n, r, F, hF, he⟩ := hmy.2 _ hy
      have eq : K + D y + (A + ∑ i : P, (x.val i - y.val i) • i.val) = K + D x + A := by
        simp only [D, sub_smul, Finset.sum_sub_distrib]
        abel
      rw [eq] at he
      exact (hfail ⟨n, r, F, hF, he⟩).elim
  choose S hs hc using loc
  let O (x : W) := {y : W | Movable π (K + D y) → ∃ φ ∈ S x, NefOn φ (K + D y)}
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover O hc
  refine ⟨T.biUnion S, fun φ hφ => ?_, ?_⟩
  · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hφ
    exact hs x φ hx
  · intro B hb hm
    obtain ⟨w, hw, hw', he⟩ := Finset.mem_convexHull'.mp hb
    let x : W := ⟨fun i => w i.val, fun i => hw _ i.property, by
      exact (P.sum_attach w).trans hw'⟩
    have hx : D x = B := (P.sum_attach (fun i => w i • i)).trans he
    rw [← hx] at hm ⊢
    have hmem : x ∈ ⋃ y ∈ T, O y := by rw [hT]; trivial
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨φ, hφ, hf⟩ := hxy hm
    exact ⟨φ, Finset.mem_biUnion.mpr ⟨y, hy, hφ⟩, hf⟩

end Graphs.LocalGeo

end BCHM
end
end
