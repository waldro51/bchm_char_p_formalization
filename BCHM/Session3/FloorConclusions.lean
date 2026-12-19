module

public import BCHM.Session3.GStepsGeneration
public import BCHM.Session3.GMainDownstream
public import BCHM.Session3.GMainFloorLemmas
public import BCHM.Session3.GStepsHorizontalThrough
import BCHM.Session3.GStepsHorizontalStop
import BCHM.Session3.GStepsContract
import BCHM.Session3.GStepsSigns
import BCHM.Session4.DirDimension
import BCHM.Session4.ExDimension
import BCHM.GraphsSteps
import BCHM.GraphsSpread
import BCHM.Graphs

/-! Unrestricted floor assertions after the lower-dimensional induction.
For use inside that induction, generation, contraction, avoidance and
the generic flip are provided separately with the smaller-dimensional
program as input. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

section
include alg ch

-- @proof pre:floorSupport | 5800 | research
/-- Such a ray admits a semiample rational supporting class with ample
adjoint difference, positive on the rest of the cone. -/
theorem supportingDivisor (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ L : Divisor X, QCartier L ∧ Nef π L ∧ SemiampleQ π L ∧ Ample π (L-(K+B)) ∧
      ∀ β ∈ Cone π, β L = 0 ↔ OnRay α β := by
  obtain ⟨L,hq,hn,hs,ha,_,hl⟩ := support_big (fun {_} => floorLength hp hd)
    (fun {_} => generateFloor hp hd) hX π hπ K B h α he hf hnD
  exact ⟨L,hq,hn,hs,ha,hl⟩

-- @proof pre:descent | 5783 | research
/-- Contract the negative floor ray by a birational contraction of rank one.
Every rational Cartier divisor of degree zero on the ray descends up to a
positive multiple. A divisorial step has a rationally factorial target. -/
theorem contractFloor (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ (T : Variety k) (a : Modification X T) (ρ : T.S ⟶ U.S),
      a.f ≫ ρ = π ∧ ProjectiveOver ρ ∧ Contraction a.f ∧ RankOne a.f ∧
      (∀ C : Curve X, C.Vertical π → (C.Vertical a.f ↔ OnRay α C.cls)) ∧
      (∀ P : Divisor X, QCartier P → α P = 0 → Descends a.f P) ∧
      (¬ Small a → QFactorial T) := by
  exact contractFloorOf (fun {_} => floorLength hp hd) (fun {_} => generateFloor hp hd)
    hX π hπ K B h α he hf hnD

-- @proof pre:givenDescent | 5827 | hard
/-- The same descent holds over a given rank-one birational contraction
with negative floor and negative adjoint. -/
theorem rankOneDescent (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    (a : Modification X W) (ha : Contraction a.f) (hr : RankOne a.f)
    (K B : Divisor X) (h : Dlt K B) (hn : Ample a.f (-(K+B)))
    (S : Prime X) (hs : B S = 1) (hS : Ample a.f (-S.divisor))
    (P : Divisor X) (hP : QCartier P) (hz : NumEq a.f P 0) : Descends a.f P := by
  exact rankOneDescentOf (fun {_} => floorLength hp hd) (fun {_} => generateFloor hp hd)
    hX a ha hr K B h hn S hs hS P hP hz

end

include alg ch in
-- @supports pre:exceptionalEndpoint
-- @proof pre:terminalFailure | 5874 | research
/-- At a finite endpoint of a partial exceptional program, either the
adjoint is nef or a negative floor contraction is available. In the small
case one can use a second floor of positive degree. -/
theorem exceptionalNext (hp : p.Prime) (hd : InRange p X) (a : Modification X W)
    (hw : IsNormal W.S) (hf : QFactorial X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (he : Enumerates a E) (hu : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (hn : ¬Nef a.f (K+B)) :
    ∃ (Y : Variety k) (f : Modification X Y) (g : Y.S ⟶ W.S),
      f.f ≫ g = a.f ∧ ProjectiveOver g ∧ Contraction f.f ∧ RankOne f.f ∧
      Ample f.f (-(K+B)) ∧ (∃ i, Ample f.f (-(E i).divisor)) ∧
      (Small f → ∃ i, Ample f.f (E i).divisor) := by
  have hx := hb.1.2.1.1
  obtain ⟨α,ha,had,j,hj⟩ := exceptional_ray a hx hw hf E he hs (K+B) hn
  have hfl : SeesFloor B α := ⟨E j,hu j,hj⟩
  obtain ⟨L,_,hL,_,_,hsupp⟩ :=
    supportingDivisor hp hd hf a.f a.projective K B hb α ha hfl had
  obtain ⟨Y,f,g,hfg,hg,hc,hrank,hcontract,_,_⟩ :=
    contractFloor hp hd hf a.f a.projective K B hb α ha hfl had
  exact ⟨Y,f,g,hfg,hg,hc,hrank,exceptional_signs a hx hw hf E he hs (K+B) α ha had j hj
    L hL hsupp f g hfg hc.2.1 hcontract⟩

namespace OpenSteps
variable {f : W.S ⟶ U.S} (D : OpenSteps f)

include alg ch in
-- @supports spread:3
-- @proof spread:stratumInduction | 8188 | research
/-- Once the smaller horizontal strata are avoided, only finitely many
changes can meet horizontal strata of the next dimension. This is the
induction step using the fixed spread and finitely many small models. -/
theorem stratumInduction (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (hf : f ≫ U.toSpec = W.toSpec) (hr : Regular U) (hdom : DenseRange f)
    (t : ℝ) (hc : D.controlled t) (s : ℕ)
    (hi : ∀ j < s, ∀ᶠ i in atTop, ¬D.touches i j) :
    ∀ᶠ i in atTop, ¬D.touches i s := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural (D.S 0).stage.X
  by_cases hpos : 0 < n
  · exact D.stratum_of_through hp (previous_program hp hd hn hpos) hd hn t hc s
  have hn₀ : n = 0 := by omega
  subst n
  refine D.stratum_of_lower hp hd 0 hn (fun d h => (Nat.not_lt_zero d h).elim) ?_ t hc s
  intro V Y hy
  obtain ⟨m,hm⟩ := Session4.dimensionNatural Y
  rw [hm] at hy
  exact (Nat.not_lt_zero m (by exact_mod_cast hy)).elim

end OpenSteps

include alg ch in
-- @proof spread:3 | 8124 | frontier
/-- Directed scaling cannot have infinitely many retained negative-floor
steps when the smooth base may be shrunk anew after each step. The
initial scaling direction lies in the fractional boundary and the dlt
limit has an ample fractional summand. -/
theorem terminateWithShrinking (hp : p.Prime) (f : W.S ⟶ U.S)
    (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U) (hdom : DenseRange f)
    (S : ℕ → Spread W) (hd : InRange p (S 0).stage.X)
    (ho : ∀ i, ∃ V : U.S.Opens, Set.range (S i).j = f ⁻¹' (V : Set U.S))
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hm : Antitone r)
    (hw : ∀ i, Retained f (S i) (S (i+1)) (r i))
    (hc : 0 ≤ (S 0).stage.C)
    (he : ∃ δ : ℝ, 0 < δ ∧ δ • (S 0).stage.C ≤ Fraction (S 0).stage.B)
    (t : ℝ) (ht : Tendsto r atTop (nhds t))
    (hl : Dlt (S 0).stage.K ((S 0).stage.B + t • (S 0).stage.C))
    (ha : AmpleFraction (S 0).stage.π ((S 0).stage.B + t • (S 0).stage.C)) : False := by
  choose R w hn hsh hchange using hw
  let D : OpenSteps f := ⟨S, r, hr, hm, ho, R, w, hsh⟩
  have hctl : D.controlled t := ⟨hc, he, ht, hl, ha⟩
  have clear (s : ℕ) : ∀ᶠ i in atTop, ¬D.touches i s := by
    induction s using Nat.strong_induction_on with
    | ind s ih => exact D.stratumInduction hp hd hf hs hdom t hctl s ih
  have hdim (i : ℕ) : topologicalKrullDim (S i).stage.X.S < p := by
    induction i with
    | zero => exact hd.2
    | succ i ih =>
      obtain ⟨_, j, -, -, hj, _⟩ := hsh i
      have hle := j.isOpenEmbedding.isInducing.topologicalKrullDim_le
      have eq := Directed.dimension_eq_of_field_equiv hp
        ((w i).b.pull.trans (w i).a.pull.symm)
        (by obtain ⟨n, hn, -⟩ := (R i).pair.1.2.1.2.1; exact ⟨n, hn⟩)
        (by obtain ⟨n, hn, -⟩ := (S i).stage.pair.1.2.1.2.1; exact ⟨n, hn⟩)
      exact hle.trans_lt (eq.trans_lt ih)
  have hall : ∀ᶠ i in atTop, ∀ s : Fin p, ¬D.touches i s.val :=
    Filter.eventually_all.mpr fun s => clear s.val
  obtain ⟨i, hi⟩ := hall.exists
  obtain ⟨s, htouch, hlt⟩ := D.meetsFloor i (hn i) (hchange i)
  have hsp : s < p := by exact_mod_cast (hlt.trans (hdim i))
  exact hi ⟨s, hsp⟩ htouch

include alg ch in
-- @proof spread:main | 8000 | frontier
/-- A small rank-one rational plt contraction with one negative prime
floor and anti-ample adjoint admits a flip after shrinking the smooth
base. The point-base case gives the unrestricted prime-floor flip. -/
theorem primeFloorFlip (hp : p.Prime) (hd : InRange p X) (a : Modification X W)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural X
  have h3 : 3 ≤ n := by exact_mod_cast (h.dim_three.trans_eq hn)
  exact floors_of_through hp hd hn (previous_program hp hd hn (by omega))
    a S K B h f hf hs hdom

end BCHM.Graphs
end
