module

public import BCHM.GenericFibre
public import BCHM.Session4.PrimeStep
public import BCHM.Session4.LengthCore
public import BCHM.Session4.Decompose

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}
variable [alg : IsAlgClosed k] {p n : ℕ} [ind : InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime) (hr : InScope p X)
variable {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)

open Session4

include alg ch hp hr hπ hd

omit hr hπ hd in
private theorem nonbigAll : NonbigLength k p n :=
  fun hx hf => Generic.nonbigSupport hx hf hp

omit hr hπ hd in
/-- The bound is needed only on varieties of a fixed dimension. -/
private theorem primeBoundAll (U : Variety k) (n : ℕ) (hle : n ≤ ind.maxDim) :
    PrimeBound p U n := by
  intro T v _ hv hdim K B h hq hb α he hn P hs
  exact Session4.primeStep hp (InScope.of_dim hdim hle) hv hdim h hq hb he hn P hs

-- @proof step:sharp | 8705 | research
/-- On a Q-factorial rational lc pair, an adjoint-negative extremal ray
negative on a prime has a rational generator of length at most twice n minus two. -/
theorem primeLength (K B : Divisor X) (h : LC K B) (hq : QFactorial X)
    (hb : RationalDiv B) (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0)
    (P : Prime X) (hs : α P.divisor < 0) : RationalGenerator π (K+B) (n-1) α := by
  exact primeBoundAll hp U n (hr.dim_le hd) hr.inRange hπ hd K B h hq hb α he hn P hs

-- @proof step:effray | 8785 | hard
/-- On a rational lc pair a negative ray also negative on an effective real
Cartier divisor has a rational generator of length at most twice n minus two. -/
theorem effectiveLength (K B : Divisor X) (h : LC K B) (hb : RationalDiv B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0)
    (M : Divisor X) (hm : RCartier M) (heff : 0 ≤ M) (hs : α M < 0) :
    RationalGenerator π (K+B) (n-1) α := by
  exact effectiveGiven hr.inRange hπ hd (lengthModification hp (hr.dim_le hd)) (primeBoundAll hp U n (hr.dim_le hd)) K B h hb α he hn M hm heff hs

-- @proof step:exposed | 8801 | research
/-- For rational lc pairs every exposed adjoint-negative ray has a rational
generator of length at most twice the dimension, including for nonbig support. -/
theorem exposedLength (K B : Divisor X) (h : LC K B) (hb : RationalDiv B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0)
    (L : Divisor X) (hs : SupportsRay π L α) : RationalGenerator π (K+B) n α := by
  exact exposedGiven hr.inRange hπ hd (lengthModification hp (hr.dim_le hd)) (nonbigAll hp) (primeBoundAll hp U n (hr.dim_le hd)) K B h hb α he hn L hs

-- @proof step:rational | 8870 | hard
/-- The rational length bound on exposed rays passes to all negative rays
by compact approximation and discreteness of bounded curve classes. -/
theorem rationalLength (K B : Divisor X) (h : LC K B) (hb : RationalDiv B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0) :
    RationalGenerator π (K+B) n α := by
  exact rationalGiven hr.inRange hπ hd (lengthModification hp (hr.dim_le hd)) (nonbigAll hp) (primeBoundAll hp U n (hr.dim_le hd))
    K B h hb α he hn

-- @proof step:real | 8875 | hard
/-- For real lc boundaries the same length estimate holds, with the stronger
bound when the ray is negative on an effective real Cartier divisor. -/
theorem realLength (K B : Divisor X) (h : LC K B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0) :
    RationalGenerator π (K+B) n α ∧
    ((∃ M, 0 ≤ M ∧ RCartier M ∧ α M < 0) → RationalGenerator π (K+B) (n-1) α) := by
  exact realGiven hp hr.inRange hπ hd (lengthModification hp (hr.dim_le hd)) (nonbigAll hp) (primeBoundAll hp U n (hr.dim_le hd))
    K B h α he hn

-- @proof step:finite | 8890 | hard
/-- Only finitely many extremal rays stay negative after an ample perturbation.
The closed cone is the nonnegative part plus finite positive sums of a
countable set of short negative rational curves, with no additional closure. -/
theorem coneDecomposition (K B : Divisor X) (h : LC K B) :
    ∃ S : Set (Curve X), S.Countable ∧
      (∀ C ∈ S, Ray π C ∧ C.Rational ∧ 0 < -degree C (K+B) ∧ -degree C (K+B) ≤ 2*n) ∧
      (∀ A, Ample π A → {C ∈ S | degree C (K+B+A) < 0}.Finite) ∧
      ∀ α ∈ Cone π, ∃ β ∈ Cone π, 0 ≤ β (K+B) ∧
        ∃ (r : ℕ) (C : Fin r → Curve X) (t : Fin r → ℝ),
          (∀ i, C i ∈ S ∧ 0 ≤ t i) ∧ α = β + ∑ i, t i • (C i).cls := by
  exact Session4.decompose hπ h.2.1.1 h.2.1.2.2 n
    (fun α he hn => (realLength hp hr hπ hd K B h α he hn).1)

omit hd in
-- @proof step:support | 8897 | hard
/-- A negative extremal ray of an lc pair has a nef rational Cartier support
whose difference from the adjoint is ample. -/
theorem rationalSupport (K B : Divisor X) (h : LC K B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0) :
    ∃ L, QCartier L ∧ SupportsRay π L α ∧ Ample π (L-(K+B)) := by
  obtain ⟨n, hd, _⟩ := h.2.1.2.1
  exact Session4.supportFromLength hπ h.2.1.1 h.2.1.2.2 he hn n
    (fun β hβ hn' => (realLength hp hr hπ hd K B h β hβ hn').1)

end BCHM
end
end
