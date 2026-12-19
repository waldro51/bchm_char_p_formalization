module

public import BCHM.Session4.LengthCore
public import BCHM.Session4.ExFloorModification
import BCHM.Session2.DilutionDescent

/-!
The length bound in the induction on dimension. The modification used
in both lifting arguments is constructed with lower-dimensional inputs
and the current prime-floor flips.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {X U : Variety k} {π : X.S ⟶ U.S} {K B : Divisor X} {α : CurveClass X}

theorem lengthModificationOfThrough (hp : p.Prime)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n) :
    LengthModification k p n := by
  intro T hr hd K B h hb hrat _ hf
  exact dltModificationOfThrough hp hr hd ih flip h hb hrat hf

/-- The induction hypothesis is used on the normalization of a prime. -/
theorem primeStepOfThrough (hp : p.Prime) (hr : InRange p X)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n) (h : LC K B)
    (hq : QFactorial X) (hb : RationalDiv B) (hα : Extremal π α) (hn : α (K+B) < 0)
    (P : Prime X) (hs : α P.divisor < 0) : RationalGenerator π (K+B) (n-1) α := by
  refine primeStepWith hp hr (lengthModificationOfThrough hp ih flip) ?_
    hπ hd h hq hb hα hn P hs
  intro T v m hm _ hv hd' A D hlc γ hγ hneg
  exact ((ih k m (by omega)).rays v hv hd' A D hlc γ hγ hneg).1

theorem primeBoundOfThrough (hp : p.Prime) (U : Variety k)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n) :
    PrimeBound p U n := by
  intro T v hr hπ hd K B h hq hb α hα hn P hs
  exact primeStepOfThrough hp hr ih flip hπ hd h hq hb hα hn P hs

theorem realLengthOfThroughWith (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (nonbig : NonbigLength k p n) (K B : Divisor X) (h : LC K B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0) :
    RationalGenerator π (K+B) n α ∧
    ((∃ M, 0 ≤ M ∧ RCartier M ∧ α M < 0) → RationalGenerator π (K+B) (n-1) α) := by
  exact realGiven hp hr hπ hd (lengthModificationOfThrough hp ih flip) nonbig
    (primeBoundOfThrough hp U ih flip) K B h α he hn

/-- This form separates the geometric generic-fibre theorem from the
induction input and uses just its current-dimensional statement. -/
theorem lengthInOfThroughWith (hp : p.Prime) (hr : max 5 n < p)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (nonbig : NonbigLength k p n) : LengthIn k n := by
  intro X U π hπ hd _ K B h α he hn
  have hx : InRange p X := ⟨(max_lt_iff.mp hr).1, by
    rw [hd]
    exact_mod_cast (max_lt_iff.mp hr).2⟩
  have hlc : LC K B := ⟨h.2.1,Dilution.kltSubLC h.1 h.2.2⟩
  obtain ⟨C,hC,_,hon,hpos,hlen⟩ :=
    (realLengthOfThroughWith hp hx hπ hd ih flip nonbig K B hlc α he hn).1
  exact ⟨C,hC,hon,hpos,hlen⟩

end BCHM.Session4
end
