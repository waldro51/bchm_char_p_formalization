module

public import BCHM.Session2.ResolutionSectorReturnSections
import BCHM.Session2.ResolutionProduct
import BCHM.Session4.ExPullback
import BCHM.Bridge
import BCHM.Divisors

/-! Returning from the final semiample model of a pencil sector.
The error on earlier rays is invisible over the finite chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart FanDescent
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C} {B : Pencil J}
  {m : ℕ} {F : Fan m} {o w : Fin m} {R U : FanModel F W} {p : Modification R.Y X}

private theorem original (a : InitialMap C R p) {r : Modification R.Y B.Y}
    (hr : r.f ≫ B.r.f = p.f) {L : Divisor R.Y} (hl : Principal L (p.pull C.t)) :
    PullsTo r B.P (R.total - L) := by
  have h : PullsTo p (D.S.divisor - C.P) L := by
    have he : EquationOn (D.S.divisor - C.P) ⊤ C.t :=
      ⟨C.divt.1,fun P _ => C.divt.2 P⟩
    intro P
    rw [hl.2]
    exact he.pullCoeff p P trivial
  have ht := Session4.pullsSub p a.first h
  rw [sub_sub_cancel] at ht
  exact fun P => (pullCoeffComposite hr D.dlt.1.2.1.1 B.gx.1
    (realCartierOfFactorial D.factorial C.P) B.pull P _).mpr (ht P)

private theorem matchTotal {P : Prime R.Y} {Q : Prime U.Y} (h : Match R U P Q) :
    R.total P = U.total Q := by
  simp only [FanModel.total,Finsupp.finsetSum_apply,Finsupp.smul_apply,Prime.divisor,
    Finsupp.single_apply,h.labels]

theorem returnFinite [IsAlgClosed k] (B : Pencil J) (hw : w.succ = o.castSucc)
    (ho : F.v o.castSucc = (J.a,J.b)) (R U : FanModel F W) (hR : Starts C R)
    (tr : Tracks R U) (hu : IsNormal U.Y.S) (d : ℕ) (hd' : 0 < d) (H : Divisor U.Y)
    (hm : SemiampleQ U.f.f H)
    (he : ∀ P : Prime U.Y, (∀ j, j < w.castSucc → P ≠ U.E j) → H P = (d • U.total) P) :
    LocalFG B.f.f B.P B.regular := by
  have := D.affine
  obtain ⟨p,a⟩ := initialMap hR
  obtain ⟨r,hr⟩ := liftSource B ho a
  obtain ⟨g,hg⟩ := liftTarget B ho a tr hu
  let f := Resolution.compose B.f r
  have hf : f.f ≫ B.s.f = R.f.f := by
    change (r.f ≫ B.f.f) ≫ B.s.f = _
    rw [Category.assoc,B.comm,← Category.assoc,hr,a.comm]
  obtain ⟨L,hl,_⟩ := principalExists (p.pull C.t) ((map_ne_zero _).mpr C.divt.1)
  obtain ⟨M,hm',_⟩ := principalExists (U.f.pull (D.f.pull.symm C.t))
    ((map_ne_zero _).mpr ((map_ne_zero _).mpr C.divt.1))
  have h₁ := agreesPull B.f f r B.gx.1 a.normal rfl (original a hr hl)
  have h₂ := changeFrame U.f g d hd' H hm hm'
  refine finiteLocal ?_ (semiampleAlgebra g.projective hu _ h₂)
  intro Z hZ n s
  refine (h₁ Z n s).trans (compareOver hf hg a.normal hu tr ?_ Z hZ n s)
  intro P Q hPQ hQ
  have hp : ∀ j, j < w.castSucc → Q ≠ U.E j :=
    fun j hj => noEarly ho a tr hu hg hQ j (lt_trans hj (by rw [← hw];exact Fin.castSucc_lt_succ))
  have ht : (d:ℝ)⁻¹ • (d • U.total) = U.total := by
    rw [← Nat.cast_smul_eq_nsmul ℝ d,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd'.ne'),
      one_smul]
  have hh : ((d:ℝ)⁻¹ • H) Q = U.total Q := by
    rw [Finsupp.smul_apply,he Q hp,← Finsupp.smul_apply,ht]
  rw [Finsupp.sub_apply,Finsupp.sub_apply,hh,matchTotal hPQ,hl.2,hm'.2,
    ← hPQ.valuation,← Modification.pull_comp D.f p R.f a.comm,D.f.pull.apply_symm_apply]

end BCHM.Comparison.Sector
end
