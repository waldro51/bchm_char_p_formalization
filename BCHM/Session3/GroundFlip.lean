module
public import BCHM.Session3.GroundScale
import BCHM.Session3.GroundFactorial
import BCHM.Session3.CoordinateConstruction
import BCHM.Session3.GraphAmple
import BCHM.Session3.GraphBoundary
import BCHM.Session3.GraphSmall
import BCHM.Session3.GStepsCompletion
import BCHM.Session3.LocalFlips
import BCHM.Session5.Ample
import BCHM.Session5.Vertices
import BCHM.Session4.ExDimension
import BCHM.Session2.Sections
import Mathlib.Tactic.FieldSimp

/-! A flip over the original field from the programs over a larger field.
We resolve before changing fields and use a Cartier multiple of the
original floor for descent of the ample model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4 Session5 Session3.Ground Session4.Ground
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

set_option maxHeartbeats 1500000 in
theorem affine_flip_of_extended (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {p : ℕ} [CharP k p] [CharP Ω p] (hp : p.Prime)
    (wall : GraphWallInput Ω p (topologicalKrullDim X.S)) (flips : PrimeFlips Ω p (topologicalKrullDim X.S))
    (hd : InRange p X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K B : Divisor X) (ha : NegativeFloor a K S B)
    (desc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P) :
    FlipExists a K (S.divisor+B) := by
  let D : Prime W := ⟨a.f S.val,ha.2.2.2.2.2.1 S⟩
  have hD : a.f S.val = D.val := rfl
  obtain ⟨R⟩ := coordinate_graph hw a ha.2.2.2.2.2.2.1 D ∅ (by simp)
  have hx := ha.2.1.1.2.1.1
  obtain ⟨G,L,Θ,_,hr,hgs,hplt,hplt',hk,hg,_,l,hl,t,ht⟩ := Completion.complete hp a hw S K B ha
  rw [sub_zero] at ht
  let B₀ := S.divisor+B+G
  have hB : RationalDiv B₀ := ratAdd (ratAdd (Session3.Zero.rat_prime S) ha.2.2.1) hr
  have hs : B₀ S = 1 := by simp [B₀,Prime.divisor,ha.2.2.2.1,hgs]
  obtain ⟨T⟩ := R.resolve hp ha hD {B₀} ∅ (by simp)
  obtain ⟨M,N,E,hdlt,hN,_,hpush,hE,hsnc⟩ := T.adjoint ha.1 hplt.1 hB
    (Finset.mem_singleton_self _) hplt' hk hg ⟨l,t,hl,ht⟩
  obtain ⟨H,m,hH,hh,hm,hmp,he,hfloor⟩ := T.polarization ha hD hE hpush hs
  obtain ⟨A,hA,hA'⟩ := T.ample_exceptional ha hD
  let b := Resolution.compose a T.c
  have heA (P) (hP : A P ≠ 0) : Exceptional b P := by
    apply (T.exceptional P).mp
    exact fun eq => hP (hA' ⟨_,eq⟩ P rfl)

  obtain ⟨J,hJ,_⟩ := pushforwardUnique a hplt'.1.2.1.1 hx (m • S.divisor)
  have hd' : InRange p T.M := ⟨hd.1,(dimensionOfModification T.c).trans_lt hd.2⟩
  obtain ⟨C,hc⟩ := extension Ω hplt'.1.2.1.1
  have hbase : GraphWallInput Ω p (topologicalKrullDim W.S) ∧
      PrimeFlips Ω p (topologicalKrullDim W.S) := by
    rw [← dimensionOfModification a]
    exact ⟨wall,flips⟩
  obtain ⟨Y,d,P,hy,hsm,hP,hamp⟩ := scale_extended hp hbase.1 hbase.2 C hc hw hd' b T.d
    R.b T.comm.symm R.normal hdlt hN hsnc hE hA heA R.ample hH hh he hfloor
    (PushesTo.compose rfl hplt'.1.2.1.1 hx hJ hmp)
    (polarized_of_rank a ha T.c T.reg.normal hm hJ)
  obtain ⟨n,hn,hCart⟩ := ha.1 _ (primeIntegral S)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let q := (n:ℝ) / m
  have hq : 0 < q := div_pos hn' hm
  have hF : PushesTo a (n • S.divisor) (q • J) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n]
    intro P Q hQ
    rw [Finsupp.smul_apply,Finsupp.smul_apply,← hJ P Q hQ,Finsupp.smul_apply]
    simp only [smul_eq_mul,← mul_assoc,show q*m = (n:ℝ) from div_mul_cancel₀ _ hm.ne']
  have hFi : IntegralDiv (q • J) := by
    intro P
    obtain ⟨Q,hQ⟩ := (a.primeOver C.sourceNormal P).exists
    rw [← hF P Q hQ]
    exact integralOfCartier hCart Q
  have hP' : PushesTo d (q • P) (C.pull (q • J)) := by
    rw [map_smul]
    intro Q T hT
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hP Q T hT]
  obtain ⟨Z,z,U,hz,hsmall,hCar,hAmple,r,hr,hpush'⟩ :=
    descend_model C hc a hx ha.2.2.2.2.2.1 hFi hCart hF d hy hsm hP'
      (Session3.Glue.scale hamp hq)
  have hm' : 0 < (r:ℝ) * (n:ℝ) := mul_pos (by exact_mod_cast hr) hn'
  have hp' : PushesTo a (((r:ℝ)*(n:ℝ)) • S.divisor) (r • (q • J)) := by
    intro Q T hT
    rw [Finsupp.nsmul_apply,← hF Q T hT,Finsupp.smul_apply,Finsupp.nsmul_apply,
      smul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]
  have hf' := factorial_of_polarization a ha desc z hz hsmall hCar hm' hp' hpush'
  exact flip_of_nef_polarization a ha z hz hf' hsmall hm' hp' hpush'
    (nefOfAmple (ampleOfCartier hAmple))

end BCHM.Graphs
end
