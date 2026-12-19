module

public import BCHM.Session4.ExKltFull
public import BCHM.Session4.ExStrictError
import BCHM.Session1.BaseEquations
import Mathlib.Tactic.NormNum

/-!
For failure of the nef full floor conclusion it is necessary to have
a nonclosed discrepancy-zero centre on the underlying variety. Its
generic point is outside the non-lc locus and a proper specialization
is in that locus. This gives the nef conclusion in dimension at most
two, and also when the relevant zero centres are isolated.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4.FullProgram
open ExceptionalSteps Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K B : Divisor X}
    {p n : ℕ} [CharP k p]

theorem specializationOfNonNef (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B)
    (hf : QFactorial X ∨ LC K B)
    (hn : ∀ (T : Variety k) (b : Modification T X) (Q : FullFloor b K B), ¬ Nef b.f (Q.L+Q.G)) :
    ∃ (v : Place X) (x : X.S), Exceptional v.a v.E ∧
      LogDiscrepancy v.a K 0 v.E 0 ∧ PullbackCoeff v.a B v.E 0 ∧
      v.center ∉ NonLocus K B ∧ x ∈ NonLocus K B ∧ x < v.center ∧
      2 ≤ Order.coheight v.center ∧ 3 ≤ n := by
  have hfac := hf.resolve_right fun hlc => by
    obtain ⟨T,b,Q,hQ⟩ := nefOfLcOrKltBase hp hr hd ih flip make h hb hrat hf (.inl hlc)
    exact hn T b Q hQ
  obtain ⟨Y,a,R,he,_,hs⟩ := strictFullFloorOfThrough hp hr hd ih flip h hb hrat hfac
  obtain ⟨P,Q,hP,_,hz,hB,hK,hmeet,hnd⟩ :=
    intersectingCentresOfNonNef hp hr hd ih flip make h hb hrat hf hn R he
  obtain ⟨x,⟨z,hzP,rfl⟩,⟨w,hwQ,hew⟩⟩ := Set.not_disjoint_iff.mp hnd
  have hg : a.f P.val ∉ NonLocus K B := fun hm => (hs P).mpr hm |>.ne hz
  have hx : a.f z ∈ NonLocus K B := by
    obtain ⟨v,d,hv,hd',hvQ⟩ := (hs Q).mp hmeet
    refine ⟨v,d,hv,hd',?_⟩
    rw [← hew]
    exact (specializes_iff_mem_closure.mpr hvQ |>.trans
      ((specializes_iff_mem_closure.mpr hwQ).map a.f.continuous)).mem_closure
  have hsp := (specializes_iff_mem_closure.mpr hzP).map a.f.continuous
  have hlt : a.f z < a.f P.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
    (fun h' => hg (by rw [(hsp.antisymm (Scheme.le_iff_specializes.mp h')).eq]; exact hx))
  have hgen := (genericPoint_specializes P.val).map a.f.continuous
  have htop : a.f P.val < a.f (genericPoint Y.S) :=
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hgen)
      (fun h' => prime_non_dominant R.dlt.1.2.1.1 a P
        ((Scheme.le_iff_specializes.mp h').antisymm hgen).eq)
  have h₁ : 1 ≤ Order.coheight (a.f P.val) :=
    le_trans le_add_self (Order.coheight_add_one_le htop)
  have h₂ : 2 ≤ Order.coheight (a.f P.val) :=
    (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr (lt_of_le_of_ne h₁ (Ne.symm hP))
  refine ⟨⟨Y,R.dlt.1.2.1.1,a,P⟩,a.f z,hP,hK,hB,hg,hx,hlt,h₂,?_⟩
  have h₃ : 3 ≤ Order.coheight (a.f z) :=
    le_trans (add_le_add_left h₂ 1) (Order.coheight_add_one_le hlt)
  have hh : Order.krullDim X.S ≤ (n : WithBot ℕ∞) := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
    exact hd.le
  have hu : Order.coheight (a.f z) ≤ n :=
    WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim _).trans hh)
  exact_mod_cast h₃.trans hu

theorem nefOfNoSpecialization (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B)
    (hf : QFactorial X ∨ LC K B)
    (hclosed : ∀ v : Place X, Exceptional v.a v.E → LogDiscrepancy v.a K 0 v.E 0 →
      PullbackCoeff v.a B v.E 0 → v.center ∉ NonLocus K B →
      Disjoint (closure {v.center}) (NonLocus K B)) :
    ∃ (Y : Variety k) (a : Modification Y X) (R : FullFloor a K B), Nef a.f (R.L+R.G) := by
  by_contra! hn
  obtain ⟨v,x,hv,hk,hB,hg,hx,hlt,_⟩ :=
    specializationOfNonNef hp hr hd ih flip make h hb hrat hf hn
  exact Set.disjoint_left.mp (hclosed v hv hk hB hg)
    (Scheme.le_iff_specializes.mp hlt.le).mem_closure hx

theorem nefInDimensionTwo (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B)
    (hf : QFactorial X ∨ LC K B) (h₂ : n ≤ 2) :
    ∃ (Y : Variety k) (a : Modification Y X) (R : FullFloor a K B), Nef a.f (R.L+R.G) := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,_,_,_,hn'⟩ :=
    specializationOfNonNef hp hr hd ih flip make h hb hrat hf hn
  exact (by decide : ¬(3:ℕ) ≤ 2) (hn'.trans h₂)

end BCHM.Session4.FullProgram
end
