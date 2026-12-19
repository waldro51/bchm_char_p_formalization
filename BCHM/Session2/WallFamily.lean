module

public import BCHM.Session2.WallPole
public import BCHM.Session2.WallFirstJet
import BCHM.Session2.ResolutionPencilNormalization
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A fixed finite generating family on the old comparison and a single
bound for the poles of lifts through the punctured ample model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {S : Side C D.S} {n r : ℕ}

structure Family (S : Side C D.S) where
  n : ℕ
  hn : 0 < n
  cartier : Cartier (n • S.H)
  r : ℕ
  s : Fin r → S.U.F
  f : Fin r → X.F
  gen : ∀ y : S.T.S, ∃ i, GeneratesAt S.H n (S.field (s i)) y
  away : ∀ i, Away C n (f i)
  res : ∀ i, RestrictsFunction S.ν.ι (f i) (s i)
  localImage : ∀ i, s i ∈ LocalImage S.ν (n • C.P) C.x

def Family.bound (H : Family S) : ℕ := Finset.univ.sup fun i => (-ord D.A (H.f i)).toNat

theorem Family.cost (H : Family S) (i) : -(ord D.A (H.f i)) ≤ (H.bound : ℤ) := by
  have h : (-ord D.A (H.f i)).toNat ≤ H.bound :=
    Finset.le_sup (f := fun l => (-ord D.A (H.f l)).toNat) (Finset.mem_univ i)
  omega

theorem chooseNonzero (S : Side C D.S) (hg : CommonSections S.H n) :
    ∃ (r : ℕ) (s : Fin r → S.U.F), (∀ i, s i ≠ 0) ∧
      (∀ i, S.field (s i) ∈ Sections (n • S.H)) ∧
      ∀ y : S.T.S, ∃ i, GeneratesAt S.H n (S.field (s i)) y := by
  obtain ⟨_,r,f,hf,h⟩ := hg
  let e := (Fintype.equivFin {j : Fin r // f j ≠ 0}).symm
  refine ⟨_,fun i => S.field.symm (f (e i)),fun i => (map_ne_zero _).mpr (e i).property,
    fun i => ?_,fun y => ?_⟩
  · rw [RingEquiv.apply_symm_apply]
    exact hf _
  obtain ⟨j,hj⟩ := h y
  exact ⟨e.symm ⟨j,hj.1⟩,by rw [RingEquiv.apply_symm_apply,e.apply_symm_apply];exact hj⟩

theorem familyOfLift (hs : S.Valid) (hn : 0 < n) (hc : Cartier (n • C.P))
    (hH : Cartier (n • S.H)) (s : Fin r → S.U.F)
    (hsec : ∀ i, S.field (s i) ∈ Sections (n • S.H))
    (hgen : ∀ y : S.T.S, ∃ i, GeneratesAt S.H n (S.field (s i)) y)
    (hl : ∀ (x : X.S), D.S.val ⤳ x → Order.coheight x = 2 → ∀ b : S.U.F,
      (∀ Q : Prime S.U, S.ν.ι Q.val = x → 0 ≤ ord Q b) → b ∈ LocalImage S.ν 0 x)
    (d : ℕ) (hd : 0 < d)
    (h : ∀ i, ∃ f, Away C (n*d) f ∧ RestrictsFunction S.ν.ι f (s i ^ d)) :
    Nonempty (Family S) := by
  choose f ha hb using h
  have hcar {Y : Variety k} {D : Divisor Y} (h : Cartier (n • D)) : Cartier ((n*d) • D) := by
    rw [Nat.mul_comm,mul_smul]
    exact cartierNat h _
  refine ⟨⟨n*d,Nat.mul_pos hn hd,hcar hH,r,fun i => s i ^ d,f,?_,ha,hb,?_⟩⟩
  · intro y
    obtain ⟨j,hj,U,hy,he⟩ := hgen y
    refine ⟨j,?_,U,hy,fun P hp => ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ hj
    rw [map_pow,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    unfold ord at he
    linear_combination (d:ℝ) * he P hp
  intro i
  apply oldLift hs (Nat.mul_pos hn hd) (hcar hc) hl C.x C.codim.le (axes C).1
  rw [map_pow,Nat.mul_comm,mul_smul]
  exact fun y => localPow (hsec i y) d

theorem family [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (h : D.ρ = 0) (off : OffSecond D) (hs : S.Valid) : Nonempty (Family S) := by
  obtain ⟨U⟩ := puncture h
  obtain ⟨R⟩ := model U off
  obtain ⟨n,hn,hc,hg⟩ := initialWeight C hs
  obtain ⟨r,s,hz,hsec,hgen⟩ := chooseNonzero S hg
  obtain ⟨d,hd',h⟩ := R.lifted hp hd hs hn s hz hsec
  exact familyOfLift hs hn hc hg.1 s hsec hgen
    (PencilReturn.liftInTwo hp hd S.ν D.dlt
      (by simp [Prime.divisor,D.distinct.symm,D.floor.2.1])) d hd' h

end BCHM.Comparison.WallChart
end
