module

import BCHM.Session5.Relative
public import BCHM.Session2.ResolutionPencilTransfer
import BCHM.Session2.Shifts
import BCHM.Session4.ExPullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Exchange the two negative floors. The same normalized graph describes
the reciprocal parameter, and the two polarizations differ by positive
rational scaling and a principal divisor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilSwap
open PencilReturn Session4
variable {k : Type u} [Field k] {X Y W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D}

private theorem inverse {f : X.F} {a : Modification Y X} (h : GraphOf f a) : GraphOf f⁻¹ a := by
  refine ⟨h.1,fun y => ?_,fun Z hz g hg => h.2.2 Z hz g (fun z => ?_)⟩
  · simpa only [map_inv₀,inv_inv] using (h.2.1 y).symm
  · simpa only [map_inv₀,inv_inv] using (hg z).symm

theorem scaledNegative [IsAlgClosed k] (D : TwoFloors X W) (hρ : D.ρ < 0) :
    Ample D.f.f (-D.A.divisor) := by
  apply ampleOfRelation D.f D.dlt.1.2.1.1 D.negative (c := -(D.ρ : ℝ))
    (neg_pos.mpr (by exact_mod_cast hρ))
  apply (qpRel D.relation D.f.f).symm.congrDiff
  rw [neg_smul,smul_neg]
  abel

theorem adjoint (D : TwoFloors X W) (hρ : D.ρ < 0) :
    QPrincipal (D.K + D.A.divisor + D.S.divisor + D.B - ((-D.κ / D.ρ : ℚ) : ℝ) • D.A.divisor) := by
  convert qpAdd D.adjoint (qpRat D.relation (D.κ / D.ρ)) using 1
  ext P
  simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Rat.cast_div,Rat.cast_neg]
  have hn : (D.ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne
  field_simp
  ring

theorem relation (D : TwoFloors X W) (hρ : D.ρ < 0) :
    QPrincipal (D.S.divisor + ((D.ρ⁻¹ : ℚ) : ℝ) • D.A.divisor) := by
  convert qpRat D.relation D.ρ⁻¹ using 1
  have hn : (D.ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne
  rw [smul_add,smul_smul,Rat.cast_inv,inv_mul_cancel₀ hn,one_smul,add_comm]

variable (J : PencilWeights C)

include J in
theorem neg : D.ρ < 0 := by
  rw [J.slope]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr J.pos.1))
    (Nat.cast_pos.mpr J.pos.2)

variable [IsAlgClosed k]

def exchange (J : PencilWeights C) : TwoFloors X W where
  f := D.f
  contr := D.contr
  affine := D.affine
  small := D.small
  factorial := D.factorial
  S := D.A
  A := D.S
  distinct := D.distinct.symm
  K := D.K
  B := D.B
  dlt := by rw [add_comm D.A.divisor]; exact D.dlt
  rational := D.rational
  floor := ⟨D.floor.1,D.floor.2.2.1,D.floor.2.1,D.floor.2.2.2⟩
  negative := scaledNegative D (neg J)
  ρ := D.ρ⁻¹
  κ := -D.κ / D.ρ
  pos := div_pos_of_neg_of_neg (neg_neg_of_pos D.pos) (neg J)
  relation := relation D (neg J)
  adjoint := adjoint D (neg J)

theorem slope : D.ρ⁻¹ = -(J.l : ℚ)/J.m := by
  rw [J.slope,inv_div,div_neg,neg_div]

def crossing : Crossing (exchange J) where
  x := C.x
  codim := C.codim
  cut := (Set.inter_comm _ _).trans C.cut
  snc := by
    change SNCAt (D.A.divisor+D.S.divisor+D.B) C.x
    rw [add_comm D.A.divisor]
    exact C.snc
  P := C.Q
  Q := C.P
  avoids := C.avoids.symm
  t := C.u
  u := C.t
  z := J.z
  h := J.m
  l := -(J.l : ℤ)
  positive := J.pos.1
  slope := by simpa only [exchange,Int.cast_neg,Int.cast_natCast] using slope J
  divt := C.divu
  divu := C.divt
  divz := by simpa only [neg_smul,natCast_zsmul,sub_eq_add_neg] using J.rel

def weights : PencilWeights (crossing J) where
  m := J.l
  l := J.m
  pos := J.pos.symm
  cartier := J.cartier.symm
  z := J.z⁻¹
  rel := by
    have h : Principal (-(J.m • C.P - J.l • C.Q)) J.z⁻¹ :=
      by simpa using principalZPow J.rel (-1)
    rw [neg_sub] at h
    exact h
  slope := slope J

theorem inverseμ : (weights J).μ = J.μ⁻¹ := by
  change (J.z⁻¹)⁻¹ * C.t ^ J.m / C.u ^ J.l = _
  unfold PencilWeights.μ
  rw [inv_inv]
  field_simp [J.rel.1,C.divt.1,C.divu.1]

theorem weightsA : (weights J).a = J.b := by
  simp only [PencilWeights.a,PencilWeights.b,PencilWeights.g,weights,Nat.gcd_comm J.l J.m]

theorem weightsB : (weights J).b = J.a := by
  simp only [PencilWeights.a,PencilWeights.b,PencilWeights.g,weights,Nat.gcd_comm J.l J.m]

variable {J} (B : Pencil J)

def pencil (Q : Divisor B.Y) (hQ : PullsTo B.r C.Q Q) : Pencil (weights J) where
  Y := B.Y
  V := B.V
  r := B.r
  s := B.s
  f := B.f
  gx := by rw [inverseμ]; exact inverse B.gx
  gw := by rw [inverseμ,map_inv₀]; exact inverse B.gw
  comm := B.comm
  E := B.E
  P := Q
  exceptional := B.exceptional
  pull := hQ

private theorem trace {T : Prime B.Y}
    (hp : PullsTo B.r D.A.divisor (T.divisor + J.b • B.E.divisor)) :
    ∃ Q : Divisor B.Y, PullsTo B.r C.Q Q ∧ IntegralDiv Q ∧
      Principal (J.m • B.P - J.l • Q) (B.r.pull J.z) := by
  let u := B.r.pull C.u
  obtain ⟨F,hF,_⟩ := principalExists u ((map_ne_zero _).mpr C.divu.1)
  have hF' : PullsTo B.r (D.A.divisor - C.Q) F := by
    intro P
    rw [hF.2]
    exact EquationOn.pullCoeff (V := ⊤) ⟨C.divu.1,fun Q _ => C.divu.2 Q⟩ B.r P trivial
  let Q := T.divisor + J.b • B.E.divisor - F
  have hq : PullsTo B.r C.Q Q := by simpa only [sub_sub_cancel] using pullsSub B.r hp hF'
  refine ⟨Q,hq,fun P => ?_,(map_ne_zero _).mpr J.rel.1,fun P => ?_⟩
  · obtain ⟨a,ha⟩ := primeIntegral T P
    obtain ⟨b,hb⟩ := primeIntegral B.E P
    exact ⟨a + J.b*b - ord P u,by simp [Q,ha,hb,hF.2,nsmul_eq_mul]⟩
  · have hl : PullsTo B.r (J.m • C.P - J.l • C.Q) (J.m • B.P - J.l • Q) := by
      simpa only [Nat.cast_smul_eq_nsmul] using
        pullsSub B.r (pullsSmul B.r B.pull (J.m : ℝ)) (pullsSmul B.r hq (J.l : ℝ))
    exact (hl P).unique (EquationOn.pullCoeff (V := ⊤)
      ⟨J.rel.1,fun A _ => J.rel.2 A⟩ B.r P trivial) D.dlt.1.2.1.1

private theorem ratio {Q : Divisor B.Y}
    (he : Principal (J.m • B.P - J.l • Q) (B.r.pull J.z)) :
    QPrincipal (Q - (((J.m : ℚ) / J.l : ℚ) : ℝ) • B.P) ∧
      QPrincipal (B.P - (((J.l : ℚ) / J.m : ℚ) : ℝ) • Q) := by
  have hm : (J.m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr J.pos.1.ne'
  have hl : (J.l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr J.pos.2.ne'
  constructor
  · refine ⟨J.l,(B.r.pull J.z)⁻¹,J.pos.2,?_⟩
    have h : Principal (-(J.m • B.P - J.l • Q)) (B.r.pull J.z)⁻¹ :=
      by simpa using principalZPow he (-1)
    rw [neg_sub] at h
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℝ J.l (_ • B.P),smul_smul,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,mul_div_cancel₀ _ hl,
      Nat.cast_smul_eq_nsmul]
    exact h
  · refine ⟨J.m,B.r.pull J.z,J.pos.1,?_⟩
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℝ J.m (_ • Q),smul_smul,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,mul_div_cancel₀ _ hm,
      Nat.cast_smul_eq_nsmul]
    exact he

theorem other (hb : B.Properties) (h : LocalFG B.f.f B.P B.torus) :
    ∃ (Q : Divisor B.Y) (hQ : PullsTo B.r C.Q Q), IntegralDiv Q ∧
      QPrincipal (B.P - (((J.l : ℚ) / J.m : ℚ) : ℝ) • Q) ∧
      (pencil B Q hQ).Properties ∧ LocalFG B.f.f Q (pencil B Q hQ).torus := by
  obtain ⟨hfac,hsm,hr,hco,hi,ha,hex,S,T,hs,ht,hs',ht',hμ,K,Δ,hK,hK',hΔ,hz,hp,hplt⟩ := hb
  obtain ⟨Q,hQ,hiQ,he⟩ := trace B ht'
  let U := pencil B Q hQ
  obtain ⟨h₁,h₂⟩ := ratio B he
  have hm : 0 < (J.m : ℚ) / J.l :=
    div_pos (Nat.cast_pos.mpr J.pos.1) (Nat.cast_pos.mpr J.pos.2)
  have hneg : Ample B.f.f (-Q) := by
    refine ampleOfRelation B.f B.gx.1 ha (c := (((J.m : ℚ) / J.l : ℚ) : ℝ))
      (by exact_mod_cast hm) ?_
    exact (qpRel h₁ B.f.f).symm.congrDiff (by rw [smul_neg];abel)
  have hU : U.Properties := by
    refine ⟨hfac,hsm,hr,hco,hiQ,hneg,hex,T,S,ht,hs,?_,?_,?_,K,Δ,hK,hK',hΔ,hz,?_,?_⟩
    · rw [weightsA];exact ht'
    · rw [weightsB];exact hs'
    · rw [inverseμ,map_inv₀]
      have hh : Principal (-(J.l • T.divisor - J.m • S.divisor)) (B.r.pull J.μ)⁻¹ :=
        by simpa using principalZPow hμ (-1)
      rw [neg_sub] at hh
      exact hh
    · change PullsTo B.r (D.K + D.A.divisor + D.S.divisor + D.B)
        (K + T.divisor + S.divisor + B.E.divisor + Δ)
      rw [add_right_comm D.K,add_right_comm K]
      exact hp
    · intro δ hδ hδ'
      have heq : (T.divisor + S.divisor) = (S.divisor + T.divisor) := add_comm _ _
      change Plt K ((1 - (δ : ℝ)) • (T.divisor + S.divisor) + B.E.divisor + Δ) ∧
        Ample B.f.f (-(K + ((1 - (δ : ℝ)) • (T.divisor + S.divisor) + B.E.divisor + Δ)))
      rw [heq]
      exact hplt δ hδ hδ'
  have hT : LocalFG U.f.f U.P U.torus := by
    have hEq : U.torus = B.torus := by
      ext x
      change (Reg x (B.s.pull (D.f.pull.symm (weights J).μ)) ∧
        Reg x (B.s.pull (D.f.pull.symm (weights J).μ))⁻¹) ↔ _
      rw [inverseμ,map_inv₀,map_inv₀]
      have hinv := inv_inv (B.s.pull (D.f.pull.symm J.μ))
      exact (and_congr Iff.rfl (iff_of_eq (congrArg (Reg (X := B.V) x) hinv))).trans and_comm
    rw [hEq]
    exact transferFG B.f B.gw.1 B.gx.1 hsm B.P Q hi hiQ _ hm h₁ h
  exact ⟨Q,hQ,hiQ,h₂,hU,hT⟩

theorem infinite (hb : B.Properties) (h : LocalFG B.f.f B.P B.torus)
    (hfinite : ∀ {D' : TwoFloors X W} {C' : Crossing D'} {J' : PencilWeights C'},
      Retained C' → RankOne D'.f.f → ∀ U : Pencil J', U.Properties →
      LocalFG U.f.f U.P U.torus → LocalFG U.f.f U.P U.regular)
    (hc : Retained C) (rank : RankOne D.f.f) :
    LocalFG B.f.f B.P {x | Reg x (B.s.pull (D.f.pull.symm J.μ))⁻¹} := by
  obtain ⟨Q,hQ,hiQ,h₂,hU,hT⟩ := other B hb h
  let U := pencil B Q hQ
  have hl : 0 < (J.l : ℚ) / J.m :=
    div_pos (Nat.cast_pos.mpr J.pos.2) (Nat.cast_pos.mpr J.pos.1)
  have hsm := hb.2.1
  have hi := hb.2.2.2.2.1
  have hu := hfinite (C' := crossing J) hc rank U hU hT
  have hv : LocalFG B.f.f Q {x | Reg x (B.s.pull (D.f.pull.symm J.μ))⁻¹} := by
    change LocalFG B.f.f Q {x | Reg x (B.s.pull (D.f.pull.symm (weights J).μ))} at hu
    rwa [inverseμ,map_inv₀,map_inv₀] at hu
  exact transferFG B.f B.gw.1 B.gx.1 hsm Q B.P hiQ hi _ hl h₂ hv

end BCHM.Comparison.PencilSwap
end
end

