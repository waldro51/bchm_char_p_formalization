module

public import BCHM.Session1.AmpleTwist
public import BCHM.Session1.BBProdNum
public import BCHM.Session1.ProjectiveAmple
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Extension of the product formula from embedding systems to arbitrary
Cartier divisors by using a common multiple, then a common twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.BB.Products
open Session1 Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S : Variety k}
  {A : Divisor T} {B : Divisor P} {M L : Divisor S} {C : Product T P S}

theorem affinePowerOfIntegral
    (ha : IntegralAmple (X := T) (U := base k) T.toSpec A) :
    WithAffinePower A := by
  obtain ⟨r,hr,he⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using ha.1⟩) ha.2
  obtain ⟨s,hs,h⟩ := affinePower (pointIso k) he
  exact ⟨s*r,Nat.mul_pos hs hr,by rwa [mul_smul]⟩

private theorem common_power
    (ha : IntegralAmple (X := T) (U := base k) T.toSpec A)
    (hb : IntegralAmple (X := P) (U := base k) P.toSpec B)
    (C : Product T P S) :
    ∃ d : ℕ, 0 < d ∧ NV.VeryAmple (d • A) ∧ NV.VeryAmple (d • B) := by
  obtain ⟨r,hr,hA⟩ := affinePowerOfIntegral ha
  obtain ⟨s,hs,hB⟩ := affinePowerOfIntegral hb
  obtain ⟨t,ht,ht',ht''⟩ := ((eventually_gt_atTop 0).and
    ((eventualVeryAmple C.nT C.pT (hA.power hs)).and
      (eventualVeryAmple C.nP C.pP (hB.power hr)))).exists
  refine ⟨t*(s*r),Nat.mul_pos ht (Nat.mul_pos hs hr),?_,?_⟩
  · rwa [mul_smul,mul_smul]
  · rwa [Nat.mul_comm s r,mul_smul,mul_smul]

theorem product_square_ample (I : IntersectionForm S 2)
    (h : Pull C.a C.i A M) (h' : Pull C.b C.flip.i B L)
    (ha : IntegralAmple (X := T) (U := base k) T.toSpec A)
    (hb : IntegralAmple (X := P) (U := base k) P.toSpec B) :
    I.value (fun _ => M+L) = 2 * total T A * total P B := by
  obtain ⟨d,hd,⟨hc,m,x,hx⟩,hc',n,z,hz⟩ := common_power ha hb C
  have hi := product_square_embedding (C := C) I (h.mul hd)
    (h'.mul hd) (show Embedding _ x from ⟨hc,hx⟩)
    (show Embedding _ z from ⟨hc',hz⟩)
  have hI : Degree.LinearSlots I.value := I.linear
  rw [← smul_add d M L,← Nat.cast_smul_eq_nsmul ℝ d (M+L),
    hI.smul (fun _ => M+L) (fun _ => realAdd (realCartier h.target) (realCartier h'.target)),
    map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at hi
  apply mul_left_cancel₀ (show (d:ℝ)^2 ≠ 0 by positivity)
  rw [hi]
  ring

theorem pair_value (I : IntersectionForm S 2) (D : Divisor S) :
    I.value (fun _ => D) = I.pair 0 D D := by
  unfold IntersectionForm.pair
  congr 1
  funext i
  fin_cases i <;> rfl

theorem square_twist (I : IntersectionForm S 2)
    {G H : Divisor S} (hg : RCartier G) (hh : RCartier H) (t : ℕ) :
    I.value (fun _ => G+t • H) = I.pair 0 G G + 2 * t * I.pair 0 G H +
      (t:ℝ)^2 * I.pair 0 H H := by
  have ht : RCartier (t • H) := by rw [← Nat.cast_smul_eq_nsmul ℝ];exact realSmul hh _
  rw [pair_value,surfAdd I realZero hg ht (realAdd hg ht),
    I.pair_comm 0 G (G+_),I.pair_comm 0 (t • H) (G+_),surfAdd I realZero hg ht hg,
    surfAdd I realZero hg ht ht,surfNat I realZero hh hg,surfNat I realZero hh ht,
    I.pair_comm 0 G (t • H),I.pair_comm 0 H (t • H),surfNat I realZero hh hg,
    surfNat I realZero hh hh,I.pair_comm 0 H G]
  ring

end BCHM.BB.Products
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.BB.Products
open Session1 Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S : Variety k}
  {A : Divisor T} {B : Divisor P} {M L : Divisor S} {C : Product T P S}

private theorem interpolate {a b c d e f g : ℝ}
    (h : ∀ᶠ t : ℕ in atTop, a + 2 * t * b + (t:ℝ)^2 * c = 2*(d+t*e)*(f+t*g)) :
    a = 2*d*f := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 h
  have h₁ := ht t le_rfl
  have h₂ := ht (2*t) (by omega)
  have h₃ := ht (3*t) (by omega)
  push_cast at h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem product_square (I : IntersectionForm S 2)
    (h : Pull C.a C.i A M) (h' : Pull C.b C.flip.i B L) :
    I.value (fun _ => M+L) = 2 * total T A * total P B := by
  obtain ⟨U,hU,_⟩ := effectiveAmple C.nT (pointProjective C.pT)
  obtain ⟨V,hV,_⟩ := effectiveAmple C.nP (pointProjective C.pP)
  obtain ⟨D,hD⟩ := pull (i := C.i) C.compatible C.nT hU.1
  obtain ⟨E,hE⟩ := pull (i := C.flip.i) C.flip.compatible C.nP hV.1
  have h₁ := ample_twists C.nT (pointIso k) ⟨hU.1,ampleOfCartier hU⟩ h.source
  have h₂ := ample_twists C.nP (pointIso k) ⟨hV.1,ampleOfCartier hV⟩ h'.source
  rw [pair_value]
  apply interpolate (b := I.pair 0 (M+L) (D+E)) (c := I.pair 0 (D+E) (D+E))
    (e := total T U) (g := total P V)
  filter_upwards [eventually_gt_atTop 0,h₁,h₂] with t ht ha hb
  have hL := h.add (hD.mul ht)
  have hR := h'.add (hE.mul ht)
  have he := product_square_ample (C := C) I hL hR ha hb
  rw [add_add_add_comm,← smul_add t D E,
    square_twist I (realAdd (realCartier h.target) (realCartier h'.target))
      (realAdd (realCartier hD.target) (realCartier hE.target)),map_add,map_add,
      map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at he
  exact he

end BCHM.BB.Products
end
