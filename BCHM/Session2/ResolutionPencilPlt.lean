module

public import BCHM.Session2.ResolutionPencilBoundary
import BCHM.Session2.Lower
import BCHM.Session4.ExDimension
import BCHM.Divisors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Crepant extraction at the primitive ray, followed by the plt
perturbation of the two strict transforms. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


variable [IsAlgClosed k] {B : Pencil J} {S A : Prime B.Y} {K G : Divisor B.Y}

theorem Data.plt (h : Data B S A K G) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    Plt K (G - δ • (S.divisor+A.divisor)) := by
  let R := G - δ • (S.divisor+A.divisor)
  obtain ⟨hR,hle,hu⟩ := h.coefficients hd hd'
  apply Floors.single _ B.E hu
  obtain ⟨V,hV,hz⟩ := D.dlt.2
  let U : B.Y.S.Opens := ⟨(S.locus ∪ A.locus)ᶜ,(isClosed_closure.union isClosed_closure).isOpen_compl⟩
  refine ⟨⟨hR,⟨B.gx.1,h.lc.2.1.2.1,realCartierOfFactorial h.factorial _⟩,?_⟩,
    (B.r.f ⁻¹ᵁ V) ⊓ U,?_,?_⟩
  · intro T ht g P
    obtain ⟨d,hd,hp,_⟩ := h.place hd T ht g P
    exact ⟨d,hd,hp⟩
  · intro y hy
    obtain ⟨hr,n,t,ht,hs,j,hj,he⟩ := simple h.blown h.hs h.ha h.hs' h.ha' h.pushG hy.2 (hV _ hy.1)
    let i : {P : Prime B.Y // R P ≠ 0 ∧ y ∈ P.locus} →
        {P : Prime B.Y // G P ≠ 0 ∧ y ∈ P.locus} := fun P =>
      ⟨P.val,fun hz => P.property.1 (le_antisymm ((hle P.val).trans_eq hz) (hR P.val)),P.property.2⟩
    have hi : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun P : {P : Prime B.Y // G P ≠ 0 ∧ y ∈ P.locus} => P.val) e)
    exact ⟨hr,n,t,ht,hs,j ∘ i,hj.comp hi,fun P => he (i P)⟩
  intro T ht g P hp
  obtain ⟨d,⟨L,hL,hk,he⟩,_,hh⟩ := h.place hd T ht g P
  obtain ⟨M,hM,hm,hp⟩ := hp
  obtain rfl := (canonicalLift g B.gx.1 ht K h.lc.2.1.2.1).unique ⟨hM,hm⟩ ⟨hL,hk⟩
  have hz' : d = 0 := by linarith only [he.unique hp B.gx.1]
  obtain ⟨hg,hu⟩ := hh hz'
  exact ⟨hz T ht (Session4.composeModification g B.r) P hg,hu⟩

theorem boundary (B : Pencil J) (h : Blown J B.r) (hy : QFactorial B.Y)
    (S A : Prime B.Y) (hs : B.r.f S.val = D.S.val) (ha : B.r.f A.val = D.A.val)
    (hs' : PullsTo B.r D.S.divisor (S.divisor+J.a • B.E.divisor))
    (ha' : PullsTo B.r D.A.divisor (A.divisor+J.b • B.E.divisor)) :
    ∃ K Δ : Divisor B.Y, IsCanonical K ∧ PushesTo B.r K D.K ∧ PushesTo B.r Δ D.B ∧
      Δ B.E = 0 ∧ PullsTo B.r (D.K + D.S.divisor + D.A.divisor + D.B)
        (K + S.divisor + A.divisor + B.E.divisor + Δ) ∧
      ∀ δ : ℚ, 0 < δ → δ < 1 →
        Plt K ((1-(δ:ℝ)) • (S.divisor + A.divisor) + B.E.divisor + Δ) := by
  obtain ⟨p,hp⟩ := neighbour J
  obtain ⟨K,G,hK,hG,hE,hlc,hpull⟩ := lift_boundary (a := B.r) (D := D) B.gx.1
    (fun P hP => (h.regular hp).crepant B.gx.1 (h.exceptional P hP))
  have H : Data B S A K G := ⟨h,hy,hs,ha,hs',ha',hlc,hK,hG,hpull,hE B.E (exception B)⟩
  obtain ⟨Δ,hΔ,h0,he⟩ := H.delta
  refine ⟨K,Δ,hlc.2.1.2.1,hK,hΔ,h0,?_,fun δ hd hd' => ?_⟩
  · rw [he] at hpull
    simpa only [add_assoc] using hpull
  have ht := H.plt (δ := (δ:ℝ)) (by exact_mod_cast hd) (by exact_mod_cast hd')
  rw [show (1-(δ:ℝ)) • (S.divisor + A.divisor) + B.E.divisor + Δ =
      G - (δ:ℝ) • (S.divisor+A.divisor) by rw [he,sub_smul,one_smul];abel]
  exact ht

end BCHM.Comparison.PencilBlowup
end
end

