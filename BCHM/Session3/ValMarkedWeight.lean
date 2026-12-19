module
public import BCHM.Session3.ValWeightData
public import BCHM.Session3.ValMarkedOpen
import BCHM.Session4.DirSupport
import BCHM.Session3.GStepsSupport
import BCHM.Session2.ResolutionProduct

/-! Principalization of the marked centre, with the supporting locus
kept explicit for the later graph program. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
variable {k : Type u} [Field k] {T : Variety k} {Z : Chart T}
  {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F} {Ω : Type u} [Field Ω]
  {χ : T.F → Ω} {I : Finset T.F}
variable (D : MarkedOpen Z G χ) (B : Marks Z)

structure WeightedResolution (D : MarkedOpen Z G χ) (B : Marks Z) (I : Finset T.F) where
  A : Finset (Divisor Z.Y)
  J : Finset G.Z.S.IdealSheafData
  R : CoordinateResolution G A J
  point : D.ideal ∈ J
  P : Variety k
  ρ : Modification P G.Z
  normal : IsNormal P.S
  H : Divisor P
  cartier : Cartier H
  effective : 0 ≤ H
  ample : AmpleCartier ρ.f (-H)
  locus : support H = ρ.f ⁻¹' closure {D.z}
  τ : Modification R.M P
  triangle : τ.f ≫ ρ.f = R.d.f
  floor : Z.S.divisor ∈ A
  marked : ∀ i, ∃ H ∈ A, Principal H (Z.ι (B.f i))
  generators : ∀ f ∈ I, ∃ H ∈ A, Principal H (Z.ι f)
  L : Divisor R.M
  fixed : FixedIdeal (Z.ι.trans R.c.pull) I L

theorem weighted_resolution [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m) :
    Nonempty (WeightedResolution D B I) := by
  obtain ⟨R⟩ := G.weight_data B hp D.ideal D.ideal_support hi hz (fun _ hf => (hm hf).1)
  have hsupp : (D.ideal.support : Set G.Z.S) = closure {D.z} := by
    rw [ideal,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hs := R.locus.trans (congrArg (fun S : Set G.Z.S => R.ρ.f ⁻¹' S) hsupp)
  exact ⟨⟨R.A,R.J,R.R,R.point,R.P,R.ρ,R.normal,R.H,R.cartier,R.effective,R.ample,hs,
    R.τ,R.triangle,R.floor,R.marked,R.generators,R.L,R.fixed⟩⟩

namespace WeightedResolution
variable {D B} (R : WeightedResolution D B I)

theorem point_pullback {Y : Variety k} (hy : IsNormal Y.S) (b : Modification Y R.P)
    {H' : Divisor Y} (hH : PullsTo b R.H H') :
    0 ≤ H' ∧ support H' = (b.f ≫ R.ρ.f) ⁻¹' closure {D.z} := by
  refine ⟨fun Q => (hH Q).nonneg R.normal R.effective,?_⟩
  rw [pull_support_eq R.normal hy ⟨1,one_pos,by simpa using R.cartier⟩ R.effective hH,
    R.locus]
  rfl

theorem point_exceptional
    {Y : Variety k} (hy : IsNormal Y.S) (b : Modification Y R.P)
    {H' : Divisor Y} (hH : PullsTo b R.H H') (Q : Prime Y) (hq : H' Q ≠ 0) :
    Exceptional (Resolution.compose G.b (Resolution.compose R.ρ b)) Q := by
  have hm := support_of_coeff hq
  rw [(R.point_pullback hy b hH).2] at hm
  change R.ρ.f (b.f Q.val) ∈ closure {D.z} at hm
  change Order.coheight (G.b.f (R.ρ.f (b.f Q.val))) ≠ 1
  exact D.higher_of_specialization _ hm

def data : G.WeightData B I D.ideal where
  A := R.A
  J := R.J
  R := R.R
  point := R.point
  P := R.P
  ρ := R.ρ
  normal := R.normal
  H := R.H
  cartier := R.cartier
  effective := R.effective
  ample := R.ample
  locus := by rw [ideal,Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact R.locus
  τ := R.τ
  triangle := R.triangle
  floor := R.floor
  marked := R.marked
  generators := R.generators
  L := R.L
  fixed := R.fixed

def weight (P : Prime R.R.M) (f : T.F) : ℝ := ord P (R.R.c.pull (Z.ι f))

lemma order (P : Prime R.R.M) : R.L P = idealOrder I (R.weight P) :=
  R.fixed.orders P

lemma ordinary (P : Prime R.R.M) :
    R.weight P ∘ Z.ι.symm = fun f => (ord P (R.R.c.pull f) : ℝ) :=
  R.data.ordinary P

lemma positive [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {t : ℚ} (h : Positive Z B.val I t)
    {K L : Divisor R.R.M} (hk : IsCanonical K) (hK : PushesTo R.R.c K Z.K)
    (hL : PullsTo R.R.c (Z.K+Z.base.bareBoundary) L) (P : Prime R.R.M) :
    B.val (R.weight P) + (t:ℝ)*R.L P < 1 + K P - L P :=
  R.data.positive hp h hk hK hL P

lemma mark_divisors (t : ℚ) (ht : 0 ≤ t) :
    ∃ M : Divisor R.R.M, 0 ≤ M ∧ RationalDiv M ∧
      (∀ P : Prime R.R.M, M P = B.val (R.weight P) + (t:ℝ)*R.L P) ∧
      ∀ P, M P ≠ 0 → ¬Exceptional R.R.c P →
        ∃ A ∈ R.A, R.R.c.f P.val ∈ support A :=
  R.data.mark_divisors t ht

lemma avoids_floor (P : Prime R.R.M) (hp : R.R.d.f P.val ∈ D.V) :
    R.R.c.f P.val ≠ Z.S.val :=
  R.data.avoids_floor D.noPole P hp

/-- The marked boundary on the common resolution. -/
theorem weighted_boundary [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {t : ℚ} (ht : 0 ≤ t) (h : Positive Z B.val I t) :
    ∃ K Ω E L A : Divisor R.R.M, Dlt K Ω ∧ RationalDiv Ω ∧ (∀ x, SNCAt Ω x) ∧
      (∀ P, Ω P = 1 ↔ Exceptional R.R.c P) ∧
      PushesTo R.R.c K Z.K ∧ PullsTo R.R.c (Z.K+Z.base.bareBoundary) L ∧
      (∀ P, A P = B.val (R.weight P) + (t:ℝ)*R.L P) ∧
      0 ≤ E ∧ (∀ P, 0 < E P ↔ Exceptional R.R.c P) ∧
      (∀ P : Prime R.R.M, R.R.d.f P.val ∈ D.V → ¬Exceptional R.R.c P → Ω P = A P) ∧
      ∀ P : Prime R.R.M, R.R.d.f P.val ∈ D.V → (K+Ω-E) P = (L+A) P :=
  R.data.weighted_boundary D.noPole hp ht h

end WeightedResolution
end BCHM.Graphs.Generic.MarkedOpen
end
