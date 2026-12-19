module
public import BCHM.Session3.ValWeightDilution
public import BCHM.Session3.ValMarkedWeight
public import BCHM.Session3.GMainPencilOrders
import BCHM.Session3.GraphPerturbation
import BCHM.Session3.GraphAdjoint
import BCHM.Session5.Vertices
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The bare slope and the principal markings furnish a principal
adjoint correction. Off the floor it is exactly the required weighted
sum of the orders of the marked functions and the general members. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Comparison
variable {k : Type u} [Field k] {X T : Variety k}

private theorem qprincipal_orders {n : ℕ} (b : T.F ≃+* X.F) (f : Fin n → T.F)
    (hf : ∀ i, f i ≠ 0) (q : Fin n → ℚ) :
    ∃ D : Divisor X, QPrincipal D ∧
      ∀ P, D P = ∑ i, (q i : ℝ) * (ord P (b (f i)) : ℝ) := by
  choose D hD using fun i => (principalExists _ ((map_ne_zero b).mpr (hf i))).exists
  have hd (i) : QPrincipal (D i) := ⟨1,_,one_pos,by simpa using hD i⟩
  have hsum (s : Finset (Fin n)) : QPrincipal (∑ i ∈ s, (q i : ℝ) • D i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨1,1,one_pos,one_ne_zero,fun P => by simp [ord]⟩
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact qprincipal_sum (qprincipal_scale (hd a) (q a)) ih
  refine ⟨_,hsum Finset.univ,fun P => ?_⟩
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg ((q i : ℝ) * ·) ((hD i).2 P)

namespace MarkedOpen
variable {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {Ω₀ : Type u} [Field Ω₀] {χ : T.F → Ω₀} {D : MarkedOpen Z G χ} {B : Marks Z} {I : Finset T.F}

structure MarkedBoundary (R : WeightedResolution D B I) (t : ℚ) where
  K : Divisor R.R.M
  Ω : Divisor R.R.M
  E : Divisor R.R.M
  A : Divisor R.R.M
  dlt : Dlt K Ω
  rat : RationalDiv Ω
  floor : ∀ P, Ω P = 1 ↔ Exceptional R.R.c P
  effective : 0 ≤ E
  support : ∀ P, 0 < E P ↔ Exceptional R.R.c P
  correction : QPrincipal A
  adjoint : ∀ P : Prime R.R.M, R.R.d.f P.val ∈ D.V → (K+Ω-E) P = A P
  n : ℕ
  g : Fin n → T.F
  length : 0 < n
  general : ∀ i, g i ∈ spanOf T I ∧ g i ≠ 0 ∧ ∀ P, 0 ≤ R.weight P (g i)
  bound : ∀ P : Prime R.R.M, R.R.d.f P.val ∈ D.V → Ω P ≠ 1 →
    B.val (R.weight P) + ((t:ℝ)/n) * ∑ i, R.weight P (g i) = Ω P
  minimum : ∀ P, Ω P = 1 → ∀ i, R.weight P (g i) = idealOrder I (R.weight P)

namespace WeightedResolution
variable (R : WeightedResolution D B I)

theorem representatives [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K Ω : Divisor R.R.M} (hd : Dlt K Ω) (hs : ∀ x, SNCAt Ω x)
    (hz : 0 ∉ I) {t : ℚ} (ht : 0 < t) :
    ∃ (n : ℕ) (g : Fin n → T.F) (A : Fin n → Divisor R.R.M), 0 < n ∧
      (∀ i, g i ∈ spanOf T I ∧ 0 ≤ A i ∧ Principal (A i + R.L) (R.R.c.pull (Z.ι (g i)))) ∧
      (∀ P : Prime R.R.M, Ω P = 1 → ∀ i, R.weight P (g i) = idealOrder I (R.weight P)) ∧
      let H := ((t:ℝ)/n) • ∑ i, A i
      Dlt K (Ω+H) ∧ RationalDiv H ∧ (∀ P, (Ω+H) P = 1 ↔ Ω P = 1) ∧
      Dilution.QLinEq H ((t:ℝ) • (-R.L)) :=
  R.data.representatives hp hd hs hz ht

theorem charged_boundary [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {t : ℚ} (ht : 0 < t) (h : Positive Z B.val I t) (hz : 0 ∉ I) :
    Nonempty (MarkedBoundary R t) := by
  obtain ⟨K,Ω,E,L,A,hd,hr,hs,hfloor,_,hL,hA,he,he',hbase,hform⟩ :=
    R.weighted_boundary hp ht.le h
  obtain ⟨n,g,V,hn,hg,hmin,hD,hT,hfloor',_⟩ := R.representatives hp hd hs hz ht
  let b := Z.ι.trans R.R.c.pull
  let H := ((t:ℝ)/n) • ∑ i, V i
  have hq : QPrincipal (Z.K+Z.base.bareBoundary) := by
    obtain ⟨_,m,hm,f,hf⟩ := Z.slope
    refine ⟨m,f,hm,?_⟩
    rw [Graphs.Chart.bareBoundary,sub_smul,one_smul,← add_sub_assoc]
    simpa only [add_zero] using hf
  have hnz (i) : g i ≠ 0 := (map_ne_zero b).mp (hg i).2.2.1
  obtain ⟨L₁,h₁,he₁⟩ := qprincipal_orders b B.f (fun i => (B.regular i).2) B.e
  obtain ⟨L₂,h₂,he₂⟩ := qprincipal_orders b g hnz (fun _ => t/n)
  have h₃ : QPrincipal (L + (L₁+L₂)) :=
    qprincipal_sum (qprincipal_pull R.R.c Z.base.barePair.1 hq hL) (qprincipal_sum h₁ h₂)
  have hsum (P) : B.val (R.weight P) + ((t:ℝ)/n) * ∑ i, R.weight P (g i) =
      (L₁+L₂) P := by
    rw [Finsupp.add_apply,he₁,he₂,Finset.mul_sum]
    simp only [Rat.cast_div,Rat.cast_natCast]
    rfl
  have hcoeff (P) : (A+H) P = (L₁+L₂) P := by
    have hgp (i) : R.weight P (g i) = V i P + R.L P := ((hg i).2.2.2 P).symm
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← hsum,Finsupp.add_apply,hA]
    simp only [H,Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply,hgp,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    <;> ring
  refine ⟨⟨K,Ω+H,E,_,hD,Session5.ratAdd hr hT,fun P => (hfloor' P).trans (hfloor P),
    he,he',h₃,?_,n,g,hn,?_,?_,fun P hP => hmin P ((hfloor' P).mp hP)⟩⟩
  · intro P hP
    rw [show K+(Ω+H)-E = K+Ω-E+H by abel,Finsupp.add_apply,hform P hP]
    calc
      _ = L P + (A+H) P := by simp only [Finsupp.add_apply,add_assoc]
      _ = _ := by rw [hcoeff];rfl
  · intro i
    refine ⟨(hg i).1,hnz i,fun P => ?_⟩
    exact (add_nonneg ((hg i).2.1 P) (R.fixed.effective P)).trans_eq ((hg i).2.2.2 P)
  · intro P hP hP'
    have nex := mt ((hfloor' P).trans (hfloor P)).mpr hP'
    rw [hsum,← hcoeff,Finsupp.add_apply,Finsupp.add_apply,hbase P hP nex]

end WeightedResolution
end MarkedOpen
end BCHM.Graphs.Generic
end
