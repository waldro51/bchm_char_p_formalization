module

public import BCHM.Session1.SystemsIndexEstimates
public import BCHM.Session1.SystemsIndexAdjoint
public import BCHM.Session1.BoundedGeneration
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.SystemsShift
import BCHM.Session1.FrameRelations
import BCHM.Session5.MovNef
import BCHM.Session5.DimCurve
import Mathlib.Tactic.Positivity

/-!
Numerical estimates on a regular model embedded by H. The only
quantities needed for the matrix bound are the top degree, the mixed
degree of the adjoint, and the total degree of the exceptional primes.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {W : Variety k}
    {H L R B : Divisor W} {n N p : ℕ} {s : Fin N → W.F} {x : W.S} {C : ℝ}

theorem prime_lower (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+1)) (hs : Embedding H s) (Q : Prime W) :
    1 ≤ slice hw I H Q.divisor := by
  obtain ⟨m,u,hu,hu',hm⟩ := GrowthBound.primeCost hw.normal hp hw I hs Q
  refine le_trans ?_ hm
  suffices 0 < m by exact_mod_cast (show 1 ≤ m from this)
  by_contra! hm0
  have h (P : Prime W) : Q.divisor P ≤ (ord P u:ℝ) := by
    have h := (unroundedSectionTest _ _ _ _ hu).mp hu' P trivial
    rw [Nat.eq_zero_of_le_zero hm0,zero_smul,zero_sub,Nat.cast_one,one_mul,
      Finsupp.neg_apply,← sub_eq_add_neg] at h
    exact sub_nonneg.mp h
  have hh (P : Prime W) : 0 ≤ ord P u := by
    have hq : (0:ℝ) ≤ Q.divisor P := by
      simp [Prime.divisor,Finsupp.single_apply];split <;> simp
    exact_mod_cast hq.trans (h P)
  obtain ⟨a,ha⟩ := Dimension.CurveTheory.constantOfRegular hp hw.normal u hh
  have he : u ∈ Submodule.span k ({1} : Set W.F) :=
    Submodule.mem_span_singleton.mpr ⟨a,by simp [Algebra.smul_def,ha]⟩
  have hz := (constantPrincipal u he hu).2 Q
  have hd := h Q
  rw [Prime.divisor,Finsupp.single_eq_same,← hz,Finsupp.zero_apply] at hd
  exact one_pos.not_ge hd

theorem volume_lower (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+1)) (hs : Embedding H s) :
    1 ≤ I.value (fun _ => H) := by
  have he : CanEmbed (complete H 1) H := ⟨_,_,hs,by
    rintro _ ⟨i,rfl⟩;exact (hs.2.1 i).2⟩
  have h := GrowthBound.mixedDegree hw.normal hp hw I he he
  rwa [show Fin.cons H (fun _ : Fin n => H) = fun _ => H by
    funext j;refine Fin.cases ?_ (fun i => ?_) j <;> simp] at h

theorem free_nef (hw : IsNormal W.S) (hc : Cartier R)
    (hg : Generation.Free R) : AbsNef R := by
  refine ⟨realCartier hc,fun T => ?_⟩
  obtain ⟨s,hs,h⟩ := hg (T.f (genericPoint T.T.S))
  exact NV.sectionDegree hw T hc hs h

theorem embedding_nef (hw : IsNormal W.S) (hs : Embedding H s) : AbsNef H := by
  apply free_nef hw hs.1
  intro y
  obtain ⟨i,hi⟩ := hs.2.2.1 y
  exact ⟨_,(hs.2.1 i).2,hi⟩

variable [CharP k p]

theorem adjoint_generated (h : p.Prime) (hw : Graphs.Regular W)
    (hp : IsHProjective W.toSpec) (I : IntersectionForm W (n+2))
    (hs : Embedding H s) (hk : IsCanonical L)
    (hb : B = 0 ∨ ∃ Q : Prime W, B = Q.divisor ∧ x = Q.val) :
    ∃ z ∈ complete (L+B+(n+3) • H) 1, GeneratesAt (L+B+(n+3) • H) 1 z x := by
  have hc : Cartier B := by
    rcases hb with rfl|⟨Q,rfl,_⟩
    · simpa using Generation.cartier_nat hs.1 0
    exact hw.integralCartier _ (integralPrime _)
  have hd := cartier_add (hw.integralCartier _ (integralCanonical hk)) hc
  refine generate_of_powers h hw hk (Generation.cartier_nat hs.1 _) hb ?_
  filter_upwards [asymptotic_generation h hw.normal I.dimension hs
    (GrowthBound.ample hp hs) hd] with e he
  exact he x

theorem adjoint_free (h : p.Prime) (hw : Graphs.Regular W)
    (hp : IsHProjective W.toSpec) (I : IntersectionForm W (n+2))
    (hs : Embedding H s) (hk : IsCanonical L) :
    Generation.Free (L+(n+3) • H) := by
  intro y
  simpa using adjoint_generated (B := 0) (x := y) h hw hp I hs hk (.inl rfl)


def gramBound (n C : ℕ) := (1+(n+3))^2 * (6 * ((n+2).factorial*C)^2)

theorem model_estimates {C : ℕ} (h : p.Prime) (hw : Graphs.Regular W)
    (hp : IsHProjective W.toSpec) (I : IntersectionForm W (n+2))
    (hs : Embedding H s) (hk : IsCanonical L)
    (hv : I.value (fun _ => H) ≤ C)
    (hr : slice hw I H (L+(n+3) • H) ≤ C)
    (E : Finset (Prime W)) (he : ∑ Q ∈ E, slice hw I H Q.divisor ≤ C) :
    E.card ≤ C ∧
    (∀ A ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W)),
      ∀ B ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W)),
        |row hw I H A B| ≤ gramBound n C) ∧
    (∃ z ∈ complete (L+(n+3+C) • H) 1, z ≠ 0) ∧
    ∀ Q ∈ E, ∃ z ∈ complete ((n+3+C) • H-Q.divisor) 1, z ≠ 0 := by
  have hlow (Q : Prime W) := prime_lower hw hp I hs Q
  have hpos (Q : Prime W) := zero_le_one.trans (hlow Q)
  have htotal (Q) (hQ : Q ∈ E) : slice hw I H Q.divisor ≤ C :=
    (Finset.single_le_sum (f := fun R : Prime W => slice hw I H R.divisor)
      (fun R _ => hpos R) hQ).trans he
  let R := L+(n+3) • H
  have hc : Cartier R := cartier_add (hw.integralCartier _ (integralCanonical hk))
    (Generation.cartier_nat hs.1 _)
  have ha := GrowthBound.ample hp hs
  have hf := adjoint_free h hw hp I hs hk
  have hn := free_nef hw.normal hc hf
  obtain ⟨i,hi⟩ := hs.2.2.1 (genericPoint W.S)
  refine ⟨?_,?_,?_,?_⟩
  · have h₁ := Finset.sum_le_sum (s := E) (fun Q _ => hlow Q)
    have h₂ := h₁.trans he
    simpa using h₂
  · intro A hA B hB
    have haug (Q : Prime W) (hQ : Q ∈ E) : |slice hw I H Q.divisor| ≤ (C:ℝ) ∧
        0 ≤ row hw I H Q.divisor (R + Q.divisor) := by
      refine ⟨by rw [abs_of_nonneg (hpos Q)];exact htotal Q hQ,?_⟩
      have hg := adjoint_generated (B := Q.divisor) (x := Q.val) h hw hp I hs hk
        (Or.inr ⟨Q,rfl,rfl⟩)
      rw [add_right_comm] at hg
      exact adjoint_prime hw hp I ha hs.1 (cartier_add hc
        (hw.integralCartier _ (integralPrime _))) Q hg
    simpa only [gramBound,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
      using row_bounds (n := n) (C := C) (c := n+3) (R := R) hw hp I ha hs.1
        (embedding_nef hw.normal hs) (volume_lower hw hp I hs) hv rfl hn hr E haug A B hA hB
  · obtain ⟨z,hz,hz'⟩ := hf (genericPoint W.S)
    rw [add_smul,← add_assoc]
    exact ⟨_,GrowthBound.multiply hz (GrowthBound.power (hs.2.1 i).2 C),
      mul_ne_zero hz'.1 (pow_ne_zero _ hi.1)⟩
  intro Q hQ
  obtain ⟨e,z,hz,hz',he'⟩ := GrowthBound.primeCost hw.normal hp hw I hs Q
  have heC : e ≤ C := Nat.cast_le.mp (he'.trans (htotal Q hQ))
  have hle : e ≤ n+3+C := by omega
  have h := GrowthBound.multiply hz' (GrowthBound.power (hs.2.1 i).2 (n+3+C-e))
  rw [sub_add_eq_add_sub,← add_smul,Nat.add_sub_of_le hle] at h
  exact ⟨_,h,mul_ne_zero hz (pow_ne_zero _ hi.1)⟩

end BCHM.Bounded.Index
end
