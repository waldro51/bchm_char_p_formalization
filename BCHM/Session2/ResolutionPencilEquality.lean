module

public import BCHM.Session2.ResolutionPencilAchieve
import BCHM.Session2.ResolutionPencilTransport
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.OpenModel
import BCHM.Session1.Linear
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Compare the two polarizations on the normal graph. An extension of
the first projection to a projective modification realizes each prime
on the graph as one of the tests in the pencil comparison. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilGraph
open Session3
variable {k : Type u} [Field k] {X Y Z W U R F V : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
  {G : Cut C} {B : Pencil J} {T : PencilModel B G}

theorem coeffOpen (c : Modification F R) (b : Modification V X) (i : R.S ⟶ X.S)
    (l : F.S ⟶ V.S) [IsOpenImmersion i] [IsOpenImmersion l] (h : l ≫ b.f = c.f ≫ i)
    {H : Divisor X} {P : Prime F} {x : ℝ} (hx : PullbackCoeff b H (Open.prime l P) x) :
    PullbackCoeff c (Open.divisor i H) P x := by
  have := Open.dominant i
  have := Open.dominant l
  obtain ⟨A,n,u,f,ha,hf,he,hx⟩ := hx
  refine ⟨i ⁻¹ᵁ A,n,u,fun m => dominantFunctionFieldMap i (f m),?_,
    fun m => (map_ne_zero _).mpr (hf m),?_,?_⟩
  · change (c.f ≫ i) P.val ∈ A
    rw [← h]; exact ha
  · intro Q hQ
    simp only [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact he (Open.prime i Q) hQ
  · simp only [Open.pull_square c b i l h,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hx

theorem equal (hb : B.Properties) (ht : T.Compares)
    (O : B.V.S.affineOpens) (j : Z.S ⟶ B.V.S) [IsOpenImmersion j]
    (ho : Set.range j = (O.1 : Set B.V.S))
    (a : Modification Y Z) (ha : Small a) (hy : IsNormal Y.S)
    (e : B.Y.F ≃+* Y.F) (he : ∀ t, RestrictsFunction (a.f ≫ j) t (e (B.f.pull t)))
    {A : Divisor Y} (hq : QCartier A) (hp : Ample a.f A)
    (hP : ∀ (P : Prime B.Y) (Q : Prime Y), B.f.f P.val = j (a.f Q.val) → B.P P = A Q)
    {L : Prime Y} (hL : B.f.f B.E.val = j (a.f L.val)) (h0 : A L = 0) (ν : Normalization L U) {H : Divisor U}
    (hr : Restriction ν.ι A H) (σ : T.U.F ≃+* U.F)
    (hσ : ∀ t s, RestrictsFunction T.ν.ι t s → RestrictsFunction ν.ι (e t) (σ s))
    (i : R.S ⟶ T.R.T.S) [IsOpenImmersion i] [IsDominant i]
    (hi : i ≫ T.R.T.toSpec = R.toSpec) (hi' : Set.range i = T.π ⁻¹' Set.range j)
    (c : Modification F R) (d : Modification F U) (hf : IsNormal F.S)
    (hcd : ∀ s, c.pull (dominantFunctionFieldMap i (T.field s)) = d.pull (σ s))
    {M : Divisor F} (hM : PullsTo d H M) : PullsTo c (Open.divisor i T.H) M := by
  obtain ⟨V,b,l,hV,hl,hl'⟩ := Open.extend i hi c hf
  have := Open.dominant l
  have hz := normal j B.gw.1
  have hsec (m : ℕ) (t : B.Y.F) := sections B.gw.1 hz hb.2.1 ha he hP ho m t
  have htq := Session1.ampleReal T.ample
  intro P
  let Q := Open.prime l P
  obtain ⟨x,hx⟩ := (pullbackCoeffUnique T.R.normal hV b Q _ htq).exists
  have hv : T.π (b.f Q.val) ∈ O.1 := by
    change T.π ((l ≫ b.f) P.val) ∈ (O.1 : Set B.V.S)
    rw [hl',Scheme.Hom.comp_apply,← ho]
    exact (show i (c.f P.val) ∈ T.π ⁻¹' Set.range j by rw [← hi'];exact Set.mem_range_self _)
  have h := ht V hV b Q O hv x hx 1 one_pos
  have ho' (s : T.U.F) : ord Q (b.pull (T.field s)) = ord P (d.pull (σ s)) := by
    rw [← hcd,Open.pull_square c b i l hl',ord,ord,
      ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl
  have lo : -(M P) ≤ -x := by
    apply h.2
    rintro _ ⟨m,t,s,hm,_,hs,hr',hs0,rfl⟩
    rw [ho']
    exact lower hy hr d hf P (hM P) hm ((hsec _ _).mp hs) (hσ _ _ hr')
      ((map_ne_zero _).mpr hs0)
  obtain ⟨m,t,s,hm,ht,hs,hs0,heq⟩ :=
    achieved hy a.f (affine j ho) hq hp h0 hr d hf P (hM P)
  obtain ⟨t,rfl⟩ := e.surjective t
  have hreg : Reg B.E.val t := by
    have h' : Reg L.val (e t) := by
      rw [← ν.generic]
      obtain ⟨r,hr,_⟩ := hs
      exact ⟨r,hr⟩
    have := primeDVR B.gx.1 B.E
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
    have := primeDVR hy L
    change 0 ≤ ord B.E t
    rw [order B.gw.1 hz hb.2.1 ha he hL]
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp h'
  obtain ⟨u,hu⟩ := restrictOfReg T.ν hreg
  have hu' := restrictUnique (hσ _ _ hu) hs
  have hu0 : u ≠ 0 := fun hz => hs0 (by rw [← hu',hz,map_zero])
  have up : -x ≤ -(M P) := by
    apply h.1
    exact ⟨m,t,u,hm,one_dvd _,(hsec m t).mpr ht,hu,hu0,by rw [ho',hu',heq]⟩
  have heq' : M P = x := by linarith
  rw [heq']
  exact coeffOpen c b i l hl' hx

end BCHM.Comparison.PencilGraph
end
end
