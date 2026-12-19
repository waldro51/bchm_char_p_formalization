module

public import BCHM.Types.BasePointFree
import BCHM.Session4.StageRestrict
import BCHM.Session4.StagePoint
import BCHM.Session2.DilutionChoice
import BCHM.Session5.DesRank
import BCHM.Session5.Vertices
import BCHM.Session1.SystemsOrders
import BCHM.Session1.BBAffine
import BCHM.Session1.BBSections
import BCHM.Session4.ExPullback
import BCHM.Session4.Lower

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X}

/-- A general Cartier representative of a multiple of the base
polarization pulls to an effective divisor on the reduction graph.
Pushing it to the original variety and pulling it back changes it by an
effective divisor supported outside the distinguished graph open. -/
theorem graphAmpleComparison (R : Quotient π L) (hx : IsNormal X.S)
    (hf : QFactorial X) (H : Divisor R.Y) (hH : AmpleCartier R.v H) :
    ∃ (m : ℕ) (H' : Divisor R.Y) (D : Divisor X) (A B : Divisor R.W),
      0 < m ∧ LinEq H' (m • H) ∧ Cartier H' ∧
      QCartier D ∧ PullsTo R.a D A ∧ RestrictsCartier R.b H' B ∧
      0 ≤ A-B ∧ Disjoint (support (A-B)) (R.a.f ⁻¹' (R.V : Set X.S)) := by
  have hy := R.contraction.2.1
  obtain ⟨m,hm,hC,hgen⟩ := BB.affinePower (pointStructureIso R.point) hH
  let S := insert (genericPoint R.Y.S)
    ((NV.finiteExceptional R.a).image (fun P : Prime R.W => R.b P.val)).toFinset
  obtain ⟨H',hH'0,⟨s,_,hlin⟩,havoid⟩ := Dilution.avoidFinite hy (m • H)
    hC (BB.sectionSpace hy (m • H)) (fun _ h => h) (fun y => by
      obtain ⟨z,V,hyV,hz₀,hz,hVa,hsection⟩ := hgen y
      exact ⟨z,hz,(hsection y).mp hyV⟩) S
  have hH'C : Cartier H' := by
    rw [← sub_add_cancel H' (m • H)]
    exact cartier_add (fun x => ⟨⊤,s,trivial,hlin.1,fun P _ => hlin.2 P⟩) hC
  have hη : R.b (genericPoint R.W.S) ∉ support H' := by
    obtain ⟨x,hx⟩ := R.contraction.2.2.1 (genericPoint R.Y.S)
    have hη := (genericPoint_specializes x).map R.b.continuous
    rw [hx] at hη
    rw [(hη.antisymm (genericPoint_specializes _)).eq]
    exact havoid _ (Finset.mem_insert_self ..)
  obtain ⟨B,hB,_,hB0,hBs⟩ := properEffectiveCartier R.normal hy hH'C hH'0 hη
  obtain ⟨D,hD,_⟩ := pushforwardUnique R.a hx R.normal B
  have hDr : RationalDiv D := fun P => by
    obtain ⟨E,hE⟩ := (R.a.primeOver hx P).exists
    rw [← hD P E hE]
    exact ratOfQC ⟨1,one_pos,by simpa using hB.2.1⟩ E
  have hDq := qcOfRat hf hDr
  have hD0 : 0 ≤ D := by
    intro P
    obtain ⟨E,hE⟩ := (R.a.primeOver hx P).exists
    rw [← hD P E hE]
    exact hB0 E
  obtain ⟨A,hA,_,hA'⟩ := pullbackExists hx R.normal R.a D (qCartierReal hDq)
  have hA0 := effectivePullback R.a hx R.normal D A (qCartierReal hDq) hD0 hA
  have hret (P : Prime R.W) (hP : ¬ Exceptional R.a P) : A P = B P := by
    let Q : Prime X := ⟨_,not_not.mp hP⟩
    exact (hA' Q P rfl).trans (hD Q P rfl).symm
  have hdiff : 0 ≤ A-B := by
    intro P
    change 0 ≤ (A-B) P
    by_cases hex : Exceptional R.a P
    · have hb : B P = 0 := by
        by_contra hne
        apply havoid (R.b P.val) (Finset.mem_insert_of_mem
          ((Set.Finite.mem_toFinset _).mpr ⟨P,hex,rfl⟩))
        change P.val ∈ R.b ⁻¹' support H'
        rw [← hBs]
        exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hne,subset_closure rfl⟩
      rw [Finsupp.sub_apply,hb,sub_zero]
      exact hA0 P
    rw [Finsupp.sub_apply,hret P hex,sub_self]
  refine ⟨m,H',D,A,B,hm,⟨s,hlin⟩,hH'C,hDq,hA,hB,hdiff,Set.disjoint_left.mpr ?_⟩
  intro x hxA hxV
  obtain ⟨E,hE,hxE⟩ := Set.mem_iUnion₂.mp hxA
  have hEV : R.a.f E.val ∈ R.V :=
    ((specializes_iff_mem_closure.mpr hxE).map R.a.f.continuous).mem_open R.V.isOpen hxV
  have he : ¬ Exceptional R.a E := by
    exact fun h => h (primeOfIso R.a E ⟨R.V,hEV,R.openGraph.1⟩)
  exact Finsupp.mem_support_iff.mp hE (by rw [Finsupp.sub_apply,hret E he,sub_self])

end BCHM.BPF
end
