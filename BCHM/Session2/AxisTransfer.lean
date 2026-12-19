module

public import BCHM.Types.Comparison
import BCHM.Session2.Sections
import BCHM.Session2.Coefficients
import BCHM.Session2.LocalOrders
import BCHM.Session2.ResolutionPencilField
import BCHM.Session2.WallSubtract
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExPullback
import BCHM.Divisors

/-! Transport of a fixed family of generators across a common graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open Session1
variable {k : Type u} [Field k] {X Y Z : Variety k} {n r : ℕ}
  {A : Divisor X} {B : Divisor Y} {M : Divisor Z}

def Spans (A : Divisor X) (n : ℕ) (s : Fin r → X.F) : Prop :=
  (∀ i, IsSection A ⊤ n (s i)) ∧ ∀ x, ∃ i, GeneratesAt A n (s i) x

theorem Spans.restrict {s : Fin r → X.F} (hs : Spans A n s) (hx : IsNormal X.S)
    (π : Y.S ⟶ X.S) (h : Restriction π A B) (u : Fin r → Y.F)
    (hu : ∀ i, RestrictsFunction π (s i) (u i))
    (hne : ∀ i y, GeneratesAt A n (s i) (π y) → u i ≠ 0) : Spans B n u := by
  constructor
  · intro i
    by_cases hi : u i = 0
    · exact sectionOn.mpr fun _ _ => .inl hi
    exact (PencilReturn.transferSections hx h hi (hu i) (hs.1 i)).1
  intro y
  obtain ⟨i,hi⟩ := hs.2 (π y)
  exact ⟨i,(PencilReturn.transferSections hx h (hne i y hi) (hu i) (hs.1 i)).2 y hi⟩

theorem generateIff {s : X.F} {D : Divisor X} (h : Principal D s) (x : X.S) :
    GeneratesAt A n s x ↔ x ∉ support (n • A + D) := by
  constructor
  · rintro ⟨_,V,hV,he⟩ hx
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
    rw [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,h.2] at hP
    exact hP ((add_comm _ _).trans (he P ((specializes_iff_mem_closure.mpr hx).mem_open V.isOpen hV)))
  intro hx
  refine ⟨h.1,⟨(support (n • A + D))ᶜ,(Graphs.support_closed _).isOpen_compl⟩,hx,fun P hP => ?_⟩
  have he : (n • A + D) P = 0 := by_contra fun he => hP (Graphs.support_of_coeff he)
  rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,h.2,add_comm] at he
  exact he

theorem generatePull (a : Modification Z X) (hx : IsNormal X.S) (hz : IsNormal Z.S)
    (ha : QCartier A) (hm : PullsTo a A M) {s : X.F} (h : IsSection A ⊤ n s) (x : Z.S) :
    GeneratesAt A n s (a.f x) ↔ GeneratesAt M n (a.pull s) x := by
  by_cases he : s = 0
  · simp [GeneratesAt,he]
  obtain ⟨D,hD,_⟩ := principalExists s he
  obtain ⟨R,hR,_⟩ := principalExists (a.pull s) ((map_ne_zero _).mpr he)
  have hp : PullsTo a (n • A+D) (n • M+R) := by
    intro P
    have h₁ := coeffSmul (hm P) (n:ℝ)
    rw [Nat.cast_smul_eq_nsmul] at h₁
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hR.2]
    exact coeffAdd h₁ (EquationOn.pullCoeff (V := ⊤) ⟨he,fun Q _ => hD.2 Q⟩ a P trivial)
  have hq : QCartier D := ⟨1,one_pos,by rw [one_smul];exact fun _ => ⟨⊤,s,trivial,he,fun P _ => hD.2 P⟩⟩
  have hn : 0 ≤ n • A+D := by
    intro P
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hD.2,add_comm]
    exact (unroundedSectionTest _ _ _ _ he).mp h P trivial
  rw [generateIff hD,generateIff hR,
    Graphs.pull_support_eq hx hz (WallCompare.addIndex (WallCompare.scaleIndex ha n) hq) hn hp]
  rfl

theorem Spans.across {s : Fin r → X.F} (hs : Spans A n s)
    (a : Modification Z X) (b : Modification Z Y)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    (ha : QCartier A) (hb : QCartier B) (hm : PullsTo a A M) (hm' : PullsTo b B M)
    {u : Fin r → Y.F} (he : ∀ i, a.pull (s i) = b.pull (u i)) : Spans B n u := by
  have hu (i) : IsSection B ⊤ n (u i) := by
    by_cases hi : u i = 0
    · exact sectionOn.mpr fun _ _ => .inl hi
    have hs' : s i ≠ 0 := fun h => ((map_ne_zero b.pull).mpr hi) ((he i).symm.trans (by simp [h]))
    refine (unroundedSectionTest _ _ _ _ hi).mpr fun P _ => ?_
    obtain ⟨Q,hQ⟩ := (b.primeOver hy P).exists
    have ht := pulledSectionOrder hx hz a Q _ ha (hm Q) n (sectionOn.mp (hs.1 i) _ trivial) hs'
    rwa [he,b.ord_pull hy hz Q P hQ,hm'.pushesTo hy hz P Q hQ] at ht
  refine ⟨hu,fun y => ?_⟩
  obtain ⟨z,rfl⟩ := Resolution.surjective b y
  obtain ⟨i,hi⟩ := hs.2 (a.f z)
  refine ⟨i,(generatePull b hy hz hb hm' (hu i) z).mpr ?_⟩
  rw [← he]
  exact (generatePull a hx hz ha hm (hs.1 i) z).mp hi

end BCHM.Comparison.Axis
end
