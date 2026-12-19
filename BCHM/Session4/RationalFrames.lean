module

public import BCHM.Types.BasePointFree
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import Mathlib.Tactic.FieldSimp

/-! Rational sections and comparison of two systems of local frames on
an integral cover. The schemes carrying the original line bundles need
not be integral. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {S T Z B : Scheme.{u}} [IsIntegral T]
  {L : Line S} {P : Line Z} {g : T ⟶ S} {f : T ⟶ Z} {m n : ℕ}

/-- A nonzero rational section of a positive tensor power, recorded
in the charts of the line bundle before pulling back. The values on
empty charts can be set to one. -/
structure RationalFrames (L : Line S) (g : T ⟶ S) (m : ℕ) where
  weight : L.I → T.functionField
  ne : ∀ i, weight i ≠ 0
  trans : ∀ i j x, ∀ hi : g x ∈ L.V i, ∀ hj : g x ∈ L.V j,
    weight i = (algebraMap (T.presheaf.stalk x) T.functionField
      (g.stalkMap x (S.presheaf.germ (L.V i ⊓ L.V j) (g x) ⟨hi,hj⟩ (L.u i j).val)))^m * weight j

namespace RationalFrames

/-- On each common chart the quotient of the two rational sections
is a unit. -/
def SameOrders (r : RationalFrames L g m) (s : RationalFrames P f m) : Prop :=
  ∀ i j x, g x ∈ L.V i → f x ∈ P.V j →
    ∃ u : T.presheaf.stalk x, IsUnit u ∧
      algebraMap _ T.functionField u = r.weight i / s.weight j

omit [IsIntegral T] in
private theorem chart (g : T ⟶ S) (L : Line S) (x : T) : ∃ i, g x ∈ L.V i := by
  apply Opens.mem_iSup.mp
  rw [L.cover]
  trivial

theorem sectionOfRegular (O : T.Opens) (a : T.functionField)
    (h : ∀ x : T, x ∈ O → ∃ u : T.presheaf.stalk x, algebraMap _ T.functionField u = a) :
    ∃ w : Γ(T,O), ∀ x : T, ∀ hx : x ∈ O,
        algebraMap (T.presheaf.stalk x) T.functionField (T.presheaf.germ O x hx w) = a := by
  by_cases ho : Nonempty O
  · obtain ⟨w,hw⟩ := exists_germToFunctionField_eq_of_forall_mem_range T O a
      (fun x => h x x.property)
    exact ⟨w,fun x hx => (T.algebraMap_germ_eq_germToFunctionField hx _).trans hw⟩
  · exact ⟨0,fun x hx => (ho ⟨⟨x,hx⟩⟩).elim⟩

set_option backward.isDefEq.respectTransparency false in
private theorem scalar (s : RationalFrames P f m) (O : T.Opens)
    (x : T) (hx : x ∈ O) (h : Generates P f n O) :
    ∃ a : T.functionField, (∀ j y, y ∈ O → f y ∈ P.V j →
        ∃ t : T.presheaf.stalk y, algebraMap _ T.functionField t = a * s.weight j ^ n) ∧
      ∃ j, f x ∈ P.V j ∧ ∃ t : T.presheaf.stalk x, IsUnit t ∧
        algebraMap _ T.functionField t = a * s.weight j ^ n := by
  obtain ⟨w,hw,j,hj,hu⟩ := h x hx
  let V (l : P.I) := O ⊓ f ⁻¹ᵁ P.V l
  let b (l : P.I) (y : T) (hy : y ∈ V l) :=
    algebraMap (T.presheaf.stalk y) T.functionField (T.presheaf.germ (V l) y hy (w l))
  have hb (l : P.I) (y : T) (hy : y ∈ V l) (hz : genericPoint T ∈ V l) :
      b l y hy = b l (genericPoint T) hz := by
    have : Nonempty (V l) := ⟨⟨y,hy⟩⟩
    dsimp only [b]
    rw [T.algebraMap_germ_eq_germToFunctionField hy,
        T.algebraMap_germ_eq_germToFunctionField hz]
  let a := b j x hj ^ m / s.weight j ^ n
  refine ⟨a,fun i y hy hi => ?_,j,hj.2,_,hu.pow m,?_⟩
  · have hη : genericPoint T ∈ V i :=
      (genericPoint_specializes y).mem_open (V i).isOpen ⟨hy,hi⟩
    have hη' : genericPoint T ∈ V j :=
      (genericPoint_specializes x).mem_open (V j).isOpen hj
    refine ⟨(T.presheaf.germ (V i) y ⟨hy,hi⟩ (w i))^m,?_⟩
    rw [map_pow]
    change b i y ⟨hy,hi⟩ ^ m = a * s.weight i ^ n
    dsimp only [a]
    rw [hb i y _ hη,hb j x hj hη',s.trans i j _ hη.2 hη'.2]
    dsimp only [b]
    erw [hw i j _ hη.1 hη.2 hη'.2,map_mul,map_pow,mul_pow,mul_pow,← pow_mul,
      ← pow_mul,Nat.mul_comm n m]
    field_simp [s.ne j]
    rfl
  · rw [map_pow]
    exact (div_mul_cancel₀ _ (pow_ne_zero n (s.ne j))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Generation passes between lines with proportional rational
trivializations. This comparison works on arbitrary open subsets. -/
theorem compare {r : RationalFrames L g m} {s : RationalFrames P f m}
    (he : r.SameOrders s) {O : T.Opens} (h : Generates P f n O) :
    Generates L g (m*n) O := by
  intro x hx
  obtain ⟨a,ha,j,hj,t,ht,ht'⟩ := scalar s O x hx h
  have step (i : L.I) (l : P.I) (y : T) (hi : g y ∈ L.V i) (hl : f y ∈ P.V l)
      (c : T.presheaf.stalk y) (hc : algebraMap _ T.functionField c = a * s.weight l ^ n) :
      ∃ z : T.presheaf.stalk y, algebraMap _ T.functionField z = a * r.weight i ^ n ∧
        (IsUnit c → IsUnit z) := by
    obtain ⟨u,hu,hu'⟩ := he i l y hi hl
    refine ⟨c * u^n,?_,fun hunit => hunit.mul (hu.pow n)⟩
    rw [map_mul,map_pow,hc,hu',div_pow]
    field_simp [s.ne l]
  let V (i : L.I) := O ⊓ g ⁻¹ᵁ L.V i
  have reg (i : L.I) (y : T) (hy : y ∈ V i) :
      ∃ z : T.presheaf.stalk y, algebraMap _ T.functionField z = a * r.weight i ^ n := by
    obtain ⟨l,hl⟩ := chart f P y
    obtain ⟨c,hc⟩ := ha l y hy.1 hl
    obtain ⟨z,hz,_⟩ := step i l y hy.2 hl c hc
    exact ⟨z,hz⟩
  choose w hw using fun i => sectionOfRegular (V i) _ (reg i)
  obtain ⟨i,hi⟩ := chart g L x
  refine ⟨w,fun l v y hy hl hv => ?_,i,⟨hx,hi⟩,?_⟩
  · apply IsFractionRing.injective _ T.functionField
    erw [hw l y ⟨hy,hl⟩,map_mul,map_pow,hw v y ⟨hy,hv⟩,r.trans l v y hl hv,
      mul_pow,← pow_mul]
    exact mul_left_comm _ _ _
  · obtain ⟨z,hz,hu⟩ := step i j x hi hj t ht'
    exact (IsFractionRing.injective _ T.functionField
      ((hw i x ⟨hx,hi⟩).trans hz.symm)).symm ▸ hu ht

end RationalFrames
end BCHM.BPF
end
