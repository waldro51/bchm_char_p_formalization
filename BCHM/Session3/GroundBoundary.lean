module
public import BCHM.Session3.GroundPrimes
public import BCHM.Session3.GraphAdjoint
import BCHM.Session5.FieldLift
import BCHM.Session5.FieldParameters
import BCHM.Session5.FieldGeometry
import BCHM.Session5.FieldTensor
import BCHM.Session4.GroundPositive

/-! Transport the log smooth starting model and the effective exceptional
part of its adjoint to the enlarged field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Ground
open Session4.Ground NV.ScalarExtension Comparison Graphs
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X W : Variety k} {Y Z : Variety Ω} (R : Change X Y) (C : Change W Z)
  {K B E H : Divisor X}

theorem qprincipal (h : QPrincipal H) : QPrincipal (R.pull H) := by
  obtain ⟨m,t,hm,ht⟩ := h
  refine ⟨m,R.i t,hm,(map_ne_zero_iff _ R.i.injective).mpr ht.1,fun Q => ?_⟩
  rw [← map_nsmul]
  exact R.frames _ Q t ⟨⊤,trivial,ht.1,fun P _ => ht.2 P⟩

theorem rational (h : RationalDiv B) : RationalDiv (R.pull B) := by
  intro Q
  rcases R.primeImage Q with he|he
  · exact ⟨0,by rw [R.divisors.generic _ Q he,Rat.cast_zero]⟩
  rw [R.divisors.prime _ Q ⟨_,he⟩ rfl]
  exact h _

theorem floor (h : ∀ P, H P ≠ 0 → B P = 1) :
    ∀ Q, R.pull H Q ≠ 0 → R.pull B Q = 1 := by
  intro Q hq
  rcases R.primeImage Q with he|he
  · exact (hq (R.divisors.generic _ Q he)).elim
  rw [R.divisors.prime _ Q ⟨_,he⟩ rfl]
  exact h _ (fun hz => hq ((R.divisors.prime _ Q ⟨_,he⟩ rfl).trans hz))

theorem adjoint (a : Modification X W) (b : Modification Y Z)
    (hp : IsPullback R.f b.f a.f C.f) (h : GraphAdjoint a K B E) :
    GraphAdjoint b (R.pull K) (R.pull B) (R.pull E) := by
  have := R.flat
  have := R.surj
  refine ⟨by simpa only [map_sub,map_add] using qprincipal R h.principal,
    R.divisors.nonneg h.effective,fun Q => ?_,fun Q hq => ?_⟩
  · rcases R.primeImage Q with he|he
    · rw [R.divisors.generic _ Q he]
      exact iff_of_false (lt_irrefl _) (fun h' => h' (above_generic R C a b hp Q he))
    let P : Prime X := ⟨_,he⟩
    rw [R.divisors.prime _ Q P rfl,h.positive]
    exact (not_congr (above_prime R C a b hp Q P rfl)).symm
  · rcases R.primeImage Q with he|he
    · exact (hq (above_generic R C a b hp Q he)).elim
    let P : Prime X := ⟨_,he⟩
    rw [R.divisors.prime _ Q P rfl]
    exact h.reduced _ (fun he' => hq ((above_prime R C a b hp Q P rfl).mpr he'))

theorem exceptional (a : Modification X W) (b : Modification Y Z)
    (hp : IsPullback R.f b.f a.f C.f) (h : ∀ P, H P ≠ 0 → Exceptional a P) :
    ∀ Q, R.pull H Q ≠ 0 → Exceptional b Q := by
  intro Q hq
  rcases R.primeImage Q with he|he
  · exact (hq (R.divisors.generic _ Q he)).elim
  let P : Prime X := ⟨_,he⟩
  rw [R.divisors.prime _ Q P rfl] at hq
  exact fun h' => h P hq ((above_prime R C a b hp Q P rfl).mp h')

theorem ample_cartier (a : Modification X W) (b : Modification Y Z)
    (hp : IsPullback R.f b.f a.f C.f) (ha : AmpleCartier a.f H) :
    AmpleCartier b.f (R.pull H) := by
  have : IsAffineHom R.f := MorphismProperty.of_isPullback R.square.flip inferInstance
  have := R.flat
  have := R.surj
  exact amplePull R.sourceNormal R.normal R.generic R.divisors (R.frames H) R.unramified hp.w ha

set_option maxHeartbeats 600000 in
theorem smooth_dlt (A : Change X (extend Ω X)) (h : Dlt K B) (hs : ∀ x, SNCAt B x) :
    QFactorial (extend Ω X) ∧ Dlt (A.pull K) (A.pull B) := by
  have := A.flat
  have := A.surj
  have hreg : NV.Regular X := fun x => (hs x).1
  have hreg' := regularExtend Ω hreg
  have hf := regularFactorial A.normal hreg'
  have hk := h.1.2.1.2.1
  obtain ⟨n,hn,_⟩ := id hk
  have hk' := NV.ScalarExtension.canonical A.sourceNormal A.normal A.square A.generic
    A.scalars A.dimension hs hk (A.frames K)
  have hs' := crossings A.divisors A.sourceNormal hreg hreg' A.square A.generic A.scalars
    (fun D _ => A.frames D) hn (A.dimension.trans hn) hs
  have hsub : SubPair (A.pull K) (A.pull B) :=
    ⟨A.normal,hk',realCartierOfFactorial hf _⟩
  refine ⟨hf,⟨A.divisors.nonneg h.1.1,(sncSubLC _ _ hsub hs').mpr ?_⟩,⊤,
    fun x _ => hs' x,by intros; trivial⟩
  intro Q
  rcases A.primeImage Q with he|he
  · rw [A.divisors.generic _ Q he]; exact zero_le_one
  rw [A.divisors.prime _ Q ⟨_,he⟩ rfl]
  exact h.1.2.bound _

end BCHM.Session3.Ground
end
