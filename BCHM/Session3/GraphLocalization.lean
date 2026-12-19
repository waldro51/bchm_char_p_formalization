module
public import BCHM.Session3.GraphUnits
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Cutting the final affine chart by a single function of the original
base. The only new poles introduced by the cut are zeros of that function. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3.Descent
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {a : Modification X W} {D : Prime W} {S : Prime X} {K B : Divisor X}

def Chart.cutOrders (Z Y : Chart X) (e : X.F) : Prop :=
  (∀ Q : Prime Y.W, Q ≠ Y.D → ∃ R : Prime Z.W, R ≠ Z.D ∧
    ord R (Z.a.pull.symm (Z.ι e)) = 0 ∧
    ∀ t, ord Q (Y.a.pull.symm (Y.ι t)) = ord R (Z.a.pull.symm (Z.ι t))) ∧
  ∀ t ∈ Y.C, ∃ n : ℕ, e^n * t ∈ Z.C

theorem OrdinaryOrders.localized {Z : Chart X} (ho : OrdinaryOrders a D Z)
    (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    (w : W.S) :
    ∃ b : Γ(W.S,⊤), w ∈ W.S.basicOpen b ∧
      ∀ Y : Chart X, Z.cutOrders Y (a.pull (W.S.germToFunctionField ⊤ b)) →
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧
        Y.C = Invert (Complement a D) s := by
  have hn := ha.2.2.2.2.2.2.1.2.1
  obtain ⟨O,hwO,hu⟩ := equations_for_shrink hw ha he hdesc Z w
  obtain ⟨b,hb,hwb⟩ := (isAffineOpen_top W.S).exists_basicOpen_le (⟨w,hwO⟩ : O) trivial
  have hb0 : b ≠ 0 := fun e => by simp [e] at hwb
  let e := a.pull (W.S.germToFunctionField ⊤ b)
  have he0 : e ≠ 0 := (map_ne_zero _).mpr
    ((map_ne_zero_iff _ (W.S.germToFunctionField_injective ⊤)).mpr hb0)
  have heq (P : Prime W) : ord P (a.pull.symm e) = 0 ↔ P.val ∈ W.S.basicOpen b := by
    unfold e
    rw [RingEquiv.symm_apply_apply]
    have := primeStalkDVR hn P
    refine ⟨fun h => by_contra fun h' => ?_,fun h => ?_⟩
    · have hpos : 0 < ord P (W.S.germToFunctionField ⊤ b) :=
        (Scheme.one_le_ord_iff_notMem_basicOpen (U := ⊤) ⟨P.val,trivial⟩ hb0).mpr h'
      exact hpos.ne h.symm
    · exact Scheme.ord_eq_zero_of_mem_basicOpen (U := ⊤) ⟨P.val,trivial⟩ h
  refine ⟨b,hwb,fun Y hY => ?_⟩
  have witnesses (Q : Prime Y.W) (hQ : Q ≠ Y.D) :
      ∃ P : Prime W, P ≠ D ∧ P ∉ lostPrimes a D Z ∧ P.val ∈ O ∧
        ∀ t, ord Q (Y.a.pull.symm (Y.ι t)) = ord P (a.pull.symm t) := by
    obtain ⟨R,hR,h0,hord⟩ := hY.1 Q hQ
    obtain ⟨P,hP,hRP⟩ := ho R hR
    refine ⟨P,hP,?_,hb ((heq P).mp ((hRP e).symm.trans h0)),
      fun t => (hord t).trans (hRP t)⟩
    rintro ⟨_,t,ht,hneg⟩
    rw [← hRP] at hneg
    rcases ht with h|h
    · simp [h,ord] at hneg
    exact hneg.not_ge (h R hR)
  have hy : OrdinaryOrders a D Y := by
    intro Q hQ
    obtain ⟨P,hP,_,_,h⟩ := witnesses Q hQ
    exact ⟨P,hP,h⟩
  refine transition_localization a hn D Y hy.complement (fun P hP t ht hneg => ?_)
  have units (u : X.F) (hu0 : u ≠ 0)
      (hmatch : ∀ Q : Prime Y.W, Q ≠ Y.D → ord Q (Y.a.pull.symm (Y.ι u)) = 0) :=
    Y.unit_of_ordinary u hu0 hmatch
  by_cases hv : P.val ∈ W.S.basicOpen b
  · obtain ⟨n,hn'⟩ := hY.2 t ht
    have ht0 : t ≠ 0 := fun h => by simp [h,ord] at hneg
    have hlost : P ∈ lostPrimes a D Z := by
      refine ⟨hP,e^n*t,hn',?_⟩
      rw [map_mul,map_pow,ord,Scheme.ord_mul (pow_ne_zero _
        ((map_ne_zero _).mpr he0)) ((map_ne_zero _).mpr ht0),Scheme.ord_pow]
      change (n:ℤ) * ord P (a.pull.symm e) + ord P (a.pull.symm t) < 0
      rwa [(heq P).mpr hv,mul_zero,zero_add]
    obtain ⟨u,hu',hu0,hpos,h⟩ := hu P hP (.inl hlost)
    have hunit := units u hu0 fun Q hQ => by
      obtain ⟨R,hR,hl,hv,hord⟩ := witnesses Q hQ
      exact (hord u).trans (h R hR hl hv)
    exact ⟨u,hu',hu0,hunit.1,hunit.2,hpos⟩
  have hunit := units e he0 fun Q hQ => by
    obtain ⟨R,_,h0,hord⟩ := hY.1 Q hQ
    exact (hord e).trans h0
  refine ⟨e,.inr ?_,he0,hunit.1,hunit.2,?_⟩
  · intro Q _
    unfold e
    rw [RingEquiv.symm_apply_apply]
    exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨Q.val,trivial⟩ hb0
  · unfold e
    rw [RingEquiv.symm_apply_apply]
    have := primeStalkDVR hn P
    exact (Scheme.one_le_ord_iff_notMem_basicOpen (U := ⊤) ⟨P.val,trivial⟩ hb0).mpr hv

end BCHM.Graphs
end
