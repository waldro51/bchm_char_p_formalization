module
public import BCHM.Session3.LocalFlips
import BCHM.Session5.Vertices
import BCHM.GraphsSpread
import Mathlib.Order.Preorder.Finite

/-! The generic point of an irreducible component of the locus of
failure. Shrinking around this point gives a single closed component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session3.Glue
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

theorem failure_point (a : Modification X W) (K B : Divisor X)
    (hx : IsNormal X.S) (hf : QFactorial X) (hk : IsCanonical K) (hr : RationalDiv B)
    (hw : IsNormal W.S) (hn : ¬ FlipExists a K B) :
    ∃ x : W.S, FailsAt a K B x := by
  by_contra h0
  have hall (x : W.S) : ¬ FailsAt a K B x := fun h => h0 ⟨x,h⟩
  obtain ⟨m,hm,hM⟩ := Session5.qcOfRat hf (Session5.ratAdd
    (Session5.ratOfCanonical hk) hr)
  obtain ⟨D,hD,hpD⟩ := Resolution.push_integral a hw _ hM
  have hl := local_of_flips a hx hw hm hpD (U := W) (𝟙 W.S) (Category.id_comp _) hall
  have he : Open.divisor (Y := W) (𝟙 W.S) D = D := by ext P; exact congrArg D (Subtype.ext rfl)
  rw [he] at hl
  have hmodel := global_model hw hD hl
  apply hn
  refine flip_of_model a hx hw ?_ (scaleModel hmodel (inv_pos.mpr (Nat.cast_pos.mpr hm)))
  intro Q E hE
  rw [Finsupp.smul_apply,smul_eq_mul,← hpD Q E hE,Finsupp.nsmul_apply,nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

theorem failed_component (a : Modification X W) (K B : Divisor X)
    (hf : QFactorial X) (h : Dlt K B) (hr : RationalDiv B)
    (hw : IsNormal W.S) (hn : ¬ FlipExists a K B) :
    ∃ (x : W.S) (O : W.S.Opens), FailsAt a K B x ∧ x ∈ O ∧
      ∀ y ∈ O, FailsAt a K B y → x ⤳ y := by
  let Z := {w : W.S | FailsAt a K B w}
  have hx := h.1.2.1.1
  have hz : Z.Nonempty := failure_point a K B hx hf h.1.2.1.2.1 hr hw hn
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (show IsClosed Z from failureClosed a K B)
  obtain ⟨w,hw⟩ := hz
  rw [he] at hw
  obtain ⟨s,hs',_⟩ := Set.mem_sUnion.mp hw
  obtain ⟨C,hC,hmax⟩ := hs.exists_maximal ⟨s,hs'⟩
  obtain ⟨x,hx⟩ := QuasiSober.sober (hi C hC) (hc C hC)
  let F := {s ∈ S | x ∉ s}
  have hf : IsClosed (⋃₀ F) := Set.Finite.isClosed_sUnion (s := F) (hs.subset (Set.sep_subset _ _))
    fun s h => hc s h.1
  refine ⟨x,⟨_,hf.isOpen_compl⟩,?_,fun h => ?_,fun y hV hy => ?_⟩
  · change x ∈ Z
    rw [he]
    exact Set.mem_sUnion.mpr ⟨C,hC,hx.mem⟩
  · obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp h
    exact hs.2 hx
  · change y ∈ Z at hy
    rw [he] at hy
    obtain ⟨s,hs,hys⟩ := Set.mem_sUnion.mp hy
    have hxs : x ∈ s := by
      by_contra hn
      exact hV (Set.mem_sUnion.mpr ⟨s,⟨hs,hn⟩,hys⟩)
    have hsub : C ⊆ s := by
      rw [← hx.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hxs) (hc s hs)
    exact hx.specializes (hmax hs hsub hys)

end BCHM.Graphs
end
