module
public import BCHM.Session3.PencilPrepare
public import BCHM.Session3.ZeroCut
import BCHM.Session3.FailedComponent
import BCHM.Session3.GStepsLengthBelow
import BCHM.GraphsSteps
import BCHM.GraphsSpread
import BCHM.Session2.CrossingFrame
import BCHM.Session5.Ample
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A unique crossing over an affine neighbourhood of a closed failure.
The denominator of the crossing relation is enlarged so that both axes
are Cartier with the indicated multiplicities. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] {X W : Variety k} {p : ℕ}
  {a : Modification X W} {K B : Divisor X} {D : TwoFloors X W}

theorem weights (C : Crossing D) (h : D.ρ < 0) : Nonempty (PencilWeights C) := by
  rw [C.slope] at h
  have hh := C.positive
  have hl : C.l < 0 := by
    by_contra! he
    exact h.not_ge (div_nonneg (Int.cast_nonneg he) (Nat.cast_nonneg _))
  let n := (-C.l).toNat
  have hn : 0 < n := by unfold n;omega
  have he : (n:ℤ) = -C.l := Int.toNat_of_nonneg (neg_nonneg.mpr hl.le)
  obtain ⟨u,hu,hS⟩ := D.factorial _ (primeIntegral D.S)
  obtain ⟨v,hv,hA⟩ := D.factorial _ (primeIntegral D.A)
  let r := u*v
  have hr : 0 < r := mul_pos hu hv
  refine ⟨⟨r*n,r*C.h,⟨mul_pos hr hn,mul_pos hr hh⟩,⟨?_,?_⟩,(C.z⁻¹)^r,?_,?_⟩⟩
  · rw [show r*n = v*n*u by unfold r;ring,mul_smul]
    exact cartierNat hS _
  · rw [show r*C.h = u*C.h*v by unfold r;ring,mul_smul]
    exact cartierNat hA _
  · refine ⟨pow_ne_zero _ (inv_ne_zero C.divz.1),fun P => ?_⟩
    have hz := C.divz.2 P
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,zsmul_eq_mul,ord] at hz
    have hne : (n:ℝ) = -(C.l:ℝ) := by exact_mod_cast he
    simp only [ord,Scheme.ord_pow,Scheme.ord_inv,Finsupp.sub_apply,Finsupp.smul_apply,
      nsmul_eq_mul]
    push_cast
    rw [hne,← hz]
    ring
  · have hne : (n:ℚ) = -(C.l:ℚ) := by exact_mod_cast he
    simp only [C.slope,Nat.cast_mul,hne]
    field_simp
    <;> ring

variable [IsAlgClosed k]

theorem Data.closed (d : Data p a K B) (hf : ¬FlipExists a K B) :
    ∃ x : W.S, FailsAt a K B x ∧ IsClosed ({x} : Set W.S) := by
  have := W.compact
  exact (failureClosed a K B).exists_closed_singleton
    (failure_point a K B d.dlt.1.2.1.1 d.fac d.dlt.1.2.1.2.1 d.rat d.contraction.2.1 hf)

theorem Data.fibre (d : Data p a K B) (x : W.S) (hx : FailsAt a K B x)
    (hc : IsClosed ({x} : Set W.S)) (S : Prime X) (hs : Ample a.f (-S.divisor)) :
    a.f ⁻¹' {x} ⊆ S.locus := by
  have he : support S.divisor = S.locus := by simp [support,Prime.divisor]
  rw [← he]
  apply saturatedSupport a d.contraction d.dlt.1.2.1.1 _ (primeEffective S) (nefOfAmple hs) x hc
  rw [he]
  by_contra hh
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let U : W.S.Opens := ⟨(a.f '' S.locus)ᶜ,(a.f.isClosedMap _ isClosed_closure).isOpen_compl⟩
  obtain ⟨J,_,hJ⟩ := window d.contraction x hx U hh
  obtain ⟨P,hP⟩ := J.survives d S hs
  have him : a.f (J.i P.val) ∈ Set.range J.j :=
    (show J.i P.val ∈ a.f ⁻¹' Set.range J.j by rw [← J.image]; exact Set.mem_range_self _)
  exact hJ him ⟨J.i P.val,subset_closure (congrArg Subtype.val hP),rfl⟩

theorem restricted_cut (J : Window a K B) (S A : Prime X) (R T : Prime J.Y)
    (he : Open.prime J.i R = S) (he' : Open.prime J.i T = A)
    (x : X.S) (hx : Order.coheight x = 2) (hx' : x ∈ Set.range J.i)
    (hs : x ∈ S.locus ∩ A.locus)
    (hcut : ∀ y : X.S, y ∈ Set.range J.i → y ∈ S.locus ∩ A.locus → x ⤳ y) :
    ∃ y : J.Y.S, Order.coheight y = 2 ∧ R.locus ∩ T.locus = closure {y} := by
  subst S A
  have mem (P : Prime J.Y) (z : J.Y.S) : J.i z ∈ (Open.prime J.i P).locus ↔ z ∈ P.locus := by
    simp only [Prime.locus,← specializes_iff_mem_closure]
    exact J.i.isOpenEmbedding.isInducing.specializes_iff
  obtain ⟨y,rfl⟩ := hx'
  refine ⟨y,(coheight_eq_of_isOpenImmersion J.i).symm.trans hx,Set.Subset.antisymm ?_ ?_⟩
  · exact fun z hz => specializes_iff_mem_closure.mp
      (J.i.isOpenEmbedding.isInducing.specializes_iff.mp
        (hcut _ (Set.mem_range_self _) ⟨(mem R z).mpr hz.1,(mem T z).mpr hz.2⟩))
  exact closure_minimal (Set.singleton_subset_iff.mpr ⟨(mem R y).mp hs.1,(mem T y).mp hs.2⟩)
    (isClosed_closure.inter isClosed_closure)

variable [CharP k p]

theorem Prepared.cut_keeps (hp : p.Prime) (h : Prepared p D B)
    (hd : ∀ A, QCartier A → NumEq D.f.f A 0 → Descends D.f.f A) :
    ∃ J : Window D.f D.K B, ∃ R : TwoFloors J.Y J.T, R.f = J.b ∧ Open.prime J.i R.S = D.S ∧
      Prepared p R (Open.divisor J.i B) ∧ Nonempty (Crossing R) := by
  obtain ⟨x,hx,hc⟩ := h.data.closed h.fail
  have hs := h.data.fibre x hx hc D.S D.negative
  have ha := h.data.fibre x hx hc D.A (h.anti _ h.two)
  have := isProper_of_isProjectiveMorphism _ D.f.projective.1
  have hconn := D.f.f.isConnected_preimage_singleton_of_isIso_app D.contr.2.2.2 x
  obtain ⟨N,hN,himage,hdim⟩ := normalizeFloor D.S
  obtain ⟨z,hz⟩ := Resolution.surjective D.f x
  obtain ⟨U,hU,_,y,hy,huy,hm,he⟩ := zeroCut hp h.data.range D N hN himage hdim x ha hconn hs
    ⟨z,ha hz,hz⟩
  obtain ⟨J,hj,hjx,R,hr,hS,hA,hR⟩ := prepare h.data D.S D.A h.one h.two D.distinct
    h.anti hd x hx U hU
  have hf : x ∈ Set.range J.j := ⟨J.x,hjx⟩
  have him : y ∈ Set.range J.i := by
    rw [J.image]
    have hmem : D.f.f z ∈ Set.range J.j := by rw [hz]; exact hf
    exact ((he z (hz.symm ▸ hU) ⟨hs hz,ha hz⟩).map D.f.f.continuous).mem_open
      J.j.isOpenEmbedding.isOpen_range hmem
  obtain ⟨v,hv,hcut⟩ := restricted_cut J D.S D.A R.S R.A hS hA y hy him hm (by
    intro w hw
    rw [J.image] at hw
    exact he w (hj hw))
  obtain ⟨C,_⟩ := CrossingFrame.inRange hp hR.data.range R v hv hcut
  exact ⟨J,R,hr,hS,hR,⟨C⟩⟩

theorem Prepared.cut (hp : p.Prime) (h : Prepared p D B)
    (hd : ∀ A, QCartier A → NumEq D.f.f A 0 → Descends D.f.f A) :
    ∃ J : Window D.f D.K B, ∃ R : TwoFloors J.Y J.T, R.f = J.b ∧
      Prepared p R (Open.divisor J.i B) ∧ Nonempty (Crossing R) := by
  obtain ⟨J,R,hr,_,hR,hC⟩ := h.cut_keeps hp hd
  exact ⟨J,R,hr,hR,hC⟩

end BCHM.Graphs.Reduction
end
