module

public import BCHM.Session1.SystemsVerticalThreshold
import BCHM.Session1.BoundedAmple
import BCHM.Session1.SystemsOpenRows
import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.ChartClearing
import BCHM.Session3.OpenModel
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.FlipPositivity
import BCHM.Session3.ValGeometry
import BCHM.Session5.MovMulti
import BCHM.Session1.Restriction
import BCHM.Session4.OpenMargin
import BCHM.Numerical
import BCHM.Divisors
import BCHM.Applications
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Cut out a divisor on a nonempty open of a positive dimensional
normal base. Make its reduced closed subscheme smooth and preserve this
property upon passing to the neighbourhood of its generic point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Vertical
open Marked Session3.Open
variable {k : Type u} [Field k] [IsAlgClosed k] {U X V Y : Variety k}
    {π : X.S ⟶ U.S} {K C : Divisor X} {p : ℕ} [CharP k p]
    {D : Prime U} {D' : Prime V}
attribute [local instance] Variety.scalars

theorem primeOfPositive (h : 0 < topologicalKrullDim U.S) : Nonempty (Prime U) := by
  have he : topologicalKrullDim U.S = Order.krullDim U.S :=
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U.S))
  obtain ⟨d,hd⟩ : ∃ d : ℕ, topologicalKrullDim U.S = d := ⟨_,U.genericDimension.2⟩
  rw [he,Order.krullDim_eq_iSup_coheight] at h
  obtain ⟨x,hx⟩ := lt_iSup_iff.mp h
  have hx' := Order.coheight_le_krullDim x
  rw [← he,hd] at hx'
  have hn : Order.coheight x ≠ ⊤ := by
    intro ht
    rw [ht] at hx'
    exact (ENat.coe_lt_top d).not_ge (WithBot.coe_le_coe.mp hx')
  let n := (Order.coheight x).toNat
  have en : Order.coheight x = n := (ENat.coe_toNat hn).symm
  have hpos : 0 < n := by rw [en] at hx;exact_mod_cast hx
  obtain ⟨q,hq,hlen⟩ := Order.exists_series_of_coheight_eq_coe x en
  let i : Fin (q.length + 1) := ⟨1,by omega⟩
  refine ⟨⟨q i.rev,?_⟩⟩
  rw [Order.coheight_eq_index_of_length_eq_head_coheight (p := q)
    (by rw [hq,hlen,en]) i.rev,Fin.rev_rev]
  exact Nat.cast_one

def SmoothDivisor (D : Prime U) : Prop :=
  ∃ (B : Variety k) (i : B.S ⟶ U.S), IsClosedImmersion i ∧
    i ≫ U.toSpec = B.toSpec ∧ Set.range i = D.locus ∧ Smooth B.toSpec

theorem locusOpen (i : V.S ⟶ U.S) [IsOpenImmersion i] (he : prime i D' = D) :
    i ⁻¹' D.locus = D'.locus := by
  subst D
  ext x
  change i x ∈ closure {i D'.val} ↔ x ∈ closure {D'.val}
  rw [← specializes_iff_mem_closure,← specializes_iff_mem_closure]
  exact i.isOpenEmbedding.isInducing.specializes_iff

theorem cutOpen (i : V.S ⟶ U.S) [IsOpenImmersion i] (he : prime i D' = D) (h : Cut D) :
    Cut D' := by
  obtain ⟨s,hs⟩ := h
  refine ⟨i.appTop s,?_⟩
  change (V.S.basicOpen (i.app ⊤ s) : Set V.S) = _
  rw [← Scheme.preimage_basicOpen]
  change i ⁻¹' (U.S.basicOpen s : Set U.S) = _
  rw [hs,Set.preimage_compl,locusOpen i he]


theorem cutNeighbourhood (D : Prime U) (hu : IsNormal U.S) :
    ∃ V : U.S.Opens, D.val ∈ V ∧ ∀ (W : U.S.Opens) (h : W ≤ V)
      (hw : (W : Set U.S).Nonempty) (P : Prime (openPart U W hw)), prime W.ι P = D → Cut P := by
  obtain ⟨A,hA,hD,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top D.val)
  obtain ⟨f,hf,hp,_⟩ := affineFactor hu A hA D hD
  let M := (ord D f:ℝ) • D.divisor
  obtain ⟨V,hv,_,he⟩ := Session1.eqn_at_prime (P := D) (D := M) hf
    (by simp [M,Prime.divisor])
  refine ⟨V,hv,fun W h hw P hP => ?_⟩
  have : Nonempty W := Set.nonempty_coe_sort.mpr hw
  have hh (Q : Prime U) (hQ : Q.val ∈ W) : 0 ≤ ord Q f := by
    have h' := he Q (h hQ)
    have hn : 0 ≤ M Q := (show 0 ≤ M from smul_nonneg
      (by exact_mod_cast hp.le : (0:ℝ) ≤ (ord D f:ℝ)) (primeNN D)) Q
    rw [h'] at hn
    exact_mod_cast hn
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne hu W f hh
  let T := openPart U W hw
  let i : T.S ⟶ U.S := W.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion W.ι)
  have htop : (⊤ : T.S.Opens) ≤ i ⁻¹ᵁ W := fun x _ => x.property
  let r := T.S.presheaf.map (homOfLE htop).op (i.app W s)
  refine ⟨r,?_⟩
  unfold r
  rw [Scheme.basicOpen_res,← Scheme.Hom.preimage_basicOpen]
  simp only [top_inf_eq]
  rw [← locusOpen i hP]
  ext x
  change i x ∈ U.S.basicOpen s ↔ i x ∉ D.locus
  constructor
  · intro hx hd
    have hD' := (specializes_iff_mem_closure.mpr hd).mem_open (U.S.basicOpen s).isOpen hx
    have hW : D.val ∈ W := (specializes_iff_mem_closure.mpr hd).mem_open W.isOpen x.property
    exact hp.ne' (hs ▸ (Scheme.ord_eq_zero_of_mem_basicOpen (U := W) ⟨D.val,hW⟩ hD'))
  intro hx
  let O : U.S.Opens := ⟨D.locusᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨u,hu',h'⟩ := Session1.germ_unit_of_order_zero hu
    (show i x ∈ W ⊓ O from ⟨x.property,hx⟩) f hf (fun Q hQ => by
      have hne : D ≠ Q := by
        rintro rfl
        exact hQ.2 (subset_closure (Set.mem_singleton _))
      have h₀ := he Q (h hQ.1)
      simp [M,Prime.divisor,hne] at h₀
      exact_mod_cast h₀.symm)
  have hg : U.S.presheaf.germ W (i x) x.property s = u :=
    FaithfulSMul.algebraMap_injective _ U.S.functionField
      ((U.S.algebraMap_germ_eq_germToFunctionField (x := i x) x.property s).trans (hs.trans h'.symm))
  exact (U.S.mem_basicOpen s (i x) x.property).mpr (by rwa [hg])


private theorem openSmooth {B : Variety k} (i : B.S ⟶ U.S) [IsClosedImmersion i]
    (hi : i ≫ U.toSpec = B.toSpec) (he : Set.range i = D.locus)
    (A : U.S.Opens) (ha : (A : Set U.S).Nonempty) {P : Prime (openPart U A ha)}
    (hP : prime A.ι P = D)
    (hs : ∀ (hb : ((i ⁻¹ᵁ A) : Set B.S).Nonempty), Smooth (openPart B _ hb).toSpec) :
    SmoothDivisor P := by
  have hmem : A.ι P.val ∈ Set.range i := by
    rw [he,← hP]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨x,hx⟩ := hmem
  have hb : ((i ⁻¹ᵁ A) : Set B.S).Nonempty :=
    ⟨x,show i x ∈ A by rw [hx]; exact P.val.property⟩
  refine ⟨openPart B _ hb,i ∣_ A,inferInstanceAs (IsClosedImmersion (i ∣_ A)),?_,?_,hs hb⟩
  · change (i ∣_ A) ≫ A.ι ≫ U.toSpec = (i ⁻¹ᵁ A).ι ≫ B.toSpec
    rw [morphismRestrict_ι_assoc,hi]
  rw [← locusOpen A.ι hP,← he]
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,(morphismRestrict_base_coe i A y).symm⟩
  rintro ⟨y,hy⟩
  refine ⟨⟨y,show i y ∈ A by rw [hy]; exact z.property⟩,Subtype.ext ?_⟩
  exact (morphismRestrict_base_coe i A _).trans hy

theorem smoothOpen (A : U.S.Opens) (ha : (A : Set U.S).Nonempty)
    {P : Prime (openPart U A ha)} (hP : prime A.ι P = D) (h : SmoothDivisor D) :
    SmoothDivisor P := by
  obtain ⟨B,i,hc,hi,he,hs⟩ := h
  exact openSmooth i hi he A ha hP fun _ =>
    inferInstanceAs (Smooth ((i ⁻¹ᵁ A).ι ≫ B.toSpec))

set_option maxHeartbeats 900000 in
theorem chooseBase (hu : IsNormal U.S) (h : 0 < topologicalKrullDim U.S) :
    ∃ (A : U.S.Opens) (ha : (A : Set U.S).Nonempty)
      (P : Prime (openPart U A ha)), SmoothDivisor P ∧ Cut P := by
  obtain ⟨D⟩ := primeOfPositive h
  obtain ⟨V,hv,hcut⟩ := cutNeighbourhood D hu
  obtain ⟨B,i,hi,hc,he⟩ := NV.pointClosure D.val
  obtain ⟨L,hη,hreg⟩ := Applications.regularLocus B
  have he' : i (genericPoint B.S) = D.val := by
    obtain ⟨x,hx⟩ := show D.val ∈ Set.range i from he.symm ▸ subset_closure (Set.mem_singleton _)
    have h' : i (genericPoint B.S) ∈ closure {D.val} := by rw [← he]; exact Set.mem_range_self _
    have hs := (genericPoint_specializes x).map i.continuous
    rw [hx] at hs
    exact (hs.antisymm (specializes_iff_mem_closure.mpr h')).eq
  let O : U.S.Opens :=
    ⟨(i '' (L : Set B.S)ᶜ)ᶜ,(i.isClosedEmbedding.isClosedMap _ L.isOpen.isClosed_compl).isOpen_compl⟩
  let A := V ⊓ O
  have hD : D.val ∈ A := by
    refine ⟨hv,?_⟩
    rintro ⟨x,hx,hx'⟩
    exact hx (i.isClosedEmbedding.injective (hx'.trans he'.symm) ▸ hη)
  have ha : (A : Set U.S).Nonempty := ⟨_,hD⟩
  obtain ⟨P,hP⟩ := liftPrime (Y := openPart U A ha) A.ι D ⟨⟨_,hD⟩,rfl⟩
  refine ⟨A,ha,P,openSmooth i hi.2 he A ha hP ?_,hcut A inf_le_left ha P hP⟩
  intro hb
  refine Graphs.Regular.smooth ?_
  intro x
  have hm : x.val ∈ L := by
    by_contra hn
    exact x.property.2 ⟨x.val,hn,rfl⟩
  have : IsRegularLocalRing (B.S.presheaf.stalk ((i ⁻¹ᵁ A).ι x)) := (hreg _).mp hm
  exact IsRegularLocalRing.of_ringEquiv (asIso ((i ⁻¹ᵁ A).ι.stalkMap x)).commRingCatIsoToRingEquiv


end BCHM.Bounded.Vertical
end
