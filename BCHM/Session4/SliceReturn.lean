module

public import BCHM.Session4.SliceModel
public import BCHM.Numerical
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Topology.DiscreteSubset
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.Slice
open Session1 NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k} {π : X.S ⟶ U.S}

/-- Compare two parametrizations by a common finite cover. -/
theorem returnZero (hx : IsNormal X.S) (hw : IsNormal W.S)
    {a : W.S ⟶ X.S} (ha : ProjectiveOver a) {D : Divisor X} {M : Divisor W}
    (hd : RCartier D) (hr : Restricts a D M) (C : Curve X) (B : Curve W)
    (hb : degree B M = 0) (h : C.f (genericPoint C.T.S) ∈ Set.range (B.f ≫ a)) :
    degree C D = 0 := by
  have := W.quasiProjective.isSeparated
  have hpB : ProjectiveOver B.f :=
    ⟨IsProjectiveMorphism.of_comp _ W.toSpec (by rw [B.overK]; exact B.proper),B.overK⟩
  have hp : ProjectiveOver (B.f ≫ a) :=
    ⟨IsProjectiveMorphism.comp hpB.1 ha.1,by rw [Category.assoc,ha.2,B.overK]⟩
  have := isProper_of_isProjectiveMorphism _ hp.1
  have hs : Set.range C.f ⊆ Set.range (B.f ≫ a) := by
    rintro _ ⟨x,rfl⟩
    exact ((genericPoint_specializes x).map C.f.continuous).mem_closed
      (B.f ≫ a).isClosedMap.isClosed_range h
  obtain ⟨A,g,hg,hgs,he⟩ := NR.coverInImage hp C hs
  have hk : g ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK,← Category.assoc,he,Category.assoc,hp.2,A.overK]
  obtain ⟨d,e,hd',he',hdeg⟩ := coverDegree g hgs
  obtain ⟨hfin,hfs⟩ := curveCoverOfNonconstant A B A.f A.overK A.nonconstant
  obtain ⟨d',e',_,he'',hdeg'⟩ := coverDegree A.f hfs
  have h₀ : mapDeg B (B.f ≫ a) D = 0 :=
    (mapDegRestriction hw hw hx B B.overK ha.2 hr).symm.trans hb
  have h₁ : mapDeg A (A.f ≫ B.f ≫ a) D = 0 := by
    rw [mapDegCover B.normal hw hx A B hp.2 A.overK hfs d' e' he'' hdeg' hd,h₀,mul_zero]
  rw [← he,mapDegCover B.normal hx hx A C C.overK hk hgs d e he' hdeg hd] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left (Nat.cast_ne_zero.mpr hd'.ne')

theorem propagate (hp : ProjectiveOver π) [Flat π] (hx : IsNormal X.S)
    {D : Divisor X} (hd : Cartier D) (hn : ∀ C : Curve X, C.Vertical π → 0 ≤ degree C D)
    {z : U.S} (hz : IsClosed ({z} : Set U.S))
    (hz' : ∀ C : Curve X, (∀ x, π (C.f x) = z) → degree C D = 0)
    (C : Curve X) (hc : C.Vertical π) : degree C D = 0 := by
  by_cases he : π (C.f (genericPoint C.T.S)) = z
  · exact hz' C fun x => (hc _ _).trans he
  obtain ⟨W,Y,a,f,q,hw,ha,hf,hq,hcomm,hW,hY,⟨x,hx'⟩,⟨y,hy⟩⟩ := model hp C hc hz he
  have hy' : IsClosed ({y} : Set Y.S) := by
    have h : IsClosed (q ⁻¹' {z}) := hz.preimage q.continuous
    exact isClosed_of_subset_discrete_closed (Set.singleton_subset_iff.mpr hy)
      (q.isDiscrete_preimage_singleton z) h
  have := C.T.compact
  obtain ⟨c,_,hc'⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := C.T.S))
  have hz₀ : IsClosed ({q (f x)} : Set U.S) := by
    change IsClosed ({(f ≫ q) x} : Set U.S)
    rw [← hcomm,Scheme.Hom.comp_apply,hx',hc _ c]
    exact NR.closedImage π hp.2 _ (NR.closedImage C.f C.overK c hc')
  have hz₁ : IsClosed ({f x} : Set Y.S) :=
    isClosed_of_subset_discrete_closed (Set.singleton_subset_iff.mpr rfl)
      (q.isDiscrete_preimage_singleton _) (hz₀.preimage q.continuous)
  obtain ⟨M,hM⟩ := restrictCartier_exists hx a hd
  have hr : Restricts a D M := ⟨1,fun _ => 1,fun _ => D,fun _ => M,fun _ => hM,by simp,by simp⟩
  have transfer (B : Curve W) (T : Curve X) (ht : Set.range T.f = Set.range (B.f ≫ a))
      {t : Y.S} (h : ∀ x, f (B.f x) = t) (u : T.T.S) : π (T.f u) = q t := by
    obtain ⟨v,hv⟩ := ht.le (Set.mem_range_self u)
    rw [← hv,← Scheme.Hom.comp_apply,Category.assoc,hcomm,← Category.assoc,
      Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,h]
  have hnef (B : Curve W) (hv : B.Vertical f) : 0 ≤ degree B M := by
    rcases restrictDegree hx hw a ha.2 hr B with h | ⟨T,ht,h⟩
    · exact h.ge
    rw [h]
    have heq := transfer B T ht (t := f (B.f (genericPoint B.T.S))) (fun u => hv u _)
    exact hn T fun u v => (heq u).trans (heq v).symm
  have hnull (B : Curve W) (hB : ∀ x, f (B.f x) = y) : degree B M = 0 := by
    rcases restrictDegree hx hw a ha.2 hr B with h | ⟨T,ht,h⟩
    · exact h
    exact h.trans (hz' T fun u => (transfer B T ht hB u).trans hy)
  obtain ⟨B,⟨v,hv⟩,hB⟩ := specialZero hf hw hW hY M hM.2.1 hnef hy' hnull hz₁ (x := x) rfl
  exact returnZero hx hw ha (realCartier hd) hr C B hB ⟨v,(congrArg a hv).trans hx'⟩

theorem flatZero [Uncountable k] (hp : ProjectiveOver π) [Flat π] (hx : IsNormal X.S)
    {L : Divisor X} (hq : QCartier L) (hn : Nef π L)
    (Z : ℕ → Closeds U.S) (hz : ∀ i, Z i ≠ ⊤)
    (ht : ∀ C : Curve X, C.Vertical π → (∀ x i, π (C.f x) ∉ Z i) → degree C L = 0) :
    NumEq π L 0 := by
  obtain ⟨z,_,hc,h⟩ := NR.avoidClosed (X := U) (fun i => (Z i : Set U.S))
    (fun i => ⟨(Z i).isClosed,fun he => hz i (SetLike.coe_injective he)⟩) ⊤ Set.univ_nonempty
  obtain ⟨m,hm,hL⟩ := hq
  have eq (C : Curve X) : degree C (m • L) = m * degree C L := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C hn.1]
  have hn' (C : Curve X) (hC : C.Vertical π) : 0 ≤ degree C (m • L) := by
    rw [eq]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion _ hp hx _ hn.1).mp hn C hC)
  have ht' (C : Curve X) (hC : ∀ x, π (C.f x) = z) : degree C (m • L) = 0 := by
    rw [eq,ht C (fun x y => (hC x).trans (hC y).symm) (fun x i => by rw [hC]; exact h i),mul_zero]
  refine ⟨by rw [sub_zero]; exact hn.1,fun C hC => ?_⟩
  have hd := propagate hp hx hL hn' hc ht' C hC
  rw [eq] at hd
  rw [sub_zero]
  exact (mul_eq_zero.mp hd).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end BCHM.Session4.Slice
end
end
