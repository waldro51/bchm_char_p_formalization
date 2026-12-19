module

public import BCHM.Session5.ParameterLift
public import BCHM.Session5.TrivialClosed
public import BCHM.Session5.FibrePoint
import BCHM.Session5.MovNef
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Numerical triviality propagates along a curve in the good open
by the two-class index theorem on the normalized restricted graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Spread
open NV Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X T B : Variety k}

theorem restrictClass (hn : IsNormal X.S) (G : Graph X) {L : Divisor X}
    {b : T.S ⟶ G.Γ.S} {f : T.S ⟶ B.S} {j : B.S ⟶ G.Y.S}
    (ht : IsNormal T.S) (hb : ProjectiveOver b) (he : b ≫ G.q = f ≫ j)
    {N : Divisor T} (hr : Restricts (b ≫ G.p.f) L N) {u : B.S}
    (hz : ∀ D : Curve X, Set.range D.f ⊆ G.fibre (j u) → degree D L = 0)
    (C : Curve T) (hC : Set.range C.f ⊆ f ⁻¹' {u}) : degree C N = 0 := by
  have hk : (b ≫ G.p.f) ≫ X.toSpec = T.toSpec := by
    rw [Category.assoc,G.p.projective.2,hb.2]
  rcases restrictDegree hn ht _ hk hr C with h | ⟨D,hD,h⟩
  · exact h
  rw [h]
  apply hz
  rw [hD]
  rintro _ ⟨v,rfl⟩
  refine ⟨b (C.f v),?_,rfl⟩
  exact (congrArg (fun m : T.S ⟶ G.Y.S => m (C.f v)) he).trans
    (congrArg j (show f (C.f v) = u from hC (Set.mem_range_self _)))

theorem returnClass (hn : IsNormal X.S) (G : Graph X) {L : Divisor X} (hl : RCartier L)
    {b : T.S ⟶ G.Γ.S} {f : T.S ⟶ B.S} {j : B.S ⟶ G.Y.S} [IsClosedImmersion j]
    (ht : IsNormal T.S) (hb : ProjectiveOver b) (he : b ≫ G.q = f ≫ j)
    {N : Divisor T} (hr : Restricts (b ≫ G.p.f) L N)
    (hz : ∀ C : Curve T, C.Vertical f → degree C N = 0)
    {y : G.Y.S} (hc : IsClosed ({y} : Set G.Y.S)) (hs : G.q ⁻¹' {y} ⊆ Set.range b)
    (D : Curve X) (hD : Set.range D.f ⊆ G.fibre y) : degree D L = 0 := by
  let g := b ≫ G.p.f
  have hk : g ≫ X.toSpec = T.toSpec := by rw [Category.assoc,G.p.projective.2,hb.2]
  let S := (b ≫ G.q) ⁻¹' {y}
  have hsub : Set.range D.f ⊆ g '' S := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := hD hx
    obtain ⟨u,rfl⟩ := hs hw
    exact ⟨u,hw,rfl⟩
  have := T.compact
  have : AlgebraicGeometry.IsNoetherian T.S := {}
  obtain ⟨Z,hZ,hZc,hZi,hZe⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (hc.preimage (b ≫ G.q).continuous)
  obtain ⟨w,hw,hw'⟩ := hsub (Set.mem_range_self (genericPoint D.T.S))
  obtain ⟨A,hA,hwA⟩ := Set.mem_sUnion.mp (hZe.le hw)
  obtain ⟨x,hx⟩ := QuasiSober.sober (hZi _ hA) (hZc _ hA)
  obtain ⟨R,i,hi,hic,hir⟩ := pointClosure x
  have hI : Set.range i = A := hir.trans hx.def
  have hproj : ProjectiveOver (i ≫ g) := ⟨IsProjectiveMorphism.comp hi.1
    (IsProjectiveMorphism.comp hb.1 G.p.projective.1),by rw [Category.assoc,hk,hi.2]⟩
  have := isProper_of_isProjectiveMorphism _ hproj.1
  have hrange : Set.range D.f ⊆ Set.range (i ≫ g) := by
    obtain ⟨u,rfl⟩ := hI.ge hwA
    rintro _ ⟨v,rfl⟩
    exact ((genericPoint_specializes v).map D.f.continuous).mem_closed
      (i ≫ g).isClosedMap.isClosed_range ⟨u,hw'⟩
  obtain ⟨E,m,hm,hms,hem⟩ := coverInImage hproj D hrange
  obtain ⟨a,d,had⟩ := E.nonconstant
  let C : Curve T := ⟨E.T,E.normal,E.dim,E.proper,E.f ≫ i,
    by rw [Category.assoc,hi.2,E.overK],⟨a,d,i.isClosedEmbedding.injective.ne had⟩⟩
  have hy (u : C.T.S) : j (f (C.f u)) = y := by
    change (f ≫ j) (C.f u) = _
    rw [← he]
    exact hZe.ge (Set.mem_sUnion.mpr ⟨_,hA,hI.le (Set.mem_range_self (E.f u))⟩)
  have hv : C.Vertical f := fun u v => j.isClosedEmbedding.injective ((hy u).trans (hy v).symm)
  obtain ⟨d,e,hd,he',hdeg⟩ := coverDegree m hms
  have hmk : m ≫ D.T.toSpec = C.T.toSpec := by
    rw [← D.overK,← Category.assoc,hem,Category.assoc,Category.assoc,hk,hi.2,E.overK]
  have h0 : mapDeg C (C.f ≫ g) L = 0 :=
    (mapDegRestriction ht ht hn C C.overK hk hr).symm.trans (hz C hv)
  have heq : C.f ≫ g = m ≫ D.f := (Category.assoc _ _ _).trans hem.symm
  rw [heq,mapDegCover ht hn hn C D D.overK hmk hms d e he' hdeg hl] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

theorem across (hn : IsNormal X.S) (G : Graph X) {L : Divisor X} (hl : AbsNef L)
    {V : G.Y.S.Opens} (hg : G.Good 0 V)
    {x y : G.Y.S} (hx : IsClosed ({x} : Set G.Y.S)) (hy : IsClosed ({y} : Set G.Y.S))
    (hxv : x ∈ V) (hyv : y ∈ V)
    (hz : ∀ D : Curve X, Set.range D.f ⊆ G.fibre x → degree D L = 0)
    (slice : ∀ (R : Variety k), IsNormal R.S → IsHProjective R.toSpec →
      ∀ {n : ℕ} (I : IntersectionForm R (n+2)) {H F D : Divisor R},
      RCartier H → RCartier F → RCartier D →
      (∀ C : Curve R, Set.range C.f ⊆ support F → degree C D = 0) → I.pair H F D = 0) :
    ∀ D : Curve X, Set.range D.f ⊆ G.fibre y → degree D L = 0 := by
  by_cases e : x = y
  · exact e ▸ hz
  obtain ⟨R,⟨u,hu⟩,⟨v,hv⟩⟩ := throughPair G.Y G.projective hx hy e
  obtain ⟨A,m,_,hm,hem⟩ := coverInImage G.proj R (by rw [G.surj.range_eq]; exact Set.subset_univ _)
  obtain ⟨u,rfl⟩ := hm u
  obtain ⟨v,rfl⟩ := hm v
  have hu' : (A.f ≫ G.q) u = x := by rw [← hem]; exact hu
  have hv' : (A.f ≫ G.q) v = y := by rw [← hem]; exact hv
  have hA : ¬ A.Vertical G.q := fun h => e (hu'.symm.trans ((h u v).trans hv'))
  obtain ⟨w,hw⟩ := G.surj x
  obtain ⟨T,B,b,f,j,ht,htp,hb,hf,hj,heq,hd,_,hs,hq,hfull⟩ :=
    Parameters.family G hg (w := w) (hw.symm ▸ hxv) A ⟨u,hu'.trans hw.symm⟩ hA
  obtain ⟨M,l,_,hms,em⟩ := coverInImage hb A hs
  have hsur : Function.Surjective (M.f ≫ f) := by
    intro z
    obtain ⟨t,ht'⟩ := hq.ge (Set.mem_range_self z)
    obtain ⟨s,rfl⟩ := hms t
    refine ⟨s,j.isClosedEmbedding.injective ?_⟩
    change (M.f ≫ f ≫ j) s = j z
    rw [← heq,← Category.assoc,← em,Category.assoc]
    exact ht'
  have hsur' : Function.Surjective f := fun z => by
    obtain ⟨s,hs⟩ := hsur z
    exact ⟨M.f s,hs⟩
  have hk : (b ≫ G.p.f) ≫ X.toSpec = T.toSpec := by
    rw [Category.assoc,G.p.projective.2,hb.2]
  obtain ⟨N,hr,hN⟩ := Parameters.nefPull hn ht hk hl
  obtain ⟨z,hz'⟩ := hq.le (show x ∈ Set.range (A.f ≫ G.q) from ⟨u,hu'⟩)
  have hcz : IsClosed ({z} : Set B.S) :=
    j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr (by rw [Set.image_singleton,hz']; exact hx)
  have hzero := restrictClass hn G ht hb heq hr (u := z) (by rw [hz']; exact hz)
  have hvert := (FibreIndex.test ht htp f hf hsur' hd N hN z hcz hzero M hsur
    (slice T ht htp)).2
  apply returnClass hn G hl.1 ht hb heq hr hvert hy
  intro t ht'
  change G.q t = y at ht'
  exact hfull t (hq.le ⟨v,hv'.trans ht'.symm⟩) (ht'.symm ▸ hyv)

end BCHM.NR.Spread
end
