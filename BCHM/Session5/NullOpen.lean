module

public import BCHM.Session5.NullData
public import BCHM.Session5.NullSpread
public import BCHM.Session5.IncidenceLift
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Form a family by restricting the Stein contraction. The fibre evaluations
have finite fibres, so the new parametrizations are nonconstant. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Null
open NV Session1
variable {k : Type u} [Field k] {X W B T Y : Variety k}

theorem nonconstant (g : T.S ⟶ Y.S) (h : T.S ⟶ X.S)
    (hi : ∀ y, IsClosed ({y} : Set Y.S) → Set.InjOn h (g ⁻¹' {y}))
    (a : Modification W T) [AlgebraicGeometry.IsFinite a.f]
    (f : W.S ⟶ B.S) (v : B.S ⟶ Y.S) (hv : ProjectiveOver v)
    (he : f ≫ v = a.f ≫ g) (b : B.S) (hc : IsClosed ({b} : Set B.S))
    (A : Curve W) (ha : Set.range A.f = f ⁻¹' {b}) :
    ∃ u w, (A.f ≫ a.f ≫ h) u ≠ (A.f ≫ a.f ≫ h) w := by
  have hb := NR.closedImage v hv.2 b hc
  have hm (u : A.T.S) : a.f (A.f u) ∈ g ⁻¹' {v b} :=
    (congrArg (fun l : W.S ⟶ Y.S => l (A.f u)) he.symm).trans
      (congrArg v (show f (A.f u) = b from ha.le (Set.mem_range_self _)))
  by_contra! eq
  obtain ⟨u,w,hne⟩ := A.nonconstant
  exact hne (constantOverFinite A.f a.f _ (fun x => hi _ hb (hm x) (hm u) (eq x u)) u w)

theorem restrictFamily {L : Divisor X} (f : W.S ⟶ B.S) (hf : Contraction f)
    (e : W.S ⟶ X.S) (hk : e ≫ X.toSpec = W.toSpec)
    (V : B.S.Opens) (hv : (V : Set B.S).Nonempty) (hflat : Flat (f ∣_ V))
    (hm : ∀ b ∈ V, IsClosed ({b} : Set B.S) →
      ∃ C : Curve X, Member f e C b ∧ degree C L = 0) :
    ∃ Z : NullIncidence L, ∀ C : Curve X, ∀ b ∈ V, IsClosed ({b} : Set B.S) →
      Member f e C b → Represents Z C := by
  have ht : ((f ⁻¹ᵁ V) : Set W.S).Nonempty := by
    obtain ⟨y,hy⟩ := hv
    obtain ⟨w,rfl⟩ := hf.2.2.1 y
    exact ⟨w,hy⟩
  let R := openPart W (f ⁻¹ᵁ V) ht
  let S := openPart B V hv
  let d : R.S ⟶ S.S := f ∣_ V
  let h : R.S ⟶ X.S := (f ⁻¹ᵁ V).ι ≫ e
  have hd : Contraction d := contractionOpen hf V hv ht
  have he : h ≫ X.toSpec = R.toSpec := by
    change ((f ⁻¹ᵁ V).ι ≫ e) ≫ X.toSpec = (f ⁻¹ᵁ V).ι ≫ W.toSpec
    rw [Category.assoc,hk]
  have lift (b : S.S) (C : Curve X) (hc : Member f e C b.val) :
      Member d h C b := by
    obtain ⟨j,hj,hj'⟩ := hc
    obtain ⟨l,hl,hl'⟩ := liftMemberToOpen f V b C j hj
    exact ⟨l,hl',by change l ≫ (f ⁻¹ᵁ V).ι ≫ e = C.f; rw [← Category.assoc,hl,hj']⟩
  have hmem (b : S.S) (hc : IsClosed ({b} : Set S.S)) :
      ∃ (C : Curve X) (j : C.T.S ⟶ R.S), Set.range j = d ⁻¹' {b} ∧
        j ≫ h = C.f ∧ degree C L = 0 := by
    obtain ⟨C,hC,hz⟩ := hm b.val b.property (NR.closedImage (X := S) V.ι rfl b hc)
    obtain ⟨j,hj,he⟩ := lift b C hC
    exact ⟨C,j,hj,he,hz⟩
  let Z : NullIncidence L := ⟨S,R,d,hd.1,hflat,h,he,hmem⟩
  refine ⟨Z,fun C b hb hc hC => represents Z C (⟨b,hb⟩ : S.S) ?_ (lift _ C hC)⟩
  change IsClosed ({(⟨b,hb⟩ : V)} : Set V)
  have hpre : (Subtype.val : V → B.S) ⁻¹' {b} = ({(⟨b,hb⟩ : V)} : Set V) :=
    Set.ext fun x => ⟨fun h => Subtype.ext h,
      fun h => congrArg Subtype.val (show x = (⟨b,hb⟩ : V) from h)⟩
  exact hpre ▸ (show IsClosed ((Subtype.val : V → B.S) ⁻¹' {b}) from
    hc.preimage continuous_subtypeVal)

set_option maxHeartbeats 900000 in
theorem allMembers [IsAlgClosed k] (hn : IsNormal X.S) {L : Divisor X} (hl : AbsNef L)
    (slice : Slicing k) (f : W.S ⟶ B.S) (hf : Contraction f)
    (hb : IsHProjective B.toSpec) (hw : IsNormal W.S)
    (e : W.S ⟶ X.S) (hk : e ≫ X.toSpec = W.toSpec)
    (hmove : ∀ b, IsClosed ({b} : Set B.S) → ∀ A : Curve W, Set.range A.f = f ⁻¹' {b} →
      ∃ u w, (A.f ≫ e) u ≠ (A.f ≫ e) w)
    (V : B.S.Opens) (hflat : Flat (f ∣_ V)) (hi : ∀ y ∈ V, IsIrreducible (f ⁻¹' {y}))
    (hd : ∀ x ∈ V, ∀ y ∈ V, topologicalKrullDim (f ⁻¹' {x}) = topologicalKrullDim (f ⁻¹' {y}))
    (x : B.S) (hx : x ∈ V) (hxc : IsClosed ({x} : Set B.S))
    (C : Curve X) (hC : Member f e C x) (hz : degree C L = 0) :
    ∃ Z : NullIncidence L, ∀ D : Curve X, ∀ b ∈ V, IsClosed ({b} : Set B.S) →
      Member f e D b → Represents Z D := by
  have hp : IsHProjective W.toSpec := by
    rw [← hf.1.2]
    exact IsProjectiveMorphism.comp hf.1.1 hb
  obtain ⟨j,hj,he⟩ := hC
  have hjk : j ≫ W.toSpec = C.T.toSpec := by rw [← hk,← Category.assoc,he,C.overK]
  have hjn : ∃ u v, j u ≠ j v := by
    obtain ⟨u,v,hne⟩ := C.nonconstant
    rw [← he] at hne
    exact ⟨u,v,fun h => hne (congrArg e h)⟩
  let A : Curve W := ⟨C.T,C.normal,C.dim,C.proper,j,hjk,hjn⟩
  obtain ⟨N,hr,hN⟩ := Parameters.nefPull hn hw hk hl
  have hzero : degree A N = 0 := by
    change mapDeg A A.f N = 0
    rw [mapDegRestriction hw hw hn A A.overK hk hr]
    change mapDeg A (j ≫ e) L = 0
    rw [he]
    exact hz
  apply restrictFamily f hf e hk V ⟨x,hx⟩ hflat
  intro y hy hyc
  have hdim : topologicalKrullDim (f ⁻¹' {y}) = 1 := by
    rw [hd y hy x hx,← hj]; exact curveDimension A
  obtain ⟨D,hD⟩ := parametrize hp (hyc.preimage f.continuous) (hi _ hy) hdim
  have hdeg := transport f hf hb hw hN hflat hi hxc hyc hx hy A hj hzero slice D hD
  let R : Curve X := ⟨D.T,D.normal,D.dim,D.proper,D.f ≫ e,
    by rw [Category.assoc,hk,D.overK],hmove _ hyc D hD⟩
  exact ⟨R,⟨D.f,hD,rfl⟩,(mapDegRestriction hw hw hn D D.overK hk hr).symm.trans hdeg⟩

end BCHM.NR.Null
end
