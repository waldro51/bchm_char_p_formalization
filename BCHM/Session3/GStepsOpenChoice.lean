module

public import BCHM.Session3.GStepsCommonMark
public import BCHM.Session3.GStepsOpenPerturb
import BCHM.Session3.SpreadGeometry

/-! # Opens of the fixed spread

For each finite segment we choose an open of the fixed spread over
an affine open of the ground variety containing the retained point.
The two segments giving a comparison are then restricted to a common
open. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts.Sequence
open Session3 SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k]
    {U W V : Variety k} {f : W.S ⟶ U.S} {D : Sequence f}

structure Fixed (D : Sequence f) (V : Variety k) where
  R : CutModel V
  b : V.S ⟶ (D.B 0).S
  op : IsOpenImmersion b
  overK : b ≫ (D.B 0).toSpec = V.toSpec
  keeps : ∀ x, (D.j 0 ≫ f) x ⤳ D.z → x ∈ Set.range b
  source : Portion (D.S 0) R b

attribute [local instance] op Fixed.op Portion.op OnOpen.op
variable (H : Fixed D V)

abbrev Fixed.e := H.b ≫ D.j 0

abbrev Fixed.g := H.e ≫ f

theorem Fixed.point : ∃ x, (H.R.π ≫ H.g) x ⤳ D.z := by
  obtain ⟨x,hx⟩ := D.point 0
  obtain ⟨y,rfl⟩ := H.source.image.ge (H.keeps _ hx)
  exact ⟨y,by
    change (H.R.π ≫ (H.b ≫ D.j 0) ≫ f) y ⤳ _
    rw [Category.assoc H.b,← Category.assoc,← H.source.square,Category.assoc]
    exact hx⟩

theorem Fixed.keeps' (x) (hx : f x ⤳ D.z) : x ∈ Set.range H.e := by
  obtain ⟨a,rfl⟩ := D.keeps 0 _ hx
  obtain ⟨b,rfl⟩ := H.keeps _ hx
  exact ⟨b,rfl⟩

structure Window (H : Fixed D V) (n : ℕ) where
  O : V.S.Opens
  keeps : ∀ x, H.g x ⤳ D.z → x ∈ O
  stage : ∀ m ≤ n, Set.range (O.ι ≫ H.e) ⊆ Set.range (D.j m)

theorem Fixed.windows (n : ℕ) : ∃ L : Window H n, IsAffineHom L.O.ι := by
  choose O hg ho using D.opens
  let Z : U.S.Opens := ⟨⋂ i ∈ Finset.range (n+1), (O i : Set U.S),
    isOpen_biInter_finset fun i _ => (O i).isOpen⟩
  have hz : D.z ∈ Z := Set.mem_iInter₂.mpr fun i _ => hg i
  obtain ⟨P,hP,hg',hp⟩ := exists_isAffineOpen_mem_and_subset hz
  have : IsAffine P.toScheme := hP
  have := U.quasiProjective.isSeparated
  have ha : IsAffineHom P.ι := IsAffineHom.of_comp _ U.toSpec
  have ha' : IsAffineHom (H.g ⁻¹ᵁ P).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict H.g P) ha
  refine ⟨⟨H.g ⁻¹ᵁ P,fun x hx => show H.g x ∈ P from hx.mem_open P.isOpen hg',?_⟩,ha'⟩
  rintro i hi _ ⟨y,rfl⟩
  apply ho i
  exact Set.mem_iInter₂.mp
    (show H.g y.val ∈ ⋂ m ∈ Finset.range (n+1), (O m : Set U.S) from hp y.property)
      i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

variable {H} {n m : ℕ} (L : Window H n)

def Window.common (J : Window H m) : Window H m where
  O := L.O ⊓ J.O
  keeps x hx := ⟨L.keeps x hx,J.keeps x hx⟩
  stage i hi := by
    rintro _ ⟨x,rfl⟩
    exact J.stage i hi ⟨⟨x.val,x.property.2⟩,rfl⟩

theorem Window.nonempty : (L.O : Set V.S).Nonempty := by
  obtain ⟨x,hx⟩ := H.point
  exact ⟨_,L.keeps _ hx⟩

theorem Window.preimage : ((H.R.π ⁻¹ᵁ L.O) : Set H.R.X.S).Nonempty := by
  obtain ⟨x,hx⟩ := H.point
  exact ⟨x,L.keeps _ hx⟩

abbrev Window.part := Portion.ofOpen H.R L.O L.nonempty L.preimage

abbrev Window.base : Base D (Open.openPart V L.O L.nonempty) where
  e := L.O.ι ≫ H.e
  op := inferInstance
  overK := by rw [Fixed.e,Category.assoc,Category.assoc,D.overK,H.overK]
  keeps x hx := by
    obtain ⟨y,rfl⟩ := H.keeps' x hx
    exact ⟨⟨y,L.keeps y hx⟩,rfl⟩
  A := Portion.openCut H.R L.O L.nonempty L.preimage
  i := L.O.ι ≫ H.b
  base := Category.assoc _ _ _
  source := H.source.trans L.part rfl

theorem Window.stage' (i : ℕ) (hi : i ≤ n) :
    Set.range L.base.e ⊆ Set.range (D.j i) := L.stage i hi

def Window.atLast : At L.base n := Classical.choice (exists_at L.stage')

abbrev Window.marked (ha : IsAffineHom L.O.ι) : OnOpen H.R.π H.g D.z :=
  ⟨L.base.A.X,_,L.base.A.π,L.base.A.proj,L.base.A.normal,L.part.i,L.O.ι,L.part.op,
    ha,L.part.square,fun P hp => L.part.image.ge (by rw [Scheme.Opens.range_ι]; exact L.keeps _ hp),
    L.atLast.p.mark,L.atLast.p.small⟩

theorem Window.nef (ha : IsAffineHom L.O.ι) {r : ℝ}
    (hn : Nef (D.S n).π ((D.S n).D + r • (D.S n).C)) :
    NefOn (L.marked ha).φ (Open.divisor (L.marked ha).i (H.R.D + r • H.R.C)) := by
  have he : Open.divisor (L.marked ha).i (H.R.D + r • H.R.C) =
      L.base.A.D + r • L.base.A.C := by
    change Open.divisor L.part.i _ = _
    rw [L.part.adj,L.part.scale]
    ext P
    simp only [Open.coeff,Finsupp.add_apply,Finsupp.smul_apply]
  rw [he]
  refine ⟨_,?_,L.atLast.part.nef hn⟩
  intro E P Q hp hq
  change (L.atLast.R.D + r • L.atLast.R.C) Q = _
  simp only [Finsupp.add_apply,Finsupp.smul_apply,
    L.atLast.p.adj E P Q hp hq,L.atLast.p.scale E P Q hp hq]

end BCHM.Graphs.Cuts.Sequence
end
