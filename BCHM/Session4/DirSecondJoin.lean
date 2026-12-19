module

public import BCHM.Session4.DirSecondStart
import BCHM.Session4.ExDimension
import BCHM.Session5.MovCompare
import BCHM.Session2.ResolutionStalk

/-! Refine the two graphs together. The adjoint error is effective and
exceptional over the replacement. The second polarization comparison
provides the inequality at every old prime over the punctured base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Second
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {M : LoweredModel A} {r : M.φ.Y.S ⟶ Y.S}
    {H₂ : Divisor M.φ.Y} {P : Divisor Y}

structure Joint (M : LoweredModel A) {r : M.φ.Y.S ⟶ Y.S}
    (ψ : BirationalContraction r) where
  W : Variety k
  normal : IsNormal W.S
  u : Modification W M.φ.W
  v : Modification W ψ.W
  centre : u.f ≫ M.φ.b.f = v.f ≫ ψ.a.f

namespace Joint
variable {ψ : BirationalContraction r}
variable (J : Joint M ψ)

abbrev a := composeModification J.u M.φ.a
abbrev b := composeModification J.v ψ.b
abbrev middle := composeModification J.v ψ.a
abbrev source := composeModification J.a A.extract

theorem first (E : Prime J.W) (hE : Order.coheight (J.middle.f E.val) = 1) :
    Order.coheight (J.a.f E.val) = 1 := by
  have he : M.φ.b.f (J.u.f E.val) = J.middle.f E.val :=
    congrArg (fun f : J.W.S ⟶ M.φ.Y.S => f E.val) J.centre
  have h : Order.coheight (M.φ.b.f (J.u.f E.val)) = 1 := by rw [he,hE]
  let I : Prime M.φ.W := ⟨_,Resolution.coheight_one M.φ.b M.φ.normal _ h⟩
  exact M.φ.noExtraction I h

theorem second (E : Prime J.W) (hE : Order.coheight (J.b.f E.val) = 1) :
    Order.coheight (J.middle.f E.val) = 1 := by
  let I : Prime ψ.W := ⟨_,Resolution.coheight_one ψ.b ψ.normal _ hE⟩
  exact ψ.noExtraction I hE

theorem noExtraction (E : Prime J.W) (hE : ¬Exceptional J.b E) : ¬Exceptional J.a E :=
  not_not.mpr (J.first E (J.second E (not_not.mp hE)))

theorem middleBase (g : Modification Y A.U) (he : r ≫ g.f = M.φ.ρ) :
    J.middle.f ≫ M.φ.ρ = J.b.f ≫ ψ.ρ ≫ g.f := by
  change (J.v.f ≫ ψ.a.f) ≫ M.φ.ρ = (J.v.f ≫ ψ.b.f) ≫ ψ.ρ ≫ g.f
  rw [← he,Category.assoc,← Category.assoc ψ.a.f,ψ.overBase]
  simp only [Category.assoc]

theorem overBase (g : Modification Y A.U) (he : r ≫ g.f = M.φ.ρ) :
    J.a.f ≫ A.extract.f ≫ A.f = J.b.f ≫ ψ.ρ ≫ g.f := by
  rw [← J.middleBase g he]
  change (J.u.f ≫ M.φ.a.f) ≫ _ = (J.v.f ≫ ψ.a.f) ≫ _
  rw [Category.assoc,M.φ.overBase,← Category.assoc,J.centre]

theorem firstCoeff {D : Divisor A.X₁} {G : Divisor M.φ.Y}
    (ht : TransformsTo M.φ D G) (E : Prime J.W) (Q : Prime A.X₁) (T : Prime M.φ.Y)
    (hQ : J.a.f E.val = Q.val) (hT : J.middle.f E.val = T.val) :
    G T = D Q := by
  let I : Prime M.φ.W := ⟨J.u.f E.val,Resolution.coheight_one M.φ.a A.pair.2.1.1 _
    (hQ.symm ▸ Q.property)⟩
  have he : M.φ.b.f (J.u.f E.val) = J.middle.f E.val :=
    congrArg (fun f : J.W.S ⟶ M.φ.Y.S => f E.val) J.centre
  exact ht I Q T hQ (he.trans hT)

theorem coefficient {D : Divisor A.X₁} {G : Divisor M.φ.Y} {F : Divisor ψ.Y}
    (ht : TransformsTo M.φ D G) (hu : TransformsTo ψ G F)
    (E : Prime J.W) (Q : Prime A.X₁) (T : Prime ψ.Y)
    (hQ : J.a.f E.val = Q.val) (hT : J.b.f E.val = T.val) : F T = D Q := by
  have h : Order.coheight (J.b.f E.val) = 1 := by rw [hT,T.property]
  let I : Prime ψ.W := ⟨_,Resolution.coheight_one ψ.b ψ.normal _ h⟩
  let Z : Prime M.φ.Y := ⟨_,J.second E h⟩
  exact (hu I Z T rfl hT).trans (J.firstCoeff ht E Q Z hQ rfl)

theorem canonical {K : Divisor ψ.Y} (h : TransformsTo ψ M.K K) :
    ∃ D, IsCanonical D ∧ PushesTo J.a D A.K ∧ PushesTo J.b D K := by
  obtain ⟨D,⟨hd,ha⟩,_⟩ := canonicalLift J.a A.pair.2.1.1 J.normal A.K A.pair.2.1.2.1
  refine ⟨D,hd,ha,fun P E hP => ?_⟩
  have hE : Order.coheight (J.b.f E.val) = 1 := by rw [hP,P.property]
  let Q : Prime A.X₁ := ⟨_,J.first E (J.second E hE)⟩
  exact (ha Q E rfl).trans (J.coefficient M.canonical h E Q P rfl hP).symm

end Joint

section
variable (T : PolarModel r M.K M.B H₂ M.S.divisor P) (J : Joint M T.φ)

theorem adjointComparison :
    ∃ D G, PullsTo J.a A.adjoint D ∧ PullsTo J.b (T.K'+T.B') G ∧
      G ≤ D ∧ ∀ E, ¬Exceptional J.b E → G E = D E := by
  have hx := A.pair.2.1.1
  have hd : RCartier A.adjoint := A.pair.2.1.2.2
  obtain ⟨D,hD,_,hDa⟩ := pullbackExists hx J.normal J.a A.adjoint hd
  obtain ⟨N,hN,hN'⟩ := T.comparison
  have hM := M.pair.1.2.2
  have hT := T.pair.1.1.2.2
  obtain ⟨G,hG,_,_⟩ := pullbackExists T.φ.normalW J.normal J.v N
    (pullRCartier T.φ.a M.φ.normal T.φ.normalW hM hN)
  have he := pullbackComposite T.φ.a J.v J.middle rfl M.φ.normal T.φ.normalW J.normal
    _ _ _ hM hN hG
  have hb := pullbackComposite T.φ.b J.v J.b rfl T.φ.normal T.φ.normalW J.normal
    _ _ _ hT hN' hG
  have hle := NV.nonPositiveRefinement M.φ hx J.a J.middle J.normal J.u
    ⟨rfl,J.centre⟩ hd M.negative.1 hD he
  refine ⟨D,G,hD,hb,hle,fun E hE => ?_⟩
  let Q : Prime A.X₁ := ⟨_,not_not.mp (J.noExtraction E hE)⟩
  let Z : Prime M.φ.Y := ⟨_,J.second E (not_not.mp hE)⟩
  exact (he.pushesTo M.φ.normal J.normal Z E rfl).trans
    ((J.firstCoeff (firstTransform M) E Q Z rfl rfl).trans (hDa Q E rfl).symm)

theorem polarizationComparison (g : Modification Y A.U) (he : r ≫ g.f = M.φ.ρ)
    (hs : support T.S = (T.φ.ρ ≫ g.f) ⁻¹' {A.z})
    {H₀ : Divisor A.X₀} {H₁ : Divisor A.X₁} (hc : Cartier H₀)
    (h₁ : PullsTo A.extract H₀ H₁) (h₂ : TransformsTo M.φ H₁ H₂)
    {D G : Divisor J.W} (hD : PullsTo J.source H₀ D) (hG : PullsTo J.b T.H' G) :
    (∀ E : Prime J.W, Order.coheight (J.b.f E.val) = 1 → D E = G E) ∧
    ∀ E : Prime J.W, Order.coheight (J.source.f E.val) = 1 →
      J.b.f E.val ∉ support T.S → G E ≤ D E := by
  have hx := A.pair.2.1.1
  have hr := realCartierOfFactorial M.factorial H₂
  obtain ⟨U,hU,_,hUp⟩ := pullbackExists M.φ.normal J.normal J.middle H₂ hr
  obtain ⟨D',hD',_,hDp⟩ := pullbackExists hx J.normal J.a H₁
    (realCartierOfFactorial A.factorial _)
  have hD'' := pullbackComposite A.extract J.a J.source rfl A.originalNormal hx J.normal
    _ _ _ (realCartier hc) h₁ hD'
  obtain rfl := samePullback J.source A.originalNormal J.normal (realCartier hc) hD hD''
  constructor
  · intro E hE
    let Q : Prime A.X₁ := ⟨_,J.first E (J.second E hE)⟩
    let Z : Prime T.φ.Y := ⟨_,hE⟩
    exact (hDp Q E rfl).trans ((J.coefficient h₂ T.marked E Q Z rfl rfl).symm.trans
      (hG.pushesTo T.φ.normal J.normal Z E rfl).symm)
  · intro E hE hoff
    have hq := Resolution.coheight_one A.extract A.originalNormal (J.a.f E.val) hE
    let Q : Prime A.X₁ := ⟨_,hq⟩
    let I : Prime M.φ.W := ⟨_,Resolution.coheight_one M.φ.a hx _ hq⟩
    have hI : M.φ.b.f I.val = J.middle.f E.val :=
      congrArg (fun f : J.W.S ⟶ M.φ.Y.S => f E.val) J.centre
    have hz : M.φ.ρ (M.φ.b.f I.val) ≠ A.z := by
      rw [hI,← Scheme.Hom.comp_apply,J.middleBase g he,Scheme.Hom.comp_apply]
      rw [hs] at hoff
      exact hoff
    let Z : Prime M.φ.Y := ⟨M.φ.b.f I.val,firstSurvives M I hq hz⟩
    have hle := NV.nonPositiveRefinement T.φ M.φ.normal J.middle J.b J.normal J.v
      ⟨rfl,rfl⟩ hr T.error hU hG
    exact (hle E).trans_eq ((hUp Z E hI.symm).trans
      ((h₂ I Q Z rfl rfl).trans (hDp Q E rfl).symm))

end
end BCHM.BPF.Second
end
