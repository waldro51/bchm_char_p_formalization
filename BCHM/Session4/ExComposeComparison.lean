module

public import BCHM.Session4.ExDimension
import BCHM.Session4.ExGraph
import BCHM.Session2.ResolutionStalk
import BCHM.DropBase
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    (φ : BirationalContraction π) (ψ : BirationalContraction φ.ρ)
    {R : Variety k} (r : Modification R φ.W) (s : Modification R ψ.W)
    (hR : IsNormal R.S) (hc : r.f ≫ φ.b.f = s.f ≫ ψ.a.f)

include hc in
private theorem intermediateCentre (E : Prime R) : φ.b.f (r.f E.val) = ψ.a.f (s.f E.val) :=
  congrArg (fun t : R.S ⟶ φ.Y.S => t E.val) hc

/-- The common refinement of the two comparison graphs marks the composite. -/
abbrev composedContraction : BirationalContraction π where
  Y := ψ.Y
  normal := ψ.normal
  ρ := ψ.ρ
  projective := ψ.projective
  W := R
  normalW := hR
  a := composeModification r φ.a
  b := composeModification s ψ.b
  overBase := by
    change (r.f ≫ φ.a.f) ≫ π = (s.f ≫ ψ.b.f) ≫ ψ.ρ
    rw [Category.assoc, φ.overBase, ← Category.assoc, hc, Category.assoc, ψ.overBase, Category.assoc]
  noExtraction := by
    intro E hE
    change Order.coheight (ψ.b.f (s.f E.val)) = 1 at hE
    let J : Prime ψ.W := ⟨s.f E.val, Resolution.coheight_one ψ.b ψ.normal _ hE⟩
    have hI : Order.coheight (φ.b.f (r.f E.val)) = 1 := by
      rw [intermediateCentre φ ψ r s hc E]
      exact ψ.noExtraction J hE
    let I : Prime φ.W := ⟨r.f E.val, Resolution.coheight_one φ.b φ.normal _ hI⟩
    exact φ.noExtraction I hI

theorem transformsComposed {D : Divisor X} {G : Divisor φ.Y} {H : Divisor ψ.Y}
    (hD : TransformsTo φ D G) (hG : TransformsTo ψ G H) :
    TransformsTo (composedContraction φ ψ r s hR hc) D H := by
  intro E P Q hP hQ
  change ψ.b.f (s.f E.val) = Q.val at hQ
  let J : Prime ψ.W := ⟨s.f E.val, Resolution.coheight_one ψ.b ψ.normal _ (hQ.symm ▸ Q.property)⟩
  let S : Prime φ.Y := ⟨ψ.a.f J.val, ψ.noExtraction J (hQ.symm ▸ Q.property)⟩
  have hI : φ.b.f (r.f E.val) = S.val := intermediateCentre φ ψ r s hc E
  let I : Prime φ.W := ⟨r.f E.val, Resolution.coheight_one φ.b φ.normal _ (hI.symm ▸ S.property)⟩
  exact (hG J S Q rfl hQ).trans (hD I P S hP hI)

/-- The effective comparison errors add on a common refinement. A source
prime lost in either step has a strictly positive composite error. -/
theorem negativeComposed (hx : IsNormal X.S) {D : Divisor X} {G : Divisor φ.Y}
    {H : Divisor ψ.Y} (hD : RCartier D) (htD : TransformsTo φ D G) (htG : TransformsTo ψ G H)
    (hφ : Negative φ D G) (hψ : Negative ψ G H) :
    Negative (composedContraction φ ψ r s hR hc) D H := by
  let θ := composedContraction φ ψ r s hR hc
  obtain ⟨A,hA,hAr,_⟩ := pullbackExists hx φ.normalW φ.a D hD
  obtain ⟨B,hB,hBr,_⟩ := pullbackExists φ.normal φ.normalW φ.b G hφ.1.1
  obtain ⟨C,hC,hCr,_⟩ := pullbackExists φ.normal ψ.normalW ψ.a G hφ.1.1
  obtain ⟨F,hF,hFr,_⟩ := pullbackExists ψ.normal ψ.normalW ψ.b H hψ.1.1
  obtain ⟨A',hA',_,hAp⟩ := pullbackExists φ.normalW hR r A hAr
  obtain ⟨B',hB',_,hBp⟩ := pullbackExists φ.normalW hR r B hBr
  obtain ⟨C',hC',_,hCp⟩ := pullbackExists ψ.normalW hR s C hCr
  obtain ⟨F',hF',_,hFp⟩ := pullbackExists ψ.normalW hR s F hFr
  have hDA : PullsTo θ.a D A' :=
    pullbackComposite φ.a r θ.a rfl hx φ.normalW hR _ _ _ hD hA hA'
  have hHF : PullsTo θ.b H F' :=
    pullbackComposite ψ.b s θ.b rfl ψ.normal ψ.normalW hR _ _ _ hψ.1.1 hF hF'
  let a₀ := composeModification r φ.b
  let b₀ := composeModification s ψ.a
  have hGB : PullsTo a₀ G B' :=
    pullbackComposite φ.b r a₀ rfl φ.normal φ.normalW hR _ _ _ hφ.1.1 hB hB'
  have hGC : PullsTo b₀ G C' :=
    pullbackComposite ψ.a s b₀ rfl φ.normal ψ.normalW hR _ _ _ hφ.1.1 hC hC'
  rw [← modificationEqOfMap a₀ b₀ hc] at hGC
  have hmid := samePullback a₀ φ.normal hR hφ.1.1 hGB hGC
  have hBA (E : Prime φ.W) : B E ≤ A E := by
    obtain ⟨d,g,hd,hg,hle,_⟩ := hφ.1.2 E
    simpa only [← (hA E).unique hd hx, ← (hB E).unique hg φ.normal] using hle
  have hFC (E : Prime ψ.W) : F E ≤ C E := by
    obtain ⟨d,g,hd,hg,hle,_⟩ := hψ.1.2 E
    simpa only [← (hC E).unique hd φ.normal, ← (hF E).unique hg ψ.normal] using hle
  have hBA' : B' ≤ A' := sub_nonneg.mp (effectivePullback r φ.normalW hR (A-B) (A'-B')
    (Session1.realSub hAr hBr) (sub_nonneg.mpr hBA) (pullsSub r hA' hB'))
  have hFC' : F' ≤ C' := sub_nonneg.mp (effectivePullback s ψ.normalW hR (C-F) (C'-F')
    (Session1.realSub hCr hFr) (sub_nonneg.mpr hFC) (pullsSub s hC' hF'))
  have hle : F' ≤ A' := hFC'.trans (hmid ▸ hBA')
  refine ⟨⟨hψ.1.1, fun E => ⟨A' E, F' E, hDA E, hHF E, hle E, ?_⟩⟩, ?_⟩
  · intro hE
    let P : Prime X := ⟨θ.a.f E.val, θ.noExtraction E hE⟩
    let Q : Prime ψ.Y := ⟨θ.b.f E.val, hE⟩
    exact ((hHF.pushesTo ψ.normal hR) Q E rfl).trans
      ((transformsComposed φ ψ r s hR hc htD htG E P Q rfl rfl).trans
      ((hDA.pushesTo hx hR) P E rfl).symm)
  · intro E hE hExc
    refine ⟨A' E, F' E, hDA E, hHF E, ?_⟩
    change Order.coheight (φ.a.f (r.f E.val)) = 1 at hE
    change Order.coheight (ψ.b.f (s.f E.val)) ≠ 1 at hExc
    let I : Prime φ.W := ⟨r.f E.val, Resolution.coheight_one φ.a hx _ hE⟩
    by_cases hI : Order.coheight (φ.b.f I.val) = 1
    · have hJ : Order.coheight (ψ.a.f (s.f E.val)) = 1 := by
        rw [← intermediateCentre φ ψ r s hc E]
        exact hI
      let J : Prime ψ.W := ⟨s.f E.val, Resolution.coheight_one ψ.a φ.normal _ hJ⟩
      obtain ⟨d,g,hd,hg,hlt⟩ := hψ.2 J hJ hExc
      rw [← (hC J).unique hd φ.normal, ← (hF J).unique hg ψ.normal] at hlt
      rw [← hFp J E rfl, ← hCp J E rfl] at hlt
      exact hlt.trans_le (hmid ▸ hBA' E)
    · obtain ⟨d,g,hd,hg,hlt⟩ := hφ.2 I hE hI
      rw [← (hA I).unique hd hx, ← (hB I).unique hg φ.normal] at hlt
      rw [← hBp I E rfl, ← hAp I E rfl] at hlt
      exact (hmid.symm ▸ hFC' E).trans_lt hlt

/-- Numerical equivalence of two adjoints descends to their strict transforms. -/
theorem numericalStrictTransform [IsAlgClosed k] (hx : IsNormal X.S) (hy : QFactorial φ.Y)
    {D G : Divisor X} {D' G' : Divisor φ.Y} (hD : RCartier D) (hG : RCartier G)
    (htD : TransformsTo φ D D') (htG : TransformsTo φ G G') (hn : NumEq π D G) :
    NumEq φ.ρ D' G' := by
  have hDr := realCartierOfFactorial hy D'
  have hGr := realCartierOfFactorial hy G'
  obtain ⟨A,hA,hAr,_⟩ := pullbackExists hx φ.normalW φ.a D hD
  obtain ⟨B,hB,hBr,hBp⟩ := pullbackExists φ.normal φ.normalW φ.b D' hDr
  have hdiff : GraphDifference φ D (A-B) := ⟨D',A,B,htD,hA,hB,rfl⟩
  obtain ⟨G₀,C,F,htG₀,hC,hF,he⟩ := graphNumerical hx φ hy D G hG hn (A-B) hdiff
  have hG₀ : G₀ = G' := (transformUnique hx φ G).unique htG₀ htG
  rw [hG₀] at hF
  have hCr := pullRCartier φ.a hx φ.normalW hG hC
  have hFr := pullRCartier φ.b φ.normal φ.normalW hGr hF
  have hAC : NumEq (φ.a.f ≫ π) A C :=
    ⟨Session1.realSub hAr hCr,
      degreePullOfVertical φ.a hx φ.normalW hn.1 (pullsSub φ.a hA hC) (· = 0) rfl hn.2⟩
  have heq : B-F = A-C := by
    calc
      _ = A-C-((A-B)-(C-F)) := by abel
      _ = _ := by rw [he, sub_self, sub_zero]
  have hBF : NumEq (φ.b.f ≫ φ.ρ) B F := by rw [← φ.overBase, NumEq, heq]; exact hAC
  exact NV.pushNumerical φ.b φ.projective φ.normal φ.normalW hy B F D' G'
    hBp (pullPush φ.b φ.normal φ.normalW hGr hF) hBF

end BCHM.Session4
end
end
