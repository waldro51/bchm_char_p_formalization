module

public import BCHM.Session5.DesModels

/-! Numerical pullbacks and strict transforms on arbitrary common refinements. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W V U : Variety k}

lemma degreeAlong [IsAlgClosed k] (b : Modification W Y) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (f : W.S ⟶ V.S) (ρ : Y.S ⟶ U.S) (ζ : V.S ⟶ U.S) (h : f ≫ ζ = b.f ≫ ρ)
    {D : Divisor Y} {G : Divisor W} (hd : RCartier D) (hg : PullsTo b D G)
    (C : Curve W) (hv : C.Vertical f) :
    degree C G = 0 ∨ ∃ C' : Curve Y, C'.Vertical ρ ∧ degree C G = degree C' D := by
  obtain ⟨L, hl, hc, _⟩ := pullbackExists hy hw b D hd
  obtain rfl := equalPulls hy hw hd hg hl
  have hdeg := (degreeRestriction C G hc hw).2
  by_cases hn : ∃ x y, b.f (C.f x) ≠ b.f (C.f y)
  · let C' : Curve Y := ⟨C.T, C.normal, C.dim, C.proper, C.f ≫ b.f,
      by rw [Category.assoc, b.projective.2, C.overK], hn⟩
    obtain ⟨⟨B, hb⟩, he⟩ := degreeRestriction C' D hd hy
    refine Or.inr ⟨C', ?_, (hdeg B (pullRestricts hy hw hg C.f hb)).trans (he B hb).symm⟩
    intro x y
    change (b.f ≫ ρ) (C.f x) = (b.f ≫ ρ) (C.f y)
    rw [← h, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv x y]
  · have hs : ∀ x y, (C.f ≫ b.f) x = (C.f ≫ b.f) y :=
      fun x y => by_contra fun hxy => hn ⟨x, y, hxy⟩
    exact Or.inl (by simpa using hdeg 0 (pullRestricts hy hw hg C.f (restrictsConstant hs hd)))

lemma nefAlong [IsAlgClosed k] (b : Modification W Y) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (f : W.S ⟶ V.S) (hf : ProjectiveOver f) (ρ : Y.S ⟶ U.S) (hρ : ProjectiveOver ρ)
    (ζ : V.S ⟶ U.S) (h : f ≫ ζ = b.f ≫ ρ) {D : Divisor Y} {G : Divisor W}
    (hd : Nef ρ D) (hg : PullsTo b D G) : Nef f G := by
  obtain ⟨L, hl, hc, _⟩ := pullbackExists hy hw b D hd.1
  obtain rfl := equalPulls hy hw hd.1 hg hl
  refine (nefCurveCriterion f hf hw G hc).mpr fun C hv => ?_
  obtain h0 | ⟨C', hv', he⟩ := degreeAlong b hy hw f ρ ζ h hd.1 hg C hv
  · exact h0.ge
  · exact ((nefCurveCriterion ρ hρ hy D hd.1).mp hd C' hv').trans_eq he.symm

lemma pushTransform {π : X.S ⟶ U.S} (φ : BirationalContraction π) (hx : IsNormal X.S)
    (a : Modification W X) (b : Modification W φ.Y) (u : Modification W φ.W)
    (ha : u.f ≫ φ.a.f = a.f) (hb : u.f ≫ φ.b.f = b.f) {D : Divisor X}
    {E : Divisor φ.Y} {G : Divisor W} (h : TransformsTo φ D E) (hd : PullsTo a D G) :
    PushesTo b G E := by
  intro Q F hF
  have hq : φ.b.f (u.f F.val) = Q.val :=
    (congrArg (fun m : W.S ⟶ φ.Y.S => m F.val) hb).trans hF
  have h1 : Order.coheight (φ.b.f (u.f F.val)) = 1 := by rw [hq, Q.property]
  let L : Prime φ.W := ⟨u.f F.val, Resolution.coheight_one φ.b φ.normal _ h1⟩
  let P : Prime X := ⟨_, φ.noExtraction L h1⟩
  have hp : a.f F.val = P.val :=
    congrArg (fun m : W.S ⟶ X.S => m F.val) ha.symm
  exact (pullPush a hx hd P F hp).trans (h L P Q rfl hq).symm

end BCHM.NV
end
end
