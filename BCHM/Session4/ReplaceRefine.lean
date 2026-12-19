module

public import BCHM.Session4.ReplaceGraph
public import BCHM.Session2.ResolutionProduct

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y U W Z O V P : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {T : LocalReplacement A}

theorem compareCharts (c : Modification Z W) (b : Modification Z Y)
    (g : Modification W X) (i : O.S ⟶ X.S) (j : O.S ⟶ Y.S) [IsOpenImmersion i]
    (m : P.S ⟶ W.S) [IsOpenImmersion m] (f : P.S ⟶ Y.S)
    (u : V.S ⟶ P.S) [IsOpenImmersion u] (l : V.S ⟶ O.S)
    (h₁ : u ≫ m ≫ g.f = l ≫ i) (h₂ : u ≫ f = l ≫ j)
    (p : Spec Z.S.functionField ⟶ O.S)
    (hp : p ≫ i = Z.S.fromSpecStalk (genericPoint Z.S) ≫ c.f ≫ g.f)
    (hq : p ≫ j = Z.S.fromSpecStalk (genericPoint Z.S) ≫ b.f) :
    ∀ z x, c.f z = m x → b.f z = f x := by
  let e := (fieldPull m).symm.trans c.pull
  let r := genericMap V ((fieldPull u).symm.trans e)
  have hru : r ≫ u = genericMap P e :=
    genericMap_open u _ e (fun t => congrArg e ((fieldPull u).symm_apply_apply t))
  have hem : genericMap P e ≫ m = Z.S.fromSpecStalk (genericPoint Z.S) ≫ c.f := by
    rw [c.generic]
    exact genericMap_open m e _ (fun t => congrArg c.pull ((fieldPull m).symm_apply_apply t))
  have hrl : r ≫ l = p := by
    rw [← cancel_mono i,Category.assoc,← h₁,← Category.assoc,hru,← Category.assoc,hem,
      Category.assoc,hp]
  refine agreeOnChart m f c.f b.f _ hem ?_
  rw [← hru,Category.assoc,h₂,← Category.assoc,hrl,hq]

/-- Refine the graph over the quotient by a compactification of the
local program. The common open identifies both projections, including
the images of divisorial points in the local program. -/
theorem refined (G : Gluing T) (hn : IsNormal G.Y) (hp : IsHProjective G.v)
    (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (g : Modification W X) (m : P.S ⟶ W.S) [IsOpenImmersion m] (f : P.S ⟶ T.T.S)
    (u : V.S ⟶ P.S) [IsOpenImmersion u] (l : V.S ⟶ T.O.S)
    (h₁ : u ≫ m ≫ g.f = l ≫ T.i ≫ A.i) (h₂ : u ≫ f = l ≫ T.j) :
    ∃ (Z : Variety k) (a : Modification Z R.W) (b : Modification Z (target G hn hp))
        (c : Modification Z W),
      IsNormal Z.S ∧ a.f ≫ R.b ≫ R.v = b.f ≫ G.v ∧ a.f ≫ R.a.f = c.f ≫ g.f ∧
      (∀ (z : Z.S) (x : G.O.S), R.a.f (a.f z) = G.i x ↔ b.f z = G.j x) ∧
      (∀ z x, c.f z = m x → b.f z = G.t (f x)) := by
  obtain ⟨W',r,s,_,hrs⟩ := commonModel hx R.a g
  let j : G.O.S ⟶ (target G hn hp).S := G.j
  let t : T.T.S ⟶ (target G hn hp).S := G.t
  have := G.openMaps.1
  have : IsOpenImmersion j := G.openMaps.2.1
  have hg : ProjectiveOver (X := target G hn hp) G.v := ⟨hp,rfl⟩
  obtain ⟨Z,d,b,hz,h,ha,p,hi,hj⟩ :=
    chartGraph (Y := target G hn hp) (Resolution.compose R.a r) G.v hπ hg G.i j G.maps.1
  let a := Resolution.compose r d
  let c := Resolution.compose s d
  have he : a.f ≫ R.a.f = c.f ≫ g.f := by
    change (d.f ≫ r.f) ≫ R.a.f = (d.f ≫ s.f) ≫ g.f
    rw [Category.assoc,hrs,Category.assoc]
  refine ⟨Z,a,b,c,hz,?_,he,ha,?_⟩
  · change d.f ≫ (r.f ≫ R.a.f) ≫ π = _ at h
    change (d.f ≫ r.f) ≫ R.b ≫ R.v = _
    rwa [Category.assoc,← R.comm,← Category.assoc r.f]
  obtain ⟨v,hv,hpb⟩ := G.overlap
  refine compareCharts c b g G.i j m (f ≫ t) u (l ≫ v) ?_ ?_ p ?_ hj
  · rw [h₁,Category.assoc,hv]
  · rw [← Category.assoc,h₂,Category.assoc,Category.assoc]
    exact congrArg (fun z => l ≫ z) hpb.w.symm
  · change p ≫ G.i = _ ≫ d.f ≫ r.f ≫ R.a.f at hi
    rw [← he]
    change p ≫ G.i = _ ≫ (d.f ≫ r.f) ≫ R.a.f
    rwa [Category.assoc d.f]

end BCHM.BPF.Patch
end
