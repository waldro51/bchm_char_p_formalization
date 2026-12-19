module

public import BCHM.Session5.TrivialClosed
public import BCHM.NefReductionSteps
import BCHM.Session1.Restriction

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV Session1
variable {k : Type u} [Field k] {X T W Y U : Variety k} {π : X.S ⟶ U.S}

-- @supports nr:graph
-- @proof nr:graphFibre | 9904 | hard
/-- On a normal source, numerical triviality on a normalized reduced
fibre of the resolution descends to that of the graph over the same point. -/
theorem graphFibre [IsAlgClosed k] (hn : IsNormal X.S)
    (Q : MapGraph π) (G : Graph X) (r : GraphImage Q G)
    (L : Divisor X) (hl : AbsNef L)
    (y : G.Y.S) (hy : IsClosed ({y} : Set G.Y.S))
    (F : NormalizedFibre Q.b (r.e.hom y)) (N : Divisor F.F)
    (hr : Restricts (F.a.f ≫ F.i ≫ Q.a.f) L N) (ht : AbsTrivial N) :
    ∃ (D : NormalizedFibre G.q y) (M : Divisor D.F),
      Restricts (D.a.f ≫ D.i ≫ G.p.f) L M ∧ AbsTrivial M := by
  let t := F.a.f ≫ F.i ≫ r.h
  have hrange : Set.range t = G.q ⁻¹' {y} := by
    unfold t
    rw [← Category.assoc,Scheme.Hom.comp_base, TopCat.coe_comp,Set.range_comp,
      normalizedFibreRange]
    have he (u : Q.W.S) : r.e.hom (G.q (r.h u)) = Q.b u :=
      congrArg (fun l : Q.W.S ⟶ Q.Y.S => l u) r.second
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact r.e.hom.homeomorph.injective ((he u).trans hu)
    · obtain ⟨u,rfl⟩ := r.surj z
      exact fun hu => ⟨u,(he u).symm.trans (congrArg r.e.hom hu),rfl⟩
  have hi : IsIrreducible (G.q ⁻¹' {y}) := by
    rw [← hrange,← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image t t.continuous.continuousOn
  obtain ⟨D⟩ := normalizedFibreOfIrreducible _ G.proj y hy hi
  let f := D.a.f ≫ D.i ≫ G.p.f
  have hk : f ≫ X.toSpec = D.F.toSpec := by
    unfold f
    rw [Category.assoc,Category.assoc,G.p.projective.2,D.overK,D.a.projective.2]
  obtain ⟨n,c,A,hA,hL⟩ := hl.1
  choose B hB using fun i => restrictCartier_exists hn f (hA i)
  let M := ∑ i, c i • B i
  have hm : Restricts f L M := ⟨n,c,A,B,hB,hL,rfl⟩
  refine ⟨D,M,hm,⟨n,c,B,fun i => (hB i).2.1,rfl⟩,fun C => ?_⟩
  rcases restrictDegree hn D.normal f hk hm C with h|⟨E,hE,h⟩
  · exact h
  have hk' : (F.a.f ≫ F.i ≫ Q.a.f) ≫ X.toSpec = F.F.toSpec := by
    rw [Category.assoc,Category.assoc,Q.a.projective.2,F.overK,F.a.projective.2]
  refine h.trans (trivialOnImage hn F.normal F.proper hk' hl.1 hr ht E ?_)
  rw [hE]
  have he : t ≫ G.p.f = F.a.f ≫ F.i ≫ Q.a.f := by
    unfold t
    rw [Category.assoc,Category.assoc,r.first]
  rw [← he]
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := hrange.ge ((normalizedFibreRange D).le (Set.mem_range_self (C.f u)))
  exact ⟨v,congrArg G.p.f hv⟩

alias graphFibreNormal := graphFibre

end BCHM.NR
end
