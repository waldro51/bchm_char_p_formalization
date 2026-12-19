module

public import BCHM.Session4.FibreMultisection
public import BCHM.Session4.FrameDiagonal
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Relative generation after lifting the diagonal of a multisection.
The source of the graph and its quotient need only be integral. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective Order
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {d : ℕ} {C Z U T W : Scheme.{u}}

theorem Fibrewise.overFactor {π : C ⟶ Z} {L : Line C}
    (h : ∀ z : Z, Fibrewise π L z) (u : U ⟶ C) (q : U ⟶ T) (j : T ⟶ Z)
    (he : q ≫ j = u ≫ π) (t : T) :
    ∃ n : ℕ, 0 < n ∧ Generates L (q.fiberι t ≫ u) n ⊤ := by
  obtain ⟨n,hn,hg⟩ := h (j t)
  let i : q.fiber t ⟶ π.fiber (j t) :=
    pullback.lift (q.fiberι t ≫ u) (q.fiberToSpecResidueField t ≫ Spec.map (j.residueFieldMap t))
      (by rw [Category.assoc,← he,← Category.assoc,Scheme.Hom.fiber_fac,Category.assoc]; simp)
  have hi : i ≫ π.fiberι (j t) = q.fiberι t ≫ u := pullback.lift_fst _ _ _
  exact ⟨n,hn,hi ▸ hg.pullTop i⟩

theorem genericImage {A B : Scheme.{u}} [IrreducibleSpace A] [IrreducibleSpace B]
    (f : A ⟶ B) (hs : Function.Surjective f) :
    f (genericPoint A) = genericPoint B := by
  obtain ⟨x,hx⟩ := hs (genericPoint B)
  have h := (genericPoint_specializes x).map f.continuous
  rw [hx] at h
  exact (h.antisymm (genericPoint_specializes _)).eq

set_option maxHeartbeats 480000 in
/-- On an integral graph C over the quotient Z, take a multisection
i and an integral cover U of the graph carrying a lift of its diagonal.
The equality of the two rational trivializations is forced by testing
the codimension-one points of the cover over the multisection. -/
theorem FibreProblem.multisectionCase (ih : ConnectedCase k d) (P : FibreProblem k (d+1))
    (hn : IsNormal P.X)
    [IsIntegral C] [IsIntegral Z] [IsIntegral U] [IsIntegral T] [IsIntegral W]
    (a : C ⟶ P.X) [IsProper a] (hs : Function.Surjective a)
    (f : C ⟶ Z) (hf : Function.Surjective f) (w : Z ⟶ P.Y)
    (he : f ≫ w = a ≫ P.π)
    (hg : TrivialPower P.L (f.fiberι (genericPoint Z) ≫ a))
    (i : T ⟶ C) (hi : Function.Surjective (i ≫ f))
    (hp : IsHProjective ((i ≫ a) ≫ P.π)) (hd : topologicalKrullDim T ≤ d)
    [IsLocallyNoetherian U] [CompactSpace U] (hu : IsNormal U)
    (b : U ⟶ C) [IsProper b] (hb : Function.Surjective b)
    (q : U ⟶ T) [IsProper q] (hq : Function.Surjective q)
    (hq' : q ≫ i ≫ f = b ≫ f)
    (hc : ∀ t : T, PreconnectedSpace (q.fiber t))
    (hcod : ∀ x : U, coheight x = 1 → q x = genericPoint T ∨ coheight (q x) = 1)
    (v : W ⟶ U) (hv : Function.Surjective (v ≫ q)) (hv' : v ≫ b = v ≫ q ≫ i) :
    P.Generated := by
  have hrange : genericPoint C ∈ Set.range (f.fiberι (genericPoint Z)) := by
    rw [f.range_fiberι]
    exact genericImage f hf
  obtain ⟨m,hm,r,hr⟩ := RationalFrames.ofTrivialPower _ hrange hg
  have hr' (x : C) (hx : f x = genericPoint Z) : r.RegularAt x := by
    obtain ⟨y,rfl⟩ : x ∈ Set.range (f.fiberι (genericPoint Z)) := by rw [f.range_fiberι]; exact hx
    exact hr y
  have hboth (x : U) (hx : q x = genericPoint T) :
      r.RegularAt (b x) ∧ r.RegularAt ((q ≫ i) x) := by
    have e : (q ≫ i ≫ f) x = genericPoint Z := by
      rw [Scheme.Hom.comp_apply,hx,genericImage _ hi]
    exact ⟨hr' _ (show (b ≫ f) x = genericPoint Z from hq' ▸ e),hr' _ e⟩
  obtain ⟨h₁,h₂⟩ := hboth _ (genericImage q hq)
  obtain ⟨r₁,hr₁⟩ := r.exists_restriction b h₁
  obtain ⟨r₂,hr₂⟩ := r.exists_restriction (q ≫ i) h₂
  have he' : q ≫ (i ≫ a) ≫ P.π = (b ≫ a) ≫ P.π := by
    rw [Category.assoc,Category.assoc,← he,← Category.assoc q i,← Category.assoc,
      Category.assoc q i,hq',Category.assoc]
  have hc' (x y : U) (h : q x = q y) : ((q ≫ i) ≫ a) x = ((q ≫ i) ≫ a) y :=
    congrArg (fun t => a (i t)) h
  have ho := RationalFrames.verticalOrders hu q hq hc hcod
    (Fibrewise.overFactor P.fibres (b ≫ a) q ((i ≫ a) ≫ P.π) he')
    hc' (fun x hx => ⟨hr₁.regularAt (hboth x hx).1,hr₂.regularAt (hboth x hx).2⟩)
    v hv (RationalFrames.agreesOfRestriction hr₁ hr₂ v hv' (hboth (v (genericPoint W)) (genericImage (v ≫ q) hv)).1)
  have H : ∃ s : RationalFrames P.L ((q ≫ i) ≫ a) m, r₁.SameOrders s := ⟨r₂,ho⟩
  rw [Category.assoc] at H
  obtain ⟨s,hs'⟩ := H
  exact P.postGraph ih hn (b ≫ a) inferInstance (hs.comp hb) (i ≫ a) hp hd q he' hm hs'

end BCHM.BPF
end
