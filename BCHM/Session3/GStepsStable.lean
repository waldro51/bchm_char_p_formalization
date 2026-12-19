module

public import BCHM.Session3.GStepsFiniteMarkings
import BCHM.Session4.DirMarked
public import BCHM.Session5.DesModels
import BCHM.Session2.ResolutionStalk
import Mathlib.Order.Filter.Finite
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-!
# Stabilization of traces on a sequence of small models

For the application to horizontal strata the fixed variety is a small
factorialization of the normalized initial stratum after discarding a
finite prefix. Its base and its marking must stay fixed. The required
geometric inputs are a small correspondence with each later model, a
big-boundary klt representative of the limiting class, and nefness of
the transformed wall classes. The last step uses a distinct input:
a change meeting the chosen stratum gives a strict inequality of the
unscaled adjoint pullbacks that persists at every later stage. All
these comparisons may use different normal common refinements.

The marking comparison refines both graphs, as in Session4.DirTail.
Here no factorization from the later graph to the earlier one is needed,
and the two target models need only be normal and Q-factorial.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Graphs.SmallModels
open Session1
variable {k : Type u} [Field k] {X Y W U : Variety k} {π : X.S ⟶ U.S}

private def iso_mod (a : Modification W X) (b : Modification W Y)
    (i : X.S ≅ Y.S) (hi : a.f ≫ i.hom = b.f) : Modification X Y where
  f := i.hom
  projective := by
    have := Directed.epi_modification a
    exact ⟨IsProjectiveMorphism.of_iso (Iso.refl _) i (by simp [Modification.identity])
      (Modification.identity X).projective.1, by
      rw [← cancel_epi a.f,← Category.assoc,hi,b.projective.2,a.projective.2]⟩
  pull := b.pull.trans a.pull.symm
  generic := by
    have he : Spec.map (CommRingCat.ofHom a.pull.symm.toRingHom) ≫
        W.S.fromSpecStalk (genericPoint W.S) ≫ a.f = X.S.fromSpecStalk (genericPoint X.S) := by
      rw [a.generic,← Category.assoc,← Spec.map_comp]
      have he' : CommRingCat.ofHom a.pull.toRingHom ≫ CommRingCat.ofHom a.pull.symm.toRingHom =
          𝟙 X.S.functionField := by
        apply CommRingCat.hom_ext
        exact RingHom.ext fun z => by simp; rfl
      rw [he']
      exact (Modification.identity X).generic.symm.trans (Category.comp_id _)
    rw [← he,Category.assoc,Category.assoc,hi,b.generic,← Category.assoc,← Spec.map_comp]
    rfl


/-- Two equal markings act by the same morphism into the marked target
on any common refinement over the initial variety. -/
theorem aligned {φ ψ χ : BirationalContraction π}
    (hp : SameMarking φ χ) (hq : SameMarking ψ χ)
    (a : Modification W φ.W) (b : Modification W ψ.W) (he : a.f ≫ φ.a.f = b.f ≫ ψ.a.f) :
    ∃ i : φ.Y.S ≅ ψ.Y.S, (a.f ≫ φ.b.f) ≫ i.hom = b.f ≫ ψ.b.f := by
  obtain ⟨i,_,T,x,y,hx,hy⟩ := hp
  obtain ⟨j,_,T',x',y',hx',hy'⟩ := hq
  obtain ⟨V,p,q,_,hp⟩ := commonModel φ.normalW a x
  obtain ⟨S,g,h,_,hg⟩ := commonModel ψ.normalW (NV.chainMod p b) x'
  change g.f ≫ p.f ≫ b.f = h.f ≫ x'.f at hg
  have eq : (g.f ≫ q.f) ≫ y.f = h.f ≫ y'.f := by
    apply NV.cancelMod χ.a (NV.chainMod (NV.chainMod g q) y) (NV.chainMod h y')
    change ((g.f ≫ q.f) ≫ y.f) ≫ χ.a.f = (h.f ≫ y'.f) ≫ χ.a.f
    rw [Category.assoc,← hx,Category.assoc,← Category.assoc q.f,← hp,Category.assoc p.f,
      he,← Category.assoc p.f,← Category.assoc,hg,Category.assoc,hx',Category.assoc]
  have hf : (a.f ≫ φ.b.f) ≫ i.hom = (b.f ≫ ψ.b.f) ≫ j.hom := by
    have := Directed.epi_modification (NV.chainMod g p)
    rw [← cancel_epi (NV.chainMod g p).f]
    change (g.f ≫ p.f) ≫ (a.f ≫ φ.b.f) ≫ i.hom =
      (g.f ≫ p.f) ≫ (b.f ≫ ψ.b.f) ≫ j.hom
    rw [Category.assoc a.f,Category.assoc b.f,Category.assoc,← Category.assoc p.f,hp,
      Category.assoc q.f,hy,← Category.assoc q.f,← Category.assoc,← Category.assoc g.f,
      eq,Category.assoc,← hy',← Category.assoc,← hg,← Category.assoc g.f p.f,
      Category.assoc]
  refine ⟨i ≪≫ j.symm,?_⟩
  rw [Iso.trans_hom,Iso.symm_hom,← Category.assoc,hf,Category.assoc,Iso.hom_inv_id,
    Category.comp_id]

/-- The same input divisor has different pullbacks on a common model.
In the stratum argument this is witnessed by an increase of discrepancy. -/
def Differs (D : Divisor X) (φ ψ : BirationalContraction π) : Prop :=
  ∃ (W : Variety k) (a : Modification W φ.W) (b : Modification W ψ.W),
    IsNormal W.S ∧ a.f ≫ φ.a.f = b.f ≫ ψ.a.f ∧
    ∃ (G : Divisor φ.Y) (H : Divisor ψ.Y) (L M : Divisor W),
      TransformsTo φ D G ∧ TransformsTo ψ D H ∧
      PullsTo (NV.chainMod a φ.b) G L ∧ PullsTo (NV.chainMod b ψ.b) H M ∧ M ≠ L

theorem same_trace {φ ψ χ : BirationalContraction π} (hx : IsNormal X.S)
    (hs : SmallFactorial ψ) (hp : SameMarking φ χ) (hq : SameMarking ψ χ)
    (D : Divisor X) : ¬ Differs D φ ψ := by
  rintro ⟨W,a,b,hw,he,G,H,L,M,hG,hH,hL,hM,hne⟩
  obtain ⟨i,hi⟩ := aligned hp hq a b he
  let s := NV.chainMod a φ.b
  let t := NV.chainMod b ψ.b
  let m := iso_mod s t i hi
  have hd := realCartierOfFactorial hs.2 H
  obtain ⟨N,hn,_⟩ := pullbackExists ψ.normal φ.normal m _ hd
  have hN : N = G := by
    ext P
    obtain ⟨F,hF⟩ := NV.liftPrime s φ.normal P
    have h₁ : Order.coheight (φ.b.f (a.f F.val)) = 1 :=
      show Order.coheight (s.f F.val) = 1 by rw [hF,P.property]
    let E : Prime φ.W := ⟨_,Resolution.coheight_one φ.b φ.normal _ h₁⟩
    let R : Prime X := ⟨_,φ.noExtraction E h₁⟩
    have hr : ψ.a.f (b.f F.val) = R.val := congrArg (fun u : W.S ⟶ X.S => u F.val) he.symm
    have h₂ : Order.coheight (ψ.a.f (b.f F.val)) = 1 := by rw [hr,R.property]
    let E' : Prime ψ.W := ⟨_,Resolution.coheight_one ψ.a hx _ h₂⟩
    let Q : Prime ψ.Y := ⟨_,hs.1 E' h₂⟩
    have hq' : m.f P.val = Q.val := by
      rw [← hF,← Scheme.Hom.comp_apply,show s.f ≫ m.f = t.f from hi] <;> rfl
    exact (NV.pullPush m ψ.normal hn Q P hq').trans
      ((hH E' R Q hr rfl).trans (hG E R P rfl hF).symm)
  subst N
  exact hne (NV.equalPulls ψ.normal hw hd hM
    (pullbackComposite m s t hi ψ.normal φ.normal hw _ _ _ hd hn hL))

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

theorem stable (hp : p.Prime) (hπ : ProjectiveOver π) (hf : QFactorial X)
    (c : CartierCoordinates π) (K B : Divisor X) (cover : Cover π K)
    (hk : KltPair K B) (hb : Big π B)
    (φ : ℕ → BirationalContraction π) (hs : ∀ i, SmallFactorial (φ i))
    (A : ℕ → Divisor X) (hn : ∀ i, NefOn (φ i) (A i))
    (hlim : Tendsto (fun i => c.coord (A i)) atTop (𝓝 (c.coord (K+B))))
    (D : Divisor X) :
    ∀ᶠ i in atTop, ∃ᶠ j in atTop, ¬ Differs D (φ i) (φ j) := by
  obtain ⟨S,hS⟩ := finiteMarkings hp hπ hf c K B cover hk hb φ hs A hn hlim
  by_contra hbad
  have h : ∃ᶠ i in atTop, ∃ ψ ∈ S, SameMarking (φ i) ψ ∧
      ∀ᶠ j in atTop, Differs D (φ i) (φ j) := by
    refine ((not_eventually.mp hbad).and_eventually hS).mono ?_
    rintro i ⟨hi,ψ,hψ,hm⟩
    exact ⟨ψ,hψ,hm,(not_frequently.mp hi).mono fun _ h => not_not.mp h⟩
  obtain ⟨ψ,_,hψ⟩ := S.frequently_exists.mp h
  obtain ⟨i,hi,he⟩ := hψ.exists
  obtain ⟨j,⟨hj,_⟩,hij⟩ := (hψ.and_eventually he).exists
  exact same_trace hk.1.1 (hs j) hi hj D hij

end BCHM.Graphs.SmallModels
end
