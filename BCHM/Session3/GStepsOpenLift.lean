module

public import BCHM.Session3.GStepsHorizontalPath
public import BCHM.Session3.GStepsCutScaling
import BCHM.Session3.LocalFlips
import BCHM.Session4.ExPullback
import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Factorializations on shrinking opens

Factorialize before restricting the outgoing model, then restrict the
small modification itself. This keeps all the markings and the divisor
classes compatible even when the base has to shrink again. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Directed SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U V W : Variety k} {s t : Stage V} {P : Prime s.X} {Q : Prime t.X}
    {A : OpenReplacement s P} {B : OpenReplacement t Q}

abbrev Model.Lifted (X : Model A) := Lift X.pair X.π X.X.C

theorem Model.projective (X : Model A) : ProjectiveOver X.π := by
  have h := cut_projective X.N
  exact ⟨IsProjectiveMorphism.comp h.1 s.proj.1,
    by rw [Model.π,Category.assoc,s.proj.2,h.2]⟩

theorem Model.dim (X : Model A) (hd : topologicalKrullDim s.X.S ≤ n) :
    topologicalKrullDim X.N.T.S < n := by
  have hi := X.N.closed
  have h : topologicalKrullDim X.N.S.S = topologicalKrullDim (closure {P.val}) :=
    (X.N.i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr X.N.image)).isHomeomorph.topologicalKrullDim_eq
  have he : topologicalKrullDim s.X.S = topologicalKrullDim X.N.T.S + 1 := by
    rw [dimensionOfModification X.N.n,h,dimensionAt s.X P.val,P.property,WithBot.coe_one]
  obtain ⟨d,hh⟩ := dimensionNatural X.N.T
  rw [he,hh] at hd
  rw [hh]
  exact_mod_cast (show d + 1 ≤ n by exact_mod_cast hd)

theorem Model.lift (X : Model A) (small : ∀ d < n, SmallFactorializations k d)
    (hd : topologicalKrullDim s.X.S ≤ n) : Nonempty X.Lifted := by
  obtain ⟨d,hh⟩ := dimensionNatural X.N.T
  have h := X.dim hd
  rw [hh] at h
  exact lift_exists (X := X.pair) (small d (by exact_mod_cast h)) X.projective hh X.X.cartier

theorem Across.transform {v : ℝ} {w : Wall s t v} {X : Model A} {Y : Model B}
    (l : Across w X Y) (hv : 0 < v)
    (he : ∀ E : Prime l.g.W, Order.coheight (l.g.b.f E.val) = 1 → l.g.N E = l.g.M E) :
    (∀ E : Prime l.g.W, Order.coheight (l.g.b.f E.val) = 1 → Order.coheight (l.g.a.f E.val) = 1) ∧
    SameTransform l.g.a l.g.b (X.X.L+X.X.Θ) (Y.X.L+Y.X.Θ) ∧
    SameTransform l.g.a l.g.b X.X.C Y.X.C := by
  refine ⟨fun E hE => by_contra fun h' => (l.g.lt E h' hE).ne (he E hE),?_,?_⟩
  · intro E P Q hP hQ
    rw [← pullPush l.g.a X.N.normal l.g.normal X.X.klt.1.2.2 l.g.source _ _ hP,
      ← pullPush l.g.b Y.N.normal l.g.normal Y.X.klt.1.2.2 l.g.target _ _ hQ]
    exact he E (by rw [hQ,Q.property])
  · intro E P Q hP hQ
    rw [← pullPush l.g.a X.N.normal l.g.normal X.X.cartier l.scale _ _ hP,
      ← pullPush l.g.b Y.N.normal l.g.normal Y.X.cartier l.scale' _ _ hQ]
    have h := congrArg (fun D : Divisor l.g.W => D E) l.equal
    rw [Finsupp.add_apply,Finsupp.add_apply,he E (by rw [hQ,Q.property]),
      Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at h
    exact (mul_left_cancel₀ hv.ne' (add_left_cancel h)).symm

structure Portion (S : CutModel V) (T : CutModel W) (u : W.S ⟶ V.S) where
  i : T.X.S ⟶ S.X.S
  op : IsOpenImmersion i
  overK : i ≫ S.X.toSpec = T.X.toSpec
  square : i ≫ S.π = T.π ≫ u
  image : Set.range i = S.π ⁻¹' Set.range u
  adj : T.D = @Open.divisor _ _ _ _ i op S.D
  scale : T.C = @Open.divisor _ _ _ _ i op S.C

attribute [local instance] Portion.op Smaller.isOpen

private theorem small_pull {X Y Z R : Variety k} (a : Modification Y X) (b : Modification Z R)
    (i : Z.S ⟶ Y.S) (j : R.S ⟶ X.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ a.f = b.f ≫ j) (hs : Small b) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hz : IsNormal Z.S) (hr : IsNormal R.S)
    {D : Divisor X} {G : Divisor Y} {E : Divisor R} (hd : RCartier D)
    (hg : PullsTo a D G) (he' : RCartier E) (eq : E = Open.divisor j D) :
    PullsTo b E (Open.divisor i G) := by
  obtain ⟨F,hf,_,hp⟩ := pullbackExists hr hz b E he'
  have h : PushesTo b (Open.divisor i G) E := by
    rw [eq]
    exact Glue.pushes a b i j he (pullPush _ hx hy hd hg)
  have hF : F = Open.divisor i G := by
    ext P
    exact (hp ⟨_,hs P⟩ P rfl).trans (h ⟨_,hs P⟩ P rfl).symm
  exact hF ▸ hf

variable {r : Stage W} {R : Prime r.X} {C : OpenReplacement r R}

theorem Restriction.lift {j : r.X.S ⟶ s.X.S} {Y : Model A} {Z : Model C}
    (w : Restriction j Y Z) (u : W.S ⟶ V.S)
    (he : j ≫ s.π = r.π ≫ u) (hr : Set.range j = s.π ⁻¹' Set.range u)
    (F : Y.Lifted) : ∃ G : Z.Lifted, Nonempty (Portion F.model G.model u) := by
  obtain ⟨X,b,i,hi,hk,hx,hb,hi'⟩ := Glue.base_open F.m F.normal w.h.j w.h.overK
  have hs := Glue.small F.m b i w.h.j hb F.small
  let G : Z.Lifted := ⟨Z.projective,X,b,hx,Open.factorial i F.fac,hs,
    Open.divisor i F.D,Open.divisor i F.H,
    small_pull F.m b i w.h.j hb hs Y.N.normal F.normal hx Z.N.normal
      Y.X.klt.1.2.2 F.adj Z.X.klt.1.2.2 (by
        change Z.pair.K+Z.pair.B = Open.divisor w.h.j (Y.pair.K+Y.pair.B)
        rw [w.h.canonical,w.h.boundary]; ext; simp),
    small_pull F.m b i w.h.j hb hs Y.N.normal F.normal hx Z.N.normal
      Y.X.cartier F.scale Z.X.cartier (Finsupp.ext ((Open.proper _).mp w.scale).2)⟩
  refine ⟨G,⟨⟨i,hi,hk,?_,?_,rfl,rfl⟩⟩⟩
  · change i ≫ F.m.f ≫ Y.N.ν ≫ s.π = (b.f ≫ Z.N.ν ≫ r.π) ≫ u
    erw [← Category.assoc,hb,Category.assoc,← Category.assoc w.h.j,w.square,
      Category.assoc,he,Category.assoc,Category.assoc]
    erw [Category.assoc Z.N.ν]
  · change Set.range i = (F.m.f ≫ Y.N.ν ≫ s.π) ⁻¹' Set.range u
    erw [hi',w.image,hr]
    rfl

end BCHM.Graphs.Cuts
end
