module

public import BCHM.Session5.MovLink
import BCHM.Session5.MovGeneral
import BCHM.Session5.MovJet
import BCHM.Session5.MovLifts
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Work at points where the two maps out of each graph of an ample
base are isomorphisms. Keep the diagram giving each graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] {X Y W V Z U : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ} {t : ℝ}

lemma agree (a : Modification Y X) (O : X.S.Opens) [IsIso (a.f ∣_ O)]
    (f g : V.S ⟶ Y.S) (e : f ≫ a.f = g ≫ a.f)
    {x : V.S} (hx : a.f (f x) ∈ O) : f = g := by
  let d := f ≫ a.f
  let U := d ⁻¹ᵁ O
  have : IsDominant U.ι := by
    rw [isDominant_iff,DenseRange,Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨x,hx⟩
  have := a.projective.1.isSeparated
  refine ext_of_isDominant_of_isSeparated a.f e U.ι ?_
  have hp := isPullback_morphismRestrict a.f O
  have he (m : V.S ⟶ Y.S) (hm : m ≫ a.f = d) :
      d ∣_ O ≫ O.ι = (U.ι ≫ m) ≫ a.f := by
    rw [Category.assoc,hm,morphismRestrict_ι]
  rw [← hp.lift_snd _ _ (he f rfl),← hp.lift_snd _ _ (he g e.symm)]
  congr 1
  apply (cancel_mono (a.f ∣_ O)).mp
  rw [hp.lift_fst,hp.lift_fst]

lemma paramLift (a : Modification W X) (O : X.S.Opens) [IsIso (a.f ∣_ O)]
    (b : W.S ⟶ Y.S) (w : W.S) (ho : a.f w ∈ O) (hu : ∀ v, b v = b w → v = w)
    (C : Curve V) (f : C.T.S ⟶ X.S) (hk : f ≫ X.toSpec = C.T.toSpec)
    (hn : ∃ x y, f x ≠ f y) (x : C.T.S) (hx : f x = a.f w) :
    ∃ g : C.T.S ⟶ W.S, g ≫ a.f = f ∧ g x = w ∧
      (∃ y z, b (g y) ≠ b (g z)) ∧ g ≫ W.toSpec = C.T.toSpec := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  let D : Curve X := { C with f, overK := hk, nonconstant := hn }
  have hη : f (genericPoint C.T.S) ∈ O :=
    ((genericPoint_specializes x).map f.continuous).mem_open O.isOpen (hx.symm ▸ ho)
  obtain ⟨g,hg⟩ := liftCurveOverOpen D a.f O hη
  change g ≫ a.f = f at hg
  have hw := (stalkAndFibre a.f O w ho).2 (g x) (by rw [← Scheme.Hom.comp_apply,hg,hx])
  refine ⟨g,hg,hw,?_,by rw [← a.projective.2,← Category.assoc,hg,hk]⟩
  by_contra! h
  have he (t : C.T.S) : g t = w := hu _ ((h t x).trans (congrArg b hw))
  obtain ⟨y,z,hyz⟩ := hn
  apply hyz
  rw [← hg,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,he,he]

structure Chart (T : PositivePart P t) (G : Polarized ζ) (z : Z.S) where
  w : G.W.S
  b : Modification G.W G.Y
  u : G.Y.S ≅ T.C.S
  src : G.a.f w = z
  eqb : b.f = G.b
  dst : u.hom ≫ T.b = G.ρ
  rel : Restricts u.hom T.L G.L
  O : Z.S.Opens
  V : G.Y.S.Opens
  iso : IsIso (G.a.f ∣_ O)
  iso' : IsIso (b.f ∣_ V)
  mem : G.a.f w ∈ O
  mem' : b.f w ∈ V
  closed : IsClosed ({u.hom (b.f w)} : Set T.C.S)
  misses : ∀ x, T.g x = u.hom (b.f w) → x ∉ support T.H
  A : Variety k
  c : Modification A T.φ.W
  r : A.S ⟶ G.W.S
  hr : r ≫ G.a.f = c.f ≫ T.φ.a.f ≫ P.f
  hr' : r ≫ b.f ≫ u.hom = c.f ≫ T.φ.b.f ≫ T.g

namespace Chart
variable {T : PositivePart P t} {G : Polarized ζ} {z : Z.S} (D : Chart T G z)

abbrev y := D.u.hom (D.b.f D.w)
abbrev q := D.b.f ≫ D.u.hom

lemma overK : D.u.hom ≫ T.C.toSpec = G.Y.toSpec := by
  rw [← T.projective.2,← Category.assoc,D.dst,G.projective.2]

lemma qk : D.q ≫ T.C.toSpec = G.W.toSpec := by
  rw [q,Category.assoc,D.overK,D.b.projective.2]

lemma ua (v : G.W.S) (hv : G.a.f v = G.a.f D.w) : v = D.w := by
  have := D.iso
  exact (stalkAndFibre G.a.f D.O D.w D.mem).2 _ hv

lemma ub (v : G.W.S) (hv : D.b.f v = D.b.f D.w) : v = D.w := by
  have := D.iso'
  exact (stalkAndFibre D.b.f D.V D.w D.mem').2 _ hv

lemma uq (v : G.W.S) (hv : D.q v = D.y) : v = D.w :=
  D.ub _ (D.u.hom.homeomorph.injective hv)

lemma nongeneric (hz : z ≠ genericPoint Z.S) : D.y ≠ genericPoint T.C.S := by
  intro h
  have hw := D.uq (genericPoint G.W.S)
    (by rw [q,Scheme.Hom.comp_apply,sendGeneric D.b.f (Resolution.surjective D.b),
      sendGeneric D.u.hom D.u.hom.homeomorph.surjective,h])
  exact hz (D.src.symm.trans (by rw [← hw,sendGeneric G.a.f (Resolution.surjective G.a)]))

lemma corr : Corresponds T z D.y := by
  intro x
  obtain ⟨v,rfl⟩ := Resolution.surjective D.c x
  have h₁ : G.a.f (D.r v) = P.f (T.φ.a.f (D.c.f v)) :=
    congrArg (fun f : D.A.S ⟶ Z.S => f v) D.hr
  have h₂ : D.q (D.r v) = T.g (T.φ.b.f (D.c.f v)) :=
    congrArg (fun f : D.A.S ⟶ T.C.S => f v) D.hr'
  rw [← h₁,← h₂]
  exact ⟨fun h => by rw [D.ua _ (h.trans D.src.symm)]; rfl,fun h => by rw [D.uq _ h,D.src]⟩

lemma targetLift (C : Curve V) (f : C.T.S ⟶ T.C.S) (hk : f ≫ T.C.toSpec = C.T.toSpec)
    (hn : ∃ x y, f x ≠ f y) (x : C.T.S) (hx : f x = D.y) :
    ∃ g : C.T.S ⟶ G.W.S, g ≫ D.q = f ∧ g x = D.w ∧
      (∃ y z, G.a.f (g y) ≠ G.a.f (g z)) ∧ g ≫ G.W.toSpec = C.T.toSpec := by
  have := D.iso'
  obtain ⟨v,w,hvw⟩ := hn
  obtain ⟨g,hg,h₁,h₂,h₃⟩ := paramLift D.b D.V G.a.f D.w D.mem' D.ua C (f ≫ D.u.inv)
    (by rw [Category.assoc,← D.overK,D.u.inv_hom_id_assoc,hk])
    ⟨v,w,fun e => hvw (D.u.inv.homeomorph.injective e)⟩ x
    (by rw [Scheme.Hom.comp_apply,hx,y,← Scheme.Hom.comp_apply,D.u.hom_inv_id];rfl)
  exact ⟨g,by rw [q,← Category.assoc,hg,Category.assoc,D.u.inv_hom_id,Category.comp_id],
    h₁,h₂,h₃⟩

lemma sourceLift (C : Curve V) (f : C.T.S ⟶ Z.S) (hk : f ≫ Z.toSpec = C.T.toSpec)
    (hn : ∃ x y, f x ≠ f y) (x : C.T.S) (hx : f x = z) :
    ∃ g : C.T.S ⟶ G.W.S, g ≫ G.a.f = f ∧ g x = D.w ∧
      (∃ y z, D.q (g y) ≠ D.q (g z)) ∧ g ≫ G.W.toSpec = C.T.toSpec := by
  have := D.iso
  exact paramLift G.a D.O D.q D.w D.mem D.uq C f hk hn x (hx.trans D.src.symm)

end Chart

lemma charts [IsAlgClosed k] [Uncountable k] (T : PositivePart P t)
    (G : Polarized ζ) (hm : Induced T G) {Q : T.C.S → Prop} (h : VeryGeneral T.C Q) :
    VeryGeneral Z fun z => ∃ D : Chart T G z, Q D.y := by
  have h' := h.inter (missesH T G hm)
  obtain ⟨u,b,A,c,r,hb,hu,he,h₁,h₂⟩ := hm
  obtain ⟨O,ho,hi⟩ := Resolution.iso_generic G.a
  obtain ⟨V,hv,hj⟩ := Resolution.iso_generic b
  have hk : u.hom ≫ T.C.toSpec = G.Y.toSpec := by
    rw [← T.projective.2,← Category.assoc,hu,G.projective.2]
  have hf := (h'.pull u.hom hk u.hom.homeomorph.surjective.denseRange).inter
    (VeryGeneral.ofOpen V ⟨_,hv⟩)
  have hg := (hf.pull b.f b.projective.2 (Resolution.surjective b).denseRange).inter
    ((VeryGeneral.ofOpen O ⟨_,ho⟩).pull G.a.f G.a.projective.2 (Resolution.surjective G.a).denseRange)
  refine (hg.push G.a.f G.a.projective.2 (Resolution.surjective G.a).denseRange).imp ?_
  rintro z ⟨w,hw,hz,⟨⟨hq,hm⟩,hv⟩,ho⟩
  exact ⟨⟨w,b,u,hz,hb,hu,he,O,V,hi,hj,ho,hv,
    NR.closedImage (b.f ≫ u.hom) (by rw [Category.assoc,hk,b.projective.2]) w hw,
    hm,A,c,r,h₁,by rwa [hb]⟩,hq⟩

end BCHM.NV.MovingPlace
end
