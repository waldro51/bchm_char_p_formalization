module

public import BCHM.Session5.MovFieldLink
public import BCHM.Session5.MovFieldModel
public import BCHM.Session5.MovJet
public import BCHM.Session5.MovRealization

/-! A single finite chain controlling the spaces of sections of
a countable family of Cartier divisors on varying models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.FieldJet
open MovingJet
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

structure Series (X : Variety k) where
  T : Variety k
  a : Modification T X
  ht : IsNormal T.S
  D : Divisor T
  hd : Cartier D

namespace Series

def Good (S : Series X) (x : X.S) :=
  IsoAt S.a.f x ∧ ∀ y, S.a.f y = x → LocalEquation S.D y 1

lemma good (S : Series X) : VeryGeneral X S.Good := by
  obtain ⟨U,hU,he⟩ := BB.equationOfOrder S.D (genericPoint S.T.S) 1 one_ne_zero
    (fun P hP => by
      have he : P.val = genericPoint S.T.S := (hP.antisymm (genericPoint_specializes _)).eq
      have h := P.property
      rw [he,show Order.coheight (genericPoint S.T.S) = 0 from Order.coheight_top _] at h
      exact (zero_ne_one h).elim)
  obtain ⟨V,hV,hv⟩ := lowerOpen S.a U hU
  obtain ⟨O,hO,ho⟩ := Resolution.iso_generic S.a
  exact (VeryGeneral.ofOpen (V ⊓ O) ⟨_,hV,hO⟩).imp fun x hx =>
    ⟨⟨O,hx.2,ho⟩,fun y hy => ⟨U,hv _ (hy.symm ▸ hx.1),he⟩⟩

def Low (S : Series X) (C : Curve X) (m : ℕ) : Prop :=
  ∀ (D : Curve S.T) (hn : ∃ u v, (D.f ≫ S.a.f) u ≠ (D.f ≫ S.a.f) v),
    postCurve S.a D hn = C → degree D S.D < m

lemma step [IsAlgClosed k] (S : Series X) (C : Curve X)
    {x y : X.S} (hx : Meets C x) (hy : Meets C y)
    (hcl : IsClosed ({x} : Set X.S)) (hg : S.Good x) (hg' : S.Good y)
    {K : Subfield k} {L : IntermediateField K X.F} (A : At L x) (B : At L y)
    {ι : Type u} [Fintype ι] (v : ι → L) (hv : LinkSections S.a S.D v)
    {m : ℕ} (hm : S.Low C m) : Link A.value B.value v m := by
  have := isProper_of_isProjectiveMorphism S.a.f S.a.projective.1
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  obtain ⟨O,ho,hi⟩ := hg.1
  have hη : C.f (genericPoint C.T.S) ∈ O :=
    (genericPoint_specializes p).mem_open (C.f ⁻¹ᵁ O).isOpen ho
  obtain ⟨f,hf⟩ := liftCurveOverOpen C S.a.f O hη
  have hn : ∃ u v, (f ≫ S.a.f) u ≠ (f ≫ S.a.f) v := hf.symm ▸ C.nonconstant
  let D : Curve S.T := ⟨C.T,C.normal,C.dim,C.proper,f,
    by rw [← S.a.projective.2,← Category.assoc,hf,C.overK],by
      obtain ⟨u,v,hu⟩ := hn
      exact ⟨u,v,fun h => hu (congrArg S.a.f h)⟩⟩
  have he : postCurve S.a D hn = C := by
    cases C
    simpa only [postCurve,D,Curve.mk.injEq,heq_eq_eq,true_and] using hf
  revert A B
  rw [← hf] at hcl hg hg' ⊢
  intro A B
  have hc : IsClosed ({f p} : Set S.T.S) := by
    have e : {f p} = S.a.f ⁻¹' ({(f ≫ S.a.f) p} : Set X.S) := by
      ext z
      exact ⟨fun h => congrArg S.a.f (show z = f p from h), fun h =>
        NR.pointUnique hg.1 h⟩
    rw [e]
    exact hcl.preimage S.a.f.continuous
  exact linkOfCurve S.a S.ht S.hd D (hm D hn he) ⟨p,rfl⟩ ⟨q,rfl⟩
    hc (hg.2 _ rfl) (hg'.2 _ rfl) A B v hv

end Series

def Reach (R : Curve X → Prop) : Prop :=
  ∀ (P : X.S → X.S → Prop) (U : X.S → Prop),
    VeryGeneral X (fun x => VeryGeneral X (P x)) → VeryGeneral X U →
    ∃ t : ℕ, ∃ x : Fin (t+1) → X.S,
      P (x 0) (x (Fin.last t)) ∧ (∀ i, IsClosed ({x i} : Set X.S) ∧ U (x i)) ∧
      ∀ i : Fin t, ∃ C : Curve X, R C ∧ Meets C (x i.castSucc) ∧ Meets C (x i.succ)

theorem seriesBound [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (R : Curve X → Prop) (hr : Reach R)
    {n : ℕ} (hn : topologicalKrullDim X.S = n) (H : Divisor X)
    {J : Type*} [Countable J] [Nonempty J] (S : J → Series X) :
    ∃ t : ℕ, ∃ (C : Fin t → Curve X) (b : Fin t → ℕ) (B : ℕ),
      (∀ i, R (C i) ∧ degree (C i) H + 1 < b i) ∧
      ∀ j : J, ∀ m : ℕ, 0 < m → (∀ i, (S j).Low (C i) (b i*m)) →
        hZero (S j).D ≤ m^n*B := by
  have := NR.functionFieldFinite X
  choose v hv hs using fun j => basisOfSections (S j).a (S j).ht (S j).D
  obtain ⟨K,L,hK,hL,hft,hsub,hdeg⟩ := fieldModel (k := k) (⋃ j, Set.range (v j))
    (Set.countable_iUnion fun j => Set.countable_range _)
  let w (j : J) (i : ULift.{u} (Fin (hZero (S j).D))) : L :=
    ⟨v j i,hsub (Set.mem_iUnion.mpr ⟨j,i,rfl⟩)⟩
  have hd : Algebra.trdeg K L ≤ n := by
    rw [NR.fieldDimension X] at hn
    exact hdeg.trans (Cardinal.toENat_eq_natCast.mp (WithBot.coe_injective hn)).le
  let P (x y : X.S) := ∀ j, ∀ (A : At L x) (B : At L y), Independent A.value B.value (w j)
  have hP : VeryGeneral X (fun x => VeryGeneral X (P x)) :=
    (At.general (L := L) hp).imp fun x _ => VeryGeneral.ofCountable _
      (fun j => At.independent (w j) (hv j) x)
  obtain ⟨t,x,hp',hx,hC⟩ := hr P _ hP
    ((At.general (L := L) hp).inter (VeryGeneral.ofCountable _ fun j => (S j).good))
  choose C hC hxy using hC
  choose b hb using fun i => exists_nat_gt (degree (C i) H + 1)
  let A (i : Fin (t+1)) : At L (x i) := Classical.choice (hx i).2.1
  obtain ⟨B,hB⟩ := chainBound (fun i => (A i).value) b hd
  refine ⟨t,C,b,B,fun i => ⟨hC i,hb i⟩,fun j m hm hlow => ?_⟩
  have h := hB m hm (w j) (hp' j _ _) fun i =>
    (S j).step (C i) (hxy i).1 (hxy i).2 (hx _).1 ((hx _).2.2 j) ((hx _).2.2 j)
      (A i.castSucc) (A i.succ) (w j) (hs j) (hlow i)
  simpa only [Fintype.card_ulift,Fintype.card_fin] using h

end BCHM.NV.FieldJet
end
