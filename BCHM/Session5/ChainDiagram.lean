module

public import BCHM.Session5.ChainGeneric
public import BCHM.Session5.ChainFlat
public import BCHM.Session5.MemberClosure

/-! Spreading a chain over a component of the fibre square. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {X W U D : Variety k} {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
attribute [local instance] Variety.scalars

theorem allFin {n : ℕ} (P : Fin n → D.S → Prop) (h : ∀ i, VeryGeneral D (P i)) :
    VeryGeneral D fun d => ∀ i, P i d := by
  induction n with
  | zero =>
    exact ⟨fun _ => ∅,fun _ => ⟨isClosed_empty,Set.empty_ne_univ⟩,fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    refine ((h 0).inter (ih (fun i => P i.succ) (fun i => h i.succ))).imp ?_
    exact fun _ hh => Fin.cases hh.1 hh.2

def Linked (G : ℕ → Polarized π) (Q : MapGraph π) (u v : X.S) : Prop :=
  ∃ C : Curve X, NullCurve G C ∧ Contracted Q C ∧ Meets C u ∧ Meets C v

def Contracting (G : ℕ → Polarized π) (Q : MapGraph π) : Prop :=
  ∀ F : Incidence G, VeryGeneral F.B fun y => ∀ (C : Curve X) (j : C.T.S ⟶ F.T.S),
    Set.range j = F.g ⁻¹' {y} → j ≫ F.eval = C.f → Contracted Q C

theorem one {Q : MapGraph π} (detect : Contracting G Q)
    (F : Incidence G) (a b : F.T.F →ₐ[k] Ω) (h : a.comp F.param = b.comp F.param)
    (δ : Spec (.of Ω) ⟶ D.S) [IsDominant δ] (p q : D.S ⟶ F.T.S)
    (hp : δ ≫ p = fieldPoint a) (hq : δ ≫ q = fieldPoint b)
    (hk : p ≫ F.T.toSpec = D.toSpec) :
    VeryGeneral D fun d => Linked G Q (F.eval (p d)) (F.eval (q d)) := by
  have eq : p ≫ F.g = q ≫ F.g := by
    have := varietySeparated F.B
    apply ext_of_isDominant δ
    rw [← Category.assoc,hp,← Category.assoc δ q,hq,fieldPoint_comp a F.gField,
      fieldPoint_comp b F.gField,h]
  have hd := denseProjection (p := p ≫ F.g)
    (show δ ≫ p ≫ F.g = fieldPoint (a.comp F.param) by
      rw [← Category.assoc,hp,fieldPoint_comp a F.gField])
  refine ((F.generic.inter (detect F)).pull (p ≫ F.g)
    (by rw [Category.assoc,F.projective.2,hk]) hd).imp ?_
  rintro d ⟨⟨C,j,hj,he,hc⟩,hd⟩
  have aux (t : F.T.S) (ht : F.g t = (p ≫ F.g) d) : Meets C (F.eval t) := by
    obtain ⟨z,rfl⟩ := hj.ge ht
    exact ⟨z,by rw [← he]; rfl⟩
  exact ⟨C,hc,hd C j hj he,aux (p d) rfl,aux (q d) (by rw [eq]; rfl)⟩

structure Diagram (G : ℕ → Polarized π) (Q : MapGraph π) (c : Modification W X)
    (g : W.S ⟶ Q.Y.S) where
  D : Variety k
  n : ℕ
  v : Fin (n+1) → (D.S ⟶ W.S)
  overK : ∀ i, v i ≫ W.toSpec = D.toSpec
  dense : ∀ i, DenseRange (v i)
  same : ∀ i, v i ≫ g = v 0 ≫ g
  generic : pullback.lift (v 0) (v (Fin.last n)) (same _).symm (genericPoint D.S) ∈
    genericPoints (pullback g g : Scheme.{u})
  members : VeryGeneral D fun d => ∀ i : Fin n,
    Linked G Q (c.f (v i.castSucc d)) (c.f (v i.succ d))

set_option maxHeartbeats 1200000 in
theorem spread {Q : MapGraph π} (e : Q.Y.F →ₐ[k] X.F) (hl : ChainField G e.fieldRange)
    (c : Modification W X) (g : W.S ⟶ Q.Y.S)
    (hf : FieldMap g ((pull c).toAlgHom.comp e))
    (detect : Contracting G Q)
    (x z : W.F →ₐ[k] Ω) (h : fieldPoint x ≫ g = fieldPoint z ≫ g)
    (hη : pullback.lift (fieldPoint x) (fieldPoint z) h (IsLocalRing.closedPoint Ω) ∈
      genericPoints (pullback g g : Scheme.{u}))
    (hc : Chain G (x.comp (pull c).toAlgHom) (z.comp (pull c).toAlgHom)) :
    Nonempty (Diagram G Q c g) := by
  obtain ⟨n,u,hu,hz,hs⟩ := path hc
  unfold Link at hs
  choose F a b ha hb he using hs
  let w (i : Fin (n+1)) := (u i).comp (pull c).symm.toAlgHom
  have hw (i : Fin (n+1)) : (w i).comp (pull c).toAlgHom = u i := by
    ext t
    simp [w]
  have hw₀ : w 0 = x := by ext t; simp [w,hu]
  have hwz : w (Fin.last n) = z := by ext t; simp [w,hz]
  let J := Fin (n+1) ⊕ (Fin n ⊕ Fin n)
  let V : J → Variety k := Sum.elim (fun _ => W) (Sum.elim (fun i => (F i).T) (fun i => (F i).T))
  let pts : ∀ j, (V j).F →ₐ[k] Ω :=
    fun j => match j with
      | .inl i => w i
      | .inr (.inl i) => a i
      | .inr (.inr i) => b i
  obtain ⟨D,δ,hd,_,hp⟩ := realize V pts x
  have : IsDominant δ := ⟨hd⟩
  choose m hm hm' using hp
  let v (i) : D.S ⟶ W.S := m (.inl i)
  have hv (i) : δ ≫ v i = fieldPoint (w i) := hm' (.inl i)
  have hy (i) : v i ≫ g = v 0 ≫ g := by
    have := varietySeparated Q.Y
    apply ext_of_isDominant δ
    rw [← Category.assoc,hv,← Category.assoc δ (v 0),hv,fieldPoint_comp _ hf,fieldPoint_comp _ hf]
    congr 1
    ext t
    change ((w i).comp (pull c).toAlgHom) (e t) = ((w 0).comp (pull c).toAlgHom) (e t)
    rw [hw,hw]
    exact path_agrees hl u (fun i => ⟨F i,a i,b i,ha i,hb i,he i⟩) i _ (AlgHom.mem_fieldRange.mpr ⟨t,rfl⟩)
  refine ⟨⟨D,n,v,fun i => hm (.inl i),fun i => denseProjection (hv i),hy,?_,?_⟩⟩
  · let f := pullback.lift (v 0) (v (Fin.last n)) (hy _).symm
    have hdη : δ (IsLocalRing.closedPoint Ω) = genericPoint D.S := by
      apply Inseparable.eq
      apply Specializes.antisymm _ (genericPoint_specializes _)
      apply specializes_iff_mem_closure.mpr
      refine closure_mono (s := Set.range δ) ?_ (hd _)
      rintro _ ⟨r,rfl⟩
      exact congrArg (fun r => δ r) (Subsingleton.elim (α := PrimeSpectrum Ω) _ _)
    have hf' : δ ≫ f = pullback.lift (fieldPoint x) (fieldPoint z) h := by
      apply pullback.hom_ext
      · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst,hv,hw₀]
      · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,hv,hwz]
    rw [← hf'] at hη
    change f (δ (IsLocalRing.closedPoint Ω)) ∈ _ at hη
    rwa [hdη] at hη
  · apply allFin
    intro i
    let p : D.S ⟶ (F i).T.S := m (.inr (.inl i))
    let q : D.S ⟶ (F i).T.S := m (.inr (.inr i))
    have hp : δ ≫ p = fieldPoint (a i) := hm' (.inr (.inl i))
    have hq : δ ≫ q = fieldPoint (b i) := hm' (.inr (.inr i))
    have aux (j : Fin (n+1)) (r : D.S ⟶ (F i).T.S) (t : (F i).T.F →ₐ[k] Ω)
        (hr : δ ≫ r = fieldPoint t) (ht : t.comp (F i).pt = u j) :
        v j ≫ c.f = r ≫ (F i).eval := by
      have := varietySeparated X
      apply ext_of_isDominant δ
      rw [← Category.assoc,hv,← Category.assoc δ r,hr,
        fieldPoint_comp _ (show FieldMap c.f (pull c).toAlgHom from c.generic),
        fieldPoint_comp _ (F i).evalField,hw,ht]
    have h₁ := aux i.castSucc p _ hp (ha i)
    have h₂ := aux i.succ q _ hq (hb i)
    apply (one detect (F i) _ _ (he i) δ p q hp hq (hm (.inr (.inl i)))).imp
    intro d hd
    change Linked G Q ((v i.castSucc ≫ c.f) d) ((v i.succ ≫ c.f) d)
    rw [h₁,h₂]
    exact hd

end BCHM.NR.Links
end
