module

public import BCHM.Session5.MovSingle
import BCHM.Session5.DesProper
import BCHM.Session5.DesPullback
import BCHM.Session5.MovBases
import BCHM.Session5.MovGeneral

/-! Identification of fibres via the birational map of the two ample bases.
The argument also works at their generic points, where it proves verticality
of the transformed perturbation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] {X U Z : Variety k} {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}
    {P : LimitProblem π ζ} {t : ℝ}

def Corresponds (T : PositivePart P t) (z : Z.S) (y : T.C.S) : Prop :=
  ∀ w : T.φ.W.S, P.f (T.φ.a.f w) = z ↔ T.g (T.φ.b.f w) = y

lemma correspondence (T : PositivePart P t) (G : Polarized ζ) (hm : Induced T G) :
    ∃ (b : Modification G.W G.Y) (u : G.Y.S ≅ T.C.S),
      b.f = G.b ∧ u.hom ≫ T.b = G.ρ ∧ Restricts u.hom T.L G.L ∧
      ∀ w : G.W.S, (∀ x, G.a.f x = G.a.f w → x = w) →
        (∀ x, b.f x = b.f w → x = w) → Corresponds T (G.a.f w) (u.hom (b.f w)) := by
  obtain ⟨u,b,R,c,h,hb,hu,hr,ha,hb'⟩ := hm
  refine ⟨b,u,hb,hu,hr,fun w h₁ h₂ r => ?_⟩
  obtain ⟨v,rfl⟩ := Resolution.surjective c r
  have he : P.f (T.φ.a.f (c.f v)) = G.a.f (h v) :=
    congrArg (fun f : R.S ⟶ Z.S => f v) ha.symm
  have hf : T.g (T.φ.b.f (c.f v)) = u.hom (b.f (h v)) := by
    rw [hb]
    exact congrArg (fun f : R.S ⟶ T.C.S => f v) hb'.symm
  rw [he,hf]
  exact ⟨fun e => by rw [h₁ _ e],fun e => by rw [h₂ _ (u.hom.homeomorph.injective e)]⟩

lemma genericCorrespondence (T : PositivePart P t) (G : Polarized ζ) (hm : Induced T G) :
    Corresponds T (genericPoint Z.S) (genericPoint T.C.S) := by
  obtain ⟨b,u,_,_,_,h⟩ := correspondence T G hm
  obtain ⟨O,ho,hi⟩ := Resolution.iso_generic G.a
  obtain ⟨V,hv,hj⟩ := Resolution.iso_generic b
  have ha := sendGeneric G.a.f (Resolution.surjective G.a)
  have hb := sendGeneric b.f (Resolution.surjective b)
  have hc := h (genericPoint G.W.S)
    (stalkAndFibre G.a.f O _ (by rw [ha];exact ho)).2
    (stalkAndFibre b.f V _ (by rw [hb];exact hv)).2
  rwa [ha,hb,sendGeneric u.hom u.hom.homeomorph.surjective] at hc

lemma verticalOriginal (P : LimitProblem π ζ) (F : Prime X) (hf : P.f F.val = genericPoint Z.S) :
    P.H F = 0 := by
  have hs := P.contraction.2.2.1
  have hz := P.contraction.2.1
  obtain ⟨A,_,ha⟩ := properCartierExists hs hz P.ample.1
  have hp := principalDifference hs hz P.pullH ha
  have hhor (Q : Prime X) (hQ : P.f Q.val = genericPoint Z.S) :
      0 ≤ (P.H-A) Q := by
    rw [Finsupp.sub_apply,properHorizontal hs ha Q hQ,sub_zero]
    exact P.effH Q
  obtain ⟨B,hB,hb⟩ := principalDescends P.contraction P.normal hp hhor
  have h := properAdd hb ha
  rw [sub_add_cancel] at h
  exact properHorizontal hs h F hf

lemma verticalModel (T : PositivePart P t) (G : Polarized ζ) (hm : Induced T G)
    (F : Prime T.φ.Y) (hf : T.g F.val = genericPoint T.C.S) : T.H F = 0 := by
  obtain ⟨E,he,_⟩ := T.φ.b.primeOver T.φ.normal F
  let J : Prime X := ⟨_,T.φ.noExtraction E (by rw [he,F.property])⟩
  rw [T.th E J F rfl he]
  exact verticalOriginal P J ((genericCorrespondence T G hm E.val).mpr (by rw [he,hf]))

lemma missesH (T : PositivePart P t) (G : Polarized ζ) (hm : Induced T G) :
    VeryGeneral T.C fun y => ∀ x, T.g x = y → x ∉ support T.H := by
  have hk := isProper_of_isProjectiveMorphism T.g T.stein.1.1
  have hc : IsClosed (support T.H) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let O : T.C.S.Opens := ⟨(T.g '' support T.H)ᶜ,(T.g.isClosedMap _ hc).isOpen_compl⟩
  have hv : genericPoint T.C.S ∈ O := by
    rintro ⟨x,hx,he⟩
    obtain ⟨F,hF,h⟩ := Set.mem_iUnion₂.mp hx
    have h' := (specializes_iff_mem_closure.mpr h).map T.g.continuous
    rw [he] at h'
    exact Finsupp.mem_support_iff.mp hF (verticalModel T G hm F
      (h'.antisymm (genericPoint_specializes _)).eq)
  exact (VeryGeneral.ofOpen O ⟨_,hv⟩).imp fun _ h x e h' => h ⟨x,h',e⟩

end BCHM.NV.MovingPlace
end
