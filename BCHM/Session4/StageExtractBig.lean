module

public import BCHM.Session5.MovExtract
public import BCHM.Session4.Places
import BCHM.Bridge
import BCHM.Session5.MovContractions
import BCHM.Session2.DilutionDescent

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 NV.MovingPlace
variable {k : Type u} [Field k] [IsAlgClosed k] {X U W : Variety k} {π : X.S ⟶ U.S}

set_option maxHeartbeats 1800000 in
/-- The ample summand on the chosen resolution remains big after
passing to the model extracting just the chosen place. Its transform
has zero coefficient on the exceptional prime of the latter model. -/
theorem bigExtractedBoundary (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (a : Modification W X) (hw : IsNormal W.S) (E : Prime W)
    (A : Extraction (⟨W,hw,a,E⟩ : Place X)) {J : Divisor W} {N Θ : Divisor X}
    {G : Divisor A.Y}
    (hJ : Ample (a.f ≫ π) J) (hJE : J E = 0) (hN : PushesTo a J N) (hle : N ≤ Θ)
    (hG : PushesTo A.a G Θ) (hS : G A.S = 1) :
    Big (A.a.f ≫ π) (G-A.S.divisor) := by
  obtain ⟨T,r,s,ht,he⟩ := commonModel hx a A.a
  have hp (R : Prime T) (P : Prime A.Y) (Q : Prime W) (hP : s.f R.val = P.val)
      (hQ : ∀ f : X.F, ord P (A.a.pull f) = ord Q (a.pull f)) : r.f R.val = Q.val := by
    apply centreOfEqualOrder hw (⟨T,ht,r,R⟩ : Place W) Q
    intro f
    obtain ⟨t,rfl⟩ := a.pull.surjective f
    change ord R (r.pull (a.pull t)) = ord Q (a.pull t)
    rw [a.pull_comp r (NV.chainMod s A.a) he,
      ← A.a.pull_comp s (NV.chainMod s A.a) rfl t,
      s.ord_pull A.normal ht R P hP]
    exact hQ t
  have hE (R : Prime T) (hR : s.f R.val = A.S.val) : r.f R.val = E.val :=
    hp R A.S E hR A.displays
  have hnon (P : Prime A.Y) (hP : P ≠ A.S) :
      ∃ Q : Prime X, A.a.f P.val = Q.val := by
    let Q : Prime X := ⟨A.a.f P.val,not_not.mp fun he => hP (A.unique P he)⟩
    exact ⟨Q,rfl⟩
  have hQ (R : Prime T) (P : Prime A.Y) (Q : Prime X)
      (hP : s.f R.val = P.val) (hQ : A.a.f P.val = Q.val) :
      ∃ P' : Prime W, r.f R.val = P'.val ∧ a.f P'.val = Q.val := by
    obtain ⟨P',hP',_⟩ := a.primeOver hx Q
    exact ⟨P',hp R P P' hP (fun f =>
      (A.a.ord_pull hx A.normal P Q hQ f).trans (a.ord_pull hx hw P' Q hP' f).symm),hP'⟩
  have ha : ProjectiveOver (a.f ≫ π) := ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,a.projective.2]⟩
  have hA : ProjectiveOver (A.a.f ≫ π) := ⟨IsProjectiveMorphism.comp A.a.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,A.a.projective.2]⟩
  have hne (R : Prime T) (hR : Order.coheight (s.f R.val) = 1) :
      Order.coheight (r.f R.val) = 1 := by
    let P : Prime A.Y := ⟨_,hR⟩
    by_cases h : P = A.S
    · rw [hE R (congrArg Subtype.val h)]
      exact E.property
    · obtain ⟨Q,hQ'⟩ := hnon P h
      obtain ⟨P',he,_⟩ := hQ R P Q rfl hQ'
      rw [he]
      exact P'.property
  let φ : BirationalContraction (a.f ≫ π) :=
    ⟨A.Y,A.normal,A.a.f ≫ π,hA,T,ht,r,s,by rw [← Category.assoc,he,Category.assoc],hne⟩
  obtain ⟨J₁,hJ₁,_,_⟩ := pullbackExists hw ht r J (ampleReal hJ)
  obtain ⟨J₂,hJ₂,_⟩ := pushforwardUnique s A.normal ht J₁
  have htrans : TransformsTo φ J J₂ := by
    intro R P Q hP hQ'
    exact (hJ₂ Q R hQ').symm.trans (hJ₁.pushesTo hw ht P R hP)
  have hbig : Big (A.a.f ≫ π) J₂ := bigTransform ha hw φ J J₂ ⟨J,hJ,le_rfl⟩ htrans
  obtain ⟨H,hH,hHJ⟩ := hbig
  refine ⟨H,hH,hHJ.trans (fun P => ?_)⟩
  obtain ⟨R,hP,_⟩ := s.primeOver A.normal P
  by_cases h : P = A.S
  · subst P
    rw [htrans R E A.S (hE R hP) hP,hJE,Finsupp.sub_apply,Prime.divisor,
      Finsupp.single_eq_same,hS,sub_self]
  · obtain ⟨Q,hQ'⟩ := hnon P h
    obtain ⟨P',hP',hQ''⟩ := hQ R P Q hP hQ'
    rw [htrans R P' P hP' hP,hN Q P' hQ'',Finsupp.sub_apply,Prime.divisor,
      Finsupp.single_apply,if_neg (Ne.symm h),sub_zero,hG Q P hQ']
    exact hle Q

end BCHM.BPF
end
