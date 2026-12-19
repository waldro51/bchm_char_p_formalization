module

public import BCHM.Session4.PatchPolar
public import BCHM.Session4.DirJetTrivial
public import BCHM.Session4.DirJetModel
public import BCHM.Session4.DirJetOldOpen
public import BCHM.Session4.StagePoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X U W : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L} {A : LocalStart R}

theorem liftNear (A : LocalStart R) (hπ : ProjectiveOver π) (hu : IsAffine U.S)
    (r : Modification W X) (hw : IsNormal W.S) {V : A.U.S.Opens} (hv : A.z ∈ V)
    {G J : Divisor W} (ha : AmpleCartier (r.f ≫ π) (G-J)) (he : 0 ≤ J)
    (hs : support J = r.f ⁻¹' (R.I.support : Set X.S)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : W.F, IsSection (n • G) (nearFibre A r V) 1 t →
      ∃ s : W.F, IsSection (n • G) ⊤ 1 s ∧ IsSection (n • (G-J)) (nearFibre A r V) 1 (t-s) := by
  have hp : ProjectiveOver (r.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp r.projective.1 hπ.1,by rw [Category.assoc,hπ.2,r.projective.2]⟩
  refine liftJets hw (Session4.projectiveOfPoint hp hu R.point) hp hu ha he
    (nearFibre A r V) (nearContains A r hv hs) ?_
  let x := A.extract.f A.S.val
  obtain ⟨w,hw'⟩ := Resolution.surjective r (A.i x)
  have hwV : w ∈ nearFibre A r V :=
    (nearMem A r V _).mpr ⟨x,by rw [show A.f x = A.z from A.exceptional.2]; exact hv,hw'.symm⟩
  exact ⟨⟨genericPoint W.S,(genericPoint_specializes w).mem_open (nearFibre A r V).isOpen hwV,
    Session3.genericOutside J⟩⟩

set_option maxHeartbeats 800000 in
theorem finish [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hq : QCartier L) (hj : SourceJets R) (T : LocalReplacement A) (Z : Gluing T)
    (hz : IsNormal Z.Y) (hp : IsProper Z.v) : IsHProjective Z.v := by
  have := pointStructureIso R.point
  have hU := isAffine_of_isAffineHom U.toSpec
  obtain ⟨W,r,E,hw,hiso,_,hE,he,hEs,hjets⟩ := oldJetModel hx T hj
  obtain ⟨m,hm,hL,V,t,hv,ht,ht'⟩ := Jets.localTrivialization hx A hq
  obtain ⟨d,u,hd,hl,hh,hs,hu,hf⟩ := localIndex T hm hL ht ht'
  obtain ⟨B,D,G,J,q,hB,hD,hG,ha,hJ,hsJ,tr⟩ :=
    transfersForJets hx hw T r hπ V hv hd hl hh hs hu hf hE he hEs
      (fun _ h => ⟨outside R.I,h,hiso⟩) (hjets T.H T.pol.1)
  have hJs := hsJ.trans hEs
  have ht := T.pair.1.1.1
  have hs0 : 0 ≤ d • T.S := nsmul_nonneg T.fibre.2.1 d
  have hS := scaleSupport hd T.S
  have hN : support (d • T.S) ⊆ (T.v ⁻¹ᵁ V : T.T.S.Opens) := by
    rw [hS,T.fibre.2.2.1]
    intro z hz
    change T.v z ∈ V
    rwa [show T.v z = A.z from hz]
  choose f hF using Session1.frames_of_cartier hB
  choose a ha' using Session1.frames_of_cartier hD.1
  let v (z : T.T.S) := (across T r).symm q * a z
  apply projectiveFromOld Z hz hp f v
  · refine oldOpen hx R.point r hw hiso hG hJs.subset ha T.S (identify T) f v
      (fun x _ => hF x) ?_
    intro n s hn _ hsec y hy
    rw [← across_inverse T r s]
    exact tr.zero ht hs hs0 hN hn (restrictSection hsec) (by rwa [hS]) (ha' y)
  · have hh := tr.newCharts hx ht r (identify T) (across_inverse T r)
      (hG.pushesTo hx hw) hs hs0 hN f a hF ha' (liftNear A hπ hU r hw hv ha hJ hJs)
      (by
        intro y n
        obtain ⟨m,s,O,hm,hm',hy,ho,hval⟩ := localChart ht A.openBase.2.2 hD y n
        exact ⟨m,s,O,hm,hm',hy,ho.2.2.1,ho.2.1,fun z => hval z _ (ha' z)⟩)
    rw [hS] at hh
    intro y hy
    obtain ⟨O,n,s,hyO,hO,hn,hs',hreg,hval⟩ := hh y hy
    exact ⟨O,n,s,hyO,hO,hn,hs',fun x _ => hreg x,hval⟩

end BCHM.BPF.Patch
end
