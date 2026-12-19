module

public import BCHM.Session5.ChainAvoid
public import BCHM.Session5.ChainDiagram
public import BCHM.Session5.ChainSquare
public import BCHM.Session5.MovLifts
import BCHM.Session2.ResolutionGraph

/-! Specialization in a fibre, then in a slice through a first
coordinate. The second very general condition may depend on that
coordinate. No uniform choice of its exceptional closed sets is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
  {X W U D Y : Variety k} {π : X.S ⟶ U.S} {G : ℕ → Polarized π}

def place {g : W.S ⟶ Y.S} {y : Y.S} (F : NormalizedFibre g y) : F.F.S ⟶ W.S :=
  F.a.f ≫ F.i

theorem conditions {g : W.S ⟶ Y.S} {y : Y.S} (F : NormalizedFibre g y)
    {P : F.F.S → Prop} (h : VeryGeneral F.F P)
    {v : D.S ⟶ W.S} (hv : v ≫ W.toSpec = D.toSpec) :
    ∃ A : D.S → Prop, Avoid D A ∧ (∀ t, v t = F.i (genericPoint F.R.S) → A t) ∧
      ∀ d, IsClosed ({d} : Set D.S) → A d → g (v d) = y →
        ∃ x : F.F.S, place F x = v d ∧ IsClosed ({x} : Set F.F.S) ∧ P x ∧
          ∀ z, place F z = v d → z = x := by
  have := F.closed
  have := isProper_of_isProjectiveMorphism F.a.f F.a.projective.1
  obtain ⟨O,⟨w,hw⟩,hi⟩ := isoOpenOfBirational F.a.f F.a.birational
  have ho := generalOpen (D := F.R) O.isOpen ((genericPoint_specializes w).mem_open O.isOpen hw)
  have h' := (h.push F.a.f F.a.projective.2 (Resolution.surjective F.a).denseRange).inter ho
  obtain ⟨A,ha,ht,he⟩ := avoidOn h' F.i hv
  refine ⟨A,ha,ht,?_⟩
  intro d hd hm hgd
  obtain ⟨r,hr⟩ := F.image.ge (show v d ∈ g ⁻¹' {y} from hgd)
  obtain ⟨⟨x,hx,hx',hp⟩,hr'⟩ := he d hd hm r hr.symm
  refine ⟨x,(congrArg F.i hx').trans hr,hx,hp,?_⟩
  intro z hz
  have hzr : F.a.f z = r := F.i.isClosedEmbedding.injective (hz.trans hr.symm)
  let u : (F.a.f ⁻¹ᵁ O).toScheme := ⟨z,show F.a.f z ∈ O by rwa [hzr]⟩
  let t : (F.a.f ⁻¹ᵁ O).toScheme := ⟨x,show F.a.f x ∈ O by rwa [hx']⟩
  have hut : (F.a.f ∣_ O) u = (F.a.f ∣_ O) t := by
    apply Subtype.ext
    rw [morphismRestrict_base_coe,morphismRestrict_base_coe]
    exact hzr.trans hx'.symm
  exact congrArg Subtype.val ((F.a.f ∣_ O).homeomorph.injective hut)

variable {Q : MapGraph π} {c : Modification W X} {g : W.S ⟶ Q.Y.S}
namespace Diagram

def square (M : Diagram G Q c g) : M.D.S ⟶ pullback g g :=
  pullback.lift (M.v 0) (M.v (Fin.last M.n)) (M.same _).symm

theorem first (M : Diagram G Q c g) (d : M.D.S) : pullback.fst g g (M.square d) = M.v 0 d :=
  congrArg (fun f : M.D.S ⟶ W.S => f d) (pullback.lift_fst _ _ (M.same _).symm)

theorem last (M : Diagram G Q c g) (d : M.D.S) :
    pullback.snd g g (M.square d) = M.v (Fin.last M.n) d :=
  congrArg (fun f : M.D.S ⟶ W.S => f d) (pullback.lift_snd _ _ (M.same _).symm)

def Good (M : Diagram G Q c g) (d : M.D.S) : Prop :=
  (∀ i : Fin M.n, Linked G Q (c.f (M.v i.castSucc d)) (c.f (M.v i.succ d))) ∧
  (∀ i, ∀ t : M.D.S, t ⤳ d → LiftsAt (M.v i) t) ∧ LiftsAt M.square d

theorem base (M : Diagram G Q c g) (i : Fin (M.n+1)) (d : M.D.S) :
    g (M.v i d) = g (M.v 0 d) := congrArg (fun f : M.D.S ⟶ Q.Y.S => f d) (M.same i)

def Result (M : Diagram G Q c g) {y : Q.Y.S} (F : NormalizedFibre g y) : Prop :=
  ∀ (P : F.F.S → F.F.S → Prop) (V : F.F.S → Prop),
    VeryGeneral F.F (fun x => VeryGeneral F.F (P x)) → VeryGeneral F.F V →
    ∃ x : Fin (M.n+1) → F.F.S,
      P (x 0) (x (Fin.last M.n)) ∧ (∀ i, IsClosed ({x i} : Set F.F.S) ∧ V (x i)) ∧
      ∀ i : Fin M.n, Linked G Q (c.f (place F (x i.castSucc))) (c.f (place F (x i.succ)))

set_option maxHeartbeats 1400000 in
theorem specialize (M : Diagram G Q c g) (hg : g ≫ Q.Y.toSpec = W.toSpec)
    {y : Q.Y.S} (hy : IsClosed ({y} : Set Q.Y.S)) (F : NormalizedFibre g y)
    {H : M.D.S → Prop} (hH : Avoid M.D H)
    (hgood : ∀ d, IsClosed ({d} : Set M.D.S) → H d → M.Good d)
    (p : M.D.S) (hp : IsClosed ({p} : Set M.D.S)) (hpH : H p) (hpy : g (M.v 0 p) = y) :
    M.Result F := by
  intro P V hP hV
  let S := (M.v 0 ≫ g) ⁻¹' {y}
  have hs : IsClosed S := hy.preimage (M.v 0 ≫ g).continuous
  obtain ⟨t,ht,htp,hmax⟩ := maximalIn hs (show p ∈ S from hpy)
  have htη (i) : M.v i t = F.i (genericPoint F.R.S) := by
    obtain ⟨r,hr⟩ := F.image.ge (show M.v i t ∈ g ⁻¹' {y} from
      (M.base i t).trans (show g (M.v 0 t) = y from ht))
    have hl := (hgood p hp hpH).2.1 i t htp
    obtain ⟨q,hqt,hq⟩ := hl (F.i (genericPoint F.R.S)) (by
      rw [← hr]
      exact (genericPoint_specializes r).map F.i.continuous)
    have hqs : q ∈ S := by
      change g (M.v 0 q) = y
      rw [← M.base i q,hq]
      exact F.image.le (Set.mem_range_self _)
    exact hmax q hqs hqt ▸ hq
  choose A ha ha' hA using fun i => conditions F (hV.inter hP) (M.overK i)
  have hj := hH.inter (Avoid.all ha)
  obtain ⟨d,htd,hd,hHd,hAd⟩ := hj.closed (t := t)
    ⟨hH.up hpH htp,fun i => ha' i _ (htη i)⟩
  have hdy : g (M.v 0 d) = y := htd.mem_closed hs ht
  obtain ⟨x₀,hx₀,_,⟨_,hx⟩,hu⟩ := hA 0 d hd (hAd 0) hdy
  obtain ⟨b,hb,hb₀,hb₁⟩ := chainSquare g hg F (M.v 0 d)
    (closedImage _ (M.overK 0) _ hd) hdy (M.square d) (M.first d)
  obtain ⟨s,hsd,hsb⟩ := (hgood d hd hHd).2.2 b hb
  have hs₀ : M.v 0 s = M.v 0 d := by rw [← M.first s,hsb,hb₀]
  have hs₁ : M.v (Fin.last M.n) s = F.i (genericPoint F.R.S) := by rw [← M.last s,hsb,hb₁]
  obtain ⟨B,hb,hb',hB⟩ := conditions F hx (M.overK (Fin.last M.n))
  obtain ⟨q,hsq,hq,⟨hHq,hAq⟩,hBq⟩ := (hj.inter hb).closed (t := s)
    ⟨hj.up ⟨hHd,hAd⟩ hsd,hb' s hs₁⟩
  have hq₀ : M.v 0 q = M.v 0 d := (hsq.map (M.v 0).continuous).mem_closed
    (closedImage _ (M.overK 0) _ hd) hs₀
  have hqy (i) : g (M.v i q) = y := by rw [M.base,hq₀,hdy]
  choose x hx' hcl hv _ using fun i => hA i q hq (hAq i) (hqy i)
  obtain ⟨z,hz,_,hz',hz''⟩ := hB q hq hBq (hqy _)
  refine ⟨x,?_,fun i => ⟨hcl i,(hv i).1⟩,?_⟩
  · rw [hu _ ((hx' 0).trans hq₀),hz'' _ (hx' (Fin.last M.n))]
    exact hz'
  · intro i
    rw [hx',hx']
    exact (hgood q hq hHq).1 i

end Diagram
end BCHM.NR.Links
end
