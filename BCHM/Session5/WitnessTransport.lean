module

public import BCHM.Session5.WitnessData
public import BCHM.Session5.WitnessCover
public import BCHM.Session5.MovProbe
import BCHM.Session5.MovGeneral
import BCHM.Session5.MovPoint
import BCHM.Session5.MovJet
import BCHM.Session5.DesModels
import BCHM.Session5.MovStrict
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Transport the resolved quotient and the local equations of a closed fibre
through the target isomorphism of a transported graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV
open MovingJet
variable {k : Type u} [Field k] {X U Z W V : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

theorem MovingPlace.FibreEquations.transport {d : W.S ⟶ V.S}
    {v : V.S} {F : Divisor W} (h : MovingPlace.FibreEquations d v F)
    (l : V.S ⟶ Z.S) {z : Z.S} (hl : IsoAt l z) (he : l v = z) :
    MovingPlace.FibreEquations (d ≫ l) z F := by
  subst z
  obtain ⟨O,ho,hi⟩ := hl
  obtain ⟨his,huniq⟩ := stalkAndFibre l O v ho
  intro x
  obtain ⟨b,hb,hb',ha,hu⟩ := h x
  refine ⟨b,hb,hb',fun hx => ?_,fun hx => hu (fun he => hx (congrArg l he))⟩
  have he := huniq (d x) hx
  have he' : IsIso (l.stalkMap (d x)) := by rw [he]; exact his
  have hm : pointIdeal l (d x) = maximalIdeal _ :=
    map_maximalIdeal_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  rw [pointIdealComp,hm]
  exact ha he

namespace FreeLimit
variable {P : LimitProblem π ζ} {S : MovingSequence P} {Q : MapGraph π}
  (D : FreeLimit S Q) {φ : BirationalContraction π}

private theorem targetIso (R : MapGraph φ.ρ) (u : R.Y.S ≅ Q.Y.S)
    (hu : u.hom ≫ Q.ρ = R.ρ) :
    ∃ l : Modification D.V R.Y, l.f = D.b.f ≫ u.inv := by
  have hk : u.inv ≫ R.Y.toSpec = Q.Y.toSpec := by
    rw [← R.projective.2,← hu,Category.assoc,u.inv_hom_id_assoc,Q.projective.2]
  have hp : ProjectiveOver (D.b.f ≫ u.inv) :=
    ⟨IsProjectiveMorphism.of_iso (Iso.refl _) u.symm (by simp) D.b.projective.1,
      by rw [Category.assoc,hk,D.b.projective.2]⟩
  have hi : IsBirational u.inv := by
    simp only [isBirational_iff,genericPoints_eq_singleton,Set.bijOn_singleton,
      Set.mem_singleton_iff,forall_eq]
    refine ⟨?_,inferInstance⟩
    obtain ⟨x,hx⟩ := u.inv.surjective (genericPoint R.Y.S)
    exact ((show u.inv (genericPoint Q.Y.S) ⤳ genericPoint R.Y.S from
      hx ▸ (genericPoint_specializes x).map u.inv.continuous).antisymm
      (genericPoint_specializes _)).eq
  exact Resolution.modification_of_birational _ hp (D.b.birational.comp hi)

set_option maxHeartbeats 1600000 in
theorem transport (R : MapGraph φ.ρ) (ht : Transports Q φ R) :
    ∃ l : Modification D.V R.Y, l.f ≫ R.ρ = D.base ∧
      ∀ {Y : Variety k} (b : Modification Y D.W) (c : Modification Y φ.W),
        b.f ≫ D.a.f = c.f ≫ φ.a.f →
          Resolves R (chainMod c φ.b) (b.f ≫ D.g ≫ l.f) := by
  obtain ⟨T,ta,tb,tc,u,ha,hb,hc,hu⟩ := ht
  obtain ⟨l,hl⟩ := D.targetIso R u hu
  refine ⟨l,by rw [hl,Category.assoc,← hu,u.inv_hom_id_assoc]; rfl,?_⟩
  intro Y b c he
  obtain ⟨A,m,n,hm,hn⟩ := D.resolves
  obtain ⟨B,r,s,_,hrs⟩ := commonModel Q.normal n ta
  obtain ⟨H,j,t,_,hjt⟩ := commonModel (normalOfRegular D.regW) b (chainMod r m)
  change j.f ≫ b.f = t.f ≫ r.f ≫ m.f at hjt
  have hs : j.f ≫ c.f = t.f ≫ s.f ≫ tb.f := by
    apply cancelMod φ.a (chainMod j c) (chainMod t (chainMod s tb))
    change (j.f ≫ c.f) ≫ φ.a.f = (t.f ≫ s.f ≫ tb.f) ≫ φ.a.f
    rw [Category.assoc,← he,← Category.assoc,hjt,Category.assoc,Category.assoc,hm,
      ← Category.assoc r.f,hrs,Category.assoc s.f,ha]
    simp only [Category.assoc]
  refine ⟨H,j,chainMod t (chainMod s tc),?_,?_⟩
  · change j.f ≫ c.f ≫ φ.b.f = (t.f ≫ s.f ≫ tc.f) ≫ R.a.f
    rw [← Category.assoc,hs]
    simp only [Category.assoc,hb]
  change j.f ≫ b.f ≫ D.g ≫ l.f = (t.f ≫ s.f ≫ tc.f) ≫ R.b
  rw [← cancel_mono u.hom,hl,← Category.assoc j.f,hjt]
  simp only [Category.assoc,u.inv_hom_id,Category.comp_id,hc,hn]
  rw [← Category.assoc r.f,hrs,Category.assoc]

theorem transportGeneral [IsAlgClosed k] [Uncountable k]
    (R : MapGraph φ.ρ) (hc : Contraction R.b) (O : φ.Y.S.Opens)
    (ho : genericPoint φ.Y.S ∈ O) (l : Modification D.V R.Y)
    {A : D.V.S → Prop} (hA : VeryGeneral D.V A) :
    VeryGeneral R.Y fun z => WitnessCover.Good R O z ∧ IsoAt l.f z ∧
      ∃ v : D.V.S, IsClosed ({v} : Set D.V.S) ∧ l.f v = z ∧ A v := by
  obtain ⟨V,hv,hi⟩ := Resolution.iso_generic l
  have his := (VeryGeneral.ofOpen V ⟨_,hv⟩).imp (fun z hz =>
    (show IsoAt l.f z from ⟨V,hz,hi⟩))
  exact (WitnessCover.general R hc O ho).inter
    (his.inter (hA.push l.f l.projective.2 (Resolution.surjective l).denseRange))

open MovingPlace

set_option maxHeartbeats 1400000 in
theorem generateWitnesses [IsAlgClosed k] [Uncountable k]
    (hq : NullQuotient S.total Q) (hd : topologicalKrullDim U.S < topologicalKrullDim Q.Y.S)
    (i : ℕ) (R : MapGraph (S.T i).φ.ρ) (ht : Transports Q (S.T i).φ R)
    (hc : Contraction R.b) {n : ℕ} (hn : topologicalKrullDim X.S = n)
    (U₀ : (S.T i).φ.Y.S.Opens) (hu : (U₀ : Set (S.T i).φ.Y.S).Nonempty)
    {A : D.V.S → Prop} (hA : VeryGeneral D.V A)
    (build : ∀ (O : (S.T i).φ.Y.S.Opens), O ≤ U₀ → ∀ [IsIso (R.a.f ∣_ O)],
      (∀ x ∈ O, IsRegularLocalRing ((S.T i).φ.Y.S.presheaf.stalk x)) → 0 < n →
      topologicalKrullDim (S.T i).φ.Y.S = n →
      ∀ l : Modification D.V R.Y, l.f ≫ R.ρ = D.base →
      (∀ {Y : Variety k} (b : Modification Y D.W) (c : Modification Y (S.T i).φ.W),
        b.f ≫ D.a.f = c.f ≫ (S.T i).φ.a.f →
          Resolves R (chainMod c (S.T i).φ.b) (b.f ≫ D.g ≫ l.f)) →
      ∀ z w : R.Y.S, IsClosed ({z} : Set R.Y.S) → IsClosed ({w} : Set R.Y.S) →
      WitnessCover.Good R O z → WitnessCover.Good R O w →
      ∀ v u : D.V.S, IsClosed ({v} : Set D.V.S) → IsClosed ({u} : Set D.V.S) →
      genericPoint D.V.S ≠ v → genericPoint D.V.S ≠ u → A v → A u →
      (∀ {Y : Variety k} {d : Y.S ⟶ D.V.S} {F : Divisor Y},
        FibreEquations d v F → FibreEquations (d ≫ l.f) z F) →
      (∀ {Y : Variety k} {d : Y.S ⟶ D.V.S} {F : Divisor Y},
        FibreEquations d u F → FibreEquations (d ≫ l.f) w F) → Nonempty (FibreWitness R z w)) :
    ∃ C : ℕ → Set R.Y.S, (∀ j, IsClosed (C j) ∧ C j ≠ Set.univ) ∧
      ∀ v w : R.Y.S, v ≠ w → IsClosed ({v} : Set R.Y.S) → IsClosed ({w} : Set R.Y.S) →
        (∀ j, v ∉ C j ∧ w ∉ C j) → Nonempty (FibreWitness R v w) := by
  have hm := dimensionNat U
  have hQ : 0 < topologicalKrullDim Q.Y.S :=
    lt_of_le_of_lt (by rw [hm]; exact Nat.cast_nonneg _) hd
  have hn' : 0 < n := by
    have hh := hQ.trans hq.2.1
    rw [hn] at hh
    exact Nat.cast_pos.mp hh
  have hd' : topologicalKrullDim (S.T i).φ.Y.S = n :=
    (Session4.dimensionOfModification (S.T i).φ.b).symm.trans
      ((Session4.dimensionOfModification (S.T i).φ.a).trans hn)
  have hne (v : D.V.S) (hv : IsClosed ({v} : Set D.V.S)) : genericPoint D.V.S ≠ v := by
    intro h
    have he (y : D.V.S) : y = v := (show v ⤳ y from h ▸ genericPoint_specializes y).mem_closed hv rfl
    have : Subsingleton D.V.S := ⟨fun x y => (he x).trans (he y).symm⟩
    rw [← Session4.dimensionOfModification D.b] at hQ
    exact hQ.not_ge (topologicalKrullDim_zero_of_discreteTopology _)
  obtain ⟨l,hl,hres⟩ := D.transport R ht
  obtain ⟨V,hv,hi⟩ := Resolution.iso_generic R.a
  obtain ⟨W,hw,hreg⟩ := Applications.regularLocus (S.T i).φ.Y
  let O := U₀ ⊓ V ⊓ W
  have ho : genericPoint (S.T i).φ.Y.S ∈ O := by
    obtain ⟨x,hx⟩ := hu
    exact ⟨⟨(genericPoint_specializes x).mem_open U₀.isOpen hx,hv⟩,hw⟩
  have : IsIso (R.a.f ∣_ O) := Resolution.iso_of_local _ O fun _ hx => ⟨V,hx.1.2,hi⟩
  obtain ⟨C,hC,h⟩ := D.transportGeneral R hc O ho l hA
  refine ⟨C,hC,fun z w _ hz hw hzw => ?_⟩
  obtain ⟨hz',hiz,v,hv,hev,hAv⟩ := h z hz fun j => (hzw j).1
  obtain ⟨hw',hiw,u,hu,heu,hAu⟩ := h w hw fun j => (hzw j).2
  exact build O (inf_le_left.trans inf_le_left) (fun x hx => (hreg x).mp hx.2) hn' hd'
    l hl hres z w hz hw hz' hw' v u hv hu (hne _ hv) (hne _ hu) hAv hAu
    (fun h => h.transport l.f hiz hev) (fun h => h.transport l.f hiw heu)

end FreeLimit
end BCHM.NV
end
