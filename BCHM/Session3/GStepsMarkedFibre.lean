module

public import BCHM.Session3.OpenSteps
import BCHM.Session3.StratumWall
import BCHM.Session4.ExDimension
import BCHM.Session5.MovMulti
import Mathlib.Order.Filter.Finite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The first graph program over the normalized blowup retains its
whole fibre over a closed point. A wall meeting the fibre therefore
changes a coefficient-one divisor vertical over this point. Infinitely
many walls give one such divisor on every model, with its whole image
retained over the same base through all the open restrictions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Graphs.OpenSteps
open Session3
variable {k : Type u} [Field k] {W U X : Variety k} {f : W.S ⟶ U.S}
    {p : ℕ} (D : OpenSteps f) (z : U.S)

def projection (i : ℕ) := (D.S i).stage.π ≫ (D.S i).j ≫ f

/-- The support is that of the pullback of the point ideal. -/
structure Marked : Prop where
  closed : IsClosed ({z} : Set U.S)
  keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j
  active : ∀ i, ∃ x : (D.S i).stage.X.S, D.projection i x = z ∧
    ¬ IsoAt (D.w i).f.f ((D.w i).f.f x)
  divisor : ∀ i, ∃ H : Divisor (D.S i).stage.X,
    support H = D.projection i ⁻¹' {z} ∧
    ∀ P ∈ H.support, (D.S i).stage.B P = 1

/-- The two generic points are over the same point of the contraction,
and both corresponding morphisms are isomorphisms there. The entire
fibre on the outgoing model survives in the following stage. -/
def tracks (i : ℕ) (P : Prime (D.S i).stage.X) (Q : Prime (D.S (i+1)).stage.X) : Prop :=
  (D.S i).j ((D.S i).stage.π P.val) =
      (D.S (i+1)).j ((D.S (i+1)).stage.π Q.val) ∧
    IsoAt (D.w i).f.f ((D.w i).f.f P.val) ∧
    ∃ j : (D.S (i+1)).stage.X.S ⟶ (D.R i).X.S, IsOpenImmersion j ∧
      ProperRestriction j (D.R i).K (D.S (i+1)).stage.K ∧
      ProperRestriction j (D.R i).B (D.S (i+1)).stage.B ∧
      ProperRestriction j (D.R i).C (D.S (i+1)).stage.C ∧
      j ≫ (D.R i).π ≫ (D.S i).j = (D.S (i+1)).stage.π ≫ (D.S (i+1)).j ∧
      ((D.R i).π ≫ (D.S i).j ≫ f) ⁻¹' {z} ⊆ Set.range j ∧
      (D.w i).f.f P.val = (D.w i).g.f (j Q.val) ∧
      IsoAt (D.w i).g.f ((D.w i).g.f (j Q.val)) ∧
      ∃ u : (D.S (i+1)).B.S ⟶ (D.S i).B.S, IsOpenImmersion u ∧
        j ≫ (D.R i).π = (D.S (i+1)).stage.π ≫ u ∧ Set.range j = (D.R i).π ⁻¹' Set.range u ∧
          u ≫ (D.S i).j = (D.S (i+1)).j

/-- Only pairs of consecutive primes are used in the comparison
diagram. No choice of a common open for the entire sequence is made. -/
structure PrimeTrack (P : ∀ i, Prime (D.S i).stage.X) : Prop where
  unit : ∀ i, (D.S i).stage.B (P i) = 1
  linked : ∀ i, D.tracks z i (P i) (P (i+1))
  projects : ∀ i, D.projection i (P i).val = z
  changes : ∃ᶠ i in atTop, ∃ x ∈ (P i).locus, ¬ IsoAt (D.w i).f.f ((D.w i).f.f x)

abbrev Floor (s : Stage W) := {P : Prime s.X // s.B P = 1}

instance (s : Stage W) : Finite (Floor s) := by
  let g : Floor s → s.B.support := fun P =>
    ⟨P.val,Finsupp.mem_support_iff.mpr (P.property.trans_ne one_ne_zero)⟩
  exact Finite.of_injective g (fun _ _ h =>
    Subtype.ext (congrArg (fun V : s.B.support => V.val) h))

theorem prime_predecessor {s t : Stage W} {v : ℝ} (w : Wall s t v) :
    ∃ e : Prime t.X ↪ Prime s.X,
      ∀ Q, w.f.f (e Q).val = w.g.f Q.val ∧ s.B (e Q) = t.B Q := by
  choose R hR using fun Q : Prime t.X => (w.b.primeOver t.pair.1.2.1.1 Q).exists
  have he (Q : Prime t.X) : w.f.f (w.a.f (R Q).val) = w.g.f Q.val := by
    rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply,hR]
  let e : Prime t.X → Prime s.X := fun Q =>
    ⟨_,Resolution.coheight_one w.f w.cf.2.1 (w.a.f (R Q).val) (by
      rw [he]; exact w.small Q)⟩
  refine ⟨⟨e,?_⟩,fun Q => ⟨he Q,(w.boundary (R Q) (e Q) Q rfl (hR Q)).symm⟩⟩
  intro Q P h
  have h' : R Q = R P :=
    (w.a.primeOver s.pair.1.2.1.1 (e P)).unique
      (show w.a.f (R Q).val = (e P).val from congrArg (fun V : Prime s.X => V.val) h) rfl
  exact Subtype.ext (by rw [← hR Q,← hR P,h'])

theorem predecessor {s t : Stage W} {v : ℝ} (w : Wall s t v) :
    ∃ e : Floor t ↪ Floor s, ∀ Q, w.f.f (e Q).val.val = w.g.f Q.val.val := by
  obtain ⟨e,he⟩ := prime_predecessor w
  exact ⟨⟨fun Q => ⟨e Q.val,(he Q.val).2.trans Q.property⟩,
    fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩, fun Q => (he Q.val).1⟩

theorem preceding [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j) (i : ℕ) :
    ∃ e : Floor (D.S (i+1)).stage ↪ Floor (D.S i).stage,
      ∀ Q, D.tracks z i (e Q).val Q.val := by
  let w := D.w i
  have hi : InRange p (D.S i).stage.X := ⟨hd.1,(D.dimension_le i).trans_lt hd.2⟩
  have ht : InRange p (D.R i).X := ⟨hd.1,((Session4.dimensionOfModification w.g).trans
    (Session4.dimensionOfModification w.f).symm).trans_lt hi.2⟩
  obtain ⟨e,he⟩ := predecessor w
  obtain ⟨u,j,hou,hu,hj,heq,hj',hk,hb,hc⟩ := D.shrink i
  let g : Floor (D.S (i+1)).stage ↪ Floor (D.R i) :=
    ⟨fun Q => ⟨Open.prime j Q.val,(((Open.proper j).mp hb).2 Q.val).symm.trans Q.property⟩,
      fun _ _ h => Subtype.ext ((Open.prime j).injective (congrArg Subtype.val h))⟩
  refine ⟨g.trans e,fun Q => ?_⟩
  have hunit := (g Q).property
  obtain ⟨hl,hr⟩ := Strata.generic_target hp hi ht w (D.pos i) (g Q).val.val
    (unitPrimeStratum _ _ hunit)
  have hsq : j ≫ (D.R i).π ≫ (D.S i).j = (D.S (i+1)).stage.π ≫ (D.S (i+1)).j := by
    rw [← Category.assoc,heq,Category.assoc,hu]
  have hret : ((D.R i).π ≫ (D.S i).j ≫ f) ⁻¹' {z} ⊆ Set.range j := by
    have := (D.S i).openImage
    rw [hj']
    intro x hx
    obtain ⟨a,ha⟩ := keeps (i+1) (show (D.S i).j ((D.R i).π x) ∈ f ⁻¹' {z} from hx)
    refine ⟨a,(D.S i).j.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,hu,ha]
  refine ⟨?_,?_,j,hj,hk,hb,hc,hsq,hret,he (g Q),hr,u,hou,heq,hj',hu⟩
  · change (D.S i).j ((D.S i).stage.π (e (g Q)).val.val) = _
    rw [← w.left,Scheme.Hom.comp_apply,he]
    change (D.S i).j ((w.g.f ≫ w.q) (j Q.val.val)) = _
    rw [w.right]
    change (j ≫ (D.R i).π ≫ (D.S i).j) Q.val.val = _
    exact congrArg (fun a : (D.S (i+1)).stage.X.S ⟶ W.S => a Q.val.val) hsq
  · change IsoAt w.f.f (w.f.f (e (g Q)).val.val)
    rw [he]
    exact hl

theorem marked_prime [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : InRange p (D.S 0).stage.X) (hm : D.Marked z) :
    ∃ P, D.PrimeTrack z P := by
  choose e he using D.preceding z hp hd hm.keeps
  let B (i : ℕ) (Q : Floor (D.S i).stage) :=
    D.projection i Q.val.val = z ∧
      ∃ x ∈ Q.val.locus, ¬ IsoAt (D.w i).f.f ((D.w i).f.f x)
  have hb : ∃ᶠ i in atTop, ∃ Q, B i Q := by
    refine (Eventually.of_forall fun i => ?_).frequently
    obtain ⟨x,hz,hx⟩ := hm.active i
    obtain ⟨H,hH,hunit⟩ := hm.divisor i
    have hxH : x ∈ support H := by rw [hH]; exact hz
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hxH
    refine ⟨⟨P,hunit P hP⟩,?_,x,hxP,hx⟩
    have hpH : P.val ∈ support H := Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure rfl⟩
    rw [hH] at hpH
    exact hpH
  obtain ⟨Q,hQ,hfreq⟩ := Strata.compatible e B hb
  have hlink (i) := show D.tracks z i (Q i).val (Q (i+1)).val by
    simpa only [hQ] using he i (Q (i+1))
  have hsame (i) : D.projection i (Q i).val.val = D.projection 0 (Q 0).val.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (congrArg f (hlink i).1.symm).trans ih
  refine ⟨fun i => (Q i).val,fun i => (Q i).property,hlink,fun i => ?_,hfreq.mono fun _ h => h.2⟩
  obtain ⟨j,hj,-⟩ := hfreq.exists
  exact (hsame i).trans ((hsame j).symm.trans hj)

open Scheme.IdealSheafData in
/-- The morphism of a projective cut over the restricted base remains
projective over the original base. Its image lies in the unchanged fibre. -/
theorem projective_at_point (hm : D.Marked z) (i : ℕ) (π : X.S ⟶ (D.S i).B.S)
    (hp : ProjectiveOver π) (he : f ((D.S i).j (π (genericPoint X.S))) = z) :
    ProjectiveOver (π ≫ (D.S i).j) := by
  let b := (D.S i).j
  have hb : IsOpenImmersion b := (D.S i).openImage
  let u := π ≫ b
  obtain ⟨Z,j,hj,hc,hr⟩ := NV.pointClosure (u (genericPoint X.S))
  have hsub : Set.range j ⊆ Set.range b := by
    rw [hr]
    exact (closure_minimal (Set.singleton_subset_iff.mpr
      (show u (genericPoint X.S) ∈ f ⁻¹' {z} from he))
        (hm.closed.preimage f.continuous)).trans (hm.keeps i)
  let v := IsOpenImmersion.lift b j hsub
  have hv : v ≫ b = j := IsOpenImmersion.lift_fac b j hsub
  have : IsSeparated (v ≫ b) := by rw [hv]; infer_instance
  have : IsSeparated v := IsSeparated.of_comp v b
  have hker : j.ker ≤ u.ker := by
    rw [← map_bot u,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    refine Set.Subset.trans ?_ j.range_subset_ker_support
    rw [hr]
    rintro _ ⟨x,rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map u.continuous)
  let g := IsClosedImmersion.lift j u hker
  have hg : g ≫ j = u := IsClosedImmersion.lift_fac j u hker
  have hv' : g ≫ v = π := (cancel_mono b).mp (by rw [Category.assoc,hv,hg] <;> rfl)
  have hproj : IsProjectiveMorphism g := IsProjectiveMorphism.of_comp g v
    (by rw [hv']; exact hp.1)
  refine ⟨?_,by rw [Category.assoc,(D.S i).overK,hp.2]⟩
  change IsProjectiveMorphism u
  rw [← hg]
  exact IsProjectiveMorphism.comp hproj hj.1

variable {D z} {P : ∀ i, Prime (D.S i).stage.X}

theorem PrimeTrack.vertical (h : D.PrimeTrack z P) (hm : D.Marked z) (i : ℕ) :
    (P i).locus ⊆ D.projection i ⁻¹' {z} :=
  closure_minimal (Set.singleton_subset_iff.mpr (h.projects i))
    (hm.closed.preimage (D.projection i).continuous)

theorem PrimeTrack.normalized_projective (h : D.PrimeTrack z P) (hm : D.Marked z)
    (i : ℕ) (N : PrimeNormalization (P i)) :
    ProjectiveOver (N.ν ≫ (D.S i).stage.π ≫ (D.S i).j) := by
  have := N.closed
  have hp : ProjectiveOver (N.ν ≫ (D.S i).stage.π) := by
    refine ⟨?_,?_⟩
    · rw [PrimeNormalization.ν,Category.assoc]
      exact IsProjectiveMorphism.comp N.n.projective.1
        (IsHProjective.comp_isClosedImmersion N.i (D.S i).stage.proj.1)
    · rw [Category.assoc,(D.S i).stage.proj.2,PrimeNormalization.ν,
        Category.assoc,N.overK,N.n.projective.2]
  rw [← Category.assoc]
  apply D.projective_at_point z hm i _ hp
  exact h.vertical hm i (show N.ν (genericPoint N.T.S) ∈ (P i).locus by
    rw [← N.image]
    exact ⟨_,rfl⟩)

/-- The prime normalized at the next stage already normalizes the
outgoing prime before shrinking. This is where retaining the *whole*
fibre is used, beyond corresponding generic points. -/
theorem PrimeTrack.outgoing (h : D.PrimeTrack z P) (hm : D.Marked z)
    (i : ℕ) (N : PrimeNormalization (P (i+1))) :
    ∃ (j : (D.S (i+1)).stage.X.S ⟶ (D.R i).X.S) (Q : Prime (D.R i).X),
      IsOpenImmersion j ∧ j ≫ (D.R i).X.toSpec = (D.S (i+1)).stage.X.toSpec ∧
      (D.R i).B Q = 1 ∧ j (P (i+1)).val = Q.val ∧
      (D.w i).f.f (P i).val = (D.w i).g.f Q.val ∧
      IsClosedImmersion (N.i ≫ j) ∧ Set.range (N.i ≫ j) = Q.locus ∧
      (N.ν ≫ j) ≫ (D.R i).π ≫ (D.S i).j =
        N.ν ≫ (D.S (i+1)).stage.π ≫ (D.S (i+1)).j := by
  obtain ⟨_,_,j,hj,_,hb,_,hsq,hret,he,_⟩ := h.linked i
  let Q := Open.prime j (P (i+1))
  have hQ : (D.R i).B Q = 1 :=
    (((Open.proper j).mp hb).2 _).symm.trans (h.unit (i+1))
  have hh : Q.locus ⊆ Set.range j := by
    apply Set.Subset.trans _ hret
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (hm.closed.preimage ((D.R i).π ≫ (D.S i).j ≫ f).continuous)
    change (j ≫ (D.R i).π ≫ (D.S i).j ≫ f) (P (i+1)).val = z
    rw [← Category.assoc (D.R i).π,← Category.assoc,hsq,Category.assoc]
    exact h.projects (i+1)
  have him : Set.range (N.i ≫ j) = Q.locus := by
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,N.image]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hx).map j.continuous)
    · intro y hy
      obtain ⟨x,rfl⟩ := hh hy
      exact ⟨x,specializes_iff_mem_closure.mp (j.isOpenEmbedding.isInducing.specializes_iff.mp
        (specializes_iff_mem_closure.mpr hy)),rfl⟩
  have := N.closed
  have hi : IsClosedImmersion (N.i ≫ j) :=
    .of_isPreimmersion _ (by rw [him]; exact isClosed_closure)
  refine ⟨j,Q,hj,?_,hQ,rfl,he,hi,him,by rw [Category.assoc,hsq]⟩
  rw [← (D.R i).proj.2,← (D.S i).overK,← Category.assoc (D.R i).π,
    ← Category.assoc,hsq,Category.assoc,(D.S (i+1)).overK,(D.S (i+1)).stage.proj.2]

end BCHM.Graphs.OpenSteps
end
