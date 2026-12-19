module

public import BCHM.Session3.GStepsRestartAt
public import BCHM.Session3.GStepsActiveFibre
import BCHM.Session4.DirIso
import BCHM.Session4.DirShiftBase
import BCHM.Session5.DesModels
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# A fixed base as a retained fibre

Regard the whole program as lying above the single point of the
ground field. The construction of the open steps and the passage
to the opposite side follow DirSpread and DirShift. Here the only
program input is the induction hypothesis in strictly smaller dimension.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
open Directed
variable {k : Type u} [Field k] {W U X Y : Variety k}

namespace FixedBase

private def pointBase (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private instance : Subsingleton (pointBase k).S := inferInstanceAs (Subsingleton (PrimeSpectrum k))

private theorem self_proper (s : Stage W) (D : Divisor s.X) :
    ProperRestriction (𝟙 s.X.S) D D := by
  have hd := realCartierOfFactorial s.fac D
  have hx := s.pair.1.2.1.1
  obtain ⟨G, hg, _, hp⟩ := pullbackExists hx hx (Modification.identity s.X) D hd
  have he : G = D := Finsupp.ext fun F => hp F F rfl
  subst G
  exact NV.pullProper (Modification.identity s.X) hx hx hd hg

private def fullSpread (s : Stage W) : Graphs.Spread W :=
  ⟨W,𝟙 _,inferInstance,Category.id_comp _,s⟩

private def fullSteps (r : Run W) :
    Graphs.OpenSteps (show W.S ⟶ (pointBase k).S from W.toSpec) where
  S i := fullSpread (r.s i)
  r := r.u
  pos := r.pos
  mono := r.mono
  openBase _ := ⟨⊤, Set.ext fun x => ⟨fun _ => trivial, fun _ => ⟨x,rfl⟩⟩⟩
  R i := r.s (i+1)
  w := r.w
  shrink i := by
    let s := r.s (i+1)
    refine ⟨𝟙 W.S, 𝟙 s.X.S, inferInstanceAs (IsOpenImmersion (𝟙 W.S)), Category.id_comp _,
      inferInstanceAs (IsOpenImmersion (𝟙 s.X.S)), ?_, ?_,
      self_proper s s.K, self_proper s s.B, self_proper s s.C⟩
    · exact (Category.id_comp s.π).trans (Category.comp_id _).symm
    · exact Set.ext fun x => ⟨fun _ => ⟨_,rfl⟩, fun _ => ⟨x,rfl⟩⟩

private theorem misses_iso_fibres {π : X.S ⟶ Y.S} (C : Curve X) (hv : C.Vertical π)
    (x : C.T.S) : ¬ IsoAt π (π (C.f x)) := by
  rintro ⟨V, hx, hΓ⟩
  obtain ⟨y, z, hyz⟩ := C.nonconstant
  have hmem (t : C.T.S) : C.f t ∈ π ⁻¹ᵁ V := by
    change π (C.f t) ∈ V
    rwa [hv t x]
  let a : π ⁻¹ᵁ V := ⟨C.f y, hmem y⟩
  let b : π ⁻¹ᵁ V := ⟨C.f z, hmem z⟩
  have hab : (π ∣_ V) a = (π ∣_ V) b := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe π V a).trans ((hv y z).trans
      (morphismRestrict_base_coe π V b).symm)
  exact hyz (congrArg Subtype.val ((π ∣_ V).homeomorph.injective hab))

private theorem on_other_side {s t : Stage W} {v : ℝ} (w : Wall s t v) (Q : Prime t.X)
    (h : ∀ x ∈ (preceding w Q).locus, IsoAt w.f.f (w.f.f x)) :
    ∀ y ∈ Q.locus, IsoAt w.g.f (w.g.f y) := by
  have := isProper_of_isProjectiveMorphism _ w.b.projective.1
  have he : w.b.f '' (overPrime w Q).locus = Q.locus := by
    rw [Prime.locus,Prime.locus,← w.b.f.isClosedMap.closure_image_eq_of_continuous
      w.b.f.continuous,Set.image_singleton,overPrime_eq]
  rw [← he]
  rintro _ ⟨z,hz,rfl⟩
  apply iso_other w
  rw [← Scheme.Hom.comp_apply,← w.comm,Scheme.Hom.comp_apply]
  exact h _ ((specializes_iff_mem_closure.mpr hz).map w.a.f.continuous).mem_closure

private theorem keeps (r : Run W) (i : ℕ) :
    (show W.S ⟶ (pointBase k).S from W.toSpec) ⁻¹' {genericPoint (pointBase k).S} ⊆
      Set.range ((fullSteps r).S i).j := fun x _ => ⟨x,rfl⟩

private theorem avoids (r : Run W) (i : ℕ)
    (h : ¬ (fullSteps r).activeAt (genericPoint (pointBase k).S) i) :
    (r.w i).Avoids := by
  have hiso (x : (r.s i).X.S) (hx : x ∈ FloorLocus (r.s i).B) :
      IsoAt (r.w i).f.f ((r.w i).f.f x) := by
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
    exact by_contra fun hi =>
      h ⟨x,Subsingleton.elim (α := (pointBase k).S) _ _,hi,P,hP,hx⟩
  refine ⟨hiso,?_⟩
  intro y hy
  obtain ⟨Q,hQ,hy⟩ := Set.mem_iUnion₂.mp hy
  exact on_other_side (r.w i) Q (fun x hx => hiso x (Set.mem_iUnion₂.mpr
    ⟨_,(preceding_coeff (r.w i) Q).symm.trans hQ,hx⟩)) y hy

end FixedBase

open FixedBase
variable [IsAlgClosed k] {p n : ℕ} [CharP k p]

theorem Discard.fibre_termination_of_through (hp : p.Prime) (ih : Through.{u} p (n-1))
    (f : W.S ⟶ U.S) (z : U.S) : Discard.FibreTermination f z p n := by
  intro D h _ hr dim hc hδ ha hf
  exact D.terminates_at hp ih z h.1 h.2 hr dim hc hδ ha hf

theorem directed_of_through (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : InRange p (r.s 0).X)
    (dim : topologicalKrullDim (r.s 0).X.S = n) (hc : r.Controlled)
    (v : ℝ) (hv : r.u 0 ≤ v) (h : Restart (r.s 0) v) :
    ∀ᶠ i in atTop, (r.w i).Avoids := by
  exact ((fullSteps r).avoids_at_restart hp ih _ (keeps r) hr dim hc.1 hc.2 v hv h).mono
    (avoids r)

theorem fractional_of_through (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : InRange p (r.s 0).X)
    (dim : topologicalKrullDim (r.s 0).X.S = n) (hc : r.Controlled)
    (ha : AmpleCartier (r.s 0).π (r.s 0).C)
    (hf : AmpleFraction (r.s 0).π (r.s 0).B) :
    ∀ᶠ i in atTop, (r.w i).Avoids := by
  exact ((fullSteps r).avoids_at hp ih _ (keeps r) hr dim hc.1 hc.2 ha hf).mono
    (avoids r)

/-- A vertical curve on a floor-negative wall meets the changing locus
and must lie on the negative prime. -/
theorem not_negative_of_avoids {s t : Stage W} {v : ℝ}
    (w : Wall s t v) (h : w.Avoids) : ¬ w.FloorNegative := by
  rintro ⟨P,hP,ha⟩
  obtain ⟨H,hH,hne,_⟩ := w.rank
  apply hne
  rw [NumEq,sub_zero]
  refine ⟨hH,fun C hv => ?_⟩
  let y := genericPoint C.T.S
  have hh := misses_iso_fibres C hv y
  have hy : C.f y ∈ P.locus := by
    by_contra hy
    exact hh (isoOutsideNegativePrime w.cf s.pair.1.2.1.1 P ha _ hy)
  exact (hh (h.1 _ (Set.mem_iUnion₂.mpr ⟨P,hP,hy⟩))).elim

theorem no_fractional_of_through (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : InRange p (r.s 0).X)
    (dim : topologicalKrullDim (r.s 0).X.S = n) (hc : r.Controlled)
    (ha : AmpleCartier (r.s 0).π (r.s 0).C)
    (hf : AmpleFraction (r.s 0).π (r.s 0).B) :
    ¬ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨i,hi⟩ := (fractional_of_through hp ih r hr dim hc ha hf).exists
  exact fun h => not_negative_of_avoids _ hi (h i)

theorem no_restart_of_through (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : InRange p (r.s 0).X)
    (dim : topologicalKrullDim (r.s 0).X.S = n) (hc : r.Controlled)
    (v : ℝ) (hv : r.u 0 ≤ v) (h : Restart (r.s 0) v) :
    ¬ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨i,hi⟩ := (directed_of_through hp ih r hr dim hc v hv h).exists
  exact fun hn => not_negative_of_avoids _ hi (hn i)

end BCHM.Graphs
end
