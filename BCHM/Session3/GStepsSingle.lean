module

public import BCHM.Session3.GStepsUnique
public import BCHM.Session3.GStepsMarkedFibre
import BCHM.Session4.DirSNC

/-!
# Boundary replacements on the retained fibre

The sequence of birational maps, the selected divisor, the selected
point, the scaling divisor and the wall parameters are unchanged. The
new program has precisely one unit prime and is plt on every model.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.OpenSteps
open Session3
variable {k : Type u} [Field k] [IsAlgClosed k] {W U : Variety k}
    {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S} {P : ∀ i, Prime (D.S i).stage.X}

structure SingleStep (D : OpenSteps f) (P : ∀ i, Prime (D.S i).stage.X)
    (i : ℕ) (A : Directed.OpenReplacement (D.S i).stage (P i))
    (B : Directed.OpenReplacement (D.S (i+1)).stage (P (i+1))) where
  j : (D.S (i+1)).stage.X.S ⟶ (D.R i).X.S
  isOpen : IsOpenImmersion j
  out : Directed.OpenReplacement (D.R i) (@Open.prime _ _ _ _ j isOpen (P (i+1)))
  boundary : SameTransform (D.w i).a (D.w i).b A.B out.B
  openBoundary : ProperRestriction j out.B B.B
  openCanonical : ProperRestriction j (D.R i).K (D.S (i+1)).stage.K
  openScale : ProperRestriction j (D.R i).C (D.S (i+1)).stage.C
  square : j ≫ (D.R i).π ≫ (D.S i).j = (D.S (i+1)).stage.π ≫ (D.S (i+1)).j
  common : (D.w i).f.f (P i).val = (D.w i).g.f (j (P (i+1)).val)
  whole : (D.R i).π ⁻¹' ((D.S i).j ⁻¹' (f ⁻¹' {z})) ⊆ Set.range j
  u : (D.S (i+1)).B.S ⟶ (D.S i).B.S
  baseOpen : IsOpenImmersion u
  square' : j ≫ (D.R i).π = (D.S (i+1)).stage.π ≫ u
  image : Set.range j = (D.R i).π ⁻¹' Set.range u
  base : u ≫ (D.S i).j = (D.S (i+1)).j

abbrev SingleStep.wall {i : ℕ} {A : Directed.OpenReplacement (D.S i).stage (P i)}
    {B : Directed.OpenReplacement (D.S (i+1)).stage (P (i+1))}
    (h : SingleStep (z := z) D P i A B) :
    Wall (Directed.altered (D.S i).stage A.B A.pair)
      (Directed.altered (D.R i) h.out.B h.out.pair) (D.r i) :=
  Directed.alteredWall (D.w i) A.pair h.out.pair A.rel h.out.rel h.boundary

theorem PrimeTrack.replaceStep (h : D.PrimeTrack z P) (i : ℕ)
    (A : Directed.OpenReplacement (D.S i).stage (P i)) :
    ∃ B, Nonempty (SingleStep (z := z) D P i A B) := by
  let w := D.w i
  obtain ⟨_,hi,j,hj,hk,hb,hc,hsq,hwhole,hcom,_,u,hu,he,hi',hu'⟩ := h.linked i
  let Q := Open.prime j (P (i+1))
  have hQ : (D.R i).B Q = 1 :=
    (((Open.proper j).mp hb).2 _).symm.trans (h.unit (i+1))
  have hpred : Directed.preceding w Q = P i := by
    apply Subtype.ext
    symm
    apply Directed.iso_injective w.f hi
    change w.f.f (w.a.f (Directed.overPrime w Q).val) = _
    rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply,Directed.overPrime_eq]
    exact hcom.symm
  obtain ⟨C,hC⟩ := Directed.next_on_open w (D.pos i) hQ hpred A
  have he' : j ≫ (D.R i).X.toSpec = (D.S (i+1)).stage.X.toSpec := by
    rw [← (D.R i).proj.2,← (D.S i).overK,← Category.assoc (D.R i).π,
      ← Category.assoc,hsq,Category.assoc,(D.S (i+1)).overK,(D.S (i+1)).stage.proj.2]
  obtain ⟨B,hB⟩ := Single.restrict j u he' he hk hb (P (i+1)) (h.unit _) C
  refine ⟨B,⟨⟨j,hj,C,hC,?_,hk,hc,hsq,hcom,hwhole,u,hu,he,hi',hu'⟩⟩⟩
  exact (Open.proper j).mpr ⟨realCartierOfFactorial (D.R i).fac _,fun R => by rw [hB,Open.coeff]⟩

theorem PrimeTrack.replace {p : ℕ} [CharP k p] (h : D.PrimeTrack z P)
    (hp : p.Prime) (ha : AmpleFraction (D.S 0).stage.π (D.S 0).stage.B) :
    ∃ A : (i : ℕ) → Directed.OpenReplacement (D.S i).stage (P i),
      (1/2 : ℝ) • Fraction (D.S 0).stage.B ≤ Fraction (A 0).B ∧
      AmpleFraction (D.S 0).stage.π (A 0).B ∧
      ∀ i, Nonempty (SingleStep (z := z) D P i (A i) (A (i+1))) := by
  obtain ⟨A₀,hb,ha⟩ := Single.start hp ha (h.unit 0)
  let A (i : ℕ) := Nat.rec (motive := fun i => Directed.OpenReplacement (D.S i).stage (P i))
    A₀ (fun i B => (h.replaceStep i B).choose) i
  exact ⟨A,hb,ha,fun i => (h.replaceStep i (A i)).choose_spec⟩

end BCHM.Graphs.OpenSteps
end
