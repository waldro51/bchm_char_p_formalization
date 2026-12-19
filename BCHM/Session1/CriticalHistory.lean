module

public import BCHM.Session1.CriticalWalls
public import BCHM.Graphs
public import BCHM.Session1.ThroughChar
public import BCHM.Session3.GStepsHistoryRestart

import all BCHM.Session3.GMainOpenWall
import all BCHM.Session3.GStepsHistoryMargin
import all BCHM.Session3.GStepsHistoryRestart
import BCHM.Session3.GStepsLength
import BCHM.Session3.GStepsNormalization
import BCHM.Session3.GStepsSeparate
import BCHM.Session3.GStepsNext
import BCHM.Session3.GStepsUpper
import BCHM.Session3.GStepsSaturation
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import BCHM.Session3.GStepsSigns
import BCHM.Session3.GStepsProjection
import BCHM.Session3.GStepsBalanced
import BCHM.Session3.GStepsLCPrime
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic
import BCHM.Session3.FactorialBase
import BCHM.Session3.ExtraBase
import BCHM.Session3.SpreadRank
import BCHM.Session3.StratumWall
import Mathlib.Order.Filter.AtTopBot.Basic
import BCHM.Session3.GMainWall
import BCHM.Session4.ExFloorWall
import BCHM.Session3.ZeroCase
import Mathlib.Tactic.Module

/-! Following floor walls over shrinking bases. The rank and the ample
part are measured on the unshrunk model. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3
variable {k : Type u} [Field k] {U W : Variety k}
    {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ}

/-- Transport of the wall data changes only the dimension index.
The other numerical parameter is a strict upper bound here. -/
theorem GraphWallInput.move_dim {δ δ' : WithBot ℕ∞} (h : GraphWallInput k p δ)
    (e : δ' = δ) : GraphWallInput k p δ' :=
  e.symm ▸ h

theorem ZeroFloorInput.move_dim {δ δ' : WithBot ℕ∞} (h : ZeroFloorInput k p δ)
    (e : δ' = δ) : ZeroFloorInput k p δ' :=
  e.symm ▸ h

namespace Discard
variable [IsAlgClosed k]
theorem Initial.restrict_cap {x y : Model f z p n} (h : Initial x) (hi : Inc x y) :
    Initial y := by
  obtain ⟨u,i,hu,he,hi,hiπ,hri,_,hb,hc⟩ := hi.1
  obtain ⟨hpos,⟨δ,hδ,hres⟩,ha,⟨A,hA,hample,hfrac⟩,hfloor⟩ := h
  have hB := ((Open.proper i).mp hb).2
  have hC := ((Open.proper i).mp hc).2
  have hfr (P) : Fraction y.S.stage.B P = Fraction x.S.stage.B (Open.prime i P) := by
    simp only [Fraction,Finsupp.filter_apply,hB]
  refine ⟨fun P => by rw [Finsupp.zero_apply,hC];exact hpos _,⟨δ,hδ,fun P => ?_⟩,?_,
    ⟨Open.divisor i A,fun P => hA (Open.prime i P),Open.ample i u hiπ hri hample,
      fun P => ?_⟩,fun P hP => ?_⟩
  · rw [Finsupp.smul_apply,hC,hfr]
    exact hres _
  · have heq : y.S.stage.C = Open.divisor i x.S.stage.C := Finsupp.ext hC
    rw [heq]
    exact Open.ampleCartier i u hiπ hri ha
  · rw [hfr]
    exact hfrac _
  · rw [hB]
    apply hfloor
    change f ((i ≫ x.S.stage.π ≫ x.S.j) P.val) = z
    rwa [← Category.assoc,hiπ,Category.assoc,he]

end Discard
end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]
include alg ch in
theorem graphUpper_through_char (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) X) (n : ℕ)
    (hn : topologicalKrullDim X.S = n) (hx : QFactorial X)
    (a : Modification X Y) (b : Modification Y W) (K B H : Divisor X)
    (h : Dlt K B) (hy : IsNormal Y.S) (hnef : Nef a.f (K+B)) (hc : Cartier H)
    (A : Divisor Y) (ha : AmpleCartier b.f A) (hA : RestrictsCartier a.f A H)
    (hr : ∀ α, Extremal (a.f ≫ b.f) α → α (K+B) < 0 → SeesFloor B α) :
    Nef (a.f ≫ b.f) (K+B + (2*((n:ℝ)-1)) • H) := by
  let c := 2 * ((n : ℝ) - 1)
  have hX := h.1.2.1.1
  have hD := h.1.2.1.2.2
  have hH := Session1.realCartier hc
  have hp' : ProjectiveOver (a.f ≫ b.f) := ⟨IsProjectiveMorphism.comp a.projective.1
    b.projective.1, by rw [Category.assoc, b.projective.2, a.projective.2]⟩
  have hdeg := graphDegree a b hX hy ha hA
  have htot := Session1.realAdd hD (Session1.realSmul hH c)
  refine (nefCurveCriterion (a.f ≫ b.f) hp' hX _ htot).mpr fun C hv => ?_
  by_contra! hneg
  have hcn : 0 ≤ c := by
    have hn' : 0 < (n : ℕ) := by
      by_contra! hn0
      have := dim_positive_of_curve C
      simp [hn, Nat.eq_zero_of_le_zero hn0] at this
    exact mul_nonneg zero_le_two (sub_nonneg.mpr (by exact_mod_cast hn'))
  obtain ⟨α, he, hneg'⟩ := negative_extremal hp' hX htot C hv hneg
  have hpos : 0 ≤ α H := by
    refine Session1.cone_nonneg hH (π := a.f ≫ b.f) ?_ he.1
    intro B hb
    rcases hdeg B hb with ⟨_, hzero⟩ | hpos
    · exact hzero.ge
    · exact zero_le_one.trans hpos
  rw [Session1.cone_linear hX hD hH c he.1] at hneg'
  have hα : α (K+B) < 0 := by linarith [mul_nonneg hcn hpos]
  obtain ⟨E, hvE, _, ⟨t, ht, ht'⟩, hlo, hup⟩ :=
    criticalLengthOn hp (ThroughChar.ofCap (by exact Fact.out) hd) n hn hx _ hp' K B h α he (hr α he hα) hα
  have heD : degree E (K+B) = t * α (K+B) := by
    simpa [Curve.cls, hD] using congrFun ht' (K+B)
  have heH : degree E H = t * α H := by
    simpa [Curve.cls, hH] using congrFun ht' H
  have ht0 : 0 < t := lt_of_le_of_ne ht fun hz => by
    simp [heD, ← hz] at hlo
  have hepos : 1 ≤ degree E H := by
    rcases hdeg E hvE with ⟨hEa, _⟩ | hpos'
    · have hge := (nefCurveCriterion a.f a.projective hX _ hD).mp hnef E hEa
      linarith
    · exact hpos'
  change -degree E (K+B) ≤ c at hup
  have hlow := mul_le_mul_of_nonneg_left hepos hcn
  rw [heD] at hup
  rw [heH] at hlow
  have hcontr := mul_neg_of_pos_of_neg ht0 hneg'
  linarith
end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]
include alg ch in
theorem finiteFailures_through_char (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) X)
    (a : Modification X W) (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U) (hdom : DenseRange f)
    (n b : ℕ) (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) :
    (GenericFailures a K (S.divisor+B) f).Finite ∧
      ∀ x ∈ GenericFailures a K (S.divisor+B) f,
        ∀ y ∈ closure ({x} : Set W.S), f y = genericPoint U.S → y = x := by
  let Z := {w : W.S | FailsAt a K (S.divisor+B) w}
  have hclosed (x : W.S) (hx : x ∈ Z) (hx' : f x = genericPoint U.S)
      (y : W.S) (hxy : x ⤳ y) (hy : f y = genericPoint U.S) : y = x := by
    by_contra hne
    obtain ⟨O,ho,hyO,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f y))
    obtain ⟨V,hv,hyV,hsV⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ f ⁻¹ᵁ O from hyO)
    let t : V.toScheme := ⟨x,hxy.mem_open V.isOpen hyV⟩
    let u : V.toScheme := ⟨y,hyV⟩
    let W' := Session3.Open.openPart W V ⟨x,t.property⟩
    have hv' : IsAffine W'.S := hv
    have ht : t ⤳ u := (subtype_specializes_iff t u).mpr hxy
    obtain ⟨T,g,hg,hg',hr,htdim⟩ := Session3.ExtraBase.extra (W := W') hs O ho hv'
      (V.ι ≫ f) (by rw [Category.assoc,hf]) (by rintro _ ⟨z,rfl⟩; exact hsV z.property)
      t u ht (fun he => hne (congrArg Subtype.val he)) hy
    obtain ⟨hpre,c,L,G,P,hc,hfail⟩ := Session3.Open.restrict_failure a K S B h V t hx
    let X' := Session3.Open.openPart X _ hpre
    have hdX : topologicalKrullDim X'.S = n := (Session3.ExtraBase.dimension X _ hpre).trans hn
    have hdT : (b : WithBot ℕ∞) < topologicalKrullDim T.S := by
      rw [htdim,hb]
      exact_mod_cast (Nat.lt_succ_self b)
    have hdom' : DenseRange g := by
      intro z
      exact closure_mono (show {genericPoint T.S} ⊆ Set.range g from Set.singleton_subset_iff.mpr ⟨t,hg'⟩)
        (specializes_iff_mem_closure.mp (genericPoint_specializes z))
    obtain ⟨A,⟨z,hz⟩,ha⟩ := hi X' W' T c P L G hdX hdT hr hc g hg hdom'
    apply hfail _ _ ha
    change g t ∈ A
    rw [hg']
    exact (genericPoint_specializes z).mem_open A.isOpen hz
  exact ⟨Session3.ExtraBase.finite f Z (failureClosed a K _) hclosed,
    fun x hx y hxy hy => hclosed x hx.2 hx.1 y (specializes_iff_mem_closure.mpr hxy) hy⟩
end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session1 Session3
variable {k : Type u} [Field k] {X Y W V : Variety k}
variable [alg : IsAlgClosed k]
include alg
variable {p : ℕ} [ch : CharP k p]
include ch
theorem Margin.generator_through_char {s : Stage W} {A H : Divisor s.X} (h : Margin s A H)
    (hp : p.Prime) [Fact (5 < p)] (n : ℕ)
    (ρ : Y.S ⟶ V.S) (hρ : ProjectiveOver ρ) (hd : InRange (p+1) Y)
    (hn : topologicalKrullDim Y.S = n) (hy : IsNormal Y.S) (hf : QFactorial Y)
    (i : Y.S ⟶ s.X.S) [IsOpenImmersion i] (hi : i ≫ s.X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) (he : i ≫ s.π = ρ ≫ j)
    (α : CurveClass Y) (hα : Extremal ρ α) (hfloor : SeesFloor (Open.divisor i s.B) α)
    (hneg : α (Open.divisor i s.D) < 0) (ha : 0 < α (Open.divisor i H)) :
    ∃ C : Curve Y, C.Vertical ρ ∧
      (extend i hi C).cls ∈ classes s H n (Set.range j) ∧
      ∃ u : ℝ, 0 < u ∧ C.cls = u • α := by
  have hx := s.pair.1.2.1.1
  have rc := realCartierOfFactorial hf
  obtain ⟨h₀,hle,hret⟩ := h.lower
  let K := Open.divisor i s.K
  let B := Open.divisor i (A-H)
  have hb : Dlt K B := Open.dlt i hi hy s.fac hf h.pair h₀ hle
  have hfl : SeesFloor B α := by
    obtain ⟨P,hP,hp⟩ := hfloor
    exact ⟨P,hret (Open.prime i P) hP,hp⟩
  have heq : α (Open.divisor i (s.K+A)) = α (Open.divisor i s.D) := by
    refine Session1.cone_eq (rc _) (rc _) ?_ hα.1
    intro C hv
    rw [degree_open hx hy i hi C _ (realCartierOfFactorial s.fac _),
      degree_open hx hy i hi C _ (realCartierOfFactorial s.fac _)]
    exact h.degree_eq _ (vertical i hi j he hv)
  have he' : Open.divisor i (s.K+A) = K+B+(1:ℝ) • Open.divisor i H := by
    ext P
    simp only [K,B,one_smul,Open.coeff,Finsupp.add_apply,Finsupp.sub_apply]
    abel
  rw [he',Session1.cone_linear hy (rc _) (rc _) _ hα.1,one_mul] at heq
  obtain ⟨C,hC,_,⟨u,hu,hce⟩,hpos,hbound⟩ :=
    criticalLengthOn hp (ThroughChar.ofCap (by exact Fact.out) hd) n hn hf ρ hρ K B hb α hα hfl (by linarith)
  have deg (D : Divisor Y) : degree C D = u * α D := by
    simpa [Curve.cls,rc D] using congrFun hce D
  have hpos' : 0 < u := lt_of_le_of_ne hu (by
    intro e
    rw [deg,← e,zero_mul,neg_zero] at hpos
    exact (lt_irrefl _ hpos))
  refine ⟨C,hC,⟨extend i hi C,vertical i hi j he hC,rfl,?_,?_⟩,u,hpos',hce⟩
  · rw [← degree_open hx hy i hi C H (realCartierOfFactorial s.fac _),deg]
    rw [deg] at hbound
    have hn' := mul_lt_mul_of_pos_left (heq.trans_lt hneg) hpos'
    rw [mul_add,mul_zero] at hn'
    linarith only [hbound,hn']
  · intro x
    exact ⟨ρ (C.f x),congrArg (fun a : Y.S ⟶ W.S => a (C.f x)) he.symm⟩

theorem Margin.decrease_through_char {s : Stage W} {A H : Divisor s.X} (h : Margin s A H)
    (hp : p.Prime) [Fact (5 < p)] (n : ℕ)
    (ρ : Y.S ⟶ V.S) (hρ : ProjectiveOver ρ) (hd : InRange (p+1) Y)
    (hn : topologicalKrullDim Y.S = n) (hy : IsNormal Y.S) (hf : QFactorial Y)
    (i : Y.S ⟶ s.X.S) [IsOpenImmersion i] (hi : i ≫ s.X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) [IsOpenImmersion j] (he : i ≫ s.π = ρ ≫ j)
    (hr : Set.range i = s.π ⁻¹' Set.range j)
    (Z : Variety k) (g : Modification Y Z) (q : Z.S ⟶ V.S) (hq : ProjectiveOver q)
    (hgz : g.f ≫ q = ρ) (hz : IsNormal Z.S)
    (α : CurveClass Y) (hα : Extremal g.f α) (hfloor : SeesFloor (Open.divisor i s.B) α)
    (hneg : α (Open.divisor i s.D) < 0)
    {U : Set W.S} (hu : U ⊆ Set.range j)
    (hremove : ∀ E : Curve Y, E.Vertical g.f → ¬∀ x, j (ρ (E.f x)) ∈ U) :
    (classes s H n U).ncard < (classes s H n (Set.range j)).ncard := by
  apply Set.ncard_lt_ncard _ (finite_classes s h.ample n _)
  refine ⟨classes_mono _ _ _ hu,?_⟩
  intro hle
  have hcone : α ∈ Cone ρ := by
    rw [← hgz]
    suffices h : Cone g.f ⊆ Cone (g.f ≫ q) from h hα.1
    apply closure_mono
    rintro β ⟨m,T,r,hv,hβ⟩
    exact ⟨m,T,r,fun l => ⟨fun x y => congrArg q ((hv l).1 x y),(hv l).2⟩,hβ⟩
  have ha := Session1.ample_positive ρ hρ hy (Open.ample i j he hr h.ample) α hcone hα.2.1
  have hcomm : i ≫ s.π = g.f ≫ q ≫ j := by rw [← Category.assoc,hgz,he]
  obtain ⟨C,hg,hC',_⟩ := h.generator_through_char hp n g.f g.projective hd hn hy hf i hi (q ≫ j)
    hcomm α hα hfloor hneg ha
  have his : Set.range (q ≫ j) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    exact ⟨q z,rfl⟩
  have hC := classes_mono s H n his hC'
  obtain ⟨F,hF,hG,_,hU⟩ := hle hC
  obtain ⟨E,hE,rfl⟩ := lift_curve i hi j he hr F hF (fun x => hu (hU x))
  have hE' := equal_open_classes s.pair.1.2.1.1 hy s.fac hf i hi hG
  apply hremove E (vertical_of_equal g q hq hgz hy hz hg hE hE')
  intro x
  have eq : j (ρ (E.f x)) = s.π ((extend i hi E).f x) :=
    congrArg (fun a : Y.S ⟶ W.S => a (E.f x)) he.symm
  rw [eq]
  exact hU x

end BCHM.Graphs.Discard
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
open Session1 Session3
variable {k : Type u} [Field k] {W U V X Y Z : Variety k}
namespace Discard
theorem less_through_char [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) [Fact (5 < p)]
    {S T R : Spread W} {A H : Divisor S.stage.X} (h : Margin S.stage A H)
    {n : ℕ} (hd : InRange (p+1) T.stage.X) (hn : topologicalKrullDim T.stage.X.S = n)
    (hx : Shrink (S := S) S.stage T) (hy : Shrink (S := T) T.stage R)
    (hrem : Removed T R) : budget S H n R < budget S H n T := by
  obtain ⟨u,i,hu,he,hi,hiπ,hri,hk,hb,_⟩ := hx
  obtain ⟨v,j,hv,hf,_⟩ := hy
  obtain ⟨Z,g,q,α,hq,hg,hz,ha,hf',hneg,hrem'⟩ := hrem
  unfold budget
  rw [← Shrink.range he]
  have eq : Open.divisor i S.stage.B = T.stage.B := by
    ext P
    exact (((Open.proper _).mp hb).2 P).symm
  rw [← eq] at hf'
  refine h.decrease_through_char hp n T.stage.π T.stage.proj hd hn T.stage.pair.1.2.1.1 T.stage.fac
    i (Shrink.overK he hiπ) u hiπ hri Z g q hq hg hz α ha hf' ?_ ?_ ?_
  · have he' : Open.divisor i S.stage.D = T.stage.D := by
      ext P
      simp only [Stage.D,Open.coeff,Finsupp.add_apply,((Open.proper _).mp hb).2,
        ((Open.proper _).mp hk).2]
    rwa [he']
  · rw [Shrink.range he]
    rintro _ ⟨x,hx⟩
    exact ⟨v x,by rw [← hf] at hx;exact hx⟩
  · intro C hC he'
    apply hrem' C hC
    intro x
    rw [← he]
    exact he' x

variable {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ}
variable [alg : IsAlgClosed k] [ch : CharP k p]
include alg ch in
theorem skip_inactive_through_char (hp : p.Prime) [Fact (5 < p)] (P : Model f z (p+1) n → Prop) (x : Model f z (p+1) n)
    (hx : P x)
    (ha : ∃ A H, Margin x.S.stage A H)
    (step : ∀ a, P a → Successor P a ∨ ∃ d b, P b ∧ Inc a d ∧ Inc d b ∧ Removed d.S b.S) :
    Successor P x := by
  obtain ⟨A,H,h⟩ := ha
  have aux (m : ℕ) (a : Model f z (p+1) n) (ha : P a) (hi : Inc x a)
      (hb : budget x.S H n a.S = m) : Successor P x := by
    induction m using Nat.strong_induction_on generalizing a with
    | ind m ih =>
      rcases step a ha with ⟨t,y,ht,hy,hu,hact⟩|⟨d,b,hb',hj,hc,hrem⟩
      · exact ⟨t,y,ht,hy,⟨hi.1.trans hu.1,hu.2.trans hi.2⟩,hact⟩
      · have hlt := (less_through_char hp h d.range d.dim (hi.1.trans hj.1) hc.1 hrem).trans_le
          (budget_mono h n hj.1)
        exact ih _ (hlt.trans_eq hb) b hb' ⟨hi.1.trans (hj.1.trans hc.1),hc.2.trans (hj.2.trans hi.2)⟩ rfl
  exact aux _ x hx ⟨Shrink.refl x.S,le_rfl⟩ rfl

end Discard
end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session3.Glue Session1 Session4
variable {k : Type u} [Field k] {U V W X Y T : Variety k}
variable [IsAlgClosed k]
variable {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ} {s : Stage W}
theorem History.next_given_good_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)]
    (input : GraphWallInput k (p+1) n) (hz : z ∈ Set.range f)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C)
    {E : Divisor s.X} (he : FloorForm s.π s.B s.D E)
    (good : ∀ (A : History f z (p+1) n s) (F : GraphFailure A.T.stage), RationalDiv A.T.stage.B →
      ∃ O : U.S.Opens, z ∈ O ∧ ∀ y : F.T.S, f (A.j (F.q y)) ∈ O →
        ¬FailsAt F.f A.T.stage.K A.T.stage.B y)
    (A : History f z (p+1) n s) (hn : ¬Nef A.T.stage.π A.T.stage.D) :
    (∃ (B : History f z (p+1) n s) (t : Stage B.B) (r : ℝ) (w : Wall B.T.stage t r),
        Inc A.model B.model ∧ 0 < r ∧ r ≤ B.T.upper ∧ Nef t.π (t.D+r • t.C) ∧
        w.FloorNegative) ∨
      ∃ B : History f z (p+1) n s, Inc A.model B.model ∧ Removed A.model.S B.model.S := by
  by_cases hstep : ExceptionalStep A.T.stage A.T.upper
  · obtain ⟨u,ψ,L,G,J,hfac,hdlt,hu,hle,_,_,_,_,hnef,w,hw⟩ := hstep
    exact Or.inl ⟨A,_,u,w,⟨Shrink.refl _,le_rfl⟩,hu,hle,hnef,hw⟩
  obtain ⟨d,hd⟩ := A.T.modification A.b A.base_map
  obtain ⟨hB,hC⟩ := A.rat hb hc
  obtain ⟨G,hG⟩ := A.form he
  obtain ⟨F,r,hr,hle,hwall,_,hzero'⟩ := graph_failure_wall_through_char hp
    (input.move_dim ((dimensionOfModification d).symm.trans A.dim)) A.T.stage A.range d hd hB hC
    hG A.T.upper A.T.positive A.T.nef hstep hn
  obtain ⟨O,hO,hgood⟩ := good A F hB
  obtain ⟨B,hAB,hup,him⟩ := A.restrict O hO hz
  have hx := A.T.stage.pair.1.2.1.1
  have rc := realCartierOfFactorial A.T.fac
  obtain ⟨C,hv,hneg,_⟩ := Zero.negative_test F.f hx A.T.fac F.rank
  by_cases hkeep : ∃ Z : Curve A.T.stage.X, Z.Vertical F.f.f ∧
      ∀ x, A.j (A.T.stage.π (Z.f x)) ∈ Set.range B.j
  · obtain ⟨Z,hZ,hZ'⟩ := hkeep
    have hq := rational_wall_class hx A.T.fac
      (Session5.ratAdd (Session5.ratOfCanonical A.T.stage.pair.1.2.1.2.1) hB)
      hC F.ray hzero' C (F.curves C hv) (neg_pos.mpr (hneg _ F.negative))
    obtain ⟨L,hL,hpull⟩ := descended_wall_class F.f hx F.contraction.2.1
      (F.descent _ hq hzero')
    obtain ⟨u,i,hu,huj,hii,hπ,hri,hK,hb',hc'⟩ := hAB.1
    have hu' : u ≫ A.B.toSpec = B.B.toSpec := by
      change u ≫ A.j = B.j at huj
      rw [← A.overK,← Category.assoc,huj,B.overK]
    have hO' (y : F.T.S) (hy : F.q y ∈ Set.range u) :
        ¬FailsAt F.f A.T.stage.K A.T.stage.B y := by
      apply hgood
      have hy' : A.j (F.q y) ∈ Set.range B.j := (Shrink.range huj).le hy
      exact (him.le hy').2
    have hr' (x) : Z.f x ∈ Set.range i := by
      rw [hri,Shrink.range huj]
      exact hZ' x
    obtain ⟨R,w,hw,hnef⟩ := keep_wall_after A.T.stage B.T.stage F hwall hL hpull hB u hu'
      i (Shrink.overK huj hπ) hπ hri hK hb' hc' hO' Z hZ hr'
    exact Or.inl ⟨B,R,r,w,hAB,hr,hle.trans_eq hup.symm,hnef,hw⟩
  · obtain ⟨α,hα,hD⟩ := negative_extremal F.f.projective hx (rc A.T.stage.D)
      C hv (hneg _ F.negative)
    obtain ⟨P,hP,hn⟩ := F.crosses
    have hpos' := ample_positive _ F.f.projective hx (F.anti P hn) α hα.1 hα.2.1
    rw [← neg_one_smul ℝ P.divisor,coneSmul hx (rc _) _ hα.1,neg_one_mul] at hpos'
    exact Or.inr ⟨B,hAB,F.T,F.f,F.q,α,F.proj,F.overBase,F.contraction.2.1,hα,
      ⟨P,hP,neg_pos.mp hpos'⟩,hD,fun Z hv he => hkeep ⟨Z,hv,he⟩⟩

end BCHM.Graphs.Discard
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session1 Session3 Session3.Zero Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {K B : Divisor X}
theorem isolated_over_through_char {U : Variety k} {p n b : ℕ} [CharP k p] (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) X)
    (hn : topologicalKrullDim X.S = n) (hi : LargerBases k n b)
    (a : Modification X W) (h : Dlt K B)
    (hf : QFactorial X) (hb : RationalDiv B) (hc : Contraction a.f)
    (ha : Small a) (hr : RankOne a.f) (hneg : Ample a.f (-(K+B)))
    (S : Prime X) (hs : B S = 1) (hS : Ample a.f (-S.divisor))
    {α : CurveClass X} (hcurves : ∀ C : Curve X, C.Vertical a.f → OnRay α C.cls)
    (hdesc : ∀ D : Divisor X, QCartier D → NumEq a.f D 0 → Descends a.f D)
    (g : W.S ⟶ U.S) (hg : g ≫ U.toSpec = W.toSpec)
    (hsmooth : Regular U) (hb' : topologicalKrullDim U.S = b)
    (x : W.S) (hx : g x = genericPoint U.S) :
    ∃ V : W.S.Opens, x ∈ V ∧ ∀ y ∈ V, FailsAt a K B y → x ⤳ y := by
  obtain ⟨E,hE,hfail⟩ := one_failure a h hf hb hc ha hr hneg S hs hS hcurves hdesc

  have hdom : DenseRange g := by
    intro y
    exact closure_mono (show {genericPoint U.S} ⊆ Set.range g from
      Set.singleton_subset_iff.mpr ⟨x,hx⟩)
      (specializes_iff_mem_closure.mp (genericPoint_specializes y))
  obtain ⟨_,hcl⟩ := finiteFailures_through_char hp hd a S K E hE g hg hsmooth hdom n b hn hb' hi
  apply Open.neighbourhood g _ (failureClosed a K B) x hx
  intro y hy he hyx
  exact (hcl y ⟨he,hfail y hy⟩ x hyx.mem_closure hx).symm

variable {U : Variety k} {f : W.S ⟶ U.S} {z : U.S}
    {p n : ℕ} {s : Stage W} (A : History f z (p+1) n s)
theorem History.clean_at_through_char {V : Variety k} {b : ℕ} [CharP k p] (hp : p.Prime) [Fact (5 < p)]
    (hzero : ZeroFloorInput k (p+1) n)
    (g : U.S ⟶ V.S) (hg : g ≫ V.toSpec = U.toSpec) (hzg : g z = genericPoint V.S)
    (hv : Regular V) (hdim : topologicalKrullDim V.S = b)
    (hi : LargerBases k n b) (hf : ProjectiveOver f)
    (F : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B)
    (y : F.T.S) (hy : FailsAt F.f A.T.stage.K A.T.stage.B y) (heq : f (A.j (F.q y)) = z) :
    ∃ O : F.T.S.Opens, y ∈ O ∧ ∀ P : Prime A.T.stage.X,
      A.T.stage.B P = 1 → F.ray P.divisor = 0 →
        Disjoint (O : Set F.T.S) (F.f.f '' P.locus) := by
  obtain ⟨S,hS,hn⟩ := F.crosses
  obtain ⟨U',hu,hgood⟩ := isolated_over_through_char hp A.range A.dim hi F.f A.T.stage.pair A.T.fac hr
    F.contraction F.small F.rank F.negative S hS (F.anti S hn) F.curves F.descend_num
    (F.q ≫ A.j ≫ f ≫ g) (by rw [Category.assoc,Category.assoc,Category.assoc,hg,hf.2,A.overK,F.proj.2])
    hv hdim y (by simp only [Scheme.Hom.comp_apply,heq,hzg])
  let I := A.T.stage.B.support.filter fun P => A.T.stage.B P = 1 ∧ F.ray P.divisor = 0
  have : IsProper F.f.f := isProper_of_isProjectiveMorphism _ F.f.projective.1
  let L := ⋃ P ∈ I, F.f.f '' P.locus
  have hl : IsClosed L := isClosed_biUnion_finset fun _ _ =>
    F.f.f.isClosedMap _ isClosed_closure
  refine ⟨⟨Lᶜ,hl.isOpen_compl⟩,fun h => ?_,fun P hP hz => Set.disjoint_left.mpr ?_⟩
  · obtain ⟨P,hI,h⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨_,hP,hz⟩ := Finset.mem_filter.mp hI
    exact avoid_dimension_through_char hp A.range F.f A.T.fac F.small F.contraction F.rank A.T.stage.K
      A.T.stage.B A.T.stage.pair F.negative hr S P hS (F.anti S hn) hP
      (trivial_on_ray F.f A.T.fac F.curves hz) y hy h U' hu hgood F.descend_num
      (hzero.move_dim A.dim)
  · intro x hx h
    exact hx (Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (by rw [hP];exact one_ne_zero),hP,hz⟩,h⟩)

theorem History.clear_at_through_char {V : Variety k} {b : ℕ} [CharP k p] (hp : p.Prime) [Fact (5 < p)]
    (hzero : ZeroFloorInput k (p+1) n)
    (g : U.S ⟶ V.S) (hg : g ≫ V.toSpec = U.toSpec) (hzg : g z = genericPoint V.S)
    (hv : Regular V) (hdim : topologicalKrullDim V.S = b)
    (hi : LargerBases k n b) (hf : ProjectiveOver f)
    (H : Divisor W) (hH : Cartier H) (he : 0 ≤ H)
    (hfloor : ∀ P : Prime s.X, s.π P.val ∈ support H → s.B P = 1)
    (F : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B)
    (y : F.T.S) (hy : FailsAt F.f A.T.stage.K A.T.stage.B y) (heq : f (A.j (F.q y)) = z) :
    ∃ O : F.T.S.Opens, y ∈ O ∧ (∀ x ∈ O, A.j (F.q x) ∉ support H) ∧
      ∀ P : Prime A.T.stage.X, F.f.f P.val ∈ O → A.T.stage.B P = 1 →
        Ample F.f.f (-P.divisor) := by
  obtain ⟨O,hO,ho⟩ := A.clean_at_through_char hp hzero g hg hzg hv hdim hi hf F hr y hy heq
  obtain ⟨G,hG,hunit⟩ := A.pulled_support H hH he hfloor F
  refine ⟨O,hO,fun x hx hx' => ?_,fun P hx hP => F.anti P ?_⟩
  · obtain ⟨w,rfl⟩ := Resolution.surjective F.f x
    have hw : w ∈ support G := by rw [hG,← F.overBase]; exact hx'
    obtain ⟨P,hP,hwP⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨hb,hz⟩ := hunit P (Finsupp.mem_support_iff.mp hP)
    exact Set.disjoint_left.mp (ho P hb hz) hx ⟨w,hwP,rfl⟩
  · exact lt_of_le_of_ne (F.nonpos P hP) fun h =>
      Set.disjoint_left.mp (ho P hP h) hx ⟨P.val,subset_closure rfl,rfl⟩

theorem History.good_over_through_char {V : Variety k} {b : ℕ} [CharP k p] (hp : p.Prime) [Fact (5 < p)] (hzero : ZeroFloorInput k (p+1) n)
    (g : U.S ⟶ V.S) (hg : g ≫ V.toSpec = U.toSpec) (hzg : g z = genericPoint V.S)
    (hv : Regular V) (hdim : topologicalKrullDim V.S = b)
    (hi : LargerBases k n b) (hf : ProjectiveOver f)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) ∈ closure {z} → s.B P = 1)
    (H : Divisor W) (hH : Cartier H) (he : 0 ≤ H) (hs : support H = f ⁻¹' closure {z})
    (F : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B) :
    ∃ O : U.S.Opens, z ∈ O ∧ ∀ y : F.T.S, f (A.j (F.q y)) ∈ O →
      ¬FailsAt F.f A.T.stage.K A.T.stage.B y := by
  let bad := {y : F.T.S | FailsAt F.f A.T.stage.K A.T.stage.B y}
  have hbad : IsClosed bad := failureClosed F.f _ _
  have : IsProper F.q := isProper_of_isProjectiveMorphism _ F.proj.1
  have hoff : ∀ b ∈ F.q '' bad, f (A.j b) ≠ z := by
    rintro _ ⟨y,hy,rfl⟩ heq
    obtain ⟨_,hO,hclear,_⟩ := A.clear_at_through_char hp hzero g hg hzg hv hdim hi hf H hH he
      (fun P hP => hfloor P (by rw [hs] at hP; exact hP)) F hr y hy heq
    apply hclear y hO
    rw [hs,Set.mem_preimage,heq]
    exact subset_closure rfl
  obtain ⟨O,hO,hgood⟩ := away_base A.model hf _ (F.q.isClosedMap _ hbad) hoff
  exact ⟨O,hO,fun y hy hy' => hgood _ ⟨y,hy',rfl⟩ hy⟩

end BCHM.Graphs.Discard
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session4 Session1
variable {k : Type u} [Field k] {W U V : Variety k}
  {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ} {s : Stage W}
variable [alg : IsAlgClosed k]
include alg in
theorem active_sequence_through_char [CharP k p] (P : Model f z (p+1) n → Prop) (x : Model f z (p+1) n) (hx : P x)
    (hi : Initial x)
    (step : ∀ a, P a → Successor P a) :
    ∃ D : OpenSteps f, ActiveFibre D z ∧ (∀ i, (D.w i).FloorNegative) ∧
      InRange (p+1) (D.S 0).stage.X ∧ topologicalKrullDim (D.S 0).stage.X.S = n ∧
      0 ≤ (D.S 0).stage.C ∧
      (∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B) ∧
      AmpleCartier (D.S 0).stage.π (D.S 0).stage.C ∧
        AmpleFraction (D.S 0).stage.π (D.S 0).stage.B := by
  let I := {a : Model f z (p+1) n // P a}
  have obtain_choices (a : I) : ∃ b c : I, Inc a.val b.val ∧ Nonempty (Act b.val c.val) := by
    obtain ⟨b,c,hb,hc,h,h'⟩ := step a.val a.property
    exact ⟨⟨b,hb⟩,⟨c,hc⟩,h,h'⟩
  choose A F inc nw using obtain_choices
  let w (a : I) := Classical.choice (nw a)
  let t : ℕ → I := Nat.rec ⟨x,hx⟩ (fun _ a => F a)
  let m (i : ℕ) := (A (t i)).val
  let D : OpenSteps f :=
    { S := fun i => (m i).S
      r := fun i => (w (t i)).r
      pos := fun i => (w (t i)).pos
      mono := antitone_nat_of_succ_le fun i =>
        (w (t (i+1))).le.trans ((inc (t (i+1))).2.trans (w (t i)).next)
      openBase := fun i => (m i).base
      R := fun i => (w (t i)).R
      w := fun i => (w (t i)).w
      shrink := fun i => (w (t i)).resize.trans (inc (t (i+1))).1 }
  have hfirst : Initial (m 0) := hi.restrict_cap (inc (t 0))
  refine ⟨D,?_,fun i => (w (t i)).neg,(m 0).range,(m 0).dim,hfirst.1,hfirst.2.1,
    hfirst.2.2.1,hfirst.2.2.2.1⟩
  refine ⟨fun i => (m i).keeps,fun i => ?_⟩
  obtain ⟨y,hy,hchange⟩ := (w (t i)).meet
  obtain ⟨P,hP,hneg⟩ := (w (t i)).neg
  refine ⟨y,hy,hchange,P,hP,?_⟩
  exact Classical.byContradiction fun h => hchange (isoOutsideNegativePrime (w (t i)).w.cf
    (m i).S.stage.pair.1.2.1.1 P hneg y h)

include alg in
theorem active_endpoint_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)] (P : Model f z (p+1) n → Prop)
    (x : Model f z (p+1) n) (hx : P x) (hi : Initial x)
    (hmargin : ∀ a, P a → ∃ A H, Margin a.S.stage A H)
    (stop : FibreTermination f z (p+1) n)
    (step : ∀ a, P a → ¬Nef a.S.stage.π a.S.stage.D →
      Successor P a ∨ ∃ d b, P b ∧ Inc a d ∧ Inc d b ∧ Removed d.S b.S) :
    ∃ a, P a ∧ Nef a.S.stage.π a.S.stage.D := by
  by_contra! hn
  obtain ⟨D,hD,hw,hd,h₁,h₂,h₃,h₄,h₅⟩ :=
    active_sequence_through_char P x hx hi (fun a ha =>
      skip_inactive_through_char hp P a ha (hmargin a ha) (fun y hy => step y hy (hn y hy)))
  exact stop D hD hw hd h₁ h₂ h₃ h₄ h₅

include alg in
theorem histories_over_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)]
    (a : Modification s.X W) (ha : a.f = s.π) (hz : z ∈ Set.range f)
    (hproper : ProjectiveOver f)
    (hw : IsNormal W.S) (hd : InRange (p+1) s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (stop : FibreTermination f z (p+1) n)
    (step : ∀ A : History f z (p+1) n s, ¬Nef A.T.stage.π A.T.stage.D →
      (∃ (B : History f z (p+1) n s) (t : Stage B.B) (r : ℝ) (w : Wall B.T.stage t r),
        Inc A.model B.model ∧ 0 < r ∧ r ≤ B.T.upper ∧ Nef t.π (t.D+r • t.C) ∧
        w.FloorNegative) ∨
      ∃ B : History f z (p+1) n s, Inc A.model B.model ∧ Removed A.model.S B.model.S) :
    ∃ A : History f z (p+1) n s, Nef A.T.stage.π A.T.stage.D := by
  obtain ⟨x,hx,hi⟩ := History.first f z s a ha hw hd hn v hv hu hc hδ hC hA hfloor
  have hmargin (y : Model f z (p+1) n) (hy : Reached s y) : ∃ D J, Margin y.S.stage D J := by
    obtain ⟨A,rfl⟩ := hy
    exact restore hp A.start A.T (A.ample hA)
  suffices h : ∃ y : Model f z (p+1) n, Reached s y ∧ Nef y.S.stage.π y.S.stage.D by
    obtain ⟨_,⟨A,rfl⟩,he⟩ := h
    exact ⟨A,he⟩
  refine active_endpoint_through_char hp _ x hx hi hmargin stop ?_
  rintro _ ⟨A,rfl⟩ hn
  rcases step A hn with ⟨B,t,r,w,hB,hp,hle,hnef,hw⟩|⟨B,hB,hrem⟩
  · by_cases hm : Active B.model w.f.f
    · obtain ⟨C,hC⟩ := B.advance w hp hle hnef hw hm
      exact Or.inl ⟨B.model,C.model,B.reached,C.reached,hB,hC⟩
    obtain ⟨y,hy,hxy,hd⟩ := remove_inactive hproper (Reached s) (shrink_histories s hz)
      B.model B.reached w.f w.q w.proj w.left w.cf.2.1 w.rank w.neg hw hm
    exact Or.inr ⟨B.model,y,hy,hB,hxy,hd⟩
  · exact Or.inr ⟨A.model,B.model,B.reached,⟨Shrink.refl _,le_rfl⟩,hB,hrem⟩

include alg in
theorem unmarked_over_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n)
    (hf : ProjectiveOver f) (hz : z ∈ Set.range f)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C)
    {E : Divisor s.X} (he : FloorForm s.π s.B s.D E)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange (p+1) s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc' : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (stop : FibreTermination f z (p+1) n) :
    (∃ A : History f z (p+1) n s, Nef A.T.stage.π A.T.stage.D) ∨
      ∃ (A : History f z (p+1) n s) (F : GraphFailure A.T.stage) (y : F.T.S),
        f (A.j (F.q y)) = z ∧ FailsAt F.f A.T.stage.K A.T.stage.B y := by
  apply or_iff_not_imp_right.mpr
  intro h
  apply histories_over_through_char hp a ha hz hf hw hd hn v hv hu hc' hδ hC hA hfloor stop
  apply History.next_given_good_through_char hp input hz hb hc he
  intro A F _
  let bad := {y : F.T.S | FailsAt F.f A.T.stage.K A.T.stage.B y}
  have : IsProper F.q := isProper_of_isProjectiveMorphism _ F.proj.1
  have hoff : ∀ b ∈ F.q '' bad, f (A.j b) ≠ z := by
    rintro _ ⟨y,hy,rfl⟩ hyz
    exact h ⟨A,F,y,hyz,hy⟩
  obtain ⟨O,hO,hgood⟩ := away_base A.model hf _
    (F.q.isClosedMap _ (failureClosed F.f _ _)) hoff
  exact ⟨O,hO,fun y hy hy' => hgood _ ⟨y,hy',rfl⟩ hy⟩

include alg in
theorem marked_over_through_char {b : ℕ} [CharP k p] (hp : p.Prime) [Fact (5 < p)]
    (input : GraphWallInput k (p+1) n) (hzero : ZeroFloorInput k (p+1) n)
    (g : U.S ⟶ V.S) (hg : g ≫ V.toSpec = U.toSpec) (hzg : g z = genericPoint V.S)
    (hv' : Regular V) (hdim : topologicalKrullDim V.S = b)
    (hi : LargerBases k n b) (hf : ProjectiveOver f) (hz : z ∈ Set.range f)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C)
    {E : Divisor s.X} (he : FloorForm s.π s.B s.D E)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange (p+1) s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc' : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) ∈ closure {z} → s.B P = 1)
    (H : Divisor W) (hH : Cartier H) (hpos : 0 ≤ H) (hs : support H = f ⁻¹' closure {z})
    (stop : FibreTermination f z (p+1) n) :
    ∃ A : History f z (p+1) n s, Nef A.T.stage.π A.T.stage.D :=
  histories_over_through_char hp a ha hz hf hw hd hn v hv hu hc' hδ hC hA
    (fun P h => hfloor P (subset_closure (Set.mem_singleton_iff.mpr h))) stop
    (History.next_given_good_through_char hp input hz hb hc he
      (fun A => A.good_over_through_char hp hzero g hg hzg hv' hdim hi hf hfloor H hH hpos hs))

end BCHM.Graphs.Discard
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session1 Session3 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k} {p : ℕ} [CharP k p]
    {K B D A : Divisor X}
theorem History.margin_of_restart_through_char {f : W.S ⟶ U.S} {z : U.S} {n : ℕ} {s : Stage W} {v : ℝ}
    (A : History f z (p+1) n s) (hp : p.Prime) [Fact (5 < p)] (hc : 0 ≤ s.C) (hv : 0 < v) (hr : Restart s v) :
    ∃ D H, Margin A.T.stage D H := by
  obtain ⟨D,hd,he,hunits,H,hH,hamp,hfrac⟩ := restart_before hp s hc le_rfl hv hr
  rw [zero_smul,add_zero] at he
  obtain ⟨u,i,hu,heq,hi,hπ,hr, hk,hb,_⟩ := A.restricts
  let R : Spread W := ⟨A.B,A.j,A.openImage,A.overK,A.start⟩
  have hover := Shrink.overK (S := whole s) (T := R) (s := s) heq hπ
  have hpair := Open.dlt i hover A.start.pair.1.2.1.1 s.fac A.start.fac hd hd.1.1 le_rfl
  have hK : Open.divisor i s.K = A.start.K := by
    ext P; exact (((Open.proper _).mp hk).2 P).symm
  have hB : Open.divisor i s.B = A.start.B := by
    ext P; exact (((Open.proper _).mp hb).2 P).symm
  rw [hK] at hpair
  have hlin := Open.relative i u hπ he
  rw [hB] at hlin
  refine restore_donor hp A.start A.T hpair hlin (fun Q hQ =>
    hunits (Open.prime i Q) ((((Open.proper _).mp hb).2 Q).symm.trans hQ))
    ⟨Open.divisor i H,fun Q => hH (Open.prime i Q),Open.ample i u hπ hr hamp,fun Q => ?_⟩
  change Open.divisor i H Q ≤ Fraction (Open.divisor i D) Q
  refine (hfrac (Open.prime i Q)).trans_eq ?_
  simp only [Fraction,Finsupp.filter_apply] <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end BCHM.Graphs.Discard
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session4 Session1
variable {k : Type u} [Field k] {W U : Variety k}
  {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ} {s : Stage W}
variable [alg : IsAlgClosed k]
include alg in
private theorem restarted_sequence_through_char [CharP k p] (P : Model f z (p+1) n → Prop) (x : Model f z (p+1) n) (hx : P x)
    {v : ℝ} (hi : Shrink (S := whole s) s x.S) (hu : x.upper ≤ v)
    (step : ∀ a, P a → Successor P a) :
    ∃ D : OpenSteps f, ActiveFibre D z ∧ (∀ i, (D.w i).FloorNegative) ∧
      InRange (p+1) (D.S 0).stage.X ∧ topologicalKrullDim (D.S 0).stage.X.S = n ∧
      Shrink (S := whole s) s (D.S 0) ∧ D.r 0 ≤ v := by
  let I := {a : Model f z (p+1) n // P a}
  have obtain_choices (a : I) : ∃ b c : I, Inc a.val b.val ∧ Nonempty (Act b.val c.val) := by
    obtain ⟨b,c,hb,hc,h,h'⟩ := step a.val a.property
    exact ⟨⟨b,hb⟩,⟨c,hc⟩,h,h'⟩
  choose A F inc nw using obtain_choices
  let w (a : I) := Classical.choice (nw a)
  let t : ℕ → I := Nat.rec ⟨x,hx⟩ (fun _ a => F a)
  let m (i : ℕ) := (A (t i)).val
  let D : OpenSteps f :=
    { S := fun i => (m i).S
      r := fun i => (w (t i)).r
      pos := fun i => (w (t i)).pos
      mono := antitone_nat_of_succ_le fun i =>
        (w (t (i+1))).le.trans ((inc (t (i+1))).2.trans (w (t i)).next)
      openBase := fun i => (m i).base
      R := fun i => (w (t i)).R
      w := fun i => (w (t i)).w
      shrink := fun i => (w (t i)).resize.trans (inc (t (i+1))).1 }
  refine ⟨D,?_,fun i => (w (t i)).neg,(m 0).range,(m 0).dim,hi.trans (inc (t 0)).1,
    (w (t 0)).le.trans ((inc (t 0)).2.trans hu)⟩
  refine ⟨fun i => (m i).keeps,fun i => ?_⟩
  obtain ⟨y,hy,hchange⟩ := (w (t i)).meet
  obtain ⟨P,hP,hneg⟩ := (w (t i)).neg
  refine ⟨y,hy,hchange,P,hP,?_⟩
  exact Classical.byContradiction fun h => hchange (isoOutsideNegativePrime (w (t i)).w.cf
    (m i).S.stage.pair.1.2.1.1 P hneg y h)

include alg in
private theorem no_restart_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)] (ih : Through.{u} p (n-1))
    (D : OpenSteps f) (hD : ActiveFibre D z)
    (hd : InRange (p+1) (D.S 0).stage.X) (hn : topologicalKrullDim (D.S 0).stage.X.S = n)
    (h : Shrink (S := whole s) s (D.S 0))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    {v : ℝ} (hr : Restart s v) (hv : D.r 0 ≤ v) : False := by
  obtain ⟨u,i,hu,he,hi,hiπ,hri,hk,hb,hc'⟩ := h
  obtain ⟨δ,hδ,hctl⟩ := hδ
  have hB := ((Open.proper i).mp hb).2
  have hC := ((Open.proper i).mp hc').2
  have hfr (P) : Fraction (D.S 0).stage.B P = Fraction s.B (Open.prime i P) := by
    simp only [Fraction,Finsupp.filter_apply,hB]
  have hpos : 0 ≤ (D.S 0).stage.C := fun P => by
    rw [Finsupp.zero_apply,hC];exact hc _
  have hbound : δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B := by
    intro P
    rw [Finsupp.smul_apply,hC,hfr]
    exact hctl _
  have hover := Shrink.overK (S := whole s) (T := D.S 0) (s := s) he hiπ
  have hs : ∀ᶠ l in atTop, ¬D.activeAt z l := by
    refine D.avoids_at_reserve_through_char hp ih z hD.1 (ThroughChar.ofCap (by exact Fact.out) hd) hn hpos ⟨δ,hδ,hbound⟩ v hv ?_
    intro P hP x hx hle
    obtain ⟨F⟩ := Cuts.by_restart hp hc hδ hctl hr ((hB P).symm.trans hP) hx hle
    exact Cuts.Reserve.restrict i u hiπ hri hover hk hb hc' hP F
  obtain ⟨l,hl⟩ := hs.exists
  exact hl (hD.2 l)

include alg in
theorem histories_restart_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)]
    (a : Modification s.X W) (ha : a.f = s.π) (hz : z ∈ Set.range f)
    (hproper : ProjectiveOver f)
    (hw : IsNormal W.S) (hd : InRange (p+1) s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hr : Restart s v) (ih : Through.{u} p (n-1))
    (step : ∀ A : History f z (p+1) n s, ¬Nef A.T.stage.π A.T.stage.D →
      (∃ (B : History f z (p+1) n s) (t : Stage B.B) (r : ℝ) (w : Wall B.T.stage t r),
        Inc A.model B.model ∧ 0 < r ∧ r ≤ B.T.upper ∧ Nef t.π (t.D+r • t.C) ∧
        w.FloorNegative) ∨
      ∃ B : History f z (p+1) n s, Inc A.model B.model ∧ Removed A.model.S B.model.S) :
    ∃ A : History f z (p+1) n s, Nef A.T.stage.π A.T.stage.D := by
  obtain ⟨x,hx,hi,hv₀⟩ := first_restart f z s a ha hw hd hn v hv hu
  have hmargin (y : Model f z (p+1) n) (hy : Reached s y) : ∃ D J, Margin y.S.stage D J := by
    obtain ⟨A,rfl⟩ := hy
    exact A.margin_of_restart_through_char hp hc hv hr
  suffices h : ∃ y : Model f z (p+1) n, Reached s y ∧ Nef y.S.stage.π y.S.stage.D by
    obtain ⟨_,⟨A,rfl⟩,he⟩ := h
    exact ⟨A,he⟩
  by_contra! hnef
  suffices step' : ∀ y : Model f z (p+1) n, Reached s y → Successor (Reached s) y ∨
      ∃ d b, Reached s b ∧ Inc y d ∧ Inc d b ∧ Removed d.S b.S by
    obtain ⟨D,hD,_,h₁,h₂,h₃,h₄⟩ := restarted_sequence_through_char (Reached s) x hx hi hv₀
      (fun y hy => skip_inactive_through_char hp (Reached s) y hy (hmargin y hy) step')
    exact no_restart_through_char hp ih D hD h₁ h₂ h₃ hc hδ hr h₄
  rintro _ ⟨A,rfl⟩
  have hn := hnef A.model A.reached
  rcases step A hn with ⟨B,t,r,w,hB,hp,hle,hnef,hw⟩|⟨B,hB,hrem⟩
  · by_cases hm : Active B.model w.f.f
    · obtain ⟨C,hC⟩ := B.advance w hp hle hnef hw hm
      exact Or.inl ⟨B.model,C.model,B.reached,C.reached,hB,hC⟩
    obtain ⟨y,hy,hxy,hd⟩ := remove_inactive hproper (Reached s) (shrink_histories s hz)
      B.model B.reached w.f w.q w.proj w.left w.cf.2.1 w.rank w.neg hw hm
    exact Or.inr ⟨B.model,y,hy,hB,hxy,hd⟩
  · exact Or.inr ⟨A.model,B.model,B.reached,⟨Shrink.refl _,le_rfl⟩,hB,hrem⟩

end BCHM.Graphs.Discard
end
