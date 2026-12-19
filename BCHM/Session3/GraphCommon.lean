module
public import BCHM.Session3.GraphAdjoint
public import BCHM.Types.Directed
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import BCHM.Session4.DirSupport
import BCHM.Divisors

/-! Transporting the second scaling divisor through the first program.
It is a pullback from the graph up to a rational principal divisor.
Both terms have exactly equal pullbacks on the comparison model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session4
variable {k : Type u} [Field k] {X Z W : Variety k}
  {π : X.S ⟶ W.S} {C H : Divisor X}

/-- The two divisors have equal pullback to the given common model. -/
def EqualPulls (φ : BirationalContraction π) (D : Divisor X) (G : Divisor φ.Y) : Prop :=
  ∃ M, PullsTo φ.a D M ∧ PullsTo φ.b G M

theorem EqualPulls.transform {φ : BirationalContraction π} {G : Divisor φ.Y}
    (h : EqualPulls φ H G) (hx : IsNormal X.S) : TransformsTo φ H G := by
  obtain ⟨M,hM,hM'⟩ := h
  intro E P Q hp hq
  exact ((hM'.pushesTo φ.normal φ.normalW) Q E hq).symm.trans
    ((hM.pushesTo hx φ.normalW) P E hp)

theorem equal_pulls_graph (φ : BirationalContraction π) (a : Modification X Z)
    (b : Modification φ.Y Z) (he : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    (hx : IsNormal X.S) (hz : IsNormal Z.S)
    {L : Divisor Z} {H' : Divisor φ.Y} (hl : RCartier L)
    (h : PullsTo a L H) (h' : PullsTo b L H') : EqualPulls φ H H' := by
  let c := composeModification φ.b b
  obtain ⟨M,hM,_,_⟩ := pullbackExists hz φ.normalW c L hl
  exact ⟨M,fun E => (pullCoeffComposite (c := c) he hz hx hl h E _).mpr (hM E),
    fun E => (pullCoeffComposite (c := c) (b := φ.b) rfl hz φ.normal hl h' E _).mpr (hM E)⟩

theorem equal_pulls_principal (φ : BirationalContraction π) (hx : IsNormal X.S)
    {G : Divisor φ.Y} (h : QPrincipal C) (hc : RCartier C)
    (ht : TransformsTo φ C G) : EqualPulls φ C G := by
  obtain ⟨m,t,hm,ht'⟩ := h
  let f := φ.b.pull.symm (φ.a.pull t)
  have hf : φ.b.pull f = φ.a.pull t := φ.b.pull.apply_symm_apply _
  have hg : Principal (m • G) f := by
    refine ⟨(map_ne_zero _).mpr ((map_ne_zero _).mpr ht'.1),fun Q => ?_⟩
    obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
    let R : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (by rw [hJ];exact Q.property)⟩
    rw [Finsupp.smul_apply,ht J R Q rfl hJ,← Finsupp.smul_apply,ht'.2,
      ← φ.b.ord_pull φ.normal φ.normalW J Q hJ f,hf,φ.a.ord_pull hx φ.normalW J R rfl]
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx φ.normalW φ.a C hc
  obtain ⟨P,hP,_⟩ := principalExists (φ.a.pull t) ((map_ne_zero _).mpr ht'.1)
  have hM' : PullsTo φ.a (m • C) (m • M) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullsSmul φ.a hM m
  have he : m • M = P := by
    ext E
    exact (hM' E).unique (Directed.principal_pull φ.a ht' hP E) hx
  have hP' : Principal (m • M) (φ.b.pull f) := by rwa [he,hf]
  have hb := pullsSmul φ.b (Directed.principal_pull φ.b hg hP') (m : ℝ)⁻¹
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨M,hM,?_⟩
  simpa only [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'] using hb

theorem EqualPulls.move {φ : BirationalContraction π} (hx : IsNormal X.S)
    {H' C' : Divisor φ.Y} (h : EqualPulls φ H H')
    (hc : RCartier (C-H)) (hp : QPrincipal (C-H)) (ht : TransformsTo φ C C') :
    EqualPulls φ C C' := by
  have hT : TransformsTo φ (C-H) (C'-H') := fun E P Q he he' =>
    congrArg₂ (· - ·) (ht E P Q he he') (h.transform hx E P Q he he')
  obtain ⟨A,hA,hB⟩ := equal_pulls_principal φ hx hp hc hT
  obtain ⟨J,hJ,hJ'⟩ := h
  refine ⟨A+J,?_,?_⟩
  · simpa using pullbackLinear φ.a _ _ _ _ hA hJ 1
  · simpa using pullbackLinear φ.b _ _ _ _ hB hJ' 1

theorem transform_fraction (φ : BirationalContraction π) {G F : Divisor φ.Y}
    (hC : TransformsTo φ C G) (hH : TransformsTo φ H F) (h : C ≤ Fraction H) :
    G ≤ Fraction F := by
  intro Q
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime X := ⟨φ.a.f E.val,φ.noExtraction E (by rw [hE];exact Q.property)⟩
  rw [hC E P Q rfl hE,Fraction,Finsupp.filter_apply,hH E P Q rfl hE]
  simpa only [Fraction,Finsupp.filter_apply] using h P

end BCHM.Graphs
end
