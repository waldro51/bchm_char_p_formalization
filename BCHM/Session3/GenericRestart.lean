module
public import BCHM.Session3.GraphPrograms
public import BCHM.Session3.GMainBaseChange
import BCHM.Session3.GraphSlope
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.FlipPositivity
import BCHM.Session3.GMainRestriction
import BCHM.Session3.GMainTransforms
import BCHM.Session4.ExDimension
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! The unmarked graph comparison over an open of the target.
Restrict the original charge and its ample representative together,
so that the second program starts with the same upper parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session1 Session4
variable {k : Type u} [Field k] {X Y U V W : Variety k}
    {a : Modification X W} {K B H E C : Divisor X} {v : ℝ} {L : Divisor W}

theorem push_over_open (h : PushesTo a H L)
    (b : Modification Y V) (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ a.f = b.f ≫ j) :
    PushesTo b (Open.divisor i H) (Open.divisor j L) := by
  intro P Q hQ
  apply h (Open.prime j P) (Open.prime i Q)
  change (i ≫ a.f) Q.val = j P.val
  rw [he,Scheme.Hom.comp_apply,hQ]

variable [IsAlgClosed k]

theorem GraphAdjoint.restrict (h : GraphAdjoint a K B E)
    (b : Modification Y V) (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ a.f = b.f ≫ j) :
    GraphAdjoint b (Open.divisor i K) (Open.divisor i B) (Open.divisor i E) := by
  have exc (P : Prime Y) : Exceptional a (Open.prime i P) ↔ Exceptional b P := by
    change Order.coheight ((i ≫ a.f) P.val) ≠ 1 ↔ _
    rw [he,Scheme.Hom.comp_apply,coheight_eq_of_isOpenImmersion j]
    rfl
  refine ⟨?_,fun P => h.effective (Open.prime i P),
    fun P => (h.positive _).trans (exc P),
    fun P hP => h.reduced _ ((exc P).mpr hP)⟩
  rw [show Open.divisor i K + Open.divisor i B - Open.divisor i E =
        Open.divisor i (K+B-E) by ext; rfl]
  exact qprincipal_open i h.principal

theorem GraphTrace.restrict (h : GraphTrace a K B C H L)
    (b : Modification Y V) (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ a.f = b.f ≫ j) :
    GraphTrace b (Open.divisor i K) (Open.divisor i B)
      (Open.divisor i C) (Open.divisor i H) (Open.divisor j L) := by
  obtain ⟨F,hF⟩ := h.adjoint
  refine ⟨⟨_,hF.restrict b i j he⟩,push_over_open h.push b i j he,?_,
    fun P => h.effective (Open.prime i P),fun P => h.floors (Open.prime i P),
    fun P => h.rat (Open.prime i P),fun P => h.scaling (Open.prime i P)⟩
  rw [show Open.divisor i C - Open.divisor i H = Open.divisor i (C-H) by ext; rfl]
  exact qprincipal_open i h.equiv

theorem GraphStart.restrict (g : GraphStart a K B H v)
    (b : Modification Y V) (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (he : i ≫ a.f = b.f ≫ j)
    (hr : Set.range i = a.f ⁻¹' Set.range j)
    (hy : IsNormal Y.S) (hf : QFactorial X) (hf' : QFactorial Y) :
    ∃ R : GraphStart b (Open.divisor i K) (Open.divisor i B)
      (Open.divisor i H) v, R.G = Open.divisor i g.G ∧ R.C = Open.divisor i g.C := by
  have frac (D : Divisor X) (P : Prime Y) :
      Fraction (Open.divisor i D) P = Fraction D (Open.prime i P) := by
    simp only [Fraction,Finsupp.filter_apply]
    split_ifs <;> simp_all [Open.coeff]
  have upper : Open.divisor i (g.G+v • g.C) =
      Open.divisor i g.G+v • Open.divisor i g.C := by ext; rfl
  have hu := Open.dlt i hi hy hf hf' g.upper g.upper.1.1 le_rfl
  rw [upper] at hu
  refine ⟨⟨Open.divisor i g.G,Open.divisor i g.E,Open.divisor i g.C,Open.divisor i g.A,
    Open.dlt i hi hy hf hf' g.pair g.pair.1.1 le_rfl,
    fun P => g.rat (Open.prime i P),g.adjoint.restrict b i j he,
    fun P => g.floors (Open.prime i P),Open.ample i j he hr g.ample,
    fun P => g.positive (Open.prime i P),?_,fun P => g.rational (Open.prime i P),?_,
    fun P => g.effective (Open.prime i P),fun P => g.rc (Open.prime i P),?_,hu,?_⟩,rfl,rfl⟩
  · intro P
    rw [frac]
    exact g.small (Open.prime i P)
  · rw [show Open.divisor i g.C - Open.divisor i H = Open.divisor i (g.C-H) by ext; rfl]
    exact qprincipal_open i g.scaling
  · obtain ⟨r,hp,hr⟩ := g.reserve
    refine ⟨r,hp,fun P => ?_⟩
    rw [frac]
    exact hr (Open.prime i P)
  · rw [← upper]
    intro P
    rw [frac]
    exact g.upper_small (Open.prime i P)

end BCHM.Graphs
end
