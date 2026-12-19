module
public import BCHM.Session3.GraphRestart
import BCHM.Session3.GraphSlope
public import BCHM.Session3.GMainOpenWall
import BCHM.Session3.GMainDirection
import BCHM.Session3.SpreadRank
import BCHM.Session3.GStepsUpper
import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session5.Vertices
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Retaining the upper boundary, charged floor and reserved scaling
divisor on an arbitrary open of the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U V W Z : Variety k}
    {π : X.S ⟶ Z.S} {a : Modification X W} {K B H E : Divisor X} {v : ℝ}

private theorem fraction_open (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (D : Divisor X) (P : Prime Y) :
    Fraction (Open.divisor i D) P = Fraction D (Open.prime i P) := by
  simp only [Fraction,Finsupp.filter_apply]
  split_ifs <;> simp_all [Open.coeff]

theorem FloorStart.restrict (g : FloorStart a K B H E v)
    (d : Modification Y V) (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (he : i ≫ a.f = d.f ≫ j)
    (hr : Set.range i = a.f ⁻¹' Set.range j)
    (hy : IsNormal Y.S) (hf : QFactorial X) (hf' : QFactorial Y) :
    ∃ R : FloorStart d (Open.divisor i K) (Open.divisor i B)
      (Open.divisor i H) (Open.divisor i E) v, R.G = Open.divisor i g.G ∧
      R.C = Open.divisor i g.C ∧ R.E = Open.divisor i g.E := by
  have upper : Open.divisor i (g.G+v • g.C) =
      Open.divisor i g.G+v • Open.divisor i g.C := by ext; rfl
  have hpr := qprincipal_open i g.principal
  have hsc := qprincipal_open i g.scaling
  have hu := Open.dlt i hi hy hf hf' g.upper g.upper.1.1 le_rfl
  rw [upper] at hu
  refine ⟨⟨Open.divisor i g.G,Open.divisor i g.E,Open.divisor i g.C,Open.divisor i g.A,
    Open.dlt i hi hy hf hf' g.pair g.pair.1.1 le_rfl,
    fun Q => g.rat (Open.prime i Q),?_,fun Q => g.nonneg (Open.prime i Q),
    fun Q => g.support (Open.prime i Q),fun Q => g.base (Open.prime i Q),
    fun Q => g.floors (Open.prime i Q),Open.ample i j he hr g.ample,
    fun Q => g.positive (Open.prime i Q),?_,fun Q => g.rational (Open.prime i Q),?_,
    fun Q => g.effective (Open.prime i Q),fun Q => g.rc (Open.prime i Q),?_,hu,?_⟩,
    rfl,rfl,rfl⟩
  · rwa [show Open.divisor i K + Open.divisor i g.G - Open.divisor i g.E =
      Open.divisor i (K+g.G-g.E) by ext; rfl]
  · intro P
    rw [fraction_open]
    exact g.small (Open.prime i P)
  · rwa [show Open.divisor i g.C - Open.divisor i H =
      Open.divisor i (g.C-H) by ext; rfl]
  · obtain ⟨r,hp,hr⟩ := g.reserve
    refine ⟨r,hp,fun P => ?_⟩
    rw [fraction_open]
    exact hr (Open.prime i P)
  · rw [← upper]
    intro P
    rw [fraction_open]
    exact g.upper_small (Open.prime i P)

theorem FloorStart.restart (g : FloorStart a K B H E v)
    (hf : QFactorial X) (φ : BirationalContraction π) (s : Stage W)
    (b : Modification φ.Y W) (h : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    {L F C' : Divisor φ.Y} (hf' : QFactorial φ.Y) (hpair : Dlt L F)
    (he : s = ⟨φ.Y,b.f,b.projective,hf',L,F,C',hpair⟩)
    (hL : TransformsTo φ K L) (hF : TransformsTo φ g.G F)
    (hn : Negative φ (K+g.G) (L+F)) (hc : EqualPulls φ g.C C') :
    Restart s v := by
  subst s
  have hx := g.pair.1.2.1.1
  obtain ⟨A,hA,_⟩ := transformUnique hx φ g.A
  obtain ⟨M,N,hM,hN,hle⟩ :=
    graph_upper_comparison φ hx g.pair.1.2.1.2.2 hn hc v
  refine ⟨X,φ.W,a.f,φ.a,φ.b,K,g.G+v • g.C,g.A,A,φ.normalW,a.projective,hf,g.upper,h,
    fun E hE hE' => hE (φ.noExtraction E hE'),hL,?_,⟨M,N,?_,hN,hle⟩,g.positive,
    Session5.qcOfRat hf g.rational,g.ample,g.upper_small,hA,transform_fraction φ hA hF g.small⟩
  · change TransformsTo φ (g.G+v • g.C) (F+v • C')
    intro E P Q hp hq
    simp only [Finsupp.add_apply,Finsupp.smul_apply,hF E P Q hp hq,
      hc.transform hx E P Q hp hq]
  · rwa [← add_assoc]

variable {p n : ℕ} [CharP k p]

theorem charged_upper (len : LengthOn X)
    {C : Divisor X} (heq : QPrincipal (C-H)) (hF : FloorForm a.f B (K+B) E) (n : ℕ) (hn : topologicalKrullDim X.S = n)
    (hf : QFactorial X) (h : Dlt K B) (d : Modification X Z) (b : Modification Z W)
    (he : d.f ≫ b.f = a.f) (hz : IsNormal Z.S)
    {A : Divisor Z} (ha : AmpleCartier b.f A) (hh : PullsTo d A H)
    (hnef : Nef d.f (K+B)) (v : ℝ) (hv : 2*((n:ℝ)-1) ≤ v) :
    Nef a.f (K+B+v • C) := by
  have hx := h.1.2.1.1
  have hr := restrict_basis_pull d hx hz ha.1 hh
  have hF' : FloorForm (d.f ≫ b.f) B (K+B) E := by rw [he]; exact hF
  have hu := graphUpperOfLength len n hn hf d b K B H h hz hnef hr.2.1 A ha hr
    (fun _ hα => hF'.negative hx hf hα.1)
  have rc := realCartierOfFactorial hf
  have hnum := num_of_qprincipal hx hf a.f _ _ heq
  apply (nefCurveCriterion _ a.projective hx _ (rc _)).mpr
  intro T ht
  have ht' : T.Vertical (d.f ≫ b.f) := he.symm ▸ ht
  have hle : 0 ≤ degree T H := by
    rcases graphDegree d b hx hz ha hr T ht' with ⟨_,h0⟩ | hp'
    · exact h0.ge
    · exact zero_le_one.trans hp'
  rw [he] at hu
  have hh' := (nefCurveCriterion _ a.projective hx _ (rc _)).mp hu T ht
  rw [linearDegree hx T _ _ _ (rc _) (rc _)] at hh'
  rw [linearDegree hx T _ _ _ (rc _) (rc _),degree_eq hx (rc _) (rc _) hnum ht]
  exact hh'.trans (add_le_add_right (mul_le_mul_of_nonneg_right hv hle) _)

theorem FloorStart.form (g : FloorStart a K B H E v)
    (hf : QFactorial X) (hs : ∀ P : Prime X, 0 < E P → B P = 1)
    (π : X.S ⟶ U.S) : FloorForm π g.G (K+g.G) g.E := by
  exact ⟨g.nonneg,fun P h => (g.floors P).mpr (hs P ((g.support P).mp
    (lt_of_le_of_ne (g.nonneg P) h.symm))),
    num_of_qprincipal g.pair.1.2.1.1 hf π _ _ g.principal⟩

/-- Start the marked program over the point blowup, using an ample
scaling class drawn from the fractional boundary. -/
theorem FloorStart.first (g : FloorStart a K B H E v)
    (hp : p.Prime) (input : GraphWallInput k p n) (hzero : ZeroFloorInput k p n)
    (hi : LargerBases k n 0) (d : Modification X Z) (e : Modification Z W)
    (he : d.f ≫ e.f = a.f) (hz : IsNormal Z.S) (z : W.S)
    (hcl : IsClosed ({z} : Set W.S)) (hf : QFactorial X) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (hs : ∀ P : Prime X, 0 < E P → B P = 1)
    (hfloor : ∀ P : Prime X, a.f P.val = z → B P = 1)
    (L : Divisor Z) (hL : Cartier L) (hpos : 0 ≤ L) (hl : BCHM.support L = e.f ⁻¹' {z})
    (stop : Discard.Terminates e.f z p n) :
    ∃ (D : Divisor X) (A : Discard.History e.f z p n
      ⟨X,d.f,d.projective,hf,K,g.G,D,g.pair⟩), Nef A.T.stage.π A.T.stage.D := by
  have hx := g.pair.1.2.1.1
  have ha : AmpleFraction d.f g.G :=
    ⟨g.A,g.positive,graph_ample_over d e hx hf (by rw [he];exact g.ample),g.small⟩
  obtain ⟨D,u,hD,hD',hδ,hu,hupper⟩ := fractional_scaling_start d hx K g.G
    g.pair.1.2.1.2.2 g.rat ha
  let s : Stage Z := ⟨X,d.f,d.projective,hf,K,g.G,D,g.pair⟩
  have hrat : RationalDiv D := Session5.ratOfQC ⟨1,one_pos,by simpa using hD.1⟩
  refine ⟨D,Discard.marked_endpoint (s := s) hp input hzero hi e.projective
    (Resolution.surjective e z) g.rat hrat (g.form hf hs d.f) d rfl hz hd hn
    u hu hupper hD' hδ hD ha ?_ hcl L hL hpos hl stop⟩
  intro P hP
  apply (g.floors P).mpr
  exact hfloor P (by rw [← he,Scheme.Hom.comp_apply]; exact hP)

end BCHM.Graphs
end
