module
public import BCHM.Session3.GraphCommon
public import BCHM.Session3.GraphScaling
import BCHM.Session5.Vertices
import BCHM.Session4.ExPullback
import BCHM.Numerical

/-! Changing the base of a graph program. The comparison of upper
adjoints follows by adding a common pullback to the two lower adjoints. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z W : Variety k}
  {π : X.S ⟶ Z.S} {C H K B : Divisor X} {v : ℝ}

theorem graph_ample_over (a : Modification X Z) (b : Modification Z W)
    (hx : IsNormal X.S) (hf : QFactorial X) {A : Divisor X}
    (h : Ample (a.f ≫ b.f) A) : Ample a.f A := by
  have hi : Cone a.f ⊆ Cone (a.f ≫ b.f) := by
    apply closure_mono
    rintro α ⟨n,T,r,ht,he⟩
    exact ⟨n,T,r,fun i => ⟨fun x y => congrArg b.f ((ht i).1 x y),(ht i).2⟩,he⟩
  apply (ampleConeCriterion a.f a.projective hx A (realCartierOfFactorial hf _)).mpr
  exact fun α hα => (ampleConeCriterion _ (composeModification a b).projective hx A
    (realCartierOfFactorial hf _)).mp h α (hi hα)

/-- Carry the nonnegative scaling divisor and its reserved fraction
to an arbitrary contraction. -/
theorem transform_reserve (φ : BirationalContraction π) {G F : Divisor φ.Y}
    (hc : TransformsTo φ C G) (hb : TransformsTo φ B F)
    (h : 0 ≤ C) (hr : ∃ r : ℝ, 0 < r ∧ r • C ≤ Fraction B) :
    0 ≤ G ∧ ∃ r : ℝ, 0 < r ∧ r • G ≤ Fraction F := by
  obtain ⟨r,hp,hr⟩ := hr
  refine ⟨fun Q => ?_,r,hp,transform_fraction φ ?_ hb hr⟩
  · obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (by rw [hJ];exact Q.property)⟩
    exact (h P).trans_eq (hc J P Q rfl hJ).symm
  · intro E P Q he he'
    simp only [Finsupp.smul_apply,hc E P Q he he']

theorem graph_upper_comparison (φ : BirationalContraction π) (hx : IsNormal X.S)
    {D : Divisor X} {D' C' : Divisor φ.Y} (hd : RCartier D)
    (hn : Negative φ D D') (hc : EqualPulls φ C C') (v : ℝ) :
    ∃ M N, PullsTo φ.a (D+v • C) M ∧ PullsTo φ.b (D'+v • C') N ∧ N ≤ M := by
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx φ.normalW φ.a D hd
  obtain ⟨N,hN,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b D' hn.1.1
  obtain ⟨J,hJ,hJ'⟩ := hc
  have hle : N ≤ M := by
    intro Q
    obtain ⟨x,y,hx',hy',hle,_⟩ := hn.1.2 Q
    rw [(hN Q).unique hy' φ.normal,(hM Q).unique hx' hx]
    exact hle
  exact ⟨_,_,pullbackLinear φ.a D C M J hM hJ v,
    pullbackLinear φ.b D' C' N J hN hJ' v,add_le_add_left hle _⟩

theorem GraphStart.restart {a : Modification X W} (g : GraphStart a K B H v)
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

end BCHM.Graphs
end
