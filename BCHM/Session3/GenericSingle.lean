module
public import BCHM.Session3.GenericPatch
import BCHM.Session3.GraphAvoid
import BCHM.Session3.GMainFailure
import BCHM.Session3.ZeroSlopes
import BCHM.Session4.ExPullback
import BCHM.Session5.Vertices
import BCHM.Session2.ResolutionProduct

/-! Remove the fractional part at a prescribed failure. The comparison
of the two adjoints uses only the one-dimensional numerical space.
The map to the smooth base and the failing point are unchanged. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Zero Session4 Session5
variable {k : Type u} [Field k] {X W U Y T : Variety k} {p : ℕ}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
  {c : Modification Y T} {K B : Divisor Y} {g : W.S ⟶ U.S}

theorem OverGenericPoint.restrict (C : OverGenericPoint R E g c K B) (J : Window c K B)
    (hf : QFactorial Y) (hj : J.j J.x = C.x) :
    Nonempty (OverGenericPoint R E g J.b (Open.divisor J.i K) (Open.divisor J.i B)) := by
  obtain ⟨Z,hZ⟩ := C.patch.restrict_map J
  refine ⟨⟨Z,?_,J.x,?_,J.fails_at hf⟩⟩
  · rw [hZ,Category.assoc,C.overK,J.hj]
  · rw [hZ,Scheme.Hom.comp_apply,hj,C.horizontal]

variable [IsAlgClosed k]

theorem Data.change (d : Data p c K B)
    (desc : ∀ A, QCartier A → NumEq c.f A 0 → Descends c.f A)
    {G : Divisor Y} (hg : RationalDiv G) (hn : Ample c.f (-(K+G)))
    {x : T.S} (hx : FailsAt c K B x) : FailsAt c K G x := by
  have hy := d.dlt.1.2.1.1
  have rc := realCartierOfFactorial d.fac
  obtain ⟨C,hv,hneg,hzero⟩ := negative_test c hy d.fac d.rank
  have hK := ratOfCanonical d.dlt.1.2.1.2.1
  have hA := ratAdd hK d.rat
  have hA' := ratAdd hK hg
  obtain ⟨r,hr⟩ := ratDegree hy d.fac hA C
  obtain ⟨s,hs⟩ := ratDegree hy d.fac hA' C
  have hr' : r < 0 := by exact_mod_cast (show (r : ℝ) < 0 by rw [← hr]; exact hneg _ d.neg)
  have hs' : s < 0 := by exact_mod_cast (show (s : ℝ) < 0 by rw [← hs]; exact hneg _ hn)
  have hrat := rat_sub hA (rat_scale hA' (r/s))
  have hd := desc _ (qcOfRat d.fac hrat) (hzero _ (by
    rw [degreeSub hy C (rc _) (rc _),Session1.degree_smul hy C (rc _),Rat.cast_div,← hr,← hs,
      div_mul_cancel₀ _ (hneg _ hn).ne,sub_self]))
  exact Discard.transfer_failure c hy d.contraction.2.1 d.fac hA hA'
    (Rat.cast_pos.mpr (div_pos_of_neg_of_neg hr' hs')) hd hx

structure BareOver (R : CoordinateGraph a D F) (E : SlopeEquations a D F)
    (g : W.S ⟶ U.S) where
  Y : Variety k
  T : Variety k
  c : Modification Y T
  affine : IsAffine T.S
  K : Divisor Y
  B : Divisor Y
  C : OverGenericPoint R E g c K B
  P : Prime Y
  unique : ∀ Q, B Q = 1 → Q = P
  data : NegativeFloor c K P 0
  slope : ∃ q : ℚ, Slope K P 0 q
  fail : FailsAt c K P.divisor C.x

theorem OverGenericPoint.single (C : OverGenericPoint R E g c K B)
    (d : Data p c K B) (ha : IsAffine T.S)
    (P : Prime Y) (hp : B P = 1) (hn : Ample c.f (-P.divisor))
    (hu : ∀ Q, B Q = 1 → Q = P)
    (desc : ∀ A, QCartier A → NumEq c.f A 0 → Descends c.f A) :
    Nonempty (BareOver R E g) := by
  let Z := C.patch
  let b := Resolution.compose R.b Z.d
  have hw := E.pair.1.2.1.1
  have ho (Q : Prime Y) := R.not_pole hw Z.d (Z.i Q.val) (Z.clear _)
  have hred (Q : Prime Y) (h : Q ≠ P) := Z.ordinary Q (fun hQ => h (hu Q hQ))
  obtain ⟨V,t,m,ht,ht0,hm,hv,he⟩ := Z.patch
  obtain ⟨q,hq⟩ := E.bare b Z.normal Z.i Z.hi d.dlt.1.2.1.1
    d.dlt.1.2.1.2.1 P hred ho (fun Q => hv Q.val) t ht0 m hm he
    (R.regular_away Z.d (Open.prime Z.i P) (Z.clear P.val) t ht)
  have hneg := hq.negative c d.fac (bare_plt d P hp) d.small d.contraction d.rank hn
  have ham : Ample c.f (-(K+P.divisor)) := by simpa using hneg.2.2.2.2.2.2.2.2.2
  exact ⟨⟨Y,T,c,ha,K,B,C,P,hu,hneg,⟨q,hq⟩,d.change desc (rat_prime P) ham C.fail⟩⟩

end BCHM.Graphs.Reduction
end
