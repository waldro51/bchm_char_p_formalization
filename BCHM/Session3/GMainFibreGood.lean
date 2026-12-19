module
public import BCHM.Session3.GMainFailure
public import BCHM.Session3.GMainHistory
public import BCHM.Session3.GraphClean
import BCHM.Session4.RealLength
import BCHM.Session4.ExPullback
import BCHM.Session3.GStepsSupport
import BCHM.Session3.ZeroCase
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Over the marked fibre, the vertical point divisor prevents failure at
a contraction with nonpositive floor degrees. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session1 Session3 Session3.Zero Session4
variable {k : Type u} [Field k] {W U : Variety k} {f : W.S ⟶ U.S} {z : U.S}
    {p n : ℕ} {s : Stage W} (A : History f z p n s)

theorem History.prime (Q : Prime A.T.stage.X) :
    ∃ P : Prime s.X, A.j (A.T.stage.π Q.val) = s.π P.val ∧
      A.T.stage.B Q = s.B P ∧ A.T.stage.C Q = s.C P := by
  obtain ⟨u,i,hu,he,hi,hπ,_,_,hb,hc⟩ := A.restricts
  change u ≫ 𝟙 W.S = A.j at he
  rw [Category.comp_id] at he
  obtain ⟨J,hJ⟩ := (A.T.φ.b.primeOver A.T.φ.normal Q).exists
  let R : Prime A.start.X :=
    ⟨A.T.φ.a.f J.val,A.T.φ.noExtraction J (by rw [hJ];exact Q.property)⟩
  refine ⟨Open.prime i R,?_,(A.T.boundary J R Q rfl hJ).trans (((Open.proper i).mp hb).2 R),
    (A.T.scaling J R Q rfl hJ).trans (((Open.proper i).mp hc).2 R)⟩
  change _ = (i ≫ s.π) R.val
  change i ≫ s.π = A.start.π ≫ u at hπ
  rw [hπ,Scheme.Hom.comp_apply,he]
  change _ = A.j ((A.T.φ.a.f ≫ A.start.π) J.val)
  rw [A.T.φ.overBase,Scheme.Hom.comp_apply,hJ]

theorem History.rat (hb : RationalDiv s.B) (hc : RationalDiv s.C) :
    RationalDiv A.T.stage.B ∧ RationalDiv A.T.stage.C := by
  constructor
  · intro Q
    obtain ⟨P,_,he,_⟩ := A.prime Q
    exact he.symm ▸ hb P
  · intro Q
    obtain ⟨P,_,_,he⟩ := A.prime Q
    exact he.symm ▸ hc P

variable [IsAlgClosed k]

theorem History.form {E : Divisor s.X} (h : FloorForm s.π s.B s.D E) :
    ∃ F : Divisor A.T.stage.X, FloorForm A.T.stage.π A.T.stage.B A.T.stage.D F := by
  obtain ⟨u,i,hu,he,hi,hπ,_,hk,hb,_⟩ := A.restricts
  have hi' := Shrink.overK he hπ
  let G := Open.divisor i E
  obtain ⟨F,hF,_⟩ := transformUnique A.start.pair.1.2.1.1 A.T.φ G
  have ho : NumEq A.start.π A.start.D G := by
    refine ⟨realCartierOfFactorial A.start.fac _,fun C hv => ?_⟩
    have e : A.start.D - G = Open.divisor i (s.D-E) := by
      ext P
      simp only [Stage.D,Finsupp.sub_apply,Finsupp.add_apply,G,Open.coeff,
        ((Open.proper i).mp hk).2,((Open.proper i).mp hb).2]
    rw [e,degree_open s.pair.1.2.1.1 A.start.pair.1.2.1.1 i hi' C _ h.num.1]
    exact h.num.2 _ (vertical i hi' u hπ hv)
  have hh (Q : Prime A.T.stage.X) : 0 ≤ F Q ∧ (F Q ≠ 0 → A.T.stage.B Q = 1) := by
    obtain ⟨J,hJ⟩ := (A.T.φ.b.primeOver A.T.φ.normal Q).exists
    let R : Prime A.start.X :=
      ⟨A.T.φ.a.f J.val,A.T.φ.noExtraction J (by rw [hJ];exact Q.property)⟩
    rw [hF J R Q rfl hJ]
    refine ⟨h.effective (Open.prime i R),fun hR => ?_⟩
    exact (A.T.boundary J R Q rfl hJ).trans ((((Open.proper i).mp hb).2 R).trans
      (h.floor (Open.prime i R) hR))
  refine ⟨F,fun Q => (hh Q).1,fun Q => (hh Q).2,?_⟩
  refine numerical_transform A.start.π A.start.pair.1.2.1.1 (φ := A.T.φ) A.T.fac ?_ hF ho
  intro J P Q hp hq
  exact congrArg₂ (· + ·) (A.T.canonical J P Q hp hq) (A.T.boundary J P Q hp hq)

theorem History.fibre_divisor (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (H : Divisor W) (hH : Cartier H) (he : 0 ≤ H) (hs : support H = f ⁻¹' {z})
    (F : GraphFailure A.T.stage) :
    ∃ G : Divisor A.T.stage.X, support G = (A.T.stage.π ≫ A.j ≫ f) ⁻¹' {z} ∧
      ∀ P, G P ≠ 0 → A.T.stage.B P = 1 ∧ F.ray P.divisor = 0 := by
  have := A.openImage
  let L := Open.divisor A.j H
  have hL : Cartier L := Open.cartier _ hH
  have hpos : 0 ≤ L := fun P => he (Open.prime _ P)
  obtain ⟨b,hb⟩ := A.T.modification A.b A.base_map
  have hx := A.T.stage.pair.1.2.1.1
  have rc := realCartierOfFactorial A.T.fac
  obtain ⟨G,hG,_⟩ := pullbackExists A.normal hx b L (realCartier hL)
  have hsup : support G = (A.T.stage.π ≫ A.j ≫ f) ⁻¹' {z} := by
    rw [pull_support_eq A.normal hx ⟨1,one_pos,by simpa using hL⟩ hpos hG,hb]
    unfold L
    rw [Open.support_divisor,hs]
    rfl
  have hz : F.ray G = 0 := by
    have h (C : Curve A.T.stage.X) (hv : C.Vertical A.T.stage.π) :
        degree C G = degree C 0 := by
      rw [degreeZero hx]
      exact degreePullConstant b A.normal hx C (by rw [hb];exact hv) (realCartier hL) hG
    rw [cone_eq (rc _) (rc _) h F.extremal.1]
    simpa using coneSmul hx (rc (0 : Divisor A.T.stage.X)) 0 F.extremal.1
  have hunit (P : Prime A.T.stage.X) (hP : G P ≠ 0) : A.T.stage.B P = 1 := by
    obtain ⟨Q,hπ,hB,_⟩ := A.prime P
    apply hB.trans
    apply hfloor
    rw [← hπ]
    have hmem := support_of_coeff hP
    rw [hsup] at hmem
    exact hmem
  have hform : FloorForm A.T.stage.π A.T.stage.B G G :=
    ⟨effectivePullback b A.normal hx L G (realCartier hL) hpos hG,hunit,rc _,
      fun C _ => by rw [sub_self,degreeZero hx]⟩
  refine ⟨G,hsup,fun P hP => ⟨hunit P hP,?_⟩⟩
  refine le_antisymm (F.nonpos P (hunit P hP)) (le_of_not_gt fun h => hP ?_)
  exact hform.vanish hx A.T.fac F.extremal.1 hz F.nonpos h

/-- No point of the marked fibre is a failure. The closed image of the
bad locus can therefore be discarded from the base of the entire program. -/
theorem History.good_open [CharP k p] (hp : p.Prime) (hzero : ZeroFloorInput k p n)
    (hi : LargerBases k n 0) (hf : ProjectiveOver f)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (H : Divisor W) (hH : Cartier H) (he : 0 ≤ H) (hs : support H = f ⁻¹' {z})
    (F : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B) :
    ∃ O : U.S.Opens, z ∈ O ∧ ∀ y : F.T.S, f (A.j (F.q y)) ∈ O →
      ¬FailsAt F.f A.T.stage.K A.T.stage.B y := by
  obtain ⟨G,hG,hunit⟩ := A.fibre_divisor hfloor H hH he hs F
  obtain ⟨S,hS,hn⟩ := F.crosses
  let bad := {y : F.T.S | FailsAt F.f A.T.stage.K A.T.stage.B y}
  have hbad : IsClosed bad := failureClosed F.f _ _
  have : IsProper F.q := isProper_of_isProjectiveMorphism _ F.proj.1
  have hoff : ∀ b ∈ F.q '' bad, f (A.j b) ≠ z := by
    rintro _ ⟨y,hy,rfl⟩ heq
    obtain ⟨x,rfl⟩ := Resolution.surjective F.f y
    have hx : x ∈ support G := by
      rw [hG,← F.overBase]
      exact heq
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hb,hz⟩ := hunit P (Finsupp.mem_support_iff.mp hP)
    obtain ⟨O,hO,hgood⟩ := isolated hp A.range A.dim hi F.f A.T.stage.pair A.T.fac hr
      F.contraction F.small F.rank F.negative S hS (F.anti S hn) F.curves F.descend_num (F.f.f x)
    exact avoid_dimension hp A.range F.f A.T.fac F.small F.contraction F.rank A.T.stage.K A.T.stage.B
      A.T.stage.pair F.negative hr S P hS (F.anti S hn) hb
      (trivial_on_ray F.f A.T.fac F.curves hz) _ hy ⟨x,hxP,rfl⟩ O hO hgood F.descend_num
      (hzero.atDim A.dim)
  obtain ⟨O,hO,hgood⟩ := away_base A.model hf _ (F.q.isClosedMap _ hbad) hoff
  exact ⟨O,hO,fun y hy hy' => hgood _ ⟨y,hy',rfl⟩ hy⟩

end BCHM.Graphs.Discard
end
