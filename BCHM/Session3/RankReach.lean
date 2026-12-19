module
public import BCHM.Session3.RankPolar
public import BCHM.Session3.RankSurjective
public import BCHM.Session3.RankDescent
public import BCHM.Session3.RankGround
public import BCHM.Session4.GroundPositive
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

/-! The one-dimensional quotient modulo exceptional divisors persists
over algebraically closed field extensions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4 Session4.Ground Session3.Rank NV.ScalarExtension
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X W : Variety k} {Y Z : Variety Ω}
  (R : Change X Y) (C : Change W Z)
  (a : Modification X W) (b : Modification Y Z)

theorem ground_match (h : R.f ≫ a.f = b.f ≫ C.f) {P : Divisor Y} (hp : RCartier P) :
    ∃ D : Divisor X, RCartier D ∧ NumEq b.f P (R.pull D) := by
  let e := algebraMap k Ω
  let B : ScalarDivisors R.f R.sourceNormal R.normal :=
    ⟨R.pull,fun _ hd => cartier (R.frames _) hd,
      fun _ hd => extended_sheaf R.sourceNormal R.normal R.generic hd (R.frames _)⟩
  exact match_real R.sourceNormal R.normal B
    (fun {_} hP => match_cartier fibre_open R.sourceNormal R.normal a.projective
      C.f R.square C.square h b.projective B (descend_line e R.f R.square) hP) hp

theorem ground_zero (h : R.f ≫ a.f = b.f ≫ C.f) {L : Divisor X}
    (hl : RCartier L) (he : ∀ T : Curve X, T.Vertical a.f → degree T L = 0)
    (T : Curve Y) (ht : T.Vertical b.f) : degree T (R.pull L) = 0 := by
  obtain ⟨H,hh,_⟩ := effectiveAmple R.sourceNormal a.projective
  have ham : Ample a.f H := ⟨0,fun _ => 1,fun _ => H,fun _ => ⟨one_pos,hh⟩,by simp⟩
  have aux (r : ℝ) : 0 ≤ r * degree T (R.pull L) := by
    have hnef : Nef a.f (r • L) := by
      apply (nefCurveCriterion _ a.projective R.sourceNormal _ (realSmul hl r)).mpr
      intro D hd
      rw [degree_smul R.sourceNormal D hl,he D hd,mul_zero]
    have hn := Ground.nef R a.projective b.projective h ham hnef
    rw [map_smul] at hn
    rw [← degree_smul R.normal T (R.real hl)]
    exact (nefCurveCriterion _ b.projective R.normal _ hn.1).mp hn T ht
  linarith [aux 1,aux (-1)]

theorem Polarized.extend (h : R.f ≫ a.f = b.f ≫ C.f)
    {J : Divisor W} (hs : Polarized a J) : Polarized b (C.pull J) := by
  intro P hp
  obtain ⟨D,hd,hD⟩ := ground_match R C a b h hp
  obtain ⟨r,L,hL,hp'⟩ := hs D hd
  refine ⟨r,R.pull L,?_,?_⟩
  · have hL' : RCartier L := by simpa only [sub_sub_cancel] using realSub hd hL.1
    refine ⟨realSub hp (R.real hL'),fun T ht => ?_⟩
    have hz := ground_zero R C a b h hL.1 hL.2 T ht
    rw [map_sub,degreeSub R.normal T (R.real hd) (R.real hL')] at hz
    rw [degreeSub R.normal T hp (R.real hL'),degree_eq R.normal hp (R.real hd) hD ht]
    exact hz
  · rw [← map_smul]
    exact Ground.push C R a b h hp'

end BCHM.Graphs
end
