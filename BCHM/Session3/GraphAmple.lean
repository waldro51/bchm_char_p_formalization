module

public import BCHM.Session3.CoordinateResolution
import BCHM.Session3.GStepsUpper
import BCHM.Session3.AmpleModels
import BCHM.Session3.SpreadRank
import BCHM.Session3.ZeroSlopes
import BCHM.Session3.ValRegular
import BCHM.Session2.ResolutionComposite
import BCHM.Session4.ExPullback
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith

/-! An ample divisor exceptional over the source. The pullback of the
polarization is nef over W and cancels the contribution of the old floor.
The adjustment is made over W before restricting to the graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session5 Session3.Zero
variable {k : Type u} [Field k] {X W M : Variety k}

private theorem rational_cartier {A : Divisor X} (h : Cartier A) : RationalDiv A :=
  ratOfQC ⟨1,one_pos,by simpa using h⟩

private theorem cancel_floor [IsAlgClosed k]
    (a : Modification X W) (c : Modification M X) (hx : IsNormal X.S)
    (hm : IsNormal M.S) (S : Prime X) (H J : Divisor M)
    (hs : Ample a.f (-S.divisor)) (hj : Cartier J) (ha : Ample c.f (-J))
    (he : ∀ Q : Prime M, J Q ≠ 0 ↔ Exceptional c Q)
    (hc : Cartier H) (hn : ∀ C : Curve M, C.Vertical (c.f ≫ a.f) → 0 ≤ degree C H)
    (hpush : ∃ m : ℝ, 0 < m ∧ PushesTo c H (m • S.divisor)) :
    ∃ A : Divisor M, AmpleCartier (c.f ≫ a.f) A ∧ PushesTo c A 0 := by
  obtain ⟨m,hpos,hH⟩ := hpush
  obtain ⟨Q,hQ⟩ := (c.primeOver hx S).exists
  obtain ⟨z,hz⟩ := rational_cartier hc Q
  rw [hH S Q hQ] at hz
  have hzm : m = (z : ℝ) := by simpa [Prime.divisor] using hz
  have hrat {T : Variety k} {D : Divisor T} (h : RationalDiv D) : RationalDiv (-D) := by
    simpa using rat_scale h (-1)
  obtain ⟨n,_,hS⟩ := Session3.Models.ampleMultiple (hrat (rat_prime S)) hs
  obtain ⟨j,_,hJ⟩ := Session3.Models.ampleMultiple (hrat (rational_cartier hj)) ha
  obtain ⟨P,hP,hP'⟩ := hS.1.pull hx c
  let b := Resolution.compose a c
  obtain ⟨N,hN⟩ := Resolution.ample_composite a c b rfl hx hm _ P _ hS hP' hJ
    (fun x => by
      obtain ⟨U,f,hu,hf,hu'⟩ := hS.1 x
      exact ⟨U,f,hu,hf,hu',fun R hR =>
        (hP R).unique ((show EquationOn _ U f from ⟨hf,hu'⟩).pullCoeff c R hR) hx⟩)
  let q : ℚ := N*n/z
  have hq : (q : ℝ) = (N:ℝ)*n/m := by simp [q,hzm]
  have hq0 : 0 ≤ (q : ℝ) := by rw [hq]; positivity
  have hnef : Nef b.f ((q:ℝ) • H) := by
    have hr := realCartier hc
    apply (nefCurveCriterion b.f b.projective hm _ (realSmul hr _)).mpr
    intro C hv
    rw [degree_smul hm C hr]
    exact mul_nonneg hq0 (hn C hv)
  have hamp := ampleAddNef b.f b.projective hm _ _ (ampleOfCartier hN) hnef
  obtain ⟨r,_,hr⟩ := Session3.Models.ampleMultiple
    (ratAdd (rational_cartier hN.1) (rat_scale (rational_cartier hc) q)) hamp
  refine ⟨_,hr,fun T R hR => ?_⟩
  have h0 : J R = 0 := by_contra fun h => (he R).mp h (by rw [hR];exact T.property)
  have hm' : (q:ℝ) * m = (N:ℝ) * n := by rw [hq,div_mul_cancel₀ _ hpos.ne']
  simp only [Finsupp.smul_apply,Finsupp.add_apply,Finsupp.neg_apply,h0,
    hP.pushesTo hx hm T R hR,hH T R hR,nsmul_eq_mul,smul_eq_mul,Finsupp.zero_apply]
  rw [← mul_assoc (q:ℝ),hm']
  ring

theorem CoordinateResolution.ample_exceptional [IsAlgClosed k]
    {a : Modification X W} {D : Prime W} {F : Finset X.F} {R : CoordinateGraph a D F}
    {A : Finset (Divisor X)} {I : Finset R.Z.S.IdealSheafData} (T : CoordinateResolution R A I)
    {K B : Divisor X} {S : Prime X} (ha : NegativeFloor a K S B) (hD : a.f S.val = D.val) :
    ∃ G : Divisor T.M, AmpleCartier (T.c.f ≫ a.f) G ∧ PushesTo T.c G 0 := by
  obtain ⟨_,hplt,_,_,_,hs,hc,_,hneg,_⟩ := ha
  have hx := hplt.1.2.1.1
  obtain ⟨H,hH,hcart⟩ := R.ample.1.pull R.normal T.d
  have hp := R.push_polarization hx hc.2.1 hs hD T.c T.d T.comm
    (hH.pushesTo R.normal T.reg.normal)
  refine cancel_floor a T.c hx T.reg.normal S H T.J hneg T.cartier T.ample T.full hcart ?_ hp
  intro C hv
  rw [T.comm] at hv
  rcases graphDegree T.d R.b T.reg.normal R.normal R.ample
    (restrict_basis_pull T.d T.reg.normal R.normal R.ample.1 hH) C hv with h | h
  · exact h.2.ge
  · exact zero_le_one.trans h

end BCHM.Graphs
end
