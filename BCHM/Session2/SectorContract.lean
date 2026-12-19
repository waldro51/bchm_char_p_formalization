module

public import BCHM.Types.Induction
public import BCHM.Session2.SectorPass
public import BCHM.Session2.ComparisonWall
import BCHM.Session2.WallContraction
import BCHM.Session2.WallInterior
import BCHM.Session2.ResolutionWall
import BCHM.Session2.WallAffine
import BCHM.Session2.WallValues
import BCHM.Session4.ExDimension
import BCHM.Session1.EffectiveDegree

/-! Contraction at and beyond the zero ray. At the zero ray we use both
charts. At every later ray a positive intersection with the next component
puts every nontrivial fibre in the affine chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart WallStart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {G : Cut C}
  {m : ℕ} {F : Fan m} {i w : Fin m} {T R U : FanModel F W}
  {p : ℕ} [CharP k p]

theorem contract (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (range : InRange p X) (s : Status D T w i.castSucc) :
    ∃ A : Datum T i, A.H = Sector.polar F w T.E i := by
  have hdim : InRange p T.Y := by
    refine ⟨range.1,?_⟩
    rw [Session4.dimensionOfModification T.f,← Session4.dimensionOfModification D.f]
    exact range.2
  obtain ⟨_,V,g,v,M,hg,hs,hc,ha,hp',hr,hl,he⟩ :=
    WallNumbers.contract hp ((Session4.dimensionOfModification T.f).trans
      ((Session4.dimensionOfModification D.f).symm.trans dim)) prior hdim F i s.test (polarRational T w i)
  exact ⟨⟨V,g,v,M,hg,⟨hs,hc,hr⟩,⟨hl,he⟩,_,⟨ha,hp'⟩,polarRational T w i,
    (effective T i).trans (wall_le T w i),polarSupport T s.order⟩,rfl⟩

private theorem locus (P : Prime X) : support P.divisor = P.locus := by
  ext x
  simp [support,Prime.divisor,Finsupp.mem_support_iff]

theorem covers (s : Status D T w i.castSucc) (hi : w.succ < i.castSucc)
    (A : Datum T i) (he : A.H = Sector.polar F w T.E i) :
    ∀ y : A.V.S, ¬IsoAt A.g.f y → y ∈ A.chart := by
  apply A.coversOfMeets
  intro Q hQ
  have hy := s.dlt.1.2.1.1
  have hv := A.proper.2.1.2.1
  have pull : PullsTo A.g A.M (Sector.polar F w T.E i) := he ▸ A.wallClass.2
  obtain ⟨hL,hE⟩ := WallNumbers.signs s.test A.g A.v hv A.comm A.wallClass.1 pull hQ
  have ht : Q.f (genericPoint Q.T.S) ∈ (T.E i.castSucc).locus := by
    by_contra h
    exact hE.not_ge (effective_degree hy Q (realCartierOfFactorial T.fac _)
      (primeEffective _) (by rw [locus]; exact h))
  have hm (x : Q.T.S) : Q.f x ∈ (T.E i.castSucc).locus :=
    ((genericPoint_specializes x).map Q.f.continuous).mem_closed isClosed_closure ht
  obtain ⟨h,hw⟩ := WallNumbers.face s.test A.g A.v hv A.comm A.wallClass.1 pull (curve_mem hQ)
  have hd := (WallNumbers.degrees s.test h hw).2
  simp only [Curve.cls,if_pos (realCartierOfFactorial T.fac _)] at hd
  have hpos : 0 < ((F.v i.castSucc).2 : ℝ) + (D.ρ:ℝ)*(F.v i.castSucc).1 := by
    have h' := s.center.later hi
    unfold slope at h'
    exact_mod_cast h'
  have hp : 0 < degree Q (T.E i.succ).divisor := hd.symm ▸ mul_pos hpos hL
  by_contra! hn
  refine hp.ne' (zeroAway hy Q _ (T.fac _ (primeIntegral _)) (fun x => ?_))
  rw [locus]
  intro h'
  apply hn x
  change Q.f x ∉ A.g.f ⁻¹' support A.M
  rw [← A.supportPull hy]
  exact awayPair _ (hm x) (.inr h')

theorem laterFG (hp : p.Prime) (hc : Retained C) (hg : G.Valid)
    (S : Side C D.S) (V : Side C D.A) (hs : G.OnSide S 0 1 C.u) (ha : G.OnSide V 1 0 C.t)
    (hr' : S.Valid) (hu : V.Valid) (b : ℕ) (hb : 0 < b)
    (hS : SourceWeight G S b) (hA : SourceWeight G V b)
    (s : Status D T w i.castSucc) (hi : w.succ < i.castSucc)
    (hR : Starts C R) (tr : Tracks R T)
    (A : Datum T i) (he : A.H = Sector.polar F w T.E i)
    (hb' : 2*(b : ℚ) < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) * slope D.ρ (F.v i.succ)) :
    FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor ∧ WallPair.AdjacentFibres A := by
  have hx := s.dlt.1.2.1.1
  have hcov := Sector.covers s hi A he
  refine ⟨?_,WallPair.adjacentFibresOfCover A hx hcov⟩
  have hq := T.fac _ (primeIntegral (T.E i.castSucc))
  have hp' : 0 < i.val := (Fin.succ_pos w).trans hi
  rcases WallChart.interiorAt hc G hg S V hs ha hr' hu b hb hS hA i hp' T hx A hR tr
      (s.center.later hi).le (s.center.later (hi.trans Fin.castSucc_lt_succ)) hcov
      with e|⟨Y,f,B,hf,_,hy,he',hc',hjets⟩
  · exact WallGeneration.ofIso A.g hx e _ hq
  have hmul : b * B.e ≤ max (F.v i.castSucc).1 (F.v i.castSucc).2 * B.d := by
    have h := hb'
    rw [← hc'] at h
    have hpos : (0 : ℚ) < B.d := by exact_mod_cast B.pos.1
    have hpos' : (0 : ℚ) < B.e := by exact_mod_cast B.pos.2
    have hlen := jetLength _ _ b (div_pos hpos hpos') h
    rw [div_div_eq_mul_div] at hlen
    exact_mod_cast ((div_lt_iff₀ hpos).mp hlen).le
  obtain ⟨n,hn⟩ := actualFromJets hp B b _ hjets hmul
  exact WallGeneration.overExceptional A.g hx A.proper.2.1.2.1 A.proper.1 _ hq f
    B.normal hy B.E he' (generatedWall B _ (hn n le_rfl))

end BCHM.Comparison.Sector
end
