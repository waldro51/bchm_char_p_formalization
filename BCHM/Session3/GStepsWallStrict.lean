module

public import BCHM.Session3.GStepsWallFrames
import BCHM.Session3.GStepsIndexBoundary
import BCHM.Session3.StratumWall
import BCHM.Session4.DirWall
import BCHM.Session4.ExPullback
import BCHM.Session2.AmbientBaseChange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The new exceptional primes on a normalized cut have a strict
discrepancy inequality. Nontriviality on the changing locus is proved
separately, since such a locus may consist entirely of small changes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Inversion
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {V : Variety k} {s t : Stage V} {v : ℝ} {w : Wall s t v}
    {P : Prime s.X} {Q : Prime t.X} {N : PrimeNormalization P} {T : PrimeNormalization Q}
    {S : Square w N T} {L Θ : Divisor N.T} {J Γ : Divisor T.T}

theorem Frames.effective (F : Frames S L Θ J Γ) : F.B ≤ F.A :=
  sub_nonneg.mp (nonneg (N := S.M) w.normal (sub_nonneg.mpr F.le) F.res)

theorem Frames.zero (F : Frames S L Θ J Γ) : (F.D-F.G) S.E = 0 := by
  obtain ⟨_,_,ha,hb⟩ := w.canonical
  rw [Finsupp.sub_apply,pullPush _ s.pair.1.2.1.1 w.normal s.pair.1.2.1.2.2 F.ha _ _ S.left,
    pullPush _ t.pair.1.2.1.1 w.normal t.pair.1.2.1.2.2 F.hb _ _ S.right,
    Finsupp.add_apply,Finsupp.add_apply,w.boundary S.E P Q S.left S.right,
    ← ha _ _ S.left,← hb _ _ S.right,sub_self]

theorem Frames.iso (F : Frames S L Θ J Γ) (hp : p.Prime) (hu : s.B P = 1)
    (x : S.M.T.S) (hx : x ∉ support (F.A-F.B)) :
    IsoAt w.f.f (w.f.f (N.ν (S.a.f x))) ∧ IsoAt w.g.f (w.g.f (T.ν (S.b.f x))) := by
  have he : S.M.ν x ∈ S.E.locus := by rw [← S.M.image]; exact ⟨_,rfl⟩
  have hh := iso_off_difference hp w F.ha F.hb F.le S.left hu he
    (fun h => hx (detects_support (N := S.M) w.normal (sub_nonneg.mpr F.le) F.zero F.res h))
  rwa [← Scheme.Hom.comp_apply S.M.ν w.a.f,← Scheme.Hom.comp_apply S.M.ν w.b.f,
    S.sq,S.sq',Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at hh

theorem Frames.strict (F : Frames S L Θ J Γ) (hp : p.Prime) (hu : s.B P = 1)
    (E : Prime S.M.T) (he : Exceptional S.a E) (hg : Order.coheight (S.b.f E.val) = 1) :
    F.B E < F.A E := by
  refine (F.effective E).lt_of_ne ?_
  intro hz
  have hx : E.val ∉ support (F.A-F.B) :=
    fun h => (Index.in_support E).mp h (by rw [Finsupp.sub_apply,hz,sub_self])
  obtain ⟨ha,hb⟩ := F.iso hp hu E.val hx
  apply he
  refine (common_codim N T w.f w.g ha hb ?_).mpr hg
  rw [← Scheme.Hom.comp_apply S.a.f N.ν,← Scheme.Hom.comp_apply S.b.f T.ν,← S.sq,← S.sq',
    ← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,
    Category.assoc S.M.ν w.a.f,Category.assoc S.M.ν w.b.f,w.comm]

theorem Frames.changed (F : Frames S L Θ J Γ) (hp : p.Prime) (hu : s.B P = 1)
    (h : ∃ x ∈ P.locus, ¬ IsoAt w.f.f (w.f.f x)) : F.B ≠ F.A := by
  intro h₀
  obtain ⟨x,hx,hn⟩ := h
  rw [← N.image] at hx
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := Resolution.surjective N.n y
  obtain ⟨r,rfl⟩ := Resolution.surjective S.a z
  exact hn (F.iso hp hu r (by simp [h₀,support])).1

def Frames.diagram (F : Frames S L Θ J Γ) (hp : p.Prime) (hu : s.B P = 1)
    (hk : KltPair L Θ) (hj : KltPair J Γ) :
    Diagram (⟨N.T,L,Θ,hk⟩ : Pair k) (⟨T.T,J,Γ,hj⟩ : Pair k) :=
  ⟨S.M.T,S.a,S.b,S.M.normal,F.K,F.canon,F.left,F.right,F.A,F.B,
    F.source,F.target,F.effective,F.strict hp hu⟩

theorem Frames.scaled (F : Frames S L Θ J Γ) (hv : 0 < v)
    (hz : s.C P = 0) {C : Divisor N.T} {C' : Divisor T.T}
    (hc : ProperRestriction N.ν s.C C) (hc' : ProperRestriction T.ν t.C C') :
    ∃ H G : Divisor S.M.T, PullsTo S.a C H ∧ PullsTo S.b C' G ∧
      F.A+v • H = F.B+v • G := by
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have hz' : t.C Q = 0 := (w.scaling S.E P Q S.left S.right).trans hz
  have hr : RCartier C := by
    obtain ⟨r,c,_,B,hB,_,he⟩ := restrictProper hx hc
    exact ⟨r,c,B,fun i => (hB i).2.1,he⟩
  have hr' : RCartier C' := by
    obtain ⟨r,c,_,B,hB,_,he⟩ := restrictProper hy hc'
    exact ⟨r,c,B,fun i => (hB i).2.1,he⟩
  obtain ⟨H,hH,_⟩ := pullbackExists N.normal S.M.normal S.a C hr
  obtain ⟨G,hG,_⟩ := pullbackExists T.normal S.M.normal S.b C' hr'
  have hs := realCartierOfFactorial s.fac s.C
  have ht := realCartierOfFactorial t.fac t.C
  obtain ⟨U,hU,_⟩ := pullbackExists hx w.normal w.a s.C hs
  obtain ⟨V,hV,_⟩ := pullbackExists hy w.normal w.b t.C ht
  have hl := Comparison.Ambient.properPull N.comparison w.a S.a S.sq hx hc hz hs hU hH
  have hm := Comparison.Ambient.properPull T.comparison w.b S.b S.sq' hy hc' hz' ht hV hG
  obtain ⟨R,T',_,_,hr₁,hr₂,_,_,_,he⟩ := Directed.wall_difference w v hv
  have h₀ : R = T' := sub_eq_zero.mp (by simpa only [div_self hv.ne',sub_self,zero_smul] using he)
  have h₁ := samePullback w.a hx w.normal (realCartierOfFactorial s.fac _) hr₁
    (pullbackLinear w.a _ _ _ _ F.ha hU v)
  have h₂ := samePullback w.b hy w.normal (realCartierOfFactorial t.fac _) hr₂
    (pullbackLinear w.b _ _ _ _ F.hb hV v)
  have h : F.D-F.G = v • (V-U) := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr ((h₁.symm.trans (h₀.trans h₂)).trans (add_comm _ _))
  have hr₀ := subtract_proper hm hl
  have hr' : ProperRestriction S.M.ν (F.D-F.G) (v • (G-H)) := by
    rw [h]
    simpa only [sub_self,zero_add] using
      Session3.Strata.proper_add (subtract_proper hr₀ hr₀) hr₀ v
  have heq := proper_unique w.normal F.res hr'
  rw [smul_sub] at heq
  exact ⟨H,G,hH,hG,(sub_eq_sub_iff_add_eq_add.mp heq).trans (add_comm _ _)⟩

end BCHM.Graphs.Cuts
end
