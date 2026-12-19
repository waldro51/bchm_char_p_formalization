module

public import BCHM.Session3.GStepsCutAdjunction
public import BCHM.Session3.GStepsCutFrame
public import BCHM.Session3.GStepsCutCodim
import BCHM.Session4.DirSNC
import BCHM.Session2.AmbientBaseChange
import BCHM.Session4.DirWall
import BCHM.Session4.DirSupport
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Abel

/-! The comparison on the graph of a wall, with compatible rational
frames on all three normalized primes. A principal adjustment on the
common graph is made only once, so the error term cancels when the
two properly restricted pullbacks are subtracted. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Inversion
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X Y V : Variety k} {s t : Stage V} {v : ℝ}

theorem adjoint_pull {P : Prime X} {E : Prime Y}
    (N : PrimeNormalization P) (M : PrimeNormalization E)
    (a : Modification Y X) (b : Modification M.T N.T)
    (he : M.ν ≫ a.f = b.f ≫ N.ν) (hx : IsNormal X.S)
    {K K' B : Divisor X} {L Θ : Divisor N.T} {D F : Divisor Y} {H : Divisor M.T}
    (hd : RCartier (K'+B)) (hz : (K'+B) P = 0)
    (hr : ProperRestriction N.ν (K'+B) (L+Θ))
    (ha : PullsTo a (K+B) D) (hf : PullsTo a (K'-K) F)
    (hb : PullsTo b (L+Θ) H) : ProperRestriction M.ν (D+F) H := by
  have h := pullbackLinear a _ _ _ _ ha hf 1
  rw [one_smul,one_smul,show K+B+(K'-K) = K'+B by abel] at h
  exact Comparison.Ambient.properPull N.comparison a b he hx hr hz hd h hb

/-- The normalized graph keeps both ambient morphisms and the two
markings of the normalized cut. -/
structure Square (w : Wall s t v) {P : Prime s.X} {Q : Prime t.X}
    (N : PrimeNormalization P) (T : PrimeNormalization Q) where
  E : Prime w.W
  left : w.a.f E.val = P.val
  right : w.b.f E.val = Q.val
  M : PrimeNormalization E
  a : Modification M.T N.T
  b : Modification M.T T.T
  sq : M.ν ≫ w.a.f = a.f ≫ N.ν
  sq' : M.ν ≫ w.b.f = b.f ≫ T.ν

variable {w : Wall s t v} {P : Prime s.X} {Q : Prime t.X}
    {N : PrimeNormalization P} {T : PrimeNormalization Q}

theorem square_exists (w : Wall s t v) (N : PrimeNormalization P) (T : PrimeNormalization Q)
    (hi : IsoAt w.f.f (w.f.f P.val)) (hc : w.f.f P.val = w.g.f Q.val) :
    Nonempty (Square w N T) := by
  obtain ⟨E,hq⟩ := (w.b.primeOver t.pair.1.2.1.1 Q).exists
  have hp : w.a.f E.val = P.val := by
    symm
    apply Directed.iso_injective w.f hi
    rw [← Scheme.Hom.comp_apply w.a.f w.f.f,w.comm,Scheme.Hom.comp_apply,hq]
    exact hc.symm
  obtain ⟨M,_⟩ := normalizeFloor E
  obtain ⟨a,ha⟩ := normalized_square s.pair.1.2.1.1 hp M N
  obtain ⟨b,hb⟩ := normalized_square t.pair.1.2.1.1 hq M T
  exact ⟨⟨E,hp,hq,M,a,b,ha,hb⟩⟩

variable (S : Square w N T)

theorem Square.over : S.a.f ≫ N.ν ≫ s.π = S.b.f ≫ T.ν ≫ t.π := by
  rw [← Category.assoc S.a.f N.ν,← Category.assoc S.b.f T.ν,← S.sq,← S.sq',
    ← w.left,← w.right,Category.assoc S.M.ν w.a.f,Category.assoc S.M.ν w.b.f,
    ← Category.assoc w.a.f,← Category.assoc w.b.f,w.comm]

/-- The same canonical form on the normalized graph pushes to both
adjunction representatives. The horizontal arrows are modifications
even if the stratum is nonnormal before normalization. -/
structure Frames (S : Square w N T) (L Θ : Divisor N.T) (J Γ : Divisor T.T) where
  K : Divisor S.M.T
  canon : IsCanonical K
  left : PushesTo S.a K L
  right : PushesTo S.b K J
  D : Divisor w.W
  G : Divisor w.W
  ha : PullsTo w.a s.D D
  hb : PullsTo w.b t.D G
  le : G ≤ D
  A : Divisor S.M.T
  B : Divisor S.M.T
  source : PullsTo S.a (L+Θ) A
  target : PullsTo S.b (J+Γ) B
  res : ProperRestriction S.M.ν (D-G) (A-B)

private theorem transport_shift (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {K K' : Divisor X} {D F : Divisor Y} {u : X.F}
    (hk : PushesTo a D K) (hf : Principal (K'-K) u) (hg : Principal F (a.pull u)) :
    PushesTo a (D+F) K' := by
  intro P E he
  rw [Finsupp.add_apply,hk P E he,hg.2,a.ord_pull hx hy E P he,← hf.2,
    Finsupp.sub_apply,add_sub_cancel]

theorem Square.outgoing (hp : p.Prime) (ht : InRange p t.X) (hv : 0 < v)
    {L Θ : Divisor N.T} (hd : IsDifferent N s.K (s.B-P.divisor) L Θ)
    (hL : KltPair L Θ) (hQ : t.B Q = 1) :
    ∃ J Γ : Divisor T.T, IsDifferent T t.K (t.B-Q.divisor) J Γ ∧
      Nonempty (Frames S L Θ J Γ) := by
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  obtain ⟨hP,K',⟨u,hu⟩,hr,hres⟩ := hd
  have hz := adjoint_zero hx N hr hP
  rw [add_assoc,add_sub_cancel] at hz hres
  obtain ⟨K,hK,ha,hb⟩ := w.canonical
  obtain ⟨F,hF,_⟩ := principalExists (w.a.pull u) ((map_ne_zero _).mpr hu.1)
  let z := w.b.pull.symm (w.a.pull u)
  obtain ⟨A,hA,_⟩ := principalExists z ((map_ne_zero _).mpr hF.1)
  let H := t.K + A
  have hH : Principal (H-t.K) z := by simp [H,hA]
  have hg : Principal F (w.b.pull z) := by simpa [z] using hF
  obtain ⟨M,hM,hm,hres'⟩ := residue_frames S.M S.a hx w.normal S.left S.sq hr
    (hK.changeFrame hF) (transport_shift w.a hx w.normal ha hu hF)
  obtain ⟨J,hJ,_⟩ := pushforwardUnique S.b T.normal S.M.normal M
  have hr' := descend_residue hy w.normal S.right S.sq' hres'
    (transport_shift w.b hy w.normal hb hH hg) hJ
  have hq : (t.B-Q.divisor) Q = 0 := by simp [hQ,Prime.divisor]
  have hlc : LC t.K (Q.divisor+(t.B-Q.divisor)) := by
    rw [add_sub_cancel]; exact t.pair.1
  obtain ⟨Γ,hΓ⟩ := restrictAdjoint hp ht t.K _ hlc hq T H J ⟨z,hH⟩ hr'
  refine ⟨J,Γ,⟨hq,H,⟨z,hH⟩,hr',hΓ⟩,?_⟩
  have hz' := adjoint_zero hy T hr' hq
  rw [add_assoc,add_sub_cancel] at hz' hΓ
  have hc : RCartier (J+Γ) := by
    obtain ⟨r,c,_,F,hF,_,he⟩ := restrictProper hy hΓ
    exact ⟨r,c,F,fun i => (hF i).2.1,he⟩
  obtain ⟨_,_,D,G,_,_,hD,hG,hle,_⟩ := Directed.wall_difference w 0 hv
  obtain ⟨D',hd',_⟩ := pullbackExists N.normal S.M.normal S.a _ hL.1.2.2
  obtain ⟨G',hg',_⟩ := pullbackExists T.normal S.M.normal S.b _ hc
  have h₁ := adjoint_pull N S.M w.a S.a S.sq hx (realCartierOfFactorial s.fac _)
    hz hres hD (Directed.principal_pull w.a hu hF) hd'
  have h₂ := adjoint_pull T S.M w.b S.b S.sq' hy (realCartierOfFactorial t.fac _)
    hz' hΓ hG (Directed.principal_pull w.b hH hg) hg'
  refine ⟨⟨M,hM,hm,hJ,D,G,hD,hG,hle,D',G',hd',hg',?_⟩⟩
  simpa only [add_sub_add_right_eq_sub] using subtract_proper h₁ h₂

end BCHM.Graphs.Cuts
end
