module

public import BCHM.Session4.MarkedState
public import BCHM.Session4.ExceptionalAmple
public import BCHM.Session4.StageTruncate
public import BCHM.ExceptionalSteps
import BCHM.Session5.Vertices
import BCHM.Session3.ValRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Marked
open BPF Session1 ExceptionalSteps
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {K : Divisor X}

private theorem perturbedError (a : Modification W X)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hf : QFactorial W)
    {D : Divisor X} {K' B' : Divisor W} (hd : RCartier D)
    (hp : PullsTo a D (K'+B')) (Λ C J : Divisor W)
    (hc : RelLinEq a.f C (-J)) (δ : ℝ) :
    NumEq a.f (K'+(Λ+δ • C)) (Λ-B'-δ • J) := by
  have hlin := (RelLinEq.refl a.f (K'+Λ)).add (hc.smul δ)
  have eq := numericalOfLinear a.f a.projective hw _ _ hlin
  have hr := realCartierOfFactorial hf
  refine ⟨hr _,fun T hv => ?_⟩
  have he := degree_eq hw (hr _) (hr _) eq hv
  rw [degreeSub hw T (hr _) (hr _),← add_assoc,he]
  have hr' : K'+Λ+δ • (-J) - (Λ-B'-δ • J) = K'+B' := by rw [smul_neg]; abel
  rw [← degreeSub hw T (hr _) (hr _),hr']
  exact degreePullConstant a hx hw T hv hd hp

/-- The controls at the two ends of the scaling interval. -/
def State.Control (S : State X) : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ ε • S.s.C ≤ Fraction S.s.B) ∧
  ∀ t ∈ Set.Icc 0 S.upper, Dlt S.s.K (S.s.B+t • S.s.C) ∧
    AmpleFraction S.s.π (S.s.B+t • S.s.C)

theorem initial {p : ℕ} [CharP k p] (hp : p.Prime) (hx : QFactorial X)
    (hk : KltPair K 0) (B : Divisor X) (he : 0 ≤ B) (hq : RationalDiv B)
    (a : Modification W X) (hr : Resolves a B) (K' B' : Divisor W) (hK : IsCanonical K')
    (hpush : PushesTo a K' K) (h : PullsTo a (K+B) (K'+B')) (ht : ∀ E, B' E ≠ 1) :
    ∃ S : State X, S.Control ∧
      (ConnectedOver S.s.π (support (mark S.err)) ↔ ConnectedOver a.f (NonKltSet B')) := by
  obtain ⟨Λ,P,N,hD,hrat,hex,hrel,hp₀,hn₀,hP,hN,hdis,hBrat,hdiff,hlow⟩ :=
    truncateMarked hx hk B he hq a hr K' B' hK hpush h ht
  have hw := hr.1
  have hreg : Graphs.Regular W := by
    obtain ⟨_,_,_,_,_,hS⟩ := hr
    exact fun x => (hS x).1
  have hf : QFactorial W := fun D hD => ⟨1,one_pos,by simpa using hreg.integralCartier D hD⟩
  obtain ⟨J,hJ,hJ₀,hJa,hJE⟩ := ExceptionalAmple.exceptionalPolarization a hk.1.1 hw hx
  obtain ⟨C,m,v,hm,hv,hC,hCa,hCJ,hamp,hdlt⟩ :=
    dltFloorScaling hp (a := a) K' Λ hD hf J hJ hJa
  let H := m • J
  have hH : 0 ≤ H := nsmul_nonneg hJ₀ m
  have hE (E : Prime W) (hE : H E ≠ 0) : Exceptional a E :=
    hJE E (fun hz => hE (by simp [H,hz]))
  have hnz (E : Prime W) (h' : H E ≠ 0) : (Λ-B') E ≠ 0 := by
    rw [Finsupp.sub_apply,hex E (hE E h')]
    exact sub_ne_zero.mpr (Ne.symm (ht E))
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  obtain ⟨δ,hδ,hδv,hsign⟩ := reserve hH hnz hv'
  let D := Λ-B'-(δ : ℝ) • H
  have hrat' : RationalDiv D := by
    intro E
    obtain ⟨x,hx⟩ := hrat E
    obtain ⟨y,hy⟩ := hBrat E
    obtain ⟨z,hz⟩ := Session5.ratOfQC (D := J) ⟨1,one_pos,by simpa using hJ⟩ E
    exact ⟨x-y-δ*(m*z),by simp [D,H,hx,hy,hz,nsmul_eq_mul]⟩
  have hsup : support (mark D) = NonKltSet B' := by
    have e : mark (Λ-B') = N := hdiff ▸ support_eq P N hp₀ hn₀ hdis
    rw [← hN,← e]
    simp only [support,Finsupp.mem_support_iff,neg_iff,D,hsign]
  have hsgn (E : Prime W) (hnot : ¬ Exceptional a E) : D E ≤ 0 := by
    let Q : Prime X := ⟨_,not_not.mp hnot⟩
    have hpz : P E = 0 := hP Q E rfl
    unfold D
    rw [← hdiff,Finsupp.sub_apply,Finsupp.sub_apply,hpz]
    exact sub_nonpos.mpr ((sub_nonpos.mpr (show 0 ≤ N E from hn₀ E)).trans
      (show 0 ≤ ((δ : ℝ) • H) E from smul_nonneg hδ.le hH E))
  have hinit := hdlt (δ : ℝ) hδ.le hδv.le
  let s : Stage X := ⟨W,a.f,a.projective,hf,K',Λ+(δ : ℝ) • C,C,hinit.1⟩
  let upper := (v : ℝ)-(δ : ℝ)
  have hu : 0 < upper := sub_pos.mpr hδv
  have hu' : s.B+upper • s.C = Λ+(v : ℝ) • C := by
    change Λ+(δ : ℝ) • C+upper • C = _
    rw [add_assoc,← add_smul,show (δ : ℝ)+upper = v by dsimp [upper]; abel]
  have hnum : NumEq s.π s.D D :=
    perturbedError a hk.1.1 hw hf (realCartierOfFactorial hx _) h Λ C H
      (by simpa only [H,smul_neg] using hCJ) δ
  have hnef : Nef s.π (s.D+upper • s.C) := by
    rw [Stage.D,add_assoc,hu']
    exact Session5.nefOfAmple (by simpa only [s,add_assoc] using hamp)
  let S : State X := ⟨s,a,rfl,D,hnum,hrat',hsgn,
    fun E he => (hinit.2 E).mpr (hex E he),
    fun E he => (hinit.2 E).mpr (hlow E (by
      have he' := (hsign E).mp he
      rwa [Finsupp.sub_apply,sub_neg] at he')),
    upper,hu,hC,by rw [hu']; exact (hdlt _ hv'.le le_rfl).1.1,hnef⟩
  refine ⟨S,⟨⟨δ,hδ,shiftedFraction Λ C hD.1.1 hC hδ le_rfl hinit.2⟩,?_⟩,?_⟩
  · intro t ht'
    change Dlt K' (Λ+(δ : ℝ) • C+t • C) ∧ AmpleFraction a.f (Λ+(δ : ℝ) • C+t • C)
    rw [add_assoc,← add_smul]
    have hdt : (δ : ℝ) ≤ (δ : ℝ)+t := le_add_of_nonneg_right ht'.1
    have htv : (δ : ℝ)+t ≤ v := by
      have hh : t ≤ (v : ℝ)-δ := ht'.2
      linarith
    have hh := hdlt _ (hδ.le.trans hdt) htv
    exact ⟨hh.1,shiftedAmpleFraction Λ C hD.1.1 hC hCa hδ hdt hh.2⟩
  · change ConnectedOver a.f (support (mark D)) ↔ _
    rw [hsup]

end BCHM.Session4.Marked
end
