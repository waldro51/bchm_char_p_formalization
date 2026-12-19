module

public import BCHM.Session4.ExStrictError
public import BCHM.Session4.ExCentreGraph
import BCHM.Session4.ZeroFinite
import BCHM.Session4.ExRationalLC
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import BCHM.Session2.DilutionRegular
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
Fixing the finitely many old zero centres. The numerical bound on
one model displaying a place excludes avoidability after any
sufficiently small shift. This bound is independent of which nef model
is used for that shift.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open ExceptionalSteps Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k} {K B : Divisor X}
    {a : Modification Y X} {p : ℕ} [CharP k p]

private theorem notAvoidable (hp : p.Prime) (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hf : QFactorial Y)
    {D F : Divisor Y} (he : 0 ≤ F) (hn : NumEq a.f (D+F) 0)
    {E Q : Prime Y} (h : a.f E.val ∈ closure {a.f Q.val}) (hQ : 0 < F Q)
    (hz : F E = 0) (C : Divisor Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      ¬ ∀ H : Divisor Y, Ample a.f H → Avoidable a.f (D+δ • C) H E := by
  obtain ⟨A,ha,_⟩ := effectiveAmple hy a.projective
  obtain ⟨M,hM⟩ := orderBoundAtCentre hp a hx hy hf ha.1 h
  obtain ⟨u,hu,ho⟩ := ampleOpen a.f a.projective hy A C (ampleOfCartier ha) (realCartierOfFactorial hf C)
  let b := u/2
  have hb : 0 < b := half_pos hu
  have hA := ho (-b) (by rw [abs_neg,abs_of_pos hb];exact half_lt_self hu)
  obtain ⟨ε,hε,hlt⟩ := exists_pos_mul_lt (mul_pos hQ hb) (max 1 M)
  refine ⟨ε,hε,fun δ hδ hδε havoc => ?_⟩
  have ht : 0 < δ/b := div_pos hδ hb
  obtain ⟨G,hG,hl,hz'⟩ := havoc _ hA (δ/b) ht
  have hlin : RelLinEq a.f G (D+(δ/b) • A) := by
    rw [smul_add,smul_smul,mul_neg,div_mul_cancel₀ _ hb.ne',neg_smul] at hl
    rwa [show D + δ • C + ((δ / b) • A + -(δ • C)) = D + (δ/b) • A by abel] at hl
  have hnum := numericalOfLinear _ a.projective hy _ _ hlin
  have heq : NumEq a.f ((δ/b)⁻¹ • (G+F)) A := by
    obtain ⟨L⟩ := numericalLattice a.f a.projective hy
    have eq (V W : Divisor Y) := L.detects V W (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)
    have he' := (eq _ _).mp hnum
    have hn' := (eq _ _).mp hn
    rw [map_add,map_zero] at hn'
    rw [eq,map_smul,map_add,he',map_add,add_right_comm,hn',zero_add,map_smul,inv_smul_smul₀ ht.ne']
  have hh := hM _ (smul_nonneg (inv_pos.mpr ht).le (add_nonneg hG he)) heq (by simp [hz,hz'])
  rw [Finsupp.smul_apply,smul_eq_mul,inv_mul_le_iff₀ ht,Finsupp.add_apply] at hh
  have hlt' : M*δ < F Q*b := ((mul_le_mul_of_nonneg_right (le_max_right 1 M) hδ.le).trans
    (mul_le_mul_of_nonneg_left hδε.le (le_max_of_le_left zero_le_one))).trans_lt hlt
  have hle : F Q ≤ δ/b*M := (le_add_of_nonneg_left (hG Q)).trans hh
  rw [div_mul_eq_mul_div,mul_comm δ] at hle
  exact hlt'.not_ge ((le_div_iff₀ hb).mp hle)

private theorem displaysOnFactorial (hp : p.Prime) (v : Place Y) :
    ∃ (W : Variety k) (r : Modification W Y) (E : Prime W), IsNormal W.S ∧
      QFactorial W ∧ r.f E.val = v.center := by
  let : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let M : Markings v.T := ⟨∅,by simp,∅,by simp,∅,∅,by simp⟩
  obtain ⟨W,r,_,hw,_,_,_,⟨_,_,_,hs⟩,_⟩ :=
    simultaneousResolution hfrob v.normal M ⊥ (by simp [Markings.GoodOn,M])
  have hr := Dilution.realCartierOnRegular hw (fun x => (hs x).1)
  obtain ⟨E,hE⟩ := (r.primeOver v.normal v.E).exists
  refine ⟨W,composeModification r v.a,E,hw,fun D hD => rationalCartierOfReal (hr D) ?_,
    congrArg v.a.f hE⟩
  intro Q
  obtain ⟨m,hm⟩ := hD Q
  exact ⟨m,by exact_mod_cast hm⟩

def FixedOver (a : Modification Y X) (D : Divisor Y) (y : Y.S) : Prop :=
  ∀ (φ : BirationalContraction a.f) (G : Divisor φ.Y) (M N : Divisor φ.W),
    QFactorial φ.Y → TransformsTo φ D G → PullsTo φ.a D M → PullsTo φ.b G N →
      0 ≤ M-N → Nef φ.ρ G → y ∈ φ.a.f '' support (M-N)

theorem fixedAtCentre (hp : p.Prime) (h : SubPair K B) (R : FullFloor a K B)
    (he : R.error ≤ 0) (C : Divisor Y) (v : Place Y)
    (hz : v.center ∉ support (-R.error)) (hbad : a.f v.center ∈ NonLocus K B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      FixedOver a (R.L+R.G+δ • C) v.center := by
  have hy := R.dlt.1.2.1.1
  have hr := realCartierOfFactorial R.fac
  obtain ⟨W,r,E,hw,hfac,hE⟩ := displaysOnFactorial hp v
  obtain ⟨D,hD,_,_⟩ := pullbackExists hy hw r (R.L+R.G) (hr _)
  obtain ⟨F,hF,_,hpush⟩ := pullbackExists hy hw r (-R.error) (hr _)
  obtain ⟨J,hJ,_,_⟩ := pullbackExists hy hw r C (hr _)
  obtain ⟨Q,hQ,hc⟩ := errorPrimeOfNonLocus h R he hbad
  obtain ⟨P,hP⟩ := (r.primeOver hy Q).exists
  let b := composeModification r a
  have hF' := effectivePullback r hy hw _ _ (hr _) (neg_nonneg.mpr he) hF
  have hz' : F E = 0 := pullZeroOutside r hy (hF E) (by rwa [hE])
  have hQ' : 0 < F P := by rw [hpush Q P hP,Finsupp.neg_apply]; exact neg_pos.mpr hQ
  have hmeet : b.f E.val ∈ closure {b.f P.val} := by
    change a.f (r.f E.val) ∈ closure {a.f (r.f P.val)}
    rwa [hE,hP]
  have hpull : PullsTo r R.D (D+F) := by
    have h' := pullbackLinear r _ _ _ _ hD hF 1
    rwa [one_smul,one_smul,←sub_eq_add_neg,FullFloor.error,sub_sub_cancel] at h'
  have hcomp := pullbackComposite a r b rfl h.1 hy hw _ _ _ h.2.2 R.pull hpull
  have hn : NumEq b.f (D+F) 0 := by
    rw [NumEq,sub_zero]
    exact ⟨pullRCartier b h.1 hw h.2.2 hcomp,
      fun T ht => degreePullConstant b h.1 hw T ht h.2.2 hcomp⟩
  obtain ⟨ε,hε,hbound⟩ := notAvoidable hp b h.1 hw hfac hF' hn hmeet hQ' hz' J
  refine ⟨ε,hε,fun δ hδ hδε φ G M N hf ht hm hn' he' hg => ?_⟩
  by_contra hnot
  apply hbound δ hδ hδε
  intro H ha
  exact avoidsAbove hy a.projective φ hf (hr _) ht hm hn' he' hg r hw hfac E
    (by rwa [hE]) (pullbackLinear r _ _ _ _ hD hJ δ) ha

theorem fixedAtZeroCentres (hp : p.Prime) (h : SubPair K B) (R : FullFloor a K B)
    (he : R.error ≤ 0) (C : Divisor Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∀ v : Place Y,
      LogDiscrepancy v.a R.L R.G v.E 0 → v.center ∉ support (-R.error) →
      a.f v.center ∈ NonLocus K B → FixedOver a (R.L+R.G+δ • C) v.center := by
  obtain ⟨S,_,hS⟩ := zeroCentres hp R.dlt
  have haux (T : Finset Y.S) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∀ v : Place Y, v.center ∈ T →
        v.center ∉ support (-R.error) → a.f v.center ∈ NonLocus K B →
          FixedOver a (R.L+R.G+δ • C) v.center := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert x T _ ih =>
      obtain ⟨ε,hε,hb⟩ := ih
      by_cases hm : ∃ v : Place Y, v.center = x ∧
          v.center ∉ support (-R.error) ∧ a.f v.center ∈ NonLocus K B
      · obtain ⟨v,rfl,hz,hbad⟩ := hm
        obtain ⟨τ,hτ,ht⟩ := fixedAtCentre hp h R he C v hz hbad
        refine ⟨min ε τ,lt_min hε hτ,fun δ hd hl w hw hwz hwb => ?_⟩
        rcases Finset.mem_insert.mp hw with e|e
        · rw [e]; exact ht δ hd (lt_min_iff.mp hl).2
        exact hb δ hd (lt_min_iff.mp hl).1 w e hwz hwb
      refine ⟨ε,hε,fun δ hd hl w hw hwz hwb => hb δ hd hl w ?_ hwz hwb⟩
      exact (Finset.mem_insert.mp hw).resolve_left (fun e => hm ⟨w,e,hwz,hwb⟩)
  obtain ⟨ε,hε,hb⟩ := haux S
  exact ⟨ε,hε,fun δ hd hl v hv => hb δ hd hl v (hS v.T v.normal v.a v.E hv)⟩

end BCHM.Session4.FullProgram
end
