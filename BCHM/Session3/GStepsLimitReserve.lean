module

public import BCHM.Session3.GStepsSingle
import BCHM.Session3.FlipPositivity
import BCHM.Session4.DirShiftBase
import BCHM.Session4.DirRestart
import BCHM.Session4.DirWall
import BCHM.Session4.DirSNC
import BCHM.Session4.DirTail
import BCHM.Session5.Relative
import Mathlib.Tactic.Abel

/-!
# Keeping an ample summand at a limiting parameter

The auxiliary representative changes at every step. After transporting
the unique zero centre, the ample exchange on the last graph restores
an ample summand. This is done while the ambient models are still over
the same open, so only then is the representative restricted.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U V W : Variety k} {s t : Stage V} {P : Prime s.X} {Q : Prime t.X} {x v : ℝ}

structure Reserve (s : Stage V) (P : Prime s.X) (x : ℝ) where
  B : Divisor s.X
  pair : Dlt s.K B
  rel : RelLinEq s.π B (s.B+x • s.C)
  unit : B P = 1
  unique : UniqueZero s.K B P
  ample : AmpleFraction s.π B

def Reserve.repl (F : Reserve s P x) : OpenReplacement (altered s F.B F.pair) P :=
  ⟨F.B,F.pair,RelLinEq.refl _ _,F.unit,F.unique⟩

theorem reserve (hp : p.Prime) {B : Divisor s.X}
    (h : Dlt s.K B) (he : RelLinEq s.π B (s.B+x • s.C))
    (hu : B P = 1) (ha : AmpleFraction s.π B) : Nonempty (Reserve s P x) := by
  obtain ⟨A,_,hA⟩ := Single.start (s := altered s B h) hp ha hu
  exact ⟨⟨A.B,A.pair,A.rel.trans he,A.unit,A.unique,hA⟩⟩

theorem Reserve.next (F : Reserve s P x) (hp : p.Prime)
    (w : Wall s t v) (hv : 0 < v) (hxv : x ≤ v)
    (hq : t.B Q = 1) (he : preceding w Q = P) :
    Nonempty (Reserve t Q x) := by
  subst P
  let φ := wallMark w
  have hx := s.pair.1.2.1.1
  obtain ⟨G,hg,_⟩ := transformUnique hx φ F.B
  obtain ⟨M,N,hm,hn,hle⟩ := wall_effective w x hxv hv
  have ht : TransformsTo φ (s.B+x • s.C) (t.B+x • t.C) := by
    intro E P Q hp hq
    simp only [Finsupp.add_apply,Finsupp.smul_apply,w.boundary E P Q hp hq,
      w.scaling E P Q hp hq]
  rw [add_assoc] at hm hn
  obtain ⟨hr,M',N',hm',hn',hle'⟩ := adjust_graph φ hx hm hn hle F.rel hg ht
  have hK := t.pair.1.2.1.2.1
  have hG := realCartierOfFactorial t.fac (t.K+G)
  have hzero := unique_over φ F.pair.1.2 F.unique hK (wall_canonical w) hG
    hm' hn' hle' (J := overPrime w Q) rfl (overPrime_eq w Q)
  have hsub := compare_lc φ F.pair.1.2 hK (wall_canonical w) hG hm' hn' hle'
  have hd := dlt_of_unique t.pair hq ⟨transform_nonneg φ hg F.pair.1.1,hsub⟩ hzero
  have hunit : G Q = 1 := (hg _ _ _ rfl (overPrime_eq w Q)).trans F.unit
  obtain ⟨A,ha,hA,hfrac⟩ := F.ample
  obtain ⟨A',ha',_⟩ := transformUnique hx φ A
  have hfrac' : A' ≤ Fraction G := by
    intro R
    have hb : G R = F.B (preceding w R) := hg _ _ _ rfl (overPrime_eq w R)
    rw [ha' (overPrime w R) (preceding w R) R rfl (overPrime_eq w R)]
    simpa only [Fraction,Finsupp.filter_apply,hb] using hfrac (preceding w R)
  obtain ⟨D,hD,hlin,hu,hAf⟩ := restore_fraction hp φ s.proj s.fac F.pair t.fac hd
    (wall_canonical w) (C := 0) le_rfl hm' (by rw [add_zero]; exact hn') hle' ha hA ha' hfrac'
  exact reserve hp hD (hlin.trans hr) (hu Q hunit) hAf

theorem Reserve.restrict {r : Stage U} (j : r.X.S ⟶ s.X.S) [IsOpenImmersion j]
    (u : U.S ⟶ V.S) [IsOpenImmersion u] (hu : j ≫ s.π = r.π ≫ u)
    (hj : Set.range j = s.π ⁻¹' Set.range u)
    (h : j ≫ s.X.toSpec = r.X.toSpec)
    (hk : ProperRestriction j s.K r.K) (hb : ProperRestriction j s.B r.B)
    (hc : ProperRestriction j s.C r.C) {Q : Prime r.X} (hQ : r.B Q = 1)
    (F : Reserve s (Open.prime j Q) x) : Nonempty (Reserve r Q x) := by
  obtain ⟨hd,hz⟩ := @Single.restrict_zero k _ _ V U (altered s F.B F.pair) r j
    ‹IsOpenImmersion j› h hk Q hQ F.repl
  have hr := Open.relative j u hu F.rel
  have he : Open.divisor j (s.B+x • s.C) = r.B + x • r.C := by
    ext P
    simp only [Open.coeff,Finsupp.add_apply,Finsupp.smul_apply,
      ((Open.proper j).mp hb).2,((Open.proper j).mp hc).2]
  rw [he] at hr
  refine ⟨⟨_,hd,hr,F.unit,hz,?_⟩⟩
  obtain ⟨A,ha,hA,hf⟩ := F.ample
  refine ⟨Open.divisor j A,fun R => ha (Open.prime j R),Open.ample j u hu hj hA,fun R => ?_⟩
  change Open.divisor j A R ≤ Fraction (Open.divisor j F.B) R
  refine (hf (Open.prime j R)).trans_eq ?_
  simp only [Fraction,Finsupp.filter_apply] <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

variable {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S}
    {R : ∀ i, Prime (D.S i).stage.X}

theorem reserve_all (hp : p.Prime) (h : D.PrimeTrack z R) (hx : ∀ i, x ≤ D.r i)
    (h₀ : Nonempty (Reserve (D.S 0).stage (R 0) x)) :
    ∀ i, Nonempty (Reserve (D.S i).stage (R i) x) := by
  intro i
  induction i with
  | zero => exact h₀
  | succ i ih =>
    obtain ⟨_,hi,j,hj,hk,hb,hc,hsq,_,hcom,_,u,hu,hjπ,hj',_⟩ := h.linked i
    let Q := Open.prime j (R (i+1))
    let w := D.w i
    have hQ : (D.R i).B Q = 1 :=
      (((Open.proper j).mp hb).2 _).symm.trans (h.unit (i+1))
    have he : preceding w Q = R i := by
      apply Subtype.ext
      symm
      apply iso_injective w.f hi
      change w.f.f (w.a.f (overPrime w Q).val) = _
      rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply,overPrime_eq]
      exact hcom.symm
    obtain ⟨F⟩ := ih
    obtain ⟨G⟩ := F.next hp w (D.pos i) (hx i) hQ he
    have hjk : j ≫ (D.R i).X.toSpec = (D.S (i+1)).stage.X.toSpec := by
      rw [← (D.R i).proj.2,← (D.S i).overK,← Category.assoc (D.R i).π,
        ← Category.assoc,hsq,Category.assoc,(D.S (i+1)).overK,(D.S (i+1)).stage.proj.2]
    exact Reserve.restrict j u hjπ hj' hjk hk hb hc (h.unit _) G

end BCHM.Graphs.Cuts
end
