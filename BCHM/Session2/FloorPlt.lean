module
public import BCHM.Session2.FloorOne
import BCHM.Session2.Lower
import BCHM.Session2.Coefficients
import BCHM.Session2.ResolutionProduct
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

/-! A zero discrepancy upstairs can only come from a zero discrepancy
on the original normalization. Its centre remains a prime over the
Stein factor, so it cannot be exceptional on the new model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Session4 Resolution
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ} {i j : ℤ} {f : X.F}

theorem pltOnGraph (r : Modification Z X) (s : Modification Z Y)
    (g : Modification X W) (t : Modification Y W)
    (hW : IsNormal W.S) (he : r.f ≫ g.f = s.f ≫ t.f)
    (hz : IsNormal Z.S) (K Δ : Divisor X) (J Γ : Divisor Y) (H R S : Divisor Z)
    (hh : IsCanonical H) (hr : PushesTo r H K) (hs : PushesTo s H J)
    (hx : Plt K Δ) (hy : LC J Γ)
    (hp : PullsTo r (K+Δ) R) (hq : PullsTo s (J+Γ) S) (hle : S ≤ R)
    (hunit : ∀ P : Prime X, Δ P = 1 → Order.coheight (g.f P.val) = 1) :
    Plt J Γ := by
  refine ⟨hy,fun U hu b E hE d hd => ?_⟩
  have hX := hx.1.2.1
  have hY := hy.2.1
  obtain ⟨T,c,e,ht,he'⟩ := commonModel hY.1 s b
  let a := compose r c
  let w := compose s c
  have hw : e.f ≫ b.f = w.f := he'.symm
  obtain ⟨F,hF,_⟩ := e.primeOver hu E
  obtain ⟨N,hN,hb,hD⟩ := hd
  obtain ⟨A,⟨ha,hc⟩,_⟩ := canonicalLift c hz ht H hh
  obtain ⟨B,⟨hB,heb⟩,_⟩ := canonicalLift e hu ht N hN
  have heq : A = B := (canonicalLift w hY.1 ht J hY.2.1).unique
    ⟨ha,PushesTo.compose rfl hY.1 hz hs hc⟩ ⟨hB,PushesTo.compose hw hY.1 hu hb heb⟩
  subst B
  obtain ⟨P,hP,hpr,_⟩ := pullbackExists hY.1 hu b _ hY.2.2
  obtain ⟨Q,hQ,_,hpush⟩ := pullbackExists hu ht e _ hpr
  have hD' : PullbackCoeff c S F (1 + A F - d) := by
    apply (pullCoeffComposite (show c.f ≫ s.f = w.f from rfl) hY.1 hz hY.2.2 hq F _).mpr
    apply (pullCoeffComposite hw hY.1 hu hY.2.2 hP F _).mp
    rw [heb E F hF,hD.unique (hP E) hY.1,← hpush E F hF]
    exact hQ F
  obtain ⟨l,⟨G,hG,hg,hL⟩,hl⟩ := hx.1.2.2 T ht a F
  have eG : G = A := (canonicalLift a hX.1 ht K hX.2.1).unique ⟨hG,hg⟩
    ⟨ha,PushesTo.compose rfl hX.1 hz hr hc⟩
  subst G
  have hL' := (pullCoeffComposite (show c.f ≫ r.f = a.f from rfl) hX.1 hz hX.2.2 hp F _).mpr hL
  have hcmp := (coeffSub hL' hD').nonneg hz (sub_nonneg.mpr hle)
  by_contra! hneg
  have el : l = 0 := by linarith
  subst l
  have hc' : Order.coheight (a.f F.val) = 1 := by
    by_contra hn
    exact (lt_irrefl 0) (hx.2 T ht a F hn 0 ⟨A,ha,hg,hL⟩)
  let V : Prime X := ⟨_,hc'⟩
  have hv : Δ V = 1 := by
    obtain ⟨D',hd',_,heD⟩ := pullbackExists hX.1 ht a _ hX.2.2
    have h' := hL.unique (hd' F) hX.1
    rw [heD V F rfl,hg V F rfl,Finsupp.add_apply] at h'
    linarith
  have ho : g.f (a.f F.val) = t.f (b.f E.val) := by
    change (c.f ≫ r.f ≫ g.f) F.val = _
    rw [he,← Category.assoc,he',Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hF]
  apply hE
  apply Resolution.coheight_one t hW
  rw [← ho]
  exact hunit V hv

namespace Base.Result
variable {B : Base C L} {R : B.Result p M i j f} (U : R.Axis)

theorem Axis.sole [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (ho : Dlt D.K (L.divisor+(M.divisor+D.B))) (hm : M ≠ L)
    (hin : Function.Injective B.N.ν) (hcut : L.locus ∩ M.locus = closure {C.x})
    (Q : Prime B.N.T) (hQ : R.graph.Δ Q = 1) : Q = U.Q := by
  have hz : (M.divisor + D.B) L = 0 := by simp [Prime.divisor,hm,B.zeroFloor]
  have hf := (dltAdjunction hp hd _ _ ho hz D.factorial B.N _ _ R.graph.diff).2.2.2
  have hx : Q.val ∈ FloorLocus R.graph.Δ :=
    Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure (Set.mem_singleton _)⟩
  rw [hf] at hx
  obtain ⟨P,hP,hy⟩ := Set.mem_iUnion₂.mp hx
  have he : M = P := by
    by_contra hn
    exact (D.floor.2.2.2 P).ne (by simpa [Prime.divisor,hn] using hP)
  have hm' : B.N.ν Q.val ∈ M.locus := he.symm ▸ hy
  have hsp : B.N.ν Q.val ∈ closure {C.x} := by
    rw [← hcut,← B.image]
    exact ⟨⟨_,rfl⟩,hm'⟩
  have hfin : AlgebraicGeometry.IsFinite B.N.ν := B.N.comparison.finite
  have hle : closure {C.x} ⊆ B.N.ν '' U.Q.locus :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨_,subset_closure rfl,U.cut⟩)
      (B.N.ν.isClosedMap _ isClosed_closure)
  obtain ⟨x,hx,ex⟩ := hle hsp
  have eq : x = Q.val := hin ex
  rw [eq] at hx
  exact (samePrime (specializes_iff_mem_closure.mpr hx)).symm

theorem Axis.plt [CharP k p] (hp : p.Prime) (hd : InRange p X) (hc : Retained C)
    (ho : Dlt D.K (L.divisor+(M.divisor+D.B))) (hm : M ≠ L)
    (hin : Function.Injective B.N.ν) (hcut : L.locus ∩ M.locus = closure {C.x}) :
    Plt R.T.K.K (R.Λ+U.P.divisor) := by
  have hu := U.sole hp hd ho hm hin hcut
  have hplt := Floors.single R.graph.dlt U.Q (fun P hn =>
    lt_of_le_of_ne (R.graph.dlt.1.2.bound P) (fun h => hn (hu _ h)))
  obtain ⟨H,hH,hr,hs⟩ := R.T.sameFrame
  rw [← U.divisor hc hin hcut]
  refine pltOnGraph R.T.r R.T.π B.g R.T.τ B.normal R.T.comm R.T.normalV _ _ _ _ H _ _
    hH hr hs hplt R.graph.lc R.graph.source R.graph.target
    (sub_le_self _ (smul_nonneg (Rat.cast_nonneg.mpr D.pos.le) R.T.effective))
    (fun P hP => ?_)
  rw [hu P hP]
  apply B.overCut _ hc
  change (B.g.f ≫ B.v) U.Q.val = _
  rw [← B.comm,Scheme.Hom.comp_apply,U.cut]

end Base.Result
end BCHM.Comparison.FloorInput
end
