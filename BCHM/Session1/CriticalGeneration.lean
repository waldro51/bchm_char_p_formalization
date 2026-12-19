module

public import BCHM.Session1.ThroughChar
public import BCHM.Types.Graphs
import all BCHM.Session3.GStepsFloor
import BCHM.Session3.GStepsFloorExtension
import BCHM.Session1.SystemsMarkAdjunction
import BCHM.Session1.Restriction
import BCHM.Session2.Lower
import BCHM.Session4.ExRationalLC
import BCHM.Induction
import Mathlib.Tactic.Abel
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A negative floor in ambient dimension at most the characteristic.
The base point free theorem is applied on the normalized divisor, where
the strict dimension bound holds. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4 BPF Bounded.Meeting
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {K B L : Divisor X} {p : ℕ} {π : X.S ⟶ U.S}

private theorem criticalMargin [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (h : Dlt K B) (S : Prime X)
    (hs : B S = 1) (N : PrimeNormalization S) (hv : ProjectiveOver N.ν)
    (hn : Nef π L) (ha : Ample π (L-(K+B)))
    {m : ℕ} (hm : 0 < m) {A : Divisor N.T} (hr : RestrictsCartier N.ν (m • L) A) :
    ∃ F Θ : Divisor N.T, Margin (N.ν ≫ π) F Θ A := by
  obtain ⟨C,hC,hfloor,hD,hA⟩ := drop_other_floors hπ hx h S hs ha
  have hplt := Comparison.Floors.plt hx hD _ hD.1.1 le_rfl S (fun P e =>
    (hD.1.2.bound P).lt_of_ne (by simpa [Prime.divisor,Ne.symm e] using hfloor P))
  obtain ⟨F,Θ,hΘ,hlc⟩ := adjunctionCritical hp K C hD.1 hC N
  have hk := kltCritical hp hx K C hD hC hplt N F Θ hΘ hlc
  have hnX := h.1.2.1.1
  obtain ⟨_,K',⟨t,ht⟩,_,hres⟩ := hΘ
  let b := (m:ℝ)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hL : Restricts N.ν L (b • A) := by
    refine ⟨1,fun _ => b,fun _ => m • L,fun _ => A,fun _ => hr,?_,by simp⟩
    rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ]
    exact (inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℝ) ≠ 0) L).symm
  have hsub : Restricts N.ν (L-(K'+S.divisor+C)) (b • A-(F+Θ)) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      restrictLinear hL (restrictProper hnX hres) (-1)
  have hlin : RelLinEq π (L-(K'+S.divisor+C)) (L-(K+(S.divisor+C))) :=
    (RelLinEq.ofTwist (Session5.principalTwist ht π)).symm.congrDiff (by abel)
  have hclosed := N.closed
  have hfin := N.finite
  have : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  have hamp := ample_restriction hπ hnX hv N.normal hsub
    (realCartierOfFactorial hx _) (realSub (realSmul (realCartier hr.2.1) b) hk.1.2.2) hlin hA
  have hvπ : ProjectiveOver (N.ν ≫ π) :=
    ⟨IsProjectiveMorphism.comp hv.1 hπ.1,by rw [Category.assoc,hπ.2,hv.2]⟩
  exact ⟨F,Θ,hk,⟨1,one_pos,by simpa using hr.2.1⟩,nef_restriction hπ hnX hv N.normal hr hn,
    b,hb,nef_of_ample_floor N.normal hvπ hamp,_,hamp,le_rfl⟩

/-- Generation for a nef support with an ample margin and an ample
perturbation away from a unit prime, including ambient dimension p. -/
theorem criticalGenerateFloor [CharP k p] (hp : p.Prime) (hd : ThroughChar p X) (hx : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B L : Divisor X)
    (h : Dlt K B) (S : Prime X) (hs : B S = 1) (hc : QCartier L) (hn : Nef π L)
    (ha : Ample π (L-(K+B))) (ε : ℚ) (he : 0 < ε)
    (hf : Ample π (L-(ε:ℝ) • S.divisor)) : SemiampleQ π L := by
  let E := (ε:ℝ) • S.divisor
  have hE : QCartier E := by
    apply rationalCartierOfReal (realCartierOfFactorial hx E)
    intro P
    by_cases e : S = P
    · exact ⟨ε,by simp [E,Prime.divisor,e]⟩
    · exact ⟨0,by simp [E,Prime.divisor,e]⟩
  have hpos : 0 ≤ E := smul_nonneg (by exact_mod_cast he.le) (by
    intro P
    by_cases e : S = P <;> simp [Prime.divisor,e])
  refine FloorLifts.relative_extension h.1.2.1.1 hπ hc hn hE hpos hf S
    (support_floor_smul he S) ?_ (FloorLifts.affine_extension hp)
  obtain ⟨N,hN,_,hnd⟩ := normalizeFloor S
  have hν : ProjectiveOver (N.ν ≫ π) :=
    ⟨IsProjectiveMorphism.comp hN.1 hπ.1,by rw [Category.assoc,hπ.2,hN.2]⟩
  obtain ⟨d,hdim⟩ := dimensionNatural N.T
  have hlt : topologicalKrullDim N.T.S < topologicalKrullDim X.S := by
    rw [hnd,hdim]
    exact_mod_cast Nat.lt_succ_self d
  obtain ⟨hu,hns⟩ := normalizeCritical hp hx K (B-S.divisor)
    (by simpa using h) (by simp [Prime.divisor,hs]) N
  have hnX := h.1.2.1.1
  obtain ⟨m,hm,hmL⟩ := hc
  obtain ⟨A,hA⟩ := restrictCartier_exists hnX N.ν hmL
  obtain ⟨F,Θ,hmar⟩ := criticalMargin hp hπ hx h S hs N hN hn ha hm hA
  obtain ⟨n,hnX'⟩ := dimensionNatural X
  have hr := hd.lower hnX' hlt
  have hd' : d < p := Nat.cast_lt.mp (hdim.symm.trans_lt hr.2)
  have pr := byDimension p d hp (max_lt hr.1 hd') k d le_rfl
  have hgen := (pr.bpf _ hν hdim F Θ A hmar).1
  have := N.finite
  exact semiOn_of_normalization hnX N hu hns m hm hA hgen (fun M hs _ =>
    finiteUniversalDescend hp N.n hu hs (N.i ≫ π) M)

end BCHM.Graphs
end
