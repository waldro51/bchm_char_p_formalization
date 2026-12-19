module

public import BCHM.Session1.SystemsTerminal
import BCHM.Session1.SystemsGap
import BCHM.Session1.SystemsPrimitive
import BCHM.Session4.FibreDimensions
import BCHM.Session2.AdjunctionRestriction
import BCHM.Adjunction
import BCHM.Numerical
import BCHM.Applications
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restriction of ordinary rows to horizontal or vertical units. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
open Computing
variable {k : Type u} [Field k] {X U Z : Variety k} {f : X.S ⟶ U.S}
  {p d m : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}
  {K J B D : Divisor X} {R : Fin m → Divisor X} {P : Prime X} {N : PrimeNormalization P}
  {π : N.T.S ⟶ Z.S} {ρ : Z.S ⟶ U.S} {A L Θ : Divisor N.T}

theorem unitDimension (hπ : Contraction π) (hρ : ProjectiveOver ρ)
    [AlgebraicGeometry.IsFinite ρ] (hcomm : π ≫ ρ = N.ν ≫ f)
    (hη : N.ν (genericPoint N.T.S) = P.val)
    (hd : topologicalKrullDim X.S = topologicalKrullDim N.T.S + 1)
    (h : topologicalKrullDim U.S + 1 < topologicalKrullDim X.S ∨
      topologicalKrullDim U.S < topologicalKrullDim X.S ∧ ¬ Horizontal f P) :
    topologicalKrullDim Z.S < topologicalKrullDim N.T.S := by
  have : Surjective π := ⟨hπ.2.2.1⟩
  have hz : ρ (genericPoint Z.S) = f P.val := by
    rw [← map_genericPoint_of_isDominant π,← Scheme.Hom.comp_apply,hcomm,
      Scheme.Hom.comp_apply,hη]
  have hbound := Session4.dimClosure hρ 0
    (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology (ρ.fiber y))
    (genericPoint Z.S)
  rw [hz,Nat.cast_zero,zero_add,show closure {genericPoint Z.S} = Set.univ from
    genericPoint_spec _,(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq] at hbound
  obtain ⟨t,ht⟩ := Session4.dimensionNatural N.T
  obtain ⟨z,hz'⟩ := Session4.dimensionNatural Z
  obtain ⟨u,hu⟩ := Session4.dimensionNatural U
  rw [hd,ht,hu] at h
  rw [ht,hz']
  have hle : z < t := by
    rcases h with h|⟨h,hv⟩
    · have hu' : u+1 < t+1 := by exact_mod_cast h
      have hz'' : z ≤ u := by
        exact_mod_cast hz'.symm.le.trans (hbound.trans
          (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hu.le))
      omega
    have hu' : u < t+1 := by exact_mod_cast h
    have hlt : f P.val < genericPoint U.S :=
      ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),fun h' => hv
        ((Scheme.le_iff_specializes.mp h').antisymm (genericPoint_specializes _)).eq⟩
    have hz'' : z+1 ≤ u := by
      have hl : topologicalKrullDim Z.S + 1 ≤ topologicalKrullDim U.S := by
        rw [Session4.dimensionAt U (f P.val)]
        exact add_le_add hbound (WithBot.coe_le_coe.mpr
          (le_trans le_add_self (Order.coheight_add_one_le hlt)))
      rw [hz',hu] at hl
      exact_mod_cast hl
    omega
  exact_mod_cast hle

theorem markMeets (hπ : Contraction π) [AlgebraicGeometry.IsFinite ρ]
    (hcomm : π ≫ ρ = N.ν ≫ f) (hη : N.ν (genericPoint N.T.S) = P.val)
    (him : Set.range N.ν = P.locus)
    (hpos : 0 ≤ A) (hs : support A = N.ν ⁻¹' support D)
    (h : ∃ x : X.S, x ∈ P.locus ∧ f x = f P.val ∧ x ∈ support D) :
    ∃ Q, Horizontal π Q ∧ 0 < A Q := by
  obtain ⟨x,hx,hf,hD⟩ := h
  obtain ⟨z,hz⟩ : x ∈ Set.range N.ν := by rwa [him]
  obtain ⟨Q,hQ,hzQ⟩ := Set.mem_iUnion₂.mp (show z ∈ support A by
    rw [hs]; exact show N.ν z ∈ support D by rwa [hz])
  refine ⟨Q,?_,lt_of_le_of_ne (hpos _) (Ne.symm (Finsupp.mem_support_iff.mp hQ))⟩
  have hg (w : N.T.S) : ρ (π w) = f (N.ν w) :=
    congrArg (fun g : N.T.S ⟶ U.S => g w) hcomm
  have hgen : π (genericPoint N.T.S) = genericPoint Z.S := by
    have : IsDominant π := ⟨hπ.2.2.1.denseRange⟩
    exact map_genericPoint_of_isDominant π
  have hge : ρ (genericPoint Z.S) = ρ (π z) := by rw [← hgen,hg,hg,hη,hz,hf]
  have hs := (specializes_iff_mem_closure.mpr hzQ).map π.continuous
  have h := eq_of_specializes_of_base_eq_of_isIntegralHom ρ
    (genericPoint_specializes (π z)) hge
  rw [← h] at hs
  exact (hs.antisymm (genericPoint_specializes _)).eq


private theorem restrictClass (hx : IsNormal X.S)
    (hη : N.ν (genericPoint N.T.S) = P.val) (hf : Contraction f) (hπ : Contraction π)
    (hcomm : π ≫ ρ = N.ν ≫ f) (hj : LinEq J K)
    (hd : ProperRestriction N.ν D A) (hb : ProperRestriction N.ν (J+B) (L+Θ))
    {s : ℚ} (hr : QRel f D ((s : ℝ) • (-(K+B)))) :
    QRel π A ((s : ℝ) • (-(L+Θ))) := by
  change D-(s : ℝ) • (-(K+B)) ∈ rationalTwists f at hr
  change A-(s : ℝ) • (-(L+Θ)) ∈ rationalTwists π
  rw [smul_neg,sub_neg_eq_add] at hr ⊢
  have ht := (rationalTwists f).add_mem hr (rationalScale (s := s) (relPrincipal hf hx hj))
  rw [add_assoc,← smul_add,add_comm (K+B),← add_assoc,sub_add_cancel] at ht
  exact restrictTwist hx hη hπ hcomm ht (properLinear hd hb _)

private theorem restrictAmple [IsAlgClosed k] (hx : IsNormal X.S)
    (hf : Contraction f) (hπ : Contraction π) (hν : ProjectiveOver N.ν)
    (hcomm : π ≫ ρ = N.ν ≫ f) (hj : LinEq J K)
    (hb : ProperRestriction N.ν (J+B) (L+Θ)) (hc : RCartier (L+Θ)) (ha : Ample f (-(K+B))) :
    Ample π (-(L+Θ)) := by
  have ham := ampleAddNef _ hf.1 hx _ _ ha (negNef hf.1 hx (relPrincipal hf hx hj))
  rw [← neg_add,add_comm (K+B),← add_assoc,sub_add_cancel] at ham
  exact ampleRestrict hf.1 hx hν hπ hcomm ham
    (by simpa only [neg_one_smul] using properSmul hb (-1)) (by simpa only [neg_one_smul] using Session1.realSmul hc (-1))


private theorem noUnitOrder (ht : Triangular ls e) (hP : B P = 1)
    (hn : ∀ i, 0 ≤ R i) (hl : ∀ i, LC K (B + row e i R)) (j : Fin m) :
    R j P = 0 := by
  refine le_antisymm ?_ (hn j P)
  by_contra! hpos
  have hrow : 0 < (row e j R) P := by
    rw [row_eq,Finset.sum_apply']
    simp only [Finsupp.smul_apply,smul_eq_mul]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (coeff_nonneg ht j i))
      (hn i P)) ⟨j,Finset.mem_univ _,mul_pos ?_ hpos⟩
    simpa [coeffs] using ht.2.1 j.val
  have hu := (hl j).2.bound P
  rw [Finsupp.add_apply,hP] at hu
  linarith

/-- A horizontal unit in relative dimension at least two, or a vertical
unit meeting a mark over its centre, permits reduction by adjunction. -/
def UsefulUnit (f : X.S ⟶ U.S) (K B : Divisor X) (R : Fin m → Divisor X) (P : Prime X) :
    Prop :=
  B P = 1 ∧
    ((topologicalKrullDim U.S + 1 < topologicalKrullDim X.S ∧ Ample f (-(K+B))) ∨
     (topologicalKrullDim U.S < topologicalKrullDim X.S ∧ ¬ Horizontal f P ∧
       ∃ (i : Fin m) (x : X.S), x ∈ P.locus ∧ f x = f P.val ∧ x ∈ support (R i)))

set_option maxHeartbeats 1300000 in
theorem unitRows [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : max 5 (d+1) < p) (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (ht : Triangular ls e) (hpos : ∀ i, 0 < ls i) (hm : 0 < m)
    (hf : Contraction f) (hl : LC K B) (hq : QCartier (K+B))
    (hR : ∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ QRel f (R i) ((ls i.val : ℝ) • (-(K+B))) ∧
      LC K (B+row e i R)) (hfr : Fractions B (-(K+B)) R) (hunit : UsefulUnit f K B R P) :
    DivisorRows.{u} p d m ls e := by
  have hX : InRange p X := ⟨(max_lt_iff.mp hr).1,
    hd.trans_lt (by exact_mod_cast (max_lt_iff.mp hr).2)⟩
  have hx := hl.2.1.1
  obtain ⟨hP,hval⟩ := hunit
  obtain ⟨N,hν,him,hdim⟩ := Meeting.normalizePrime P
  have hη := (Branch.normalData N).2.1
  have hproj : ProjectiveOver (N.ν ≫ f) :=
    ⟨IsProjectiveMorphism.comp hν.1 hf.1.1,by rw [Category.assoc,hf.1.2,hν.2]⟩
  obtain ⟨Z,π,ρ,hπ,hρ,hfin,hcomm⟩ := Applications.projectiveStein _ hproj N.normal
  have hlt := unitDimension hπ hρ hcomm hη hdim
    (hval.imp And.left fun h => ⟨h.1,h.2.1⟩)
  have hle : topologicalKrullDim N.T.S ≤ d := by
    obtain ⟨t,ht'⟩ := Session4.dimensionNatural N.T
    rw [ht'] at hdim ⊢
    have hle : t + 1 ≤ d + 1 := by exact_mod_cast hdim.symm.le.trans hd
    exact_mod_cast Nat.le_of_succ_le_succ hle
  obtain ⟨L,Θ,hD,hL⟩ := lcAdjunction hp hX K (B-P.divisor)
    (by rwa [add_sub_cancel]) (by simp [hP,Prime.divisor]) N
  obtain ⟨J,hJ,_,hres⟩ := hD.2
  rw [add_assoc,add_sub_cancel] at hres
  have hq' : QCartier (J+B) := by
    obtain ⟨s,hs⟩ := hJ
    have h := Branch.addQ (show QCartier (J-K) from
      ⟨1,one_pos,by rw [one_smul]; exact Adjunction.principalCartier hs⟩) hq
    rwa [← add_assoc,sub_add_cancel] at h
  have hqc := restrictQ hx hη hres hq'
  have hz := noUnitOrder ht hP (fun i => (hR i).1) (fun i => (hR i).2.2.2)
  choose S hn hs hsupp using fun i => effective hx hη (hR i).2.1 (hR i).1 (hz i)
  have hsc (i) := restrictQ hx hη (hs i) (hR i).2.1
  have hrel (i) := restrictClass hx hη hf hπ hcomm hJ (hs i) hres (hR i).2.2.1
  have hfrac : Fractions Θ (L+Θ) S := by
    refine Branch.simultaneous (R := R) hp N hl hq hP hD
      (fun i => ⟨(hR i).1,(hR i).2.1,hz i,hs i⟩) ?_
    intro c z Q
    simpa only [smul_neg,neg_smul,neg_neg] using hfr (-c) z Q
  refine ⟨k,inferInstance,inferInstance,inferInstance,N.T,Z,π,L,Θ,-(L+Θ),S,
    hle,hlt,hπ,hL,rationalBoundary hL.2.1.2.1 hqc,rfl,?_,
    fun i => ⟨hn i,hsc i,hrel i,?_⟩,?_⟩
  · have hex : ∃ i Q, Horizontal π Q ∧ 0 < S i Q := by
      rcases hval with ⟨_,ha⟩ | ⟨_,_,i,hi⟩
      · have hamp := restrictAmple hx hf hπ hν hcomm hJ hres hL.2.1.2.2 ha
        let i : Fin m := ⟨0,hm⟩
        exact ⟨i,horizontalOfAmple N.normal hπ hlt (hn i) hamp
          (Rat.cast_pos.mpr (hpos _)) (hrel i)⟩
      exact ⟨i,markMeets hπ hcomm hη him (hn i) (hsupp i) hi⟩
    obtain ⟨i,Q,hQ,hpos'⟩ := hex
    have hsq := rationalCartierScale (hsc i) (ls i.val)⁻¹
    refine ⟨_,rationalOfQCartier hsq,smul_nonneg ?_ (hn i),
      QRel.reciprocal (hpos _) (hrel i),Q,hQ,?_⟩
    · exact Rat.cast_nonneg.mpr (inv_pos.mpr (hpos _)).le
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact mul_pos (Rat.cast_pos.mpr (inv_pos.mpr (hpos _))) hpos'
  · have hh := differentRow (D := fun j (_ : Fin 1) => R j) (E := fun j (_ : Fin 1) => S j)
      hp hX (coeff_nonneg ht i) hD hL.1
      (by simpa [average,row_eq] using (hR i).2.2.2)
      (fun j _ => hz j) (fun j _ => hn j) (fun j _ => hs j)
    simpa [average,row_eq] using hh
  · intro c z Q
    simpa only [smul_neg,neg_smul] using hfrac (-c) z Q


end BCHM.Bounded.Marked
end
