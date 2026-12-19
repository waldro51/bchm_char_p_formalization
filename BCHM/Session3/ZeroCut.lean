module

public import BCHM.Session2.ResolutionCut
import BCHM.Session2.Sections
public import BCHM.Adjunction
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session5.Principal
import BCHM.Session5.Relative
import BCHM.Numerical
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The zero-slope case of the two-floor argument. The full fibre is
contained in both components. Hence on the normalization of the first
floor the cut fibre is already connected. We adapt the normalization
and codimension calculation of Session 2's ResolutionCutBridge. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Zero
open Comparison Comparison.CrossingLocal Session1
variable {k : Type u} [Field k] {X V : Variety k}

theorem zero_nef [IsAlgClosed k] (D : TwoFloors X V) (hz : D.ρ = 0) :
    Nef D.f.f (-D.A.divisor) := by
  have hx := D.dlt.1.2.1.1
  have hp : QPrincipal D.A.divisor := by simpa [hz] using D.relation
  obtain ⟨m,z,hm,hz⟩ := hp
  have he : RelLinEq D.f.f (-D.A.divisor) 0 := by
    have h := (RelLinEq.ofTwist (Session5.principalTwist hz D.f.f)).smul (-(m:ℝ)⁻¹)
    have hn : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simpa only [← Nat.cast_smul_eq_nsmul ℝ,neg_smul,inv_smul_smul₀ hn,smul_zero] using h
  have ht := numericalOfLinear D.f.f D.f.projective hx _ _ he
  rw [NumEq,sub_zero] at ht
  exact (nefCurveCriterion D.f.f D.f.projective hx _ ht.1).mpr fun C hv => (ht.2 C hv).ge

theorem canonical_frame {n : ℕ} (K : Divisor X) (hk : IsCanonical K)
    (hd : topologicalKrullDim X.S = n) : ∃ F : Frame X n, F.K = K := by
  obtain ⟨m,hm,w,hw,h⟩ := hk
  have e : m = n := by exact_mod_cast hm.symm.trans hd
  subst m
  exact ⟨⟨hd,w,hw,K,h⟩,rfl⟩

theorem normalizationData {P : Prime X} (N : PrimeNormalization P)
    (hp : ProjectiveOver N.ν) (hr : Set.range N.ν = P.locus) :
    ∃ ν : Normalization P N.T, ν.ι = N.ν := by
  have := N.closed
  have := N.finite
  have hf : AlgebraicGeometry.IsFinite N.ν := by unfold PrimeNormalization.ν; infer_instance
  have hη : N.ν (genericPoint N.T.S) = P.val := by
    have hmem : N.ν (genericPoint N.T.S) ∈ P.locus := hr ▸ Set.mem_range_self _
    obtain ⟨z,hz⟩ := (show P.val ∈ Set.range N.ν by rw [hr]; exact subset_closure rfl)
    exact ((hz ▸ (genericPoint_specializes z).map N.ν.continuous :
      N.ν (genericPoint N.T.S) ⤳ P.val).antisymm (specializes_iff_mem_closure.mpr hmem)).eq
  refine ⟨⟨N.ν,hf,N.normal,hp.2,hη,fun f => ?_⟩,rfl⟩
  have hs : Function.Surjective (N.ν.stalkMap (genericPoint N.T.S)) := by
    rw [PrimeNormalization.ν, Scheme.Hom.stalkMap_comp]
    have := N.n.birational.isIso_stalkMap (genericPoint N.T.S)
      (by rw [genericPoints_eq_singleton]; exact rfl)
    exact (ConcreteCategory.bijective_of_isIso
      (N.n.f.stalkMap (genericPoint N.T.S))).surjective.comp
      (N.i.stalkMap_surjective (N.n.f (genericPoint N.T.S)))
  obtain ⟨a,ha⟩ := hs f
  exact ⟨_,a,rfl,ha⟩

theorem zeroCut [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (D : TwoFloors X V)
    (N : PrimeNormalization D.S) (hN : ProjectiveOver N.ν)
    (himage : Set.range N.ν = D.S.locus)
    (hdim : topologicalKrullDim X.S = topologicalKrullDim N.T.S + 1)
    (y : V.S) (hfull : D.f.f ⁻¹' {y} ⊆ D.A.locus) (hy : _root_.IsConnected (D.f.f ⁻¹' {y})) (hs : D.f.f ⁻¹' {y} ⊆ D.S.locus)
    (ha : y ∈ D.f.f '' D.A.locus) :
    ∃ U : V.S.Opens, y ∈ U ∧ IsAffineOpen U ∧ ∃ x : X.S, Order.coheight x = 2 ∧
      D.f.f x ∈ U ∧ x ∈ D.S.locus ∩ D.A.locus ∧
      ∀ t : X.S, D.f.f t ∈ U → t ∈ D.S.locus ∩ D.A.locus → x ⤳ t := by
  have hdl : Dlt D.K (D.S.divisor+(D.A.divisor+D.B)) := by rw [← add_assoc]; exact D.dlt
  have hb : (D.A.divisor + D.B) D.S = 0 := by
    simp [Prime.divisor,D.distinct,D.floor.2.1]
  obtain ⟨hinj,_⟩ := unitNormalization hp range _ _ hdl hb
    (D.factorial _ (primeIntegral D.S)) N
  have := N.closed
  have hi : Function.Injective N.ν := N.i.isClosedEmbedding.injective.comp N.n.f.injective
  have := isProper_of_isProjectiveMorphism _ hN.1
  obtain ⟨L,Θ,hΘ,hLC⟩ := lcAdjunction hp range _ _ hdl.1 hb N
  obtain ⟨hdlt,_,hstr,hfloor⟩ := dltAdjunction hp range _ _ hdl hb D.factorial N L Θ hΘ
  rw [floorLocus D] at hfloor
  have hdis := disjoint D N.ν hi himage Θ (fun Z h => ((hstr Z).mp h).1) hfloor
  obtain ⟨ν,e⟩ := normalizationData N hN himage
  have hcod (P : Prime N.T) : Order.coheight (N.ν P.val) = 2 := by
    obtain ⟨n,hn,_⟩ := hLC.2.1.2.1
    obtain ⟨K,_⟩ := canonical_frame D.K hdl.1.2.1.2.1
      (show topologicalKrullDim X.S = ↑(n+1) by rw [hdim,hn,Nat.cast_add,Nat.cast_one])
    obtain ⟨R,_⟩ := canonical_frame L hLC.2.1.2.1 hn
    rw [← e]
    exact (Adjunction.codimensionOfPrime ν K R P).1
  apply uniqueCut D N.ν himage N.ν.isClosedMap Θ hfloor hdis hcod y hs ha
  have hh : (N.ν ≫ D.f.f) ⁻¹' {y} ⊆ FloorLocus Θ := by
    rw [hfloor]
    exact fun _ h => hfull h
  rw [Set.inter_eq_self_of_subset_right hh]
  exact (hy.preimage_of_isClosedMap hi N.ν.isClosedMap (hs.trans himage.ge)).2

end BCHM.Session3.Zero
end
