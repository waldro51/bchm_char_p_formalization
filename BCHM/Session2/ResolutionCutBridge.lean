module

public import BCHM.Session2.ResolutionCut
public import BCHM.Session2.ResolutionFan
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session2.Ceiling
import BCHM.Session2.RestrictedOrders
import BCHM.Session3.GStepsNormalizeFloor
import BCHM.Session4.Connected
import BCHM.Session4.AdjointPush
import BCHM.Session4.DirRepresentative
import BCHM.Session4.Stein
import BCHM.Session5.Principal
import BCHM.Session5.Relative
public import BCHM.Types.Induction
import BCHM.Numerical
import Mathlib.Tactic.Abel
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Localizing the two-floor comparison. Adjunction to the normalization of
the first floor gives a log Fano contraction in one lower dimension.
The connectedness theorem for that pair isolates a unique crossing over
each relevant closed fibre of the original map. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.CrossingLocal
open Session1 Session4
variable {k : Type u} [Field k] {X Y V W : Variety k}

private theorem normalizationData {P : Prime X} (N : PrimeNormalization P)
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

private theorem ampleDifferent [IsAlgClosed k] (D : TwoFloors X V) (N : PrimeNormalization D.S)
    (hv : ProjectiveOver N.ν) (L Θ : Divisor N.T)
    (hr : IsDifferent N D.K (D.A.divisor+D.B) L Θ) (hd : RCartier (L+Θ)) :
    Ample (N.ν ≫ D.f.f) (-(L+Θ)) := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨_,K',⟨t,ht⟩,_,hres⟩ := hr
  let R := -(K'+D.S.divisor+(D.A.divisor+D.B))
  have hzero : Restricts N.ν 0 0 := ⟨0,0,0,0,fun i => i.elim0,by simp,by simp⟩
  have hR : Restricts N.ν R (-(L+Θ)) := by
    simpa only [neg_one_smul,zero_add] using restrictLinear hzero (restrictProper hx hres) (-1)
  have hlin : RelLinEq D.f.f R (-(D.K+(D.S.divisor+D.A.divisor+D.B))) :=
    (RelLinEq.ofTwist (Session5.principalTwist ht D.f.f)).symm.congrDiff (by unfold R; abel)
  have hn := numericalOfLinear D.f.f D.f.projective hx _ _ hlin
  have hproj : ProjectiveOver (N.ν ≫ D.f.f) :=
    ⟨IsProjectiveMorphism.comp hv.1 D.f.projective.1,by rw [Category.assoc,D.f.projective.2,hv.2]⟩
  have := N.closed
  have := N.finite
  have : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  have ha := FanDescent.negativeAdjoint D
  have hQ := realCartierOfFactorial D.factorial R
  obtain ⟨F,hF,hamp⟩ := Directed.ample_finite hx N.normal N.ν ha
  have hg : RCartier (-(L+Θ)) := by simpa only [neg_one_smul] using realSmul hd (-1)
  refine (ampleConeCriterion _ hproj N.normal _ hg).mpr fun β hβ hne => ?_
  obtain ⟨α,hα,hpush⟩ := push_exists hx N.normal hv hβ
  rw [hpush _ _ hR,cone_eq hQ (ampleReal ha) (fun C hC =>
    degree_eq hx hQ (ampleReal ha) hn hC) hα,← hpush _ _ hF]
  exact (ampleConeCriterion _ hproj N.normal _ (ampleReal hamp)).mp hamp β hβ hne

private theorem floorFibre [IsAlgClosed k] {m : ℕ}
    (hd : topologicalKrullDim Y.S = m) (ih : Program k m) (f : Y.S ⟶ V.S) (hf : ProjectiveOver f)
    (L Θ : Divisor Y) (ht : Dlt L Θ) (hr : RationalDiv Θ)
    (hq : QCartier (BPF.Floor Θ)) (ha : Ample f (-(L+Θ))) (y : V.S)
    (hy : _root_.IsConnected (f ⁻¹' {y})) :
    IsPreconnected (FloorLocus Θ ∩ f ⁻¹' {y}) := by
  have hn := ht.1.2.1.1
  obtain ⟨Z,a,b,hc,_,hb,rfl⟩ := stein f hf hn
  have hs : Cone a ⊆ Cone (a ≫ b) := by
    refine closure_mono ?_
    rintro _ ⟨n,C,r,h,rfl⟩
    exact ⟨n,C,r,fun i => ⟨fun x y => congrArg b ((h i).1 x y),(h i).2⟩,rfl⟩
  have ha' := (ampleConeCriterion _ hc.1 hn _ (ampleReal ha)).mpr
    (fun α he => (ampleConeCriterion _ hf hn _ (ampleReal ha)).mp ha α (hs he))
  have h := ih.connected _ hc hd L Θ ht hr hq ha'
  obtain ⟨x,hx⟩ := hy.1
  have he : (a ≫ b) ⁻¹' {y} = a ⁻¹' {a x} := by
    ext z
    constructor
    · intro hz
      exact hy.2.constant_of_mapsTo (b.isDiscrete_preimage_singleton y)
        a.continuous.continuousOn (fun _ h => h) hz hx
    · intro hz
      exact (congrArg b (show a z = a x from hz)).trans hx
  rw [he]
  exact h.fibre _

private theorem rationalDifferent [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p X) (D : TwoFloors X V) (N : PrimeNormalization D.S)
    (h : Dlt D.K (D.S.divisor+(D.A.divisor+D.B))) (L Θ : Divisor N.T)
    (hr : IsDifferent N D.K (D.A.divisor+D.B) L Θ) : RationalDiv Θ := by
  let B := D.A.divisor+D.B
  have hb : RationalDiv B := by
    intro P
    obtain ⟨u,hu⟩ := primeIntegral D.A P
    obtain ⟨v,hv⟩ := D.rational P
    exact ⟨u+v,by simp [B,hu,hv]⟩
  choose b he using hb
  intro Q
  rcases differentCoefficient hp hd D.K B h.1 N L Θ hr Q with hQ|⟨m,l,_,hQ,_⟩
  · exact ⟨1,by simpa using hQ⟩
  refine ⟨1-(1-∑ R ∈ B.support, (l R : ℚ)*b R)/m,?_⟩
  rw [hQ]
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_sum,Rat.cast_one,Rat.cast_mul,
    Rat.cast_natCast,he]

private theorem qFloor (D : TwoFloors X V) (N : PrimeNormalization D.S)
    (ν : Normalization D.S N.T) (e : ν.ι = N.ν) (Θ : Divisor N.T)
    (hf : FloorLocus Θ = N.ν ⁻¹' D.A.locus)
    (hd : ∀ P Q : Prime N.T, Θ P = 1 → Θ Q = 1 → ∀ x : N.T.S,
      x ∈ P.locus → x ∈ Q.locus → P = Q) : QCartier (BPF.Floor Θ) := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨G,hG,hq,_⟩ := restrictionExists hx ν
    (D.factorial _ (primeIntegral D.A)) (by simp [Prime.divisor,D.distinct])
  have heq : support D.A.divisor = D.A.locus := by
    ext x
    simp [support,Prime.divisor,Finsupp.mem_support_iff]
  apply floorCartier Θ G hq _ hd
  intro P
  obtain ⟨h1,h2⟩ := Adjunction.meetsRestriction ν hx hG (primeEffective D.A) P
  rw [heq,e] at h2
  refine ⟨h1,h2.trans ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨Q,hQ,hP⟩ := Set.mem_iUnion₂.mp (show P.val ∈ FloorLocus Θ by rw [hf]; exact h)
    rwa [← primeSpecializes (P := Q) (Q := P) (specializes_iff_mem_closure.mpr hP)]
  · exact show P.val ∈ N.ν ⁻¹' D.A.locus by
      rw [← hf]
      exact Set.mem_iUnion₂.mpr ⟨P,h,subset_closure rfl⟩

theorem cutOverFibre [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (D : TwoFloors X V)
    (y : V.S) (hy : _root_.IsConnected (D.f.f ⁻¹' {y})) (hs : D.f.f ⁻¹' {y} ⊆ D.S.locus)
    (ha : y ∈ D.f.f '' D.A.locus) :
    ∃ U : V.S.Opens, y ∈ U ∧ IsAffineOpen U ∧ ∃ x : X.S, Order.coheight x = 2 ∧
      D.f.f x ∈ U ∧ x ∈ D.S.locus ∩ D.A.locus ∧
      ∀ t : X.S, D.f.f t ∈ U → t ∈ D.S.locus ∩ D.A.locus → x ⤳ t := by
  obtain ⟨N,hN,himage,hdim⟩ := Graphs.normalizeFloor D.S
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
    obtain ⟨K,_⟩ := frameOfCanonical D.K hdl.1.2.1.2.1
      (show topologicalKrullDim X.S = ↑(n+1) by rw [hdim,hn,Nat.cast_add,Nat.cast_one])
    obtain ⟨R,_⟩ := frameOfCanonical L hLC.2.1.2.1 hn
    rw [← e]
    exact (Adjunction.codimensionOfPrime ν K R P).1
  apply uniqueCut D N.ν himage N.ν.isClosedMap Θ hfloor hdis hcod y hs ha
  have hdlt' : topologicalKrullDim N.T.S < topologicalKrullDim X.S := by
    obtain ⟨n,hn,_⟩ := hLC.2.1.2.1
    rw [hdim,hn,← Nat.cast_one (R := WithBot ℕ∞),← Nat.cast_add]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨n,hn,_⟩ := hLC.2.1.2.1
  have hlt : n < d₀ := by rw [dim,hn] at hdlt';exact_mod_cast hdlt'
  have hp' : ProjectiveOver (N.ν ≫ D.f.f) :=
    ⟨IsProjectiveMorphism.comp hN.1 D.f.projective.1,by rw [Category.assoc,D.f.projective.2,hN.2]⟩
  apply floorFibre hn (prior k n (by omega)) _ hp' L Θ hdlt (rationalDifferent hp range D N hdl L Θ hΘ)
    (qFloor D N ν e Θ hfloor hdis) (ampleDifferent D N hN L Θ hΘ hLC.2.1.2.2)
  exact hy.preimage_of_isClosedMap
    hi N.ν.isClosedMap (hs.trans himage.ge)

end BCHM.Comparison.CrossingLocal
end
end
