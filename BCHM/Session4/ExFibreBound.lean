module

public import BCHM.Numerical
import BCHM.Session4.Mobile
import BCHM.Session4.StageRestrict
import BCHM.Session5.Ample
import BCHM.Session5.MovNef
import BCHM.Session1.Linear
import BCHM.Session1.Restriction
import BCHM.Session4.Stein
import BCHM.Session3.GStepsNormalizeFloor
import BCHM.Session1.SystemsNegative
import BCHM.Session1.SystemsTwists
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Coefficients of effective divisors in one numerical class. If the
coefficient at one fibre component is bounded, then so is the
coefficient at a neighbouring component which meets it horizontally.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open Session1 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y V : Variety k} {π : X.S ⟶ U.S}

private theorem boundFromNegative (hp : ProjectiveOver π) (hx : IsNormal X.S)
    {A E H : Divisor X} (hA : RCartier A) (hE : RCartier E) (hH : RCartier H)
    (hn : ¬ PseudoEffective π (-H)) (M : ℝ) :
    ∃ L : ℝ, ∀ (m r : ℝ) (G : Divisor X), 0 ≤ m → m ≤ M → 0 ≤ G →
      NumEq π G (A+(-m) • E+(-r) • H) → r ≤ L := by
  by_contra! h
  apply hn
  refine ⟨by simpa using realSmul hH (-1),fun J hJ ε hε => ?_⟩
  let T := (ε/2) • J
  have hT : Ample π T := ampleScale hJ (half_pos hε)
  obtain ⟨δ,hδ,hδ'⟩ := ampleOpen π hp hx T A hT hA
  obtain ⟨η,hη,hη'⟩ := ampleOpen π hp hx T E hT hE
  obtain ⟨m,r,G,hm,hm',hg,he,hr⟩ := h (max (1/δ) (M/η))
  have hr' : 0 < r := (div_pos one_pos hδ).trans (max_lt_iff.mp hr).1
  have ha : |-(1/r)| < δ := by
    rw [abs_neg,abs_of_pos (div_pos one_pos hr')]
    exact (div_lt_iff₀ hr').mpr ((mul_comm r δ) ▸ (div_lt_iff₀ hδ).mp (max_lt_iff.mp hr).1)
  have hb : |m/r| < η := by
    rw [abs_of_nonneg (div_nonneg hm hr'.le)]
    apply (div_lt_iff₀ hr').mpr
    rw [mul_comm]
    exact hm'.trans_lt ((div_lt_iff₀ hη).mp (max_lt_iff.mp hr).2)
  let S := T+(-(1/r)) • A+(T+(m/r) • E)
  have hs : Ample π S := ampleAddNef π hp hx _ _ (hδ' _ ha) (nefOfAmple (hη' _ hb))
  apply bigOfNumerical π hp hx (S+r⁻¹ • G) _ _ ⟨S,hs,
    le_add_of_nonneg_right (smul_nonneg (inv_pos.mpr hr').le hg)⟩
  have eq : S+r⁻¹ • G-(-H+ε • J) = r⁻¹ • (G-(A+(-m) • E+(-r) • H)) := by
    dsimp only [S,T]
    rw [smul_sub,smul_add,smul_add,smul_smul,smul_smul,mul_neg,mul_neg,inv_mul_cancel₀ hr'.ne']
    module
  rw [NumEq,eq]
  refine ⟨realSmul he.1 _,fun C hc => ?_⟩
  rw [degree_smul hx C he.1,he.2 C hc,mul_zero]

section
variable {f : Y.S ⟶ X.S}

omit [IsAlgClosed k] in
private theorem primeSupport (Q : Prime X) : support Q.divisor = Q.locus := by
  ext x
  simp [support,Prime.divisor,Prime.locus]

omit [IsAlgClosed k] in
private theorem distinctPrimes {P Q : Prime X} (hn : Q ≠ P) : P.val ∉ Q.locus := by
  intro h
  have hs := specializes_iff_mem_closure.mpr h
  have hlt : P.val < Q.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs)
    (fun h' => hn (Subtype.ext (hs.antisymm (Scheme.le_iff_specializes.mp h')).eq))
  have := Order.coheight_add_one_le hlt
  rw [P.property,Q.property] at this
  norm_num at this

omit [IsAlgClosed k] in
private theorem nonnegPrime (P : Prime X) : 0 ≤ P.divisor := by
  intro Q
  simp only [Prime.divisor,Finsupp.single_apply,Finsupp.zero_apply]
  split <;> simp

omit [IsAlgClosed k] in
private theorem restrictPositive (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hc : ∀ P : Prime X, Cartier P.divisor)
    {P : Prime X} (hη : f (genericPoint Y.S) = P.val)
    {D : Divisor X} (hd : 0 ≤ D) (hz : D P = 0) :
    ∃ G : Divisor Y, Restricts f D G ∧ 0 ≤ G := by
  let e := (Fintype.equivFin ↥D.support).symm
  let S := fun i => (e i).val
  have h (i) : ∃ G : Divisor Y, RestrictsCartier f (S i).divisor G ∧ 0 ≤ G := by
    have hn : S i ≠ P := fun he => (Finsupp.mem_support_iff.mp (e i).property)
      (show D (S i) = 0 from he.symm ▸ hz)
    have havoids : f (genericPoint Y.S) ∉ support (S i).divisor := by
      rw [hη,primeSupport]
      exact distinctPrimes hn
    obtain ⟨G,hr,hG,_⟩ := BPF.restrictEffectiveCartier hy hx (hc (S i)) (nonnegPrime _) havoids
    exact ⟨G,hr,hG⟩
  choose G hG hg using h
  refine ⟨∑ i, D (S i) • G i,
    ⟨_,fun i => D (S i),fun i => (S i).divisor,G,hG,?_,rfl⟩,
    Finset.sum_nonneg fun i _ => smul_nonneg (hd _) (hg i)⟩
  calc
    D = ∑ Q ∈ D.support, D Q • Q.divisor := by
      simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single_one] using D.sum_single.symm
    _ = ∑ Q : D.support, D Q.val • Q.val.divisor := (Finset.sum_finset_coe _ _).symm
    _ = _ := (Equiv.sum_comp e (fun Q => D Q.val • Q.val.divisor)).symm

omit [IsAlgClosed k] in
private theorem restrictOne {D : Divisor X} {G : Divisor Y} (h : RestrictsCartier f D G) :
    Restricts f D G := ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => h,by simp,by simp⟩

private theorem numericalOnCut (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : ProjectiveOver f) {g : Y.S ⟶ V.S} {b : V.S ⟶ U.S} (hcomm : g ≫ b = f ≫ π)
    {D E : Divisor X} {L J : Divisor Y} (hd : Restricts f D L) (he : Restricts f E J)
    (hn : NumEq π D E) : NumEq g L J := by
  have hr : Restricts f (D-E) (L-J) := by
    simpa only [neg_one_smul,← sub_eq_add_neg] using restrictLinear hd he (-1)
  refine ⟨?_,fun C hc => ?_⟩
  · obtain ⟨n,c,_,B,hB,_,e⟩ := hr
    exact ⟨n,c,B,fun i => (hB i).2.1,e⟩
  rcases NV.restrictDegree hx hy f hf.2 hr C with hz|⟨F,hF,hg⟩
  · exact hz
  apply hg.trans
  apply hn.2
  intro x y
  obtain ⟨u,hu⟩ := show F.f x ∈ Set.range (C.f ≫ f) from hF ▸ Set.mem_range_self x
  obtain ⟨v,hv⟩ := show F.f y ∈ Set.range (C.f ≫ f) from hF ▸ Set.mem_range_self y
  have hw : C.Vertical (f ≫ π) := by
    rw [←hcomm]
    exact fun i j => congrArg b (hc i j)
  rw [← hu,← hv]
  exact hw u v

/-- A fixed class and a specified prime where each divisor avoids
the generic point. The bound is uniform over all such members. -/
def OrderBound (π : X.S ⟶ U.S) (A : Divisor X) (E P : Prime X) : Prop :=
  ∃ M : ℝ, ∀ D : Divisor X, 0 ≤ D → NumEq π D A → D E = 0 → D P ≤ M

theorem neighborBound (hx : IsNormal X.S) (hc : ∀ P : Prime X, Cartier P.divisor)
    (hy : IsNormal Y.S) (hf : ProjectiveOver f)
    {g : Y.S ⟶ V.S} {b : V.S ⟶ U.S} (hg : Contraction g) (hcomm : g ≫ b = f ≫ π)
    {P Q : Prime X} (hη : f (genericPoint Y.S) = P.val) (hne : Q ≠ P)
    {H : Divisor Y} (hH : RestrictsCartier f Q.divisor H) (hn : ¬ PseudoEffective g (-H))
    {A : Divisor X} (hA : Cartier A) {E : Prime X} (hp : OrderBound π A E P) :
    OrderBound π A E Q := by
  obtain ⟨M,hm⟩ := hp
  obtain ⟨J,hJ⟩ := restrictCartier_exists hx f hA
  obtain ⟨T,hT⟩ := restrictCartier_exists hx f (hc P)
  obtain ⟨L,hL⟩ := boundFromNegative hg.1 hy (realCartier hJ.2.1) (realCartier hT.2.1)
    (realCartier hH.2.1) hn (max 1 M)
  refine ⟨L,fun D hd he hz => ?_⟩
  let F := D+(-(D P)) • P.divisor + (-(D Q)) • Q.divisor
  have hF : 0 ≤ F := by
    intro R
    by_cases hRP : R = P
    · subst R; simp [F,Prime.divisor,hne]
    by_cases hRQ : R = Q
    · subst R; simp [F,Prime.divisor,hne.symm]
    simpa [F,Prime.divisor,Finsupp.single_apply,Ne.symm hRP,Ne.symm hRQ] using hd R
  have hP : F P = 0 := by simp [F,Prime.divisor,hne]
  obtain ⟨G,hG,hg'⟩ := restrictPositive hx hy hc hη hF hP
  apply hL _ _ G (hd P) ((hm D hd he hz).trans (le_max_right _ _)) hg'
  apply numericalOnCut hx hy hf hcomm hG
    (restrictLinear (restrictLinear (restrictOne hJ) (restrictOne hT) (-(D P)))
      (restrictOne hH) (-(D Q)))
  rw [NumEq,show F - (A + (-(D P)) • P.divisor + (-(D Q)) • Q.divisor) = D-A by
    unfold F; abel]
  exact he

end

omit [IsAlgClosed k] in
private theorem finiteGeneric (b : V.S ⟶ U.S) [AlgebraicGeometry.IsFinite b]
    (x : V.S) (hx : b x = b (genericPoint V.S)) : x = genericPoint V.S := by
  let F := b ⁻¹' ({b x} : Set U.S)
  have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp
    (b.isDiscrete_preimage_singleton _)
  have h : (⟨genericPoint V.S,hx.symm⟩ : F) ⤳ ⟨x,rfl⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes x)
  exact congrArg Subtype.val h.eq.symm

omit [IsAlgClosed k] in
private theorem horizontalCut (hy : IsNormal Y.S) {g : Y.S ⟶ V.S}
    (hg : Contraction g) {b : V.S ⟶ U.S} [AlgebraicGeometry.IsFinite b]
    {H : Divisor Y} (hH : Cartier H) (he : 0 ≤ H)
    {y : Y.S} (hyH : y ∈ support H) (hyb : b (g y) = b (g (genericPoint Y.S))) :
    ¬ PseudoEffective g (-H) := by
  obtain ⟨R,hR,hyR⟩ := Set.mem_iUnion₂.mp hyH
  obtain ⟨u,hu⟩ := hg.2.2.1 (genericPoint V.S)
  have h₀ := (genericPoint_specializes u).map g.continuous
  rw [hu] at h₀
  rw [(h₀.antisymm (genericPoint_specializes _)).eq] at hyb
  have hw := finiteGeneric b (g y) hyb
  have hR' : Bounded.Horizontal g R := by
    have hh := (specializes_iff_mem_closure.mpr hyR).map g.continuous
    rw [hw] at hh
    exact (hh.antisymm (genericPoint_specializes _)).eq
  have hr : RationalDiv H := by
    intro Q
    obtain ⟨O,t,hQ,_,ht⟩ := hH Q.val
    exact ⟨ord Q t,by simp [ht Q hQ]⟩
  have ht : Bounded.QRel g (-(-H)) H :=
    ⟨1,one_pos,by rw [neg_neg,sub_self,smul_zero]; exact Bounded.twistZero g⟩
  exact Bounded.Marked.antiHorizontal hy hg hr he ht hR'
    ((he R).lt_of_ne (Finsupp.mem_support_iff.mp hR).symm)

/-- Propagate a uniform bound through an intersection lying over the
generic point of the image of P. -/
theorem orderBoundOfMeeting (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hc : ∀ P : Prime X, Cartier P.divisor) {A : Divisor X} (hA : Cartier A)
    {E P Q : Prime X} (hP : OrderBound π A E P)
    {x : X.S} (hxP : x ∈ P.locus) (hxQ : x ∈ Q.locus) (he : π x = π P.val) :
    OrderBound π A E Q := by
  by_cases hne : Q = P
  · rwa [hne]
  obtain ⟨N,hf,hN,_⟩ := Graphs.normalizeFloor P
  have hη : N.ν (genericPoint N.T.S) = P.val := by
    have h₁ : N.ν (genericPoint N.T.S) ∈ P.locus := hN ▸ Set.mem_range_self _
    obtain ⟨w,hw⟩ := show P.val ∈ Set.range N.ν by rw [hN]; exact subset_closure rfl
    have h₂ := (genericPoint_specializes w).map N.ν.continuous
    rw [hw] at h₂
    exact (h₂.antisymm (specializes_iff_mem_closure.mpr h₁)).eq
  have hproj : ProjectiveOver (N.ν ≫ π) :=
    ⟨IsProjectiveMorphism.comp hf.1 hp.1,by rw [Category.assoc,hp.2,hf.2]⟩
  obtain ⟨V,g,b,hg,_,hb,hcomm⟩ := stein _ hproj N.normal
  have hout : N.ν (genericPoint N.T.S) ∉ support Q.divisor := by
    rw [hη,primeSupport]
    exact distinctPrimes hne
  obtain ⟨H,hH,heff,hs⟩ := BPF.restrictEffectiveCartier N.normal hx (hc Q) (nonnegPrime _) hout
  obtain ⟨y,hy⟩ := show x ∈ Set.range N.ν by rwa [hN]
  apply neighborBound hx hc N.normal hf hg hcomm hη hne hH _ hA hP
  apply horizontalCut N.normal hg (b := b) hH.2.1 heff (y := y)
  · rw [hs,Set.mem_preimage,hy,primeSupport]
    exact hxQ
  · rw [← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply,hy,he,
      ← Scheme.Hom.comp_apply g,hcomm,Scheme.Hom.comp_apply,hη]

/-- On a connected fibre covered by finitely many divisors with
generic point over z, boundedness propagates across the whole cover. -/
theorem orderBoundOnFibre (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hc : ∀ P : Prime X, Cartier P.divisor) {A : Divisor X} (hA : Cartier A)
    (z : U.S) (hconn : _root_.IsPreconnected (π ⁻¹' {z}))
    (S : Finset (Prime X)) (hS : ∀ P ∈ S, π P.val = z)
    (hcov : π ⁻¹' {z} ⊆ ⋃ P ∈ S, P.locus) (E : Prime X) (hE : π E.val = z)
    (Q : Prime X) (hQ : π Q.val = z) : OrderBound π A E Q := by
  have hmem (P : Prime X) (he : π P.val = z) : P ∈ S := by
    obtain ⟨T,hT,ht⟩ := Set.mem_iUnion₂.mp (hcov (show P.val ∈ π ⁻¹' {z} from he))
    exact (show T = P from by_contra fun h => distinctPrimes h ht) ▸ hT
  let U₁ := S.filter (OrderBound π A E)
  let U₂ := S.filter (fun P => ¬ OrderBound π A E P)
  have h₁ : E ∈ U₁ := Finset.mem_filter.mpr ⟨hmem E hE,0,fun _ _ _ h => h.le⟩
  by_contra h
  have h₂ : Q ∈ U₂ := Finset.mem_filter.mpr ⟨hmem Q hQ,h⟩
  have hsub : π ⁻¹' {z} ⊆ (⋃ P ∈ U₁, P.locus) ∪ (⋃ P ∈ U₂, P.locus) := by
    intro y hy
    obtain ⟨P,hP,hy'⟩ := Set.mem_iUnion₂.mp (hcov hy)
    by_cases hm : OrderBound π A E P
    · exact .inl (Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr ⟨hP,hm⟩,hy'⟩)
    exact .inr (Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr ⟨hP,hm⟩,hy'⟩)
  obtain ⟨x,hx',hL,hR⟩ := isPreconnected_closed_iff.mp hconn _ _
    (isClosed_biUnion_finset (fun _ _ => isClosed_closure))
    (isClosed_biUnion_finset (fun _ _ => isClosed_closure)) hsub
    ⟨E.val,hE,Set.mem_iUnion₂.mpr ⟨E,h₁,subset_closure rfl⟩⟩
    ⟨Q.val,hQ,Set.mem_iUnion₂.mpr ⟨Q,h₂,subset_closure rfl⟩⟩
  obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hL
  obtain ⟨T,hT,hxT⟩ := Set.mem_iUnion₂.mp hR
  obtain ⟨hp',hm⟩ := Finset.mem_filter.mp hP
  exact (Finset.mem_filter.mp hT).2 (orderBoundOfMeeting hx hp hc hA hm hxP hxT
    ((show π x = z from hx').trans (hS P hp').symm))

end BCHM.Session4.FullProgram
end
