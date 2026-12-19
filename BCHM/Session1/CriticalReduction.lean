module

public import BCHM.Session1.CriticalPrograms
public import BCHM.Session1.ThroughChar
public import BCHM.Session1.CriticalTree
public import BCHM.Session3.GenericStep

import all BCHM.Session3.GenericTerminal
import all BCHM.Session3.GenericStep
import BCHM.Session3.CoordinateConstruction
import BCHM.Session3.ZeroCase
import BCHM.Session3.GStepsLength
import BCHM.Session2.CrossingFrame
import BCHM.Session5.Ample
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import BCHM.Session3.ExtraBase
import BCHM.Session3.GStepsChartSNC
import BCHM.Session3.ValTransfer
import BCHM.Session1.CriticalCompareReturn
import BCHM.Session3.GraphClean
import BCHM.Session3.PencilInduction

/-! Cut out a single crossing over the generic point and reduce the
number of unit components. The marked transition keeps the given
characteristic when the dimension equals p. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Zero Comparison Session5
variable {k : Type u} [Field k] {X W Y T : Variety k}
    {a : Modification X W} {D : Prime W} {F : Finset X.F}
    {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
    {b : Modification Y T} {K B : Divisor Y} {p : ℕ}
variable [IsAlgClosed k]
variable [CharP k p]
theorem negative_data_through_char (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) Y) {S : Prime Y}
    (h : NegativeFloor b K S B) : Data (p+1) b K (S.divisor+B) := by
  obtain ⟨hf,hp',hr,_,_,hs,hc,hR,_,hn⟩ := h
  have hx := hp'.1.2.1.1
  choose U hu hsnc using fun P => Refinement.snc_at_prime hp hx P (S.divisor+B)
  refine ⟨hd,hf,hs,hc,hR,⟨hp'.1,⨆ P,U P,?_,?_⟩,ratAdd (rat_prime S) hr,?_⟩
  · intro x hx
    obtain ⟨P,hP⟩ := Opens.mem_iSup.mp hx
    exact hsnc P x hP
  · intro Z hz g Q hq
    by_cases he : Order.coheight (g.f Q.val) = 1
    · exact Opens.mem_iSup.mpr ⟨⟨_,he⟩,hu _⟩
    exact (lt_irrefl _ (hp'.2 Z hz g Q he 0 hq)).elim
  · rwa [← add_assoc]

end BCHM.Graphs.Reduction
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Zero
open Comparison Comparison.CrossingLocal Session1
variable {k : Type u} [Field k] {X V : Variety k}
theorem zeroCut_through_char [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) [Fact (5 < p)]
    (range : InRange (p+1) X) (D : TwoFloors X V)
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
  obtain ⟨hinj,_⟩ := Bounded.Meeting.normalizeCritical hp D.factorial _ _ hdl hb N
  have := N.closed
  have hi : Function.Injective N.ν := N.i.isClosedEmbedding.injective.comp N.n.f.injective
  have := isProper_of_isProjectiveMorphism _ hN.1
  obtain ⟨L,Θ,hΘ,hLC⟩ := Bounded.Meeting.adjunctionCritical hp _ _ hdl.1 hb N
  obtain ⟨hdlt,_,hstr,hfloor⟩ := Bounded.Meeting.dltAdjunctionCritical hp (ThroughChar.ofCap (by exact Fact.out) range) _ _ hdl hb D.factorial N L Θ hΘ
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

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Y T : Variety k} {p : ℕ}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
  {c : Modification Y T} {K B : Divisor Y} {g : W.S ⟶ U.S}
theorem Prepared.cut_at_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)] {L : TwoFloors Y T}
    (h : Prepared (p+1) L B) (x : T.S) (hx : FailsAt L.f L.K B x)
    (hd : ∀ A, QCartier A → NumEq L.f.f A 0 → Descends L.f.f A) :
    ∃ (J : Window L.f L.K B) (M : TwoFloors J.Y J.T),
      Prepared (p+1) M (Open.divisor J.i B) ∧ Nonempty (Crossing M) ∧
      M.f = J.b ∧ M.K = Open.divisor J.i L.K ∧ Open.prime J.i M.S = L.S ∧ J.j J.x = x := by
  have hs := h.data.fibre_at x hx L.S L.negative
  have ha := h.data.fibre_at x hx L.A (h.anti _ h.two)
  have := isProper_of_isProjectiveMorphism _ L.f.projective.1
  have hconn := L.f.f.isConnected_preimage_singleton_of_isIso_app L.contr.2.2.2 x
  obtain ⟨N,hN,himage,hdim⟩ := normalizeFloor L.S
  obtain ⟨z,hz⟩ := Resolution.surjective L.f x
  obtain ⟨O,hO,_,y,hy,huy,hm,he⟩ := zeroCut_through_char hp h.data.range L N hN himage hdim x ha hconn hs
    ⟨z,ha hz,hz⟩
  obtain ⟨J,hj,hjx,M,hr,hk,hS,hA,hM⟩ := prepare_at h.data L.S L.A h.one h.two L.distinct
    h.anti hd x hx O hO
  have hf : x ∈ Set.range J.j := ⟨J.x,hjx⟩
  have him : y ∈ Set.range J.i := by
    rw [J.image]
    have hmem : L.f.f z ∈ Set.range J.j := by rw [hz]; exact hf
    exact ((he z (hz.symm ▸ hO) ⟨hs hz,ha hz⟩).map L.f.f.continuous).mem_open
      J.j.isOpenEmbedding.isOpen_range hmem
  obtain ⟨v,hv,hcut⟩ := restricted_cut J L.S L.A M.S M.A hS hA y hy him hm (by
    intro w hw
    rw [J.image] at hw
    exact he w (hj hw))
  obtain ⟨C,_⟩ := CrossingFrame.inRangeCritical hp (ThroughChar.ofCap (by exact Fact.out) hM.data.range) M v hv hcut
  exact ⟨J,M,hM,⟨C⟩,hr,hk,hS,hjx⟩

theorem Prepared.cut_over_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)] {L : TwoFloors Y T}
    (h : Prepared (p+1) L B) (Z : OverGenericPoint R E g L.f L.K B)
    (hd : ∀ A, QCartier A → NumEq L.f.f A 0 → Descends L.f.f A) :
    ∃ (J : Window L.f L.K B) (M : TwoFloors J.Y J.T),
      Prepared (p+1) M (Open.divisor J.i B) ∧ Nonempty (Crossing M) ∧
      Nonempty (OverGenericPoint R E g M.f M.K (Open.divisor J.i B)) := by
  obtain ⟨J,M,hM,hC,hr,hk,_,hjx⟩ := h.cut_at_through_char hp Z.x Z.fail hd
  refine ⟨J,M,hM,hC,?_⟩
  rw [hr,hk]
  exact Z.restrict J h.data.fac hjx

end BCHM.Graphs.Reduction
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Zero Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Y T : Variety k}
  {p : ℕ} {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
  {b : Modification Y T} {K B : Divisor Y} {r : W.S ⟶ U.S}
set_option maxHeartbeats 1000000 in
theorem to_bare_over_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)] (input : Input k (p+1) (topologicalKrullDim W.S))
    (n : ℕ) (Z : OverGenericPoint R E r b K B) (ha : IsAffine T.S) (d : Data (p+1) b K B)
    (hj : ∃ P : Prime Y, B P = 1) (hn : ∀ P : Prime Y, B P = 1 → Ample b.f (-P.divisor))
    (hsize : (floors B).card ≤ n) : Nonempty (BareOver R E r) := by
  induction n using Nat.strong_induction_on generalizing Y T with
  | ind n ih =>
    obtain ⟨S,hs⟩ := hj
    have hd := input.descend Z.patch.dimension d S hs (hn _ hs)
    by_cases hu : ∀ Q, B Q = 1 → Q = S
    · exact Z.single d ha S hs (hn _ hs) hu hd
    push Not at hu
    obtain ⟨P,hP,hne⟩ := hu
    obtain ⟨V,L,hl,⟨Z₁⟩⟩ := Z.prepare d S P hs hP (Ne.symm hne) hn hd
    obtain ⟨J,D,h',⟨C⟩,⟨Z₂⟩⟩ := hl.cut_over_through_char hp Z₁
      (input.descend Z₁.patch.dimension hl.data L.S hl.one L.negative)
    obtain ⟨M,V',f,A,G,ha',⟨Z₃⟩,hd',hfloors,hanti,hlt⟩ := decrease_over input h' C Z₂
    have hlt' := hlt.trans_le ((open_count J.i _).trans ((open_count V.i _).trans hsize))
    exact ih _ hlt' Z₃ ha' hd' hfloors hanti le_rfl

theorem reduce_over_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)] (input : Input k (p+1) (topologicalKrullDim W.S))
    (h : FirstPatch R E r (p+1)) : Nonempty (BareOver R E r) := by
  obtain ⟨Y,T,b,K,B,ha,d,⟨Z⟩,hj,hn⟩ := h
  exact to_bare_over_through_char hp input _ Z ha d hj hn le_rfl

end BCHM.Graphs.Reduction
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3 Session3.Zero Comparison Reduction
variable {k : Type u} [Field k] {T X W Y V U : Variety k}
    {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {M : Marks Z} {I : Finset T.F} {t : ℚ} {n : ℕ} {f : Fin n → T.F} {p : ℕ}
    {E : SlopeEquations Z.a Z.D F} {a : Modification X W} {K B : Divisor X}
    {r : Z.W.S ⟶ U.S}
namespace MarkedPatch
variable {P : Prime X}
variable [IsAlgClosed k]
variable [CharP k p]
set_option maxHeartbeats 1500000 in
theorem to_single_through_char (hp : p.Prime) [Fact (5 < p)]
    (input : Input k (p+1) (topologicalKrullDim Z.W.S)) (m : ℕ)
    (R : MarkedPatch Z G M I t f E a B P) (d : Data (p+1) a K B) (ha : IsAffine W.S)
    (hr : R.Horizontal r K)
    (hp' : B P = 1) (hn : ∀ Q : Prime X, B Q = 1 → Ample a.f (-Q.divisor))
    (hsize : (floors B).card ≤ m) :
    ∃ (Y V : Variety k) (b : Modification Y V) (N A : Divisor Y) (S : Prime Y),
      (∃ R : MarkedPatch Z G M I t f E b A S, R.Horizontal r N) ∧ Data (p+1) b N A ∧
      IsAffine V.S ∧ A S = 1 ∧ Ample b.f (-S.divisor) ∧ (∀ Q, A Q = 1 → Q = S) := by
  induction m using Nat.strong_induction_on generalizing X W with
  | ind m ih =>
    by_cases hu : ∀ Q, B Q = 1 → Q = P
    · exact ⟨X,W,a,K,B,P,⟨R,hr⟩,d,ha,hp',hn P hp',hu⟩
    push Not at hu
    obtain ⟨Q,hQ,hne⟩ := hu
    obtain ⟨x,hx,hg⟩ := hr
    have hd := input.descend R.C.dimension d P hp' (hn _ hp')
    obtain ⟨V,_,hj,L,hL,hK,hS,_,hl⟩ := prepare_at d P Q hp' hQ (Ne.symm hne) hn hd x hx ⊤ trivial
    have hv : ∃ R₁ : MarkedPatch Z G M I t f E L.f (Open.divisor V.i B) L.S, R₁.Horizontal r L.K := by
      rw [hL,hK]
      exact R.restrict_horizontal V L.S hS d.fac (by rw [hj];exact hg)
    obtain ⟨R₁,x₁,hx₁,hg₁⟩ := hv
    obtain ⟨J,A,h',⟨C⟩,hA,hK',hP,hj'⟩ := hl.cut_at_through_char hp x₁ hx₁
      (input.descend R₁.C.dimension hl.data L.S hl.one L.negative)
    have hj'' : ∃ R₂ : MarkedPatch Z G M I t f E A.f (Open.divisor J.i (Open.divisor V.i B)) A.S,
        R₂.Horizontal r A.K := by
      rw [hA,hK']
      exact R₁.restrict_horizontal J A.S hP hl.data.fac (by rw [hj'];exact hg₁)
    obtain ⟨R₂,hr₂⟩ := hj''
    obtain ⟨U',T',b,N,B',S,⟨R₃,hr₃⟩,hd',ha',hs,hanti,hlt⟩ := decrease input h' C R₂ hr₂
    have hlt' := hlt.trans_le ((open_count J.i _).trans ((open_count V.i _).trans hsize))
    exact ih _ hlt' R₃ hd' ha' hr₃ hs hanti le_rfl

end MarkedPatch
end BCHM.Graphs.Generic
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
open Session3 Session4 Discard
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}
    {Ω : Type u} [Field Ω] {χ : T.F → Ω}
open Reduction
set_option maxHeartbeats 3000000 in
theorem Stalled.initial_through_char (D : MarkedOpen Z G χ) (h : D.Stalled (p+1) M I t f)
    (r₀ : Z.W.S ⟶ U.S) (hx₀ : r₀ Z.x = genericPoint U.S)
    (E : SlopeEquations Z.a Z.D F) :
    ∃ (Y V : Variety k) (b : Modification Y V) (N A : Divisor Y) (P : Prime Y),
      (∃ L : MarkedPatch Z G M I t f E b A P, L.Horizontal r₀ N) ∧
      Data (p+1) b N A ∧ IsAffine V.S ∧ A P = 1 ∧ ∀ Q, A Q = 1 → Ample b.f (-Q.divisor) := by
  obtain ⟨V,u,hu,s,b,w,hk,hr,he,hd,hrat,ho,hm,S,x,O,hS,hs,hneg,hx,hz,hxO,hclean⟩ := h
  have data : Data (p+1) w.f s.K s.B :=
    ⟨hd,s.fac,w.small,w.contraction,w.rank,s.pair,hrat,w.negative⟩
  let r := w.q ≫ u ≫ G.b.f
  obtain ⟨A,g,m,ha,hg,hg0,hm0,hord⟩ := E.local_eq (r x)
  obtain ⟨J,hjx,hj⟩ := window w.contraction x hx (O ⊓ r ⁻¹ᵁ A) ⟨hxO,ha⟩
  have hmem (y : J.Y.S) : w.f.f (J.i y) ∈ O ⊓ r ⁻¹ᵁ A :=
    hj (show J.i y ∈ w.f.f ⁻¹' Set.range J.j by rw [← J.image]; exact Set.mem_range_self _)
  obtain ⟨P,hP⟩ := J.survives data S (w.anti S hneg)
  obtain ⟨U,d,i,hU,hi,hd'⟩ := Open.extend u hk b s.pair.1.2.1.1
  have hik : i ≫ U.toSpec = s.X.toSpec := by
    rw [← d.projective.2,← Category.assoc,hd',Category.assoc,hk,b.projective.2]
  have hq : b.f = w.f.f ≫ w.q := he.trans w.overBase.symm
  have hee (y : J.Y.S) : d.f ((J.i ≫ i) y) = u (b.f (J.i y)) :=
    congrArg (fun q : s.X.S ⟶ G.Z.S => q (J.i y)) hd'
  have hmap : (J.i ≫ i) ≫ (Resolution.compose G.b d).f = J.b.f ≫ J.j ≫ r := by
    change (J.i ≫ i) ≫ d.f ≫ G.b.f = J.b.f ≫ J.j ≫ w.q ≫ u ≫ G.b.f
    rw [Category.assoc,← Category.assoc i,hd',hq]
    simp only [Category.assoc]
    rw [← Category.assoc,J.comm,Category.assoc]
  have ordinary (Q : Prime J.Y) (hQ : Open.divisor J.i s.B Q ≠ 1) :
      Order.coheight ((Resolution.compose G.b d).f ((J.i ≫ i) Q.val)) = 1 := by
    change Order.coheight (G.b.f (d.f ((J.i ≫ i) Q.val))) = 1
    rw [hee]
    exact by_contra fun e => hQ ((ho (Open.prime J.i Q)).mpr e)
  have clear' (y : J.Y.S) : d.f ((J.i ≫ i) y) ∉ support G.H :=
    D.clear _ (hr ⟨_,(hee y).symm⟩)
  have inA (y : J.Y.S) : (Resolution.compose G.b d).f ((J.i ≫ i) y) ∈ A := by
    change G.b.f (d.f ((J.i ≫ i) y)) ∈ A
    rw [hee,hq]
    exact (hmem y).2
  let C : Patch G E J.b (Open.divisor J.i s.B) :=
    ⟨U,hU,d,J.i ≫ i,inferInstance,by rw [Category.assoc,hik,J.hi],J.j ≫ r,
      hmap,ordinary,clear',A,g,m,hg,hg0,hm0,inA,hord⟩
  refine ⟨J.Y,J.T,J.b,_,_,P,⟨⟨C,?_,?_⟩,J.x,J.fails_at s.fac,?_⟩,J.restrict data,J.affine,
    (congrArg s.B hP).trans hS,?_⟩
  · have hcentre : d.f ((J.i ≫ i) P.val) = D.z :=
      (hee P.val).trans ((congrArg (fun P : Prime s.X => u (b.f P.val)) hP).trans hs)
    exact specializes_of_eq ((congrArg G.b.f hcentre).trans D.image).symm
  · have := Open.dominant i
    have := Open.dominant u
    have hfield : (G.fieldMap.trans d.pull).trans (openField i) =
        (G.fieldMap.trans (openField u)).trans b.pull := by
      ext t
      exact (Open.pull_square b d u i hd' (G.fieldMap t)).symm
    change MarkOrders _ _ _ _ ((G.fieldMap.trans d.pull).trans (openField (J.i ≫ i))) _
    rw [openField_comp]
    change MarkOrders _ _ _ _
      (((G.fieldMap.trans d.pull).trans (openField i)).trans (openField J.i)) _
    rw [hfield]
    exact hm.restrict J.i
  · change r₀ (G.b.f (u (w.q (J.j J.x)))) = _
    rw [hjx,hz,D.image,hx₀]
  · intro Q hQ
    apply J.anti Q
    apply w.anti
    apply lt_of_le_of_ne (w.nonpos _ hQ)
    intro hz
    exact Set.disjoint_left.mp (hclean _ hQ hz) (hmem Q.val).1
      ⟨_,subset_closure (Set.mem_singleton _),rfl⟩

end BCHM.Graphs.Generic.MarkedOpen
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session3.Zero Reduction
variable {k : Type u} [Field k] {X W U Y T : Variety k} {p : ℕ}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
  {c : Modification Y T} {K B : Divisor Y} {g : W.S ⟶ U.S}
variable [IsAlgClosed k]
set_option maxHeartbeats 3000000 in
theorem Reduction.BareOver.successor_through_char [CharP k p] (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) X)
    (Z : BareOver R E g) {S : Prime X} {K B : Divisor X}
    (hw : IsAffine W.S) (ha : NegativeFloor a K S B) (he : a.f S.val = D.val)
    (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    {A : Subring X.F} (hA : BaseCoordinates a g A) :
    ∃ Y : Chart X, (F : Set X.F) ⊆ Y.A ∧ (A : Set X.F) ⊆ Y.A ∧ TrivialOn A Y.v ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert (Complement a D) s := by
  let L := Z.C.patch
  let d := Resolution.compose R.b L.d
  have hdim := L.dimension.trans (Session4.dimensionOfModification a).symm
  have hd' : InRange (p+1) Z.Y := ⟨hd.1,hdim.trans_lt hd.2⟩
  have data := negative_data_through_char hp hd' Z.data
  rw [add_zero] at data
  obtain ⟨q,hq⟩ := Z.slope
  have hpr : Comparison.QPrincipal (Z.K+Z.P.divisor-(q:ℝ) • Z.P.divisor) := by
    obtain ⟨_,m,hm,t,ht⟩ := hq
    rw [add_zero] at ht
    exact ⟨m,t,hm,ht⟩
  have hmiss := missing data (fun h => Z.fail ⊤ trivial (flip_on_top _ Z.data.1 _ _ h))
    Z.P hq.1 hpr
  have : IsDominant L.i := Open.dominant L.i
  have : IsDominant d.f := ⟨(Resolution.surjective d).denseRange⟩
  have : IsDominant (Z.c.f ≫ L.r) := by rw [← L.comm]; infer_instance
  have : IsDominant L.r := IsDominant.of_comp Z.c.f L.r
  have hn := ha.2.2.2.2.2.2.1.2.1
  have ho (Q : Prime Z.Y) := R.not_pole hn L.d (L.i Q.val) (L.clear _)
  have hg (t : X.F) (ht : t ∈ F) (Q : Prime Z.Y) :=
    R.regular_away L.d (Open.prime L.i Q) (L.clear Q.val) t ht
  obtain ⟨V,x,r,hr,hx,hord,hF,htr,hmap⟩ := single_chart_with hn a D F Z.c Z.affine Z.K
    Z.P q hq Z.data hmiss L.r d L.normal L.i L.hi L.comm
    (fun Q h => L.ordinary Q (fun hQ => h (Z.unique Q hQ))) ho
    (fun {_} _ Q j => ∀ t ∈ A, ord Q (j t) = 0) (Z.trivial_base hA) hg
  obtain ⟨Y,_,hy,hle,s,hs,hs0,_,hi,hc⟩ := hord.transition_keeps hw ha he hdesc x hx r hmap
  refine ⟨Y,hF.trans hle,(V.includes_base r hmap hA).trans hle,fun t ht => ?_,s,hs,hs0,hi,hc⟩
  rw [hy.value]
  change (ord V.S (V.ι t) : ℝ) = 0
  rw [htr t ht,Int.cast_zero]

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3 Session4 Reduction Discard
variable {k : Type u} [Field k] {X W U : Variety k} {n b p : ℕ}
variable [IsAlgClosed k] [CharP k p]
theorem ReductionData.prepare_through_char (H : ReductionData k (p+1) n) (hp : p.Prime) [Fact (5 < p)]
    (hd : InRange (p+1) X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (D : Prime W) (hD : a.f S.val = D.val)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U)
    (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K (S.divisor+B) f).Nonempty)
    (F : Finset X.F) (hF : (F : Set X.F) ⊆ Complement a D) :
    (∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P) ∧
    ∃ (G : Finset X.F) (R : CoordinateGraph a D G) (E : SlopeEquations a D G),
      F ⊆ G ∧ Nonempty (BareOver R E f) := by
  obtain ⟨z,hz,hfail⟩ := he
  have d := negative_data_through_char hp hd h
  have desc := H.pencil.descend hn d S (by simp [Prime.divisor,h.2.2.2.1]) h.2.2.2.2.2.2.2.2.1
  obtain ⟨G,hG,hc,⟨E⟩⟩ := slope_equations hp hw h hD desc F hF
  obtain ⟨R⟩ := coordinate_graph hw a d.contraction D G hc
  have hpatch := R.first_over_through_char hp H.wall H.zero hd hw E h hD f hf hs hb hi hn z hz hfail
    (H.stop R.b.f z)
  have hdim := (dimensionOfModification a).symm.trans hn
  exact ⟨desc,G,R,E,hG,reduce_over_through_char hp (hdim.symm ▸ H.pencil) hpatch⟩

theorem ReductionData.successors_through_char (H : ReductionData k (p+1) n) (hp : p.Prime) [Fact (5 < p)]
    (hd : InRange (p+1) X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K : Divisor X) (h : NegativeFloor a K S 0)
    (D : Prime W) (hD : a.f S.val = D.val)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U)
    (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K S.divisor f).Nonempty)
    (A : Subring X.F) (hA : BaseCoordinates a f A) : Successors A (Complement a D) := by
  intro F hF
  have fail : (GenericFailures a K (S.divisor+0) f).Nonempty := by simpa using he
  obtain ⟨desc,G,R,E,hG,⟨Y⟩⟩ := H.prepare_through_char hp hd a hw S K 0 h D hD f hf hs hn hb hi fail F hF
  obtain ⟨Q,hQ,ht⟩ := Y.successor_through_char hp hd hw h hD desc hA
  exact ⟨Q,fun _ ht => hQ (hG ht),ht⟩

theorem ReductionData.nonfinite_through_char (H : ReductionData k (p+1) n) (hp : p.Prime) [Fact (5 < p)]
    (hd : InRange (p+1) X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K : Divisor X) (h : NegativeFloor a K S 0)
    (D : Prime W) (hD : a.f S.val = D.val)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U)
    (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K S.divisor f).Nonempty)
    (A : Subring X.F) (hA : BaseCoordinates a f A) :
    ¬ OverGeneric A (Localized (Complement a D) A) :=
  not_finite_of_successors a h.2.2.2.2.2.2.1.2.1 hw D A H.restore
    (H.successors_through_char hp hd a hw S K h D hD f hf hs hn hb hi he A hA)

theorem ReductionData.affine_through_char (H : ReductionData k (p+1) n) (hp : p.Prime) [Fact (5 < p)]
    (hd : InRange (p+1) X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U) (hu : IsAffine U.S)
    (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K (S.divisor+B) f).Nonempty) :
    ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b := by
  let D : Prime W := ⟨a.f S.val,h.2.2.2.2.2.1 S⟩
  obtain ⟨_,G,R,E,_,⟨Y⟩⟩ := H.prepare_through_char hp hd a hw S K B h D rfl f hf hs hn hb hi he ∅
    (by simp)
  let P : Prime Y.T := ⟨Y.c.f Y.P.val,Y.data.2.2.2.2.2.1 Y.P⟩
  let g := Y.C.patch.r ≫ f
  have hg : g ≫ U.toSpec = Y.T.toSpec := by unfold g; rw [Category.assoc,hf,Y.C.overK]
  have dim := Y.C.patch.dimension.trans ((dimensionOfModification a).symm.trans hn)
  have hd' : InRange (p+1) Y.Y := ⟨hd.1,(dim.trans hn.symm).trans_lt hd.2⟩
  have fail : (GenericFailures Y.c Y.K Y.P.divisor g).Nonempty := ⟨Y.C.x,Y.C.horizontal,Y.fail⟩
  have steps := H.successors_through_char hp hd' Y.c Y.affine Y.P Y.K Y.data P rfl g hg hs dim hb hi fail
  obtain ⟨Z,hZ,hU⟩ := bare_over Y.c Y.affine g hu hs hg Y.K Y.P Y.data Y.slope P rfl fail
    H.restore steps
  exact ⟨Z,by rw [hZ];exact dim,by rw [hU];exact hb⟩

theorem ReductionData.generic_through_char (H : ReductionData k (p+1) n) (hp : p.Prime) [Fact (5 < p)]
    (hd : InRange (p+1) X) (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K (S.divisor+B) f).Nonempty) :
    ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b := by
  obtain ⟨w,hw,hfail⟩ := he
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f w))
  obtain ⟨O,hO,ho,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show w ∈ f ⁻¹ᵁ V from hv)
  let t : O.toScheme := ⟨w,ho⟩
  obtain ⟨hp',c,L,G,P,hc,ht⟩ := Open.restrict_failure a K S B h O t hfail
  let T := Open.openPart U V ⟨f w,hv⟩
  let W' := Open.openPart W O ⟨w,ho⟩
  have hsub : Set.range (O.ι ≫ f) ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hle x.property
  let g : W'.S ⟶ T.S := IsOpenImmersion.lift V.ι (O.ι ≫ f) hsub
  have hcomm : g ≫ V.ι = O.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hg : g ≫ T.toSpec = W'.toSpec := by
    change g ≫ V.ι ≫ U.toSpec = O.ι ≫ W.toSpec
    rw [← Category.assoc,hcomm,Category.assoc,hf]
  have hr : Regular T := by
    intro x
    have := hs (V.ι x)
    exact IsRegularLocalRing.of_ringEquiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
  letI : Nonempty V := ⟨⟨f w,hv⟩⟩
  letI : IsIntegral T.S := T.integral
  have hgt : g t = genericPoint T.S := by
    let j : T.S ⟶ U.S := V.ι
    have hj : g ≫ j = O.ι ≫ f := hcomm
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hj,genericPoint_eq_of_isOpenImmersion j]
    exact hw
  exact H.affine_through_char hp ⟨hd.1,(ExtraBase.dimension X _ hp').trans_lt hd.2⟩ c hO P L G hc g hg
    hr hV ((ExtraBase.dimension X _ hp').trans hn)
    ((ExtraBase.dimension U V ⟨f w,hv⟩).trans hb) hi ⟨t,hgt,ht⟩

end BCHM.Graphs.Generic
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3.Descent
variable {k : Type u} [Field k] {T U W : Variety k} {Ω : Type u} [Field Ω]
open Session3 Session3.Glue Session3.Zero Session5
variable [IsAlgClosed k] {Z : Graphs.Chart T} {A : Subring T.F} {χ : T.F → Ω} {x : Z.W.S}
theorem Mark.closed_through_char [IsAffine U.S] {p : ℕ} [CharP k p] (hx : Mark Z χ x) (h : Bad A Z.C χ)
    (g : Z.W.S ⟶ U.S) (hg : DenseRange g)
    (hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ (g.appTop t))))
    (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) Z.Y) (he : g ≫ U.toSpec = Z.W.toSpec) (hu : Regular U)
    (n b : ℕ) (hn : topologicalKrullDim Z.Y.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) :
    ∀ y ∈ closure ({x} : Set Z.W.S), g y = genericPoint U.S → y = x := by
  apply (finiteFailures_through_char hp hd Z.a Z.S Z.K 0 Z.data g he hu hg n b hn hb hi).2 x
  exact ⟨hx.generic h g hg hA,by simpa only [add_zero] using hx.failure h⟩

end BCHM.Graphs.Generic
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T U : Variety k} {A : Subring T.F} {Z Y : Chart T}
  {p b n : ℕ}
variable [IsAlgClosed k]
namespace Above
variable [IsAffine U.S]
variable [CharP k p]
theorem closed_through_char (H : Above U A Z) (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) Z.Y) (hu : Regular U)
    (hn : topologicalKrullDim Z.Y.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) :
    ∀ y ∈ closure ({Z.x} : Set Z.W.S), H.g y = genericPoint U.S → y = Z.x :=
  H.mark.closed_through_char H.bad H.g H.dense H.coords hp hd H.overK hu n b hn hb hi

theorem algebraic_through_char (H : Above U A Z) (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) Z.Y) (hu : Regular U)
    (hn : topologicalKrullDim Z.Y.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (v : T.F → ℝ) (hv : Z.AtPoint v)
    (f : T.F) (hf : f ∈ Z.A) : AlgebraicResidue A v f := by
  have : LocallyOfFiniteType (H.g ≫ U.toSpec) := by rw [H.overK]; exact Z.W.locallyFiniteType
  have := locallyOfFiniteType_of_comp H.g U.toSpec
  exact H.mark.algebraic (Z := Z) H.bad H.g H.dense H.coords
    (H.closed_through_char hp hd hu hn hb hi) v hv f hf

theorem contracts_through_char (H : Above U A Z) (H' : Above U A Y)
    (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) Z.Y) (hu : Regular U)
    (hn : topologicalKrullDim Z.Y.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) {s : T.F} (hs : s ∈ Z.C) (hz : s ≠ 0)
    (he : Y.C = Invert Z.C s) (ha : Z.A ⊆ Y.A) (hm : Z.m ⊆ Y.m) :
    Z.m = Z.A ∩ Y.m :=
  (marked_contraction (Z := Z) (Y := Y) H.g H.dense H.coords (H.closed_through_char hp hd hu hn hb hi)
    H.bad H.mark H'.bad H'.mark hs hz he ha hm).2.2

end Above
end BCHM.Graphs.Generic
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3 Session3.Zero Comparison Reduction CoordinateGraph.MarkedOpen
variable {k : Type u} [Field k] [IsAlgClosed k] {T X W U : Variety k}
    {Z Y : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {M : Marks Z} {I : Finset T.F} {t : ℚ} {m : ℕ} {f : Fin m → T.F} {p b n : ℕ}
    {E : SlopeEquations Z.a Z.D F} {a : Modification X W} {K B : Divisor X} {P : Prime X}
    {A : Subring T.F}
variable [IsAffine U.S] [CharP k p]
theorem retained_above_through_char (H : Above U A Z) (D : ReductionData k (p+1) n)
    (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) T) (hu : Regular U)
    (dim : ∀ Y : Graphs.Chart T, topologicalKrullDim Y.Y.S = topologicalKrullDim T.S)
    (hn : topologicalKrullDim T.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b)
    (V Y : Graphs.Chart Z.Y) (x : V.W.S)
    (r : V.W.S ⟶ Z.W.S) [IsDominant r]
    (hr : r ≫ Z.W.toSpec = V.W.toSpec)
    (hx : H.g (r x) = genericPoint U.S)
    (hfield : ∀ t, V.a.pull.symm (V.ι (Z.a.pull t)) = dominantFunctionFieldMap r t)
    (hres : V.Retains Y x) :
    ∃ X : Chart T, X.base = reindex Z.base Y ∧ Tree.Live (LiveOver U A) X := by
  obtain ⟨j,hj,y,hk,hy,hfail,he⟩ := hres
  let C := reindex Z.base Y
  let g := j ≫ r ≫ H.g
  have hg : g ≫ U.toSpec = C.W.toSpec := by
    unfold g
    rw [Category.assoc,Category.assoc,H.overK,hr,hk]
    rfl
  have hgy : g y = genericPoint U.S := by
    simp only [g,Scheme.Hom.comp_apply,hy,hx]
  have hgd : DenseRange g := by
    intro z
    exact closure_mono (show {genericPoint U.S} ⊆ Set.range g from
      Set.singleton_subset_iff.mpr ⟨y,hgy⟩)
      (specializes_iff_mem_closure.mp (genericPoint_specializes z))
  have := Open.dominant j
  have hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      C.ι.symm (C.a.pull (C.W.S.germToFunctionField ⊤ (g.appTop t))) := by
    rw [H.coords]
    refine congrArg Set.range (funext fun t => ?_)
    apply C.ι.injective
    rw [C.ι.apply_symm_apply]
    apply C.a.pull.symm.injective
    rw [RingEquiv.symm_apply_apply]
    change Y.a.pull.symm (Y.ι (Z.ι (Z.ι.symm _))) = Y.W.S.germToFunctionField ⊤ _
    rw [Z.ι.apply_symm_apply,he,hfield]
    exact pull_app_pair j r H.g y t
  apply above_of_nonfinite C g hg hgd hA
  have hd' : InRange (p+1) C.Y := ⟨hd.1,(dim C).trans_lt hd.2⟩
  exact fun h => D.nonfinite_through_char hp hd' C.a C.affine C.S C.K C.data C.D C.image g hg hu
    ((dim C).trans hn) hb hi ⟨y,hgy,hfail⟩ _ (base_on_chart C g hA) (generic_on_chart C h)

set_option maxHeartbeats 3800000 in
theorem MarkedPatch.localized_through_char (H : Above U A Z) (D : ReductionData k (p+1) n)
    (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) T) (hU : Regular U)
    (dim : ∀ Y : Graphs.Chart T, topologicalKrullDim Y.Y.S = topologicalKrullDim T.S)
    (hn₀ : topologicalKrullDim T.S = n) (hb₀ : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b)
    (L : MarkedPatch Z G M I t f E a B P) (hr : L.Horizontal H.g K)
    (d : Data (p+1) a K B) (hw : IsAffine W.S) (hone : B P = 1) (hn : Ample a.f (-P.divisor))
    (hu : ∀ Q, B Q = 1 → Q = P)
    (hdesc : ∀ A, QCartier A → NumEq Z.a.f A 0 → Descends Z.a.f A) :
    ∃ Y : Chart T, Tree.Live (LiveOver U A) Y ∧ Nonempty (Saved Z G M I t f Y.K Y.S Y.ι) ∧
      ∃ V : Graphs.Chart Z.Y, Y.base = reindex Z.base V ∧ (F : Set Z.Y.F) ⊆ V.A ∧
      ∃ s ∈ Complement Z.a Z.D, s ≠ 0 ∧ s ∈ V.A ∧ s⁻¹ ∈ V.A ∧
        V.C = Invert (Complement Z.a Z.D) s := by
  let C := L.C
  have := Open.dominant C.i
  let b := Resolution.compose G.b C.d
  have : IsDominant b.f := ⟨(Resolution.surjective b).denseRange⟩
  have : IsDominant (a.f ≫ C.r) := by rw [← C.comm]; infer_instance
  have := IsDominant.of_comp a.f C.r
  have hnW := Z.data.2.2.2.2.2.2.1.2.1
  have ho (Q : Prime X) := G.not_pole hnW C.d (C.i Q.val) (C.clear _)
  have hg (u : Z.Y.F) (ht : u ∈ F) (Q : Prime X) :=
    G.regular_away C.d (Open.prime C.i Q) (C.clear Q.val) u ht
  obtain ⟨V₀,r,m,hrF,hr0,hm,hpatch,hord⟩ := C.patch
  have hplt := bare_plt d P hone
  have hordinary (Q : Prime X) (hq : Q ≠ P) := C.ordinary Q (fun e => hq (hu Q e))
  obtain ⟨q,hq⟩ := E.bare b C.normal C.i C.hi hplt.1.2.1.1 hplt.1.2.1.2.1
    P hordinary ho (fun Q => hpatch Q.val) r hr0 m hm hord (hg r hrF P)
  have hb := hq.negative a d.fac hplt d.small d.contraction d.rank hn
  obtain ⟨x,hx,hg₀⟩ := hr
  have hdZ : InRange (p+1) Z.Y := ⟨hd.1,(dim Z.base).trans_lt hd.2⟩
  have hdim := (dim Z.base).trans hn₀
  have hw' := (Session4.dimensionOfModification Z.a).symm.trans hdim
  have hf : FailsAt a K P.divisor x :=
    d.change (D.pencil.descend (C.dimension.trans hw') d P hone hn) (rat_prime P)
      (by simpa using hb.2.2.2.2.2.2.2.2.2) hx
  have heq : G.b.f (C.d.f (C.i P.val)) = C.r (a.f P.val) :=
    congrArg (fun u : X.S ⟶ Z.W.S => u P.val) C.comm
  have hcentre : G.b.f (C.d.f (C.i P.val)) = Z.x := by
    apply H.closed_through_char hp hdZ hU hdim hb₀ hi _ (specializes_iff_mem_closure.mp L.centre)
    rw [heq]
    exact negative_horizontal P hb (C.r ≫ H.g) x hg₀ hf
  obtain ⟨V,x',π,hπ,hx',hpt,hbase,ha,hF,⟨R⟩,he⟩ :=
    single_chart_at hnW Z.a Z.D F a hw K P q hq hb x hf
      (fun u => H.g u = genericPoint U.S) C.r b C.normal C.i C.hi C.comm hordinary ho
      (fun {_} K S e => Nonempty (Saved Z G M I t f K S (Z.ι.trans e)))
      (fun j hj => by
        have hj' : j = openField C.i := by ext u; exact hj u
        subst j
        exact ⟨⟨B,d.dlt,hone,hu,L.orders,C.Z,C.normal,C.d,C.i,C.oi,C.hi,
          hcentre,C.clear,hordinary,fun _ => rfl⟩⟩) hg hg₀
  obtain ⟨Y,_,hres,hkeep,hA,hcut⟩ :=
    ha.transition_at Z.affine Z.data Z.image hdesc x' hx' π he
  obtain ⟨J,hJ,hj⟩ := retained_above_through_char H D hp hd hU dim hn₀ hb₀ hi V Y x' π hbase hpt he hkeep
  refine ⟨J,hj,?_,Y,hJ,hF.trans hA,hcut⟩
  change Nonempty (Saved Z G M I t f J.base.K J.base.S J.base.ι)
  rw [hJ]
  exact R.restrict hres

end BCHM.Graphs.Generic
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Comparison Session1 Session3 Session4 Session3.Zero
variable {k : Type u} [Field k] [IsAlgClosed k] {T U : Variety k}
    {p n b : ℕ} [CharP k p]
set_option maxHeartbeats 5000000 in
theorem step_through_char (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) T) (hn : topologicalKrullDim T.S = n)
    (ih : BCHM.Through.{u} p (n-1)) (R : ReductionData k (p+1) n)
    (A : Subring T.F) [IsAffine U.S] (hu : Regular U)
    (hb : topologicalKrullDim U.S = b) (large : LargerBases k n b) :
    Step (LiveOver U A) := by
  rintro Z ⟨_,⟨H⟩⟩ F hF B I hi hz hm t ht h
  have hd' : InRange (p+1) Z.Y := ⟨hd.1,(chart_dim_through_char hp (ThroughChar.ofCap (by exact Fact.out) hd) Z.base).trans_lt hd.2⟩
  have d := Reduction.negative_data_through_char hp hd' Z.data
  have hneg := Z.data.2.2.2.2.2.2.2.2.1
  have desc := R.pencil.descend ((chart_dim_through_char hp (ThroughChar.ofCap (by exact Fact.out) hd) Z.base).trans hn) d Z.S (by simp [Prime.divisor,Z.data.2.2.2.1]) hneg
  have hF' : (F.image Z.ι : Set Z.Y.F) ⊆ Complement Z.a Z.D := by
    intro g hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
    exact hF hu
  obtain ⟨J,hJ,hJ',⟨E⟩⟩ := slope_equations hp Z.affine Z.data Z.image desc _ hF'
  obtain ⟨G⟩ := coordinate_graph Z.affine Z.a d.contraction Z.D J hJ'
  obtain ⟨D⟩ := marked_open (Z := Z) G H.bad H.mark
  obtain ⟨P⟩ := D.weighted_resolution B hp hi hz hm
  obtain ⟨N⟩ := P.charged_boundary hp ht h hz
  have dim := (chart_dim_through_char hp (ThroughChar.ofCap (by exact Fact.out) hd) Z.base).trans hn
  have fail := N.failure_through_char ht hz hm hp R.wall R.zero ih H.g H.overK H.generic hu hb large hd' dim R.stop
  have hw := (dimensionOfModification Z.a).symm.trans dim
  have red : Reduction.Input k (p+1) (topologicalKrullDim Z.W.S) := by rw [hw];exact R.pencil
  obtain ⟨X,W,a,K,B₀,S,⟨L,hL⟩,data,ha,hS,hanti⟩ :=
    MarkedOpen.Stalled.initial_through_char D fail H.g H.generic E
  obtain ⟨X',W',a',K',B',S',⟨L',hL'⟩,data',ha',hs',hneg',hone⟩ :=
    MarkedPatch.to_single_through_char hp red _ L data ha hL hS hanti le_rfl
  obtain ⟨Y,hY,⟨saved⟩,V,hV,hreg,hC⟩ :=
    L'.localized_through_char H R hp hd hu (chart_dim_through_char hp (ThroughChar.ofCap (by exact Fact.out) hd)) hn hb large hL' data' ha' hs' hneg' hone desc
  have hcut : ∃ s ∈ Z.C, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert Z.C s := by
    change ∃ s ∈ Z.C, s ≠ 0 ∧ s ∈ Y.base.A ∧ s⁻¹ ∈ Y.base.A ∧ Y.base.C = Invert Z.C s
    rw [hV]
    exact CoordinateGraph.MarkedOpen.inverse_on_reindex (Z := Z.base) V hC
  have haY : Z.A ⊆ Y.A := saved.old_ring
  have hpY : ∀ g ∈ Z.m, g ≠ 0 → 0 < Y.v g := saved.positive
  have hmY : Z.m = Z.A ∩ Y.m := by
    obtain ⟨s,hs,hs0,_,_,he⟩ := hcut
    obtain ⟨H'⟩ := hY.2
    exact H.contracts_through_char H' hp hd' hu dim hb large hs hs0 he haY fun g hg =>
      Y.mem_of_positive (haY hg.1) (hpY g hg)
  have := Open.dominant saved.i
  have hbar := transfer_bare hp Z.base Y.base (Resolution.compose G.b saved.d)
    saved.normal saved.i saved.hi saved.field saved.ordinary
    (fun Q => G.not_pole Z.data.2.2.2.2.2.2.1.2.1 saved.d _ (saved.clear Q.val))
  obtain ⟨hv,hq,_⟩ := fixedDiscrepancy hp Y.base
  refine ⟨Y,hY,⟨haY,hmY,hcut,hpY,hbar⟩,
    MarkOrders.pair (Z := Z.base) (Y := Y.base) saved.orders saved.dlt saved.one saved.unique hi hq,
    ?_,positive_min (Z := Z) (Y := Y) hpY hi hz hm,h _ (hbar.1 _ hv) _ (hbar.2 _ _ hq)⟩
  intro g hg
  change g ∈ Y.base.A
  rw [hV]
  exact hreg (hJ (Finset.mem_image_of_mem Z.ι hg))

end BCHM.Graphs.Generic
end
