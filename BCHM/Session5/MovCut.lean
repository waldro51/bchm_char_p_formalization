module

public import BCHM.Session5.MovNefTop
public import BCHM.Session5.MovJet
public import BCHM.Session5.MovSlopeChart
public import BCHM.Session5.MovPoint
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import BCHM.NefReductionSteps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Degree identities on the strict transform of an arbitrary vertical
test variety through the isomorphism locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {W X Y Z B U : Variety k}
variable {ζ : Z.S ⟶ U.S}

theorem restrictionReal {f : W.S ⟶ X.S} {D : Divisor X} {H : Divisor W}
    (h : Restricts f D H) : RCartier H := by
  obtain ⟨m,c,A,B,h,-,e⟩ := h
  exact ⟨m,c,B,fun i => (h i).2.1,e⟩

theorem principalReal {K : Divisor X} (h : K ∈ principalSpace X) : RCartier K := by
  obtain ⟨m,c,A,ha,e⟩ := (show RLinEq K 0 from h)
  rw [sub_zero] at e
  exact ⟨m,c,A,fun i => principalCartier (ha i).choose_spec,e⟩

theorem mapDegSquare [IsAlgClosed k] (hw : IsNormal W.S) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {g : W.S ⟶ X.S} (hg : g ≫ X.toSpec = W.toSpec)
    {p : X.S ⟶ Y.S} (hp : p ≫ Y.toSpec = X.toSpec)
    {D : Divisor Y} {H : Divisor X} {E : Divisor W}
    (hh : Restricts p D H) (he : Restricts (g ≫ p) D E) (C : Curve W) :
    mapDeg C (C.f ≫ g) H = degree C E := by
  rw [mapDegRestriction hw hx hy C (by rw [Category.assoc,hg,C.overK]) hp hh,
    Category.assoc,← mapDegRestriction hw hw hy C C.overK
      (show (g ≫ p) ≫ Y.toSpec = W.toSpec by rw [Category.assoc,hp,hg]) he]
  rfl

theorem systemPull [IsAlgClosed k] (hw : IsNormal W.S) (hy : IsNormal Y.S)
    {g : W.S ⟶ Y.S} (hg : g ≫ Y.toSpec = W.toSpec)
    {π : Y.S ⟶ U.S} (hc : ∀ u v, π (g u) = π (g v))
    {D : Divisor Y} (ha : Ample π D) :
    ∃ E : Divisor W, Restricts g D E ∧ System E ∧ AbsNef E := by
  have aux {A : Divisor Y} {H : Divisor W} (hh : Ample π A)
      (h : Restricts g A H) : AbsNef H := by
    refine ⟨restrictionReal h,fun C => ?_⟩
    change 0 ≤ mapDeg C C.f H
    rw [mapDegRestriction hw hw hy C C.overK hg h]
    exact (mapDegAmple hw hy C (by rw [Category.assoc,hg,C.overK]) hh
      (fun x y => hc (C.f x) (C.f y))).1
  obtain ⟨m,c,A,hA,hD⟩ := ha
  choose L hL using fun i => restrictCartier_exists hy g (hA i).2.1
  let E := ∑ i, c i • L i
  have he : Restricts g D E := ⟨m+1,c,A,L,hL,hD,rfl⟩
  refine ⟨E,he,⟨m+1,c,L,fun i => ⟨(hA i).1,(hL i).2.1,?_⟩,rfl⟩,
    aux ⟨m,c,A,hA,hD⟩ he⟩
  exact aux (ampleOfCartier (hA i).2) ⟨1,fun _ => 1,fun _ => A i,fun _ => L i,
    fun _ => hL i,by simp,by simp⟩

theorem pullNef [IsAlgClosed k] (hw : IsNormal W.S) (hy : IsNormal Y.S)
    {a : Modification W Y} {H : Divisor Y} (hh : AbsAmple H)
    {l : ℕ} {L : Divisor W} (h : PullsTo a (l • H) L) (hr : RCartier L) : AbsNef L := by
  obtain ⟨T,π,hT,hπ,ha⟩ := hh
  have hH : RCartier H := ampleReal ha
  have hl : RCartier (l • H) := by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul hH _
  refine ⟨hr,fun C => ?_⟩
  change 0 ≤ mapDeg C C.f L
  rw [mapDegPull hw hw hy C C.overK hl h]
  by_cases hn : ∃ u v, (C.f ≫ a.f) u ≠ (C.f ≫ a.f) v
  · change 0 ≤ degree (postCurve a C hn) (l • H)
    rw [← Nat.cast_smul_eq_nsmul ℝ, degree_smul hy _ hH]
    exact mul_nonneg (Nat.cast_nonneg _) (BB.positiveAmple hy ⟨T,π,hT,hπ,ha⟩ _).le
  push Not at hn
  rw [mapDegVertical hw C hn hl]

theorem mapDegDifference [IsAlgClosed k] (hw : IsNormal W.S) (hy : IsNormal Y.S)
    {g : W.S ⟶ Y.S} (hg : g ≫ Y.toSpec = W.toSpec)
    {D E H K : Divisor Y} (hd : RCartier D) (he : RCartier E) (hh : RCartier H)
    (hk : K ∈ principalSpace Y) (δ : ℝ) {F : Divisor W}
    (hf : Restricts g (E-(D+δ • H)+K) F) (C : Curve W) :
    degree C F = mapDeg C (C.f ≫ g) E -
      (mapDeg C (C.f ≫ g) D + δ * mapDeg C (C.f ≫ g) H) := by
  change mapDeg C C.f F = _
  rw [mapDegRestriction hw hw hy C C.overK hg hf]
  have hc : (C.f ≫ g) ≫ Y.toSpec = C.T.toSpec := by rw [Category.assoc,hg,C.overK]
  have h := mapDegLinear hw hy C hc (realSub he (realAdd hd (realSmul hh δ)))
    (principalReal hk) 1
  rw [one_smul,principalDegree hy hw hg hk,mul_zero,add_zero] at h
  rw [h,sub_eq_add_neg,← neg_one_smul ℝ,mapDegLinear hw hy C hc he (realAdd hd (realSmul hh δ)),
    mapDegLinear hw hy C hc hd hh,neg_one_mul,sub_eq_add_neg]

theorem adjointRatio [IsAlgClosed k] (hw : IsNormal W.S) (hz : IsNormal Z.S)
    (hb : IsNormal B.S) {g : W.S ⟶ X.S} (hg : g ≫ X.toSpec = W.toSpec)
    (hx : IsNormal X.S) {p : X.S ⟶ Z.S} (hp : p ≫ Z.toSpec = X.toSpec)
    {a : Modification W B} {f : B.S ⟶ Z.S} (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : g ≫ p = a.f ≫ f)
    {A : Divisor Z} {H : Divisor X} {J : Divisor B} {l : ℕ} {L : Divisor W}
    (hh : Restricts p A H) (hJ : RestrictsCartier f A J)
    (hL : PullsTo a (l • J) L) (C : Curve W) :
    degree C L = l * mapDeg C (C.f ≫ g) H := by
  have hj : RCartier J := realCartier hJ.2.1
  have hr : RCartier (l • J) := by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul hj _
  have ha : (C.f ≫ a.f) ≫ B.toSpec = C.T.toSpec := by rw [Category.assoc,a.projective.2,C.overK]
  have hl := mapDegLinear hw hb C ha realZero hj (l:ℝ)
  have hz' : mapDeg C (C.f ≫ a.f) (0 : Divisor B) = 0 := by
    simpa using mapDegLinear hw hb C ha realZero realZero 1
  rw [zero_add,Nat.cast_smul_eq_nsmul,hz',zero_add] at hl
  have hJ' : Restricts f A J := ⟨1,fun _ => 1,fun _ => A,fun _ => J,
    fun _ => hJ,by simp,by simp⟩
  change mapDeg C C.f L = _
  rw [mapDegPull hw hw hb C C.overK hr hL,hl,mapDegRestriction hw hb hz C ha hf hJ',
    mapDegRestriction hw hx hz C (by rw [Category.assoc,hg,C.overK]) hp hh,
    Category.assoc,Category.assoc,hc]

end BCHM.NV.MovingJet
end

/-! A lower bound on volume on the strict transform, using a later
mixed intersection against a fixed polarization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {W X Y Z B U : Variety k}
variable {ζ : Z.S ⟶ U.S} {π : X.S ⟶ U.S} {P : LimitProblem π ζ}
variable {G G' : Polarized ζ} {A : Divisor Z} {δ : ℝ}

def correction (M : SlopeChart G G' A δ) := M.E - (M.D + δ • M.H) + M.K

theorem bOverK (hζ : ProjectiveOver ζ) (G : Polarized ζ) :
    G.b ≫ G.Y.toSpec = G.W.toSpec := by
  rw [← G.projective.2,← Category.assoc,G.compatible,Category.assoc,hζ.2,G.a.projective.2]

theorem bSurj {t : ℝ} {T : PositivePart P t} (h : Induced T G) : Function.Surjective G.b := by
  obtain ⟨u,b,_,_,_,hb,-⟩ := h
  rw [← hb]
  exact Resolution.surjective b

theorem chartBase [IsAlgClosed k] {n : ℕ} (hζ : ProjectiveOver ζ) (hz : IsNormal Z.S)
    (hs : Function.Surjective G.b) (hs' : Function.Surjective G'.b)
    (M : SlopeChart G G' A δ) (hδ : 0 < δ)
    (f : B.S ⟶ Z.S) (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y)) (hb : IsNormal B.S)
    (hi : IsoAt G'.a.f (f (genericPoint B.S)))
    {J : Divisor B} (l : ℕ) (hl : 0 < l) (hJ : RestrictsCartier f A J)
    (hA : VeryAmple (l • J)) (ha : AbsAmple J)
    (a : Modification W B) (g : W.S ⟶ M.R.S) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (hd : topologicalKrullDim W.S = ↑(n+1 : ℕ))
    (hg : g ≫ M.R.toSpec = W.toSpec) (h : g ≫ M.p.f ≫ G.a.f = a.f ≫ f)
    (hu : g (genericPoint W.S) ∉ support (correction M))
    {v} (hv : IsVolume W (n+1) v) :
    ∃ (E : Divisor W) (d : ℝ), Restricts (g ≫ M.p.f ≫ G.b) G.L E ∧
      System E ∧ AbsNef E ∧ MixedDegree G' f (l • J) d ∧ (δ/l)^n*d ≤ v E := by
  have h' : g ≫ M.q.f ≫ G'.a.f = a.f ≫ f := by rw [← M.eq,h]
  have hE : (M.p.f ≫ G.b) ≫ G.Y.toSpec = M.R.toSpec := by
    rw [Category.assoc,bOverK hζ,M.p.projective.2]
  have hD : (M.q.f ≫ G'.b) ≫ G'.Y.toSpec = M.R.toSpec := by
    rw [Category.assoc,bOverK hζ,M.q.projective.2]
  obtain ⟨E,hE',hsE,hnE⟩ := systemPull hw G.normalY
    (show (g ≫ M.p.f ≫ G.b) ≫ G.Y.toSpec = W.toSpec by rw [Category.assoc,hE,hg])
    (π := G.ρ) (by
      intro x y
      change (g ≫ M.p.f ≫ G.b ≫ G.ρ) x = (g ≫ M.p.f ≫ G.b ≫ G.ρ) y
      rw [G.compatible,← Category.assoc M.p.f,← Category.assoc g,h]
      exact hc (a.f x) (a.f y)) G.ample
  obtain ⟨D,hD',_,hnD⟩ := systemPull hw G'.normalY
    (show (g ≫ M.q.f ≫ G'.b) ≫ G'.Y.toSpec = W.toSpec by rw [Category.assoc,hD,hg])
    (π := G'.ρ) (by
      intro x y
      change (g ≫ M.q.f ≫ G'.b ≫ G'.ρ) x = (g ≫ M.q.f ≫ G'.b ≫ G'.ρ) y
      rw [G'.compatible,← Category.assoc M.q.f,← Category.assoc g,h']
      exact hc (a.f x) (a.f y)) G'.ample
  obtain ⟨L,hL,hrL,-⟩ := pullbackExists hb hw a (l • J) (realCartier hA.1)
  have hnL := pullNef hw hb ha hL hrL
  have hpE := properToRestricts (f := M.p.f ≫ G.b) (hs.comp (Resolution.surjective M.p)) G.normalY M.earlier
  have hpD := properToRestricts (f := M.q.f ≫ G'.b) (hs'.comp (Resolution.surjective M.q)) G'.normalY M.later
  let b := chainMod M.p G.a
  have hpH := properToRestricts (Resolution.surjective b) hz M.pulls
  have hdF : RCartier (correction M) :=
    realAdd (realSub (restrictionReal hpE)
      (realAdd (restrictionReal hpD) (realSmul (restrictionReal hpH) δ))) (principalReal M.principal)
  obtain ⟨F,hF,heF⟩ := effectiveOnOpen M.normal hw hdF M.lower hu
  obtain ⟨I⟩ := intersectionExists hw hp (n+1) hd
  let d := I.value (Fin.cons D (fun _ => L))
  refine ⟨E,d,hE',hsE,hnE,⟨W,a,g ≫ M.q.f,D,L,n,I,hw,?_,hi,?_,hL,rfl⟩,?_⟩
  · rw [Category.assoc,h']
  · rw [Category.assoc]; exact hD'
  obtain ⟨H,hH⟩ := MovingTop.ampleWitness hw hp
  rw [MovingTop.nefTop hw I hv hnE hH]
  refine MovingTop.mixedLower hw hp I (div_pos hδ (Nat.cast_pos.mpr hl)) hnD hnE hnL
    heF (restrictionReal hF) (fun C => ?_)
  have he := mapDegSquare hw M.normal G.normalY hg hE hpE hE' C
  have hd := mapDegSquare hw M.normal G'.normalY hg hD hpD hD' C
  have hj := adjointRatio hw hz hb hg M.normal b.projective.2 hf h hpH hJ hL C
  have hf' := mapDegDifference hw M.normal hg (restrictionReal hpD) (restrictionReal hpE)
    (restrictionReal hpH) M.principal δ hF C
  rw [linearDegree hw C D L _ hnD.1 hnL.1,hj,hf',he,hd]
  have hl' := (Nat.cast_pos.mpr hl : (0:ℝ) < l)
  field_simp
  <;> ring

end BCHM.NV.MovingJet
end

/-! Very general points usable with every pair of moving graphs and
a mixed-intersection lower bound detected on a single fixed curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {W X Y Z B U : Variety k}
variable {ζ : Z.S ⟶ U.S} {π : X.S ⟶ U.S} {P : LimitProblem π ζ}

theorem dimNontrivial {z : Z.S} (hz : IsClosed ({z} : Set Z.S)) {V : Set Z.S}
    (hm : z ∈ V) (hi : IsIrreducible V) (hn : V ≠ {z}) :
    0 < topologicalKrullDim V := by
  have : IrreducibleSpace V := isIrreducible_iff_irreducibleSpace.mp hi
  let v : V := ⟨z,hm⟩
  have hv : IsClosed ({v} : Set V) := by
    have he : ({v} : Set V) = Subtype.val ⁻¹' {z} :=
      Set.ext fun _ => ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [he]
    exact hz.preimage continuous_subtypeVal
  let A : IrreducibleCloseds V := ⟨{v},isIrreducible_singleton,hv⟩
  let B : IrreducibleCloseds V := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  refine Order.krullDim_pos_iff.mpr ⟨A,B,lt_of_le_not_ge (Set.subset_univ _) (fun h => hn ?_)⟩
  exact Set.Subset.antisymm (fun x hx => congrArg Subtype.val
    (show (⟨x,hx⟩ : V) = v from h (Set.mem_univ _))) (Set.singleton_subset_iff.mpr hm)

theorem curveAt [Uncountable k] (hp : IsHProjective B.toSpec) (y : B.S)
    (hy : IsClosed ({y} : Set B.S)) (hd : 0 < topologicalKrullDim B.S) :
    ∃ C : Curve B, Meets C y := by
  have h : ({y} : Set B.S) ≠ Set.univ := by
    intro e
    have : Subsingleton B.S := ⟨fun x z => (show x = y from e.ge (Set.mem_univ _)).trans
      (show z = y from e.ge (Set.mem_univ _)).symm⟩
    exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology _)
  obtain ⟨z,-,hc,hz⟩ := NR.avoidClosed (fun _ : Unit => {y}) (fun _ => ⟨hy,h⟩)
    ⊤ ⟨genericPoint B.S,trivial⟩
  obtain ⟨C,hC,-⟩ := throughPair B hp hy hc (fun e => hz () e.symm)
  exact ⟨C,hC⟩

def ChartRegular (S : MovingSequence P) (z : Z.S) : Prop :=
  (∀ i, IsoAt (S.G i).a.f z) ∧ ∀ i j, S.t j < S.t i →
    ∃ M : SlopeChart (S.G i) (S.G j) P.A (S.t i - S.t j),
      IsoAt (M.p.f ≫ (S.G i).a.f) z ∧ ∃ V : Z.S.Opens, z ∈ V ∧
        ∀ r, (M.p.f ≫ (S.G i).a.f) r ∈ V → r ∉ support (correction M)

theorem chartRegular [IsAlgClosed k] (S : MovingSequence P) :
    VeryGeneral Z (ChartRegular S) := by
  have ho (W : Variety k) (a : Modification W Z) : VeryGeneral Z (IsoAt a.f) := by
    have := isProper_of_isProjectiveMorphism a.f a.projective.1
    obtain ⟨O,hO,hi⟩ := isoOpenOfBirational a.f a.birational
    exact (VeryGeneral.ofOpen O hO).imp fun z hz => ⟨O,hz,hi⟩
  refine VeryGeneral.inter (VeryGeneral.forallNat _ (fun i => ho _ (S.G i).a))
    (VeryGeneral.forallNat _ (fun i => VeryGeneral.forallNat _ (fun j => ?_)))
  by_cases h : S.t j < S.t i
  · obtain ⟨M⟩ := slopeChart S h
    let b := chainMod M.p (S.G i).a
    have hc : IsClosed (support (correction M)) :=
      isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hn : genericPoint M.R.S ∉ support (correction M) := by
      intro h
      obtain ⟨P,_,hp⟩ := Set.mem_iUnion₂.mp h
      have e := ((specializes_iff_mem_closure.mpr hp).antisymm (genericPoint_specializes _)).eq
      have hP := P.property
      rw [e,show Order.coheight (genericPoint M.R.S) = 0 from Order.coheight_top _] at hP
      exact zero_ne_one hP
    obtain ⟨V,hV,hv⟩ := lowerOpen b ⟨_,hc.isOpen_compl⟩ hn
    exact ((ho _ b).inter (VeryGeneral.ofOpen V ⟨_,hV⟩)).imp fun z hz _ =>
      ⟨M,hz.1,V,hz.2,hv⟩
  exact (ho _ (S.G i).a).imp fun _ _ hh => (h hh).elim

def PositiveThrough (G : ℕ → Polarized ζ) (z : Z.S) : Prop :=
  ∀ C : Curve Z, C.Vertical ζ → Meets C z → ∃ r : ℝ, 0 < r ∧
    ∀ i d, GraphDegree (G i) C d → r ≤ d

theorem positiveThrough [IsAlgClosed k] (hζ : ProjectiveOver ζ) (hZ : IsNormal Z.S)
    (G : ℕ → Polarized ζ) (z : Z.S)
    (hn : ¬ ∃ C : Curve Z, Meets C z ∧ NullCurve G C)
    (hm : ∀ C : Curve Z, C.Vertical ζ → Meets C z →
      ∃ d : ℕ → ℝ, (∀ i, GraphDegree (G i) C (d i) ∧ 0 ≤ d i) ∧
        Antitone d) :
    PositiveThrough G z := by
  intro C hc hz
  obtain ⟨d,hd,ha⟩ := hm C hc hz
  by_contra! h
  refine hn ⟨C,hz,hc,d,fun i => (hd i).1,?_⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (hd i).2,
    fun a ha' => ?_⟩
  obtain ⟨i,e,he,he'⟩ := h a ha'
  exact (eventually_ge_atTop i).mono fun j hj =>
    ((ha hj).trans_eq (GraphDegree.unique hζ hZ (hd i).1 he)).trans_lt he'

end BCHM.NV.MovingJet
end

/-! A positive lower bound on all mixed intersections for one fixed
test variety, followed by choice of the comparison parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {W X Y Z B U : Variety k}
variable {ζ : Z.S ⟶ U.S} {π : X.S ⟶ U.S} {P : LimitProblem π ζ}

theorem isoGeneric {X Y : Scheme.{u}} {p : X ⟶ Y} {y y' : Y} (hi : IsoAt p y)
    (h : y' ⤳ y) : IsoAt p y' := by
  obtain ⟨O,hO,ho⟩ := hi
  exact ⟨O,h.mem_open O.isOpen hO,ho⟩

theorem mixedMargin [IsAlgClosed k] [Uncountable k] (S : MovingSequence P)
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (hr : ChartRegular S z) (hp : PositiveThrough S.G z)
    (f : B.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y)) (hm : z ∈ Set.range f)
    (hb : IsNormal B.S) (hb' : IsHProjective B.toSpec) (hd : 0 < topologicalKrullDim B.S)
    {J : Divisor B} {l : ℕ} (hl : 0 < l) (hJ : AbsAmple J)
    (hA : VeryAmple (l • J)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j d, MixedDegree (S.G j) f (l • J) d → c ≤ d := by
  obtain ⟨y,hy⟩ := hm
  obtain ⟨C,⟨x,hx⟩⟩ := curveAt hb' y (closedAbove f z hz _ hy) hd
  let E := BB.forwardCurve f hf C
  have he : Meets E z := ⟨x,(congrArg f hx).trans hy⟩
  have hvc : E.Vertical ζ := fun u v => hc (C.f u) (C.f v)
  obtain ⟨r,hr',hrC⟩ := hp E hvc he
  have hd' := degreeRestriction C (l • J) (realCartier hA.1) hb
  obtain ⟨D,hD⟩ := hd'.1
  let b := D.sum fun _ t => t
  have hbD : 0 < b := by
    change 0 < D.sum _
    rw [← hd'.2 D hD,← Nat.cast_smul_eq_nsmul ℝ]
    have h : RCartier J := by
      obtain ⟨_,_,_,_,ha⟩ := hJ
      exact ampleReal ha
    rw [degree_smul hb C h]
    exact mul_pos (Nat.cast_pos.mpr hl) (BB.positiveAmple hb hJ C)
  refine ⟨r/b,div_pos hr' hbD,fun j d h => ?_⟩
  have hi : IsoAt (S.G j).a.f (E.f (genericPoint E.T.S)) := by
    apply isoGeneric (hr.1 j)
    have he : E.f x = z := (congrArg f hx).trans hy
    exact he ▸ (genericPoint_specializes x).map E.f.continuous
  obtain ⟨e,he',_,hle⟩ := NR.mixedBound P.base (S.G j) f hf hc hb hb' _ hA d h E C.f rfl D hD hi
  exact (div_le_iff₀ hbD).mpr ((hrC j _ he').trans hle)

theorem scaledTarget {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ i, 0 < t i) (n : ℕ) {l : ℕ} (hl : 0 < l) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∃ i j, t j < t i ∧ ∀ d e : ℝ, c ≤ d → ((t i - t j) / l)^n * d ≤ e →
      b < (t i)⁻¹ ^ (n+1) * e := by
  obtain ⟨i,hi⟩ := ((ht.const_mul b).eventually
    (gt_mem_nhds (show b * 0 < (c / l^n) / 2^n by rw [mul_zero]; positivity))).exists
  have hti := hp i
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (show 0 < t i/2 by positivity))).exists
  change b * t i < _ at hi
  change t j < _ at hj
  refine ⟨i,j,by linarith,fun d e hd he => ?_⟩
  rw [inv_pow,← div_eq_inv_mul]
  apply (lt_div_iff₀ (pow_pos hti _)).mpr
  calc
    b * t i ^ (n+1) = (b * t i) * t i ^ n := by ring
    _ < ((c / l^n) / 2^n) * t i ^ n := mul_lt_mul_of_pos_right hi (pow_pos hti _)
    _ = ((t i / 2) / l) ^ n * c := by rw [div_pow,div_pow]; ring
    _ ≤ ((t i - t j) / l)^n * d := by
      apply mul_le_mul _ hd hc.le
      · exact pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) _
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) _
    _ ≤ e := he

theorem chartLarge [IsAlgClosed k] [Uncountable k] (S : MovingSequence P)
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (hr : ChartRegular S z) (hp : PositiveThrough S.G z)
    (f : B.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y)) (hm : z ∈ Set.range f)
    (hb : IsNormal B.S) (hb' : IsHProjective B.toSpec)
    {n : ℕ} (hd : topologicalKrullDim B.S = ↑(n+1 : ℕ)) (b : ℝ) :
    ∃ (i : ℕ) (W : Variety k) (a : Modification W B) (q : W.S ⟶ (S.G i).W.S)
      (E : Divisor W) (v : Divisor W → ℝ),
      IsNormal W.S ∧ IsHProjective W.toSpec ∧ UnchangedAbove f z a ∧
      q ≫ (S.G i).a.f = a.f ≫ f ∧ Restricts (q ≫ (S.G i).b) (S.G i).L E ∧
      System E ∧ AbsNef E ∧ IsVolume W (n+1) v ∧ b < v ((S.t i)⁻¹ • E) := by
  obtain ⟨J,l,hl,hJ,hA,hJ'⟩ := amplePull P.contraction.2.1 hb hb' f hf P.ample
  have hd' : 0 < topologicalKrullDim B.S := by rw [hd]; exact_mod_cast Nat.zero_lt_succ _
  obtain ⟨c,hc',h⟩ := mixedMargin S z hz hr hp f hf hc hm hb hb' hd' hl hJ' hA
  obtain ⟨i,j,hij,hb''⟩ := scaledTarget S.tends (fun i => (S.T i).pos) n hl hc' b
  obtain ⟨M,⟨O,hzO,hi⟩,V,hzV,hV⟩ := hr.2 i j hij
  let p := chainMod M.p (S.G i).a
  have hη : f (genericPoint B.S) ⤳ z := by
    obtain ⟨y,hy⟩ := hm
    exact hy ▸ (genericPoint_specializes y).map f.continuous
  have : IsIso (p.f ∣_ O) := hi
  obtain ⟨W,a,g,hw,hg,hgf,hiso⟩ := strictModel hb f hf p O (hη.mem_open O.isOpen hzO)
  have hpW : IsHProjective W.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hb'
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hdW : topologicalKrullDim W.S = ↑(n+1 : ℕ) :=
    (a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap).trans hd
  have hv := Growth.volumeSpec (Nat.zero_lt_succ n) hw hpW hdW
  have hu : g (genericPoint W.S) ∉ support (correction M) := by
    apply hV
    change (g ≫ p.f) (genericPoint W.S) ∈ V
    rw [hgf]
    obtain ⟨y,hy⟩ := hm
    obtain ⟨w,hw⟩ := Resolution.surjective a y
    exact (genericPoint_specializes w).mem_open ((a.f ≫ f) ⁻¹ᵁ V).isOpen
      (show (a.f ≫ f) w ∈ V by rw [Scheme.Hom.comp_apply,hw,hy]; exact hzV)
  obtain ⟨E,d,he,hse,hne,hmix,hle⟩ := chartBase P.base P.contraction.2.1
    (bSurj (S.map i)) (bSurj (S.map j)) M (sub_pos.mpr hij) f hf hc hb
    (isoGeneric (hr.1 j) hη) l hl hJ hA hJ' a g hw hpW hdW hg hgf hu hv
  refine ⟨i,W,a,g ≫ M.p.f,E,_,hw,hpW,fun w hw => hiso w (hw.symm ▸ hzO),
    (Category.assoc _ _ _).trans hgf,?_,hse,hne,hv,?_⟩
  · rw [Category.assoc]; exact he
  exact (hb'' d _ (h _ d hmix) hle).trans_eq
    (hv.2.1 E hne.1 _ (inv_pos.mpr (S.T i).pos).le).symm

end BCHM.NV.MovingJet
end

/-! The exceptional set is the complement of the open on the normalization
where all the resulting sections give the desired inequality. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {W X Y Z B U : Variety k}
variable {ζ : Z.S ⟶ U.S} {π : X.S ⟶ U.S} {P : LimitProblem π ζ}

theorem liftedDegree [IsAlgClosed k] (hζ : ProjectiveOver ζ) (hz : IsNormal Z.S)
    (hb : IsNormal B.S) (hw : IsNormal W.S)
    (f : B.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ Z.toSpec = B.toSpec)
    (a : Modification W B) (G : Polarized ζ) (q : W.S ⟶ G.W.S)
    (he : q ≫ G.a.f = a.f ≫ f) {E : Divisor W}
    (hE : Restricts (q ≫ G.b) G.L E)
    (C : Curve B) (g : C.T.S ⟶ W.S) (hg : g ≫ a.f = C.f)
    {d : ℝ} (hd : GraphDegree G (BB.forwardCurve f hf C) d) :
    mapDeg C g E = d := by
  obtain ⟨h,hh,A,hA,rfl⟩ := hd
  have hq : q ≫ G.W.toSpec = W.toSpec := by
    rw [← G.a.projective.2,← Category.assoc,he,Category.assoc,hf,a.projective.2]
  have h' : Lifts G.toMapGraph (BB.forwardCurve f hf C) (g ≫ q) :=
    ⟨by rw [Category.assoc,he,← Category.assoc,hg],hh.2⟩
  obtain rfl := hh.unique h'
  have hg' : g ≫ W.toSpec = C.T.toSpec := by
    rw [← a.projective.2,← Category.assoc,hg,C.overK]
  have hq' : (q ≫ G.b) ≫ G.Y.toSpec = W.toSpec := by
    rw [Category.assoc,bOverK hζ,hq]
  rw [mapDegRestriction hb hw G.normalY C hg' hq' hE,← Category.assoc]
  exact mapDegEval hb G.normalY C (by rw [Category.assoc,bOverK hζ,
    Category.assoc,hq,hg']) hA

theorem cutOnModel [IsAlgClosed k] [Uncountable k] (S : MovingSequence P)
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (hr : ChartRegular S z) (hp : PositiveThrough S.G z)
    (f : B.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y)) (hm : z ∈ Set.range f)
    (hb : IsNormal B.S) (hb' : IsHProjective B.toSpec)
    {n : ℕ} (hd : topologicalKrullDim B.S = ↑(n+1 : ℕ)) (R : ℝ) :
    ∃ (i : ℕ) (O : B.S.Opens), genericPoint B.S ∈ O ∧
      ∀ C : Curve B, C.f (genericPoint C.T.S) ∈ O → Meets (BB.forwardCurve f hf C) z →
        ∀ m, pointOrder (BB.forwardCurve f hf C) z m → ∀ d,
          GraphDegree (S.G i) (BB.forwardCurve f hf C) d → R*S.t i*m < d := by
  obtain ⟨b,hbnd⟩ := branchThreshold f hf hd z hz hm R
  obtain ⟨i,W,a,q,E,v,hw,hpw,hu,he,hE,hs,hn,hv,hvol⟩ :=
    chartLarge S z hz hr hp f hf hc hm hb hb' hd b
  have ht := (S.T i).pos
  obtain ⟨O,hO,ho⟩ := hbnd W a hu hw hpw v hv _ (hs.scale (inv_pos.mpr ht)) hvol
  refine ⟨i,O,hO,fun C hC hm m horder d hd => ?_⟩
  by_cases hm' : m = 0
  · obtain ⟨r,hr,hr'⟩ := hp (BB.forwardCurve f hf C) (fun x y => hc _ _) hm
    rw [hm',Nat.cast_zero,mul_zero]
    exact hr.trans_le (hr' _ d hd)
  obtain ⟨g,hg,h⟩ := ho C hC
  have h' := h m horder (Nat.pos_of_ne_zero hm')
  have hg' : g ≫ W.toSpec = C.T.toSpec := by
    rw [← a.projective.2,← Category.assoc,hg,C.overK]
  have heq := mapDegLinear hb hw C hg' realZero hn.1 (S.t i)⁻¹
  have hz' : mapDeg C g (0 : Divisor W) = 0 := by
    simpa using mapDegLinear hb hw C hg' realZero realZero 1
  rw [zero_add,hz',zero_add] at heq
  rw [heq,liftedDegree P.base P.contraction.2.1 (by assumption) hw f hf a (S.G i) q he hE C g hg hd,
    ← div_eq_inv_mul] at h'
  rw [mul_right_comm]
  exact (lt_div_iff₀ ht).mp h'

theorem cutAtPoint [IsAlgClosed k] [Uncountable k] (S : MovingSequence P)
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (hr : ChartRegular S z) (hp : PositiveThrough S.G z)
    (V : Set Z.S) (hm : z ∈ V) (hv : IsClosed V) (hi : IsIrreducible V)
    (hn : V ≠ {z}) (hc : V ⊆ ζ ⁻¹' {ζ z}) (R : ℝ) :
    ∃ (i : ℕ) (F : Set Z.S), IsClosed F ∧ F ⊂ V ∧
      ∀ C : Curve Z, Meets C z → Set.range C.f ⊆ V → ¬ Set.range C.f ⊆ F →
        ∀ m, pointOrder C z m → ∀ d, GraphDegree (S.G i) C d → R*S.t i*m < d := by
  obtain ⟨B,f,hfin,hf,n,hb,hb',hd,hf',hlift⟩ :=
    finiteModel P.base V z hz hc hv hi (dimNontrivial hz hm hi hn)
  have hc' (x : B.S) : ζ (f x) = ζ z := hc (hf'.le (Set.mem_range_self _))
  obtain ⟨i,O,hO,h⟩ := cutOnModel S z hz hr hp f hf
    (fun x y => (hc' x).trans (hc' y).symm) (hf'.ge hm) hb hb' hd R
  obtain ⟨F,hF,hFV,h'⟩ := hlift O hO
  refine ⟨i,F,hF,hFV,fun C hm hV hnot => ?_⟩
  obtain ⟨E,rfl,he⟩ := h' C hV hnot
  exact h E he hm

end BCHM.NV.MovingJet
end
