module

public import BCHM.Session5.MovChoices
public import BCHM.Session5.MovCut
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import BCHM.NefReductionSteps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.NoetherianSpace

/-! The point cost estimate needs only a nef lower bound for a single
graph and eventual positivity on the fixed test curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {W X Y Z B U : Variety k}
variable {ζ : Z.S ⟶ U.S} {π : X.S ⟶ U.S}

def Dominates (G : Polarized ζ) (A : Divisor Z) (t : ℝ) : Prop :=
  ∃ L H : Divisor G.W, Restricts G.b G.L L ∧ PullsTo G.a A H ∧ Nef (G.a.f ≫ ζ) (L - t • H)

def EventuallyPositive (G : ℕ → Polarized ζ) (z : Z.S) : Prop :=
  ∀ C : Curve Z, C.Vertical ζ → Meets C z →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∃ d, GraphDegree (G i) C d ∧ δ ≤ d

theorem mapNef [IsAlgClosed k] (hw : IsNormal W.S) (hx : IsNormal X.S) (C : Curve W)
    {f : C.T.S ⟶ X.S} (hf : f ≫ X.toSpec = C.T.toSpec) (hp : ProjectiveOver π)
    {D : Divisor X} (hd : Nef π D) (hv : ∀ x y, π (f x) = π (f y)) :
    0 ≤ mapDeg C f D := by
  by_cases h : ∃ x y, f x ≠ f y
  · let B : Curve X := { C with f := f, overK := hf, nonconstant := h }
    exact (nefCurveCriterion π hp hx D hd.1).mp hd B hv
  push Not at h
  exact (mapDegVertical hw C h hd.1).ge

theorem nefComparison [IsAlgClosed k] {n : ℕ} (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (I : IntersectionForm W (n+1))
    {E L : Divisor W} (he : AbsNef E) (hl : AbsNef L)
    {δ : ℝ} (hδ : 0 < δ) (hh : AbsNef (E - δ • L)) :
    δ^n * I.value (Fin.cons E (fun _ => L)) ≤ I.value (fun _ => E) := by
  rw [← MovingTop.mixedScale I he.1 hl.1 δ]
  refine MovingTop.monoTop hw hp I _ _ ?_ (fun _ => he) ?_
  · intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i =>
      change AbsNef (δ • L)
      refine ⟨realSmul hl.1 δ,fun C => ?_⟩
      rw [degree_smul hw C hl.1]
      exact mul_nonneg hδ.le (hl.2 C)
  intro i
  cases i using Fin.cases with
  | zero =>
    change AbsNef (E - E)
    rw [sub_self]
    exact ⟨realZero,fun C => by simp [degree_zero hw C]⟩
  | succ i => exact hh

theorem dominatedBound [IsAlgClosed k] {n : ℕ} (hζ : ProjectiveOver ζ) (hz : IsNormal Z.S)
    (G : Polarized ζ) {A : Divisor Z} {t : ℝ} (ht : 0 < t)
    (hdom : Dominates G A t)
    (f : B.S ⟶ Z.S) (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y)) (hb : IsNormal B.S)
    (hi : IsoAt G.a.f (f (genericPoint B.S)))
    {J : Divisor B} (l : ℕ) (hl : 0 < l) (hJ : RestrictsCartier f A J)
    (hA : VeryAmple (l • J)) (ha : AbsAmple J)
    (a : Modification W B) (g : W.S ⟶ G.W.S) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (hd : topologicalKrullDim W.S = ↑(n+1 : ℕ))
    (hg : g ≫ G.W.toSpec = W.toSpec) (h : g ≫ G.a.f = a.f ≫ f)
    {v} (hv : IsVolume W (n+1) v) :
    ∃ (E : Divisor W) (d : ℝ), Restricts (g ≫ G.b) G.L E ∧
      System E ∧ AbsNef E ∧ MixedDegree G f (l • J) d ∧ (t/l)^n*d ≤ v E := by
  obtain ⟨E,hE',hsE,hnE⟩ := systemPull hw G.normalY
    (show (g ≫ G.b) ≫ G.Y.toSpec = W.toSpec by rw [Category.assoc,bOverK hζ,hg])
    (π := G.ρ) (by
      intro x y
      change (g ≫ G.b ≫ G.ρ) x = (g ≫ G.b ≫ G.ρ) y
      rw [G.compatible,← Category.assoc g,h]
      exact hc (a.f x) (a.f y)) G.ample
  obtain ⟨L,hL,hrL,-⟩ := pullbackExists hb hw a (l • J) (realCartier hA.1)
  have hnL := pullNef hw hb ha hL hrL
  obtain ⟨I⟩ := intersectionExists hw hp (n+1) hd
  let d := I.value (Fin.cons E (fun _ => L))
  refine ⟨E,d,hE',hsE,hnE,⟨W,a,g,E,L,n,I,hw,h,hi,hE',hL,rfl⟩,?_⟩
  obtain ⟨D,H,hD,hH,hn⟩ := hdom
  have hpH := properToRestricts (Resolution.surjective G.a) hz
    (pullProper G.a hz G.normal (realCartier hJ.1) hH)
  obtain ⟨T,hT⟩ := MovingTop.ampleWitness hw hp
  rw [MovingTop.nefTop hw I hv hnE hT]
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  refine nefComparison hw hp I hnE hnL (div_pos ht hl')
    ⟨realSub hnE.1 (realSmul hrL _),fun C => ?_⟩
  have he := mapDegSquare hw G.normal G.normalY hg (bOverK hζ G) hD hE' C
  have hj := adjointRatio hw hz hb hg G.normal G.a.projective.2 hf h hpH hJ hL C
  have hc' : (C.f ≫ g) ≫ G.W.toSpec = C.T.toSpec := by rw [Category.assoc,hg,C.overK]
  have hf' : ProjectiveOver (G.a.f ≫ ζ) := ⟨IsProjectiveMorphism.comp G.a.projective.1 hζ.1,
    by rw [Category.assoc,hζ.2,G.a.projective.2]⟩
  have hnon := mapNef hw G.normal C hc' hf' hn (by
    intro x y
    change (C.f ≫ g ≫ G.a.f ≫ ζ) x = (C.f ≫ g ≫ G.a.f ≫ ζ) y
    rw [← Category.assoc g,h]
    exact hc _ _)
  have hh := mapDegLinear hw G.normal C hc' (restrictionReal hD) (restrictionReal hpH) (-t)
  rw [neg_smul,← sub_eq_add_neg,he] at hh
  rw [hh] at hnon
  have hlin := linearDegree hw C E L (-(t/l)) hnE.1 hrL
  rw [neg_smul,← sub_eq_add_neg,hj] at hlin
  rw [hlin]
  refine hnon.trans_eq ?_
  field_simp
  <;> ring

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

theorem eventualMixedMargin [IsAlgClosed k] [Uncountable k] (hζ : ProjectiveOver ζ) (hZ : IsNormal Z.S)
    (G : ℕ → Polarized ζ)
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (hr : ∀ i, IsoAt (G i).a.f z) (hp : EventuallyPositive G z)
    (f : B.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y)) (hm : z ∈ Set.range f)
    (hb : IsNormal B.S) (hb' : IsHProjective B.toSpec) (hd : 0 < topologicalKrullDim B.S)
    {J : Divisor B} {l : ℕ} (hl : 0 < l) (hJ : AbsAmple J)
    (hA : VeryAmple (l • J)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ d, MixedDegree (G j) f (l • J) d → c ≤ d := by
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
  refine ⟨r/b,div_pos hr' hbD,?_⟩
  filter_upwards [hrC] with j hj
  intro d h
  have hi : IsoAt (G j).a.f (E.f (genericPoint E.T.S)) := by
    apply isoGeneric (hr j)
    have he : E.f x = z := (congrArg f hx).trans hy
    exact he ▸ (genericPoint_specializes x).map E.f.continuous
  obtain ⟨e,he',_,hle⟩ := NR.mixedBound hζ (G j) f hf hc hb hb' _ hA d h E C.f rfl D hD hi
  obtain ⟨d',hd',hr'⟩ := hj
  rw [GraphDegree.unique hζ hZ hd' he'] at hr'
  exact (div_le_iff₀ hbD).mpr (hr'.trans hle)


theorem eventualTarget {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ i, 0 < t i) (n : ℕ) {l : ℕ} (hl : 0 < l) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∀ᶠ i in atTop, ∀ d e : ℝ, c ≤ d → (t i / l)^n * d ≤ e →
      b < (t i)⁻¹ ^ (n+1) * e := by
  filter_upwards [(ht.const_mul b).eventually
    (gt_mem_nhds (show b * 0 < c / l^n by rw [mul_zero]; positivity))] with i hi
  have hti := hp i
  change b * t i < _ at hi
  intro d e hd he
  rw [inv_pow,← div_eq_inv_mul]
  apply (lt_div_iff₀ (pow_pos hti _)).mpr
  calc
    b * t i ^ (n+1) = (b * t i) * t i ^ n := by ring
    _ < (c/l^n) * t i ^ n := mul_lt_mul_of_pos_right hi (pow_pos hti _)
    _ = (t i / l) ^ n * c := by rw [div_pow]; ring
    _ ≤ (t i / l)^n * d := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ e := he

theorem dominatingLarge [IsAlgClosed k] [Uncountable k]
    (hζ : ProjectiveOver ζ) (hZ : IsNormal Z.S) {A : Divisor Z} (ha : VeryAmple A)
    (G : ℕ → Polarized ζ) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ i, 0 < t i)
    (hdom : ∀ i, Dominates (G i) A (t i))
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (hr : ∀ i, IsoAt (G i).a.f z) (hp : EventuallyPositive G z)
    (f : B.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y)) (hm : z ∈ Set.range f)
    (hb : IsNormal B.S) (hb' : IsHProjective B.toSpec)
    {n : ℕ} (hd : topologicalKrullDim B.S = ↑(n+1 : ℕ)) (b : ℝ) :
    ∃ (i : ℕ) (W : Variety k) (a : Modification W B) (q : W.S ⟶ (G i).W.S)
      (E : Divisor W) (v : Divisor W → ℝ),
      IsNormal W.S ∧ IsHProjective W.toSpec ∧ UnchangedAbove f z a ∧
      q ≫ (G i).a.f = a.f ≫ f ∧ Restricts (q ≫ (G i).b) (G i).L E ∧
      System E ∧ AbsNef E ∧ IsVolume W (n+1) v ∧ b < v ((t i)⁻¹ • E) := by
  obtain ⟨J,l,hl,hJ,hA,hJ'⟩ := amplePull hZ hb hb' f hf ha
  have hd' : 0 < topologicalKrullDim B.S := by rw [hd]; exact_mod_cast Nat.zero_lt_succ _

  obtain ⟨c,hc',h⟩ := eventualMixedMargin hζ hZ G z hz hr hp f hf hc hm hb hb' hd' hl hJ' hA
  obtain ⟨i,hb'',hmix⟩ := ((eventualTarget ht htp n hl hc' b).and h).exists
  obtain ⟨O,hzO,hi⟩ := hr i
  let p := (G i).a
  have hη : f (genericPoint B.S) ⤳ z := by
    obtain ⟨y,hy⟩ := hm
    exact hy ▸ (genericPoint_specializes y).map f.continuous
  obtain ⟨W,a,g,hw,hg,hgf,hiso⟩ := strictModel hb f hf p O (hη.mem_open O.isOpen hzO)
  have hpW : IsHProjective W.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hb'
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hdW : topologicalKrullDim W.S = ↑(n+1 : ℕ) :=
    (a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap).trans hd
  have hv := Growth.volumeSpec (Nat.zero_lt_succ n) hw hpW hdW

  obtain ⟨E,d,he,hse,hne,hm,hle⟩ := dominatedBound hζ hZ (G i) (htp i) (hdom i) f hf hc hb
    (isoGeneric (hr i) hη) l hl hJ hA hJ' a g hw hpW hdW hg hgf hv
  refine ⟨i,W,a,g,E,_,hw,hpW,fun w hw => hiso w (hw.symm ▸ hzO),hgf,he,hse,hne,hv,?_⟩
  exact (hb'' d _ (hmix d hm) hle).trans_eq
    (hv.2.1 E hne.1 _ (inv_pos.mpr (htp i)).le).symm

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

private theorem primeOver (C : Curve X) {x : X.S} (hx : IsClosed ({x} : Set X.S))
    (hp : x ∈ Set.range C.f) : ∃ P : Prime C.T, C.f P.val = x ∧ C.f (genericPoint C.T.S) ≠ x := by
  have hne : C.f (genericPoint C.T.S) ≠ x := by
    intro he
    have h (y : C.T.S) : C.f y = x :=
      ((genericPoint_specializes y).map C.f.continuous).mem_closed hx he
    obtain ⟨a,b,hab⟩ := C.nonconstant
    exact hab ((h a).trans (h b).symm)
  obtain ⟨p, rfl⟩ := hp
  have hlt : p < genericPoint C.T.S := by
    have h := genericPoint_specializes p
    exact ⟨Scheme.le_iff_specializes.mpr h, fun g =>
      hne (congrArg C.f (h.antisymm (Scheme.le_iff_specializes.mp g)).eq)⟩
  have hle : (Order.coheight p : WithBot ℕ∞) ≤ 1 := by
    rw [← C.dim, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  exact ⟨⟨p, le_antisymm (by exact_mod_cast hle)
    (le_trans le_add_self (Order.coheight_add_one_le hlt))⟩, rfl, hne⟩

theorem orderPositive (C : Curve X) {x : X.S} (hx : IsClosed ({x} : Set X.S))
    (hp : Meets C x) {m : ℕ} (hm : pointOrder C x m) : 0 < m := by
  obtain ⟨P,hP,-⟩ := primeOver C hx hp
  obtain ⟨w,rfl,hw⟩ := hm
  have h : 1 ≤ w P := ((hw P).2 hP).2 (by
    intro t ht
    rw [pow_one]
    rw [← IsLocalRing.maximalIdeal_comap (C.f.stalkMap P.val).hom] at ht
    exact ht)
  exact (show 0 < w P from h).trans_le (Finset.single_le_sum
    (f := fun Q => w Q) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr (by omega)))

theorem dominatingOnModel [IsAlgClosed k] [Uncountable k] (hζ : ProjectiveOver ζ) (hZ : IsNormal Z.S)
    {A : Divisor Z} (ha : VeryAmple A)
    (G : ℕ → Polarized ζ) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ i, 0 < t i)
    (hdom : ∀ i, Dominates (G i) A (t i))
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (hr : ∀ i, IsoAt (G i).a.f z) (hp : EventuallyPositive G z)
    (f : B.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y)) (hm : z ∈ Set.range f)
    (hb : IsNormal B.S) (hb' : IsHProjective B.toSpec)
    {n : ℕ} (hd : topologicalKrullDim B.S = ↑(n+1 : ℕ)) (R : ℝ) :
    ∃ (i : ℕ) (O : B.S.Opens), genericPoint B.S ∈ O ∧
      ∀ C : Curve B, C.f (genericPoint C.T.S) ∈ O → Meets (BB.forwardCurve f hf C) z →
        ∀ m, pointOrder (BB.forwardCurve f hf C) z m → ∀ d,
          GraphDegree (G i) (BB.forwardCurve f hf C) d → R*t i*m < d := by
  obtain ⟨b,hbnd⟩ := branchThreshold f hf hd z hz hm R
  obtain ⟨i,W,a,q,E,v,hw,hpw,hu,he,hE,hs,hn,hv,hvol⟩ :=
    dominatingLarge hζ hZ ha G t ht htp hdom z hz hr hp f hf hc hm hb hb' hd b
  have ht := htp i
  obtain ⟨O,hO,ho⟩ := hbnd W a hu hw hpw v hv _ (hs.scale (inv_pos.mpr ht)) hvol
  refine ⟨i,O,hO,fun C hC hm m horder d hd => ?_⟩
  have hm' := orderPositive _ hz hm horder
  obtain ⟨g,hg,h⟩ := ho C hC
  have h' := h m horder hm'
  have hg' : g ≫ W.toSpec = C.T.toSpec := by
    rw [← a.projective.2,← Category.assoc,hg,C.overK]
  have heq := mapDegLinear hb hw C hg' realZero hn.1 (t i)⁻¹
  have hz' : mapDeg C g (0 : Divisor W) = 0 := by
    simpa using mapDegLinear hb hw C hg' realZero realZero 1
  rw [zero_add,hz',zero_add] at heq
  rw [heq,liftedDegree hζ hZ hb hw f hf a (G i) q he hE C g hg hd,
    ← div_eq_inv_mul] at h'
  rw [mul_right_comm]
  exact (lt_div_iff₀ ht).mp h'

theorem dominatingAtPoint [IsAlgClosed k] [Uncountable k] (hζ : ProjectiveOver ζ) (hZ : IsNormal Z.S)
    {A : Divisor Z} (ha : VeryAmple A)
    (G : ℕ → Polarized ζ) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ i, 0 < t i)
    (hdom : ∀ i, Dominates (G i) A (t i))
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (hr : ∀ i, IsoAt (G i).a.f z) (hp : EventuallyPositive G z)
    (V : Set Z.S) (hm : z ∈ V) (hv : IsClosed V) (hi : IsIrreducible V)
    (hn : V ≠ {z}) (hc : V ⊆ ζ ⁻¹' {ζ z}) (R : ℝ) :
    ∃ (i : ℕ) (F : Set Z.S), IsClosed F ∧ F ⊂ V ∧
      ∀ C : Curve Z, Meets C z → Set.range C.f ⊆ V → ¬ Set.range C.f ⊆ F →
        ∀ m, pointOrder C z m → ∀ d, GraphDegree (G i) C d → R*t i*m < d := by
  obtain ⟨B,f,hfin,hf,n,hb,hb',hd,hf',hlift⟩ :=
    finiteModel hζ V z hz hc hv hi (dimNontrivial hz hm hi hn)
  have hc' (x : B.S) : ζ (f x) = ζ z := hc (hf'.le (Set.mem_range_self _))
  obtain ⟨i,O,hO,h⟩ := dominatingOnModel hζ hZ ha G t ht htp hdom z hz hr hp f hf
    (fun x y => (hc' x).trans (hc' y).symm) (hf'.ge hm) hb hb' hd R
  obtain ⟨F,hF,hFV,h'⟩ := hlift O hO
  refine ⟨i,F,hF,hFV,fun C hm hV hnot => ?_⟩
  obtain ⟨E,rfl,he⟩ := h' C hV hnot
  exact h E he hm

end BCHM.NV.MovingJet
end

/-! Finite sums of positive combinations suffice. Each step in a
Noetherian induction spends less than half the remaining allowance. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

structure Budget (t : ℕ → ℝ) (ε : ℝ) where
  n : ℕ
  i : Fin n → ℕ
  m : Fin n → ℚ
  positive : ∀ j, 0 < m j
  bound : ∑ j, (m j : ℝ) * t (i j) < ε

namespace Budget
variable {t : ℕ → ℝ} {ε : ℝ}

def zero (h : 0 < ε) : Budget t ε :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simpa⟩

def add (a b : Budget t (ε/2)) : Budget t ε where
  n := a.n + b.n
  i := Fin.append a.i b.i
  m := Fin.append a.m b.m
  positive := by
    intro j
    cases j using Fin.addCases with
    | left i => simpa using a.positive i
    | right i => simpa using b.positive i
  bound := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    linarith [a.bound,b.bound]

def value (a : Budget t ε) (d : ℕ → ℝ) := ∑ j, (a.m j : ℝ)*d (a.i j)

theorem nonneg (a : Budget t ε) {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j) : 0 ≤ a.value d :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast (a.positive j).le) (hd _)

theorem value_add (a b : Budget t (ε/2)) (d : ℕ → ℝ) :
    (add a b).value d = a.value d + b.value d := by
  change (∑ j : Fin (a.n+b.n), ((Fin.append a.m b.m j : ℚ) : ℝ) * d (Fin.append a.i b.i j)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,value]

theorem one (htp : ∀ i, 0 < t i) (htq : ∀ i, ∃ q : ℚ, t i = q)
    (R : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, ∀ i, ∃ a : Budget t ε, ∀ r : ℕ, ∀ d : ℕ → ℝ,
      T*t i*r < d i → R*r < a.value d := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
  refine ⟨R/q,fun i => ?_⟩
  obtain ⟨w,hw⟩ := htq i
  have hw' : (0:ℝ) < w := hw ▸ htp i
  have hp : 0 < q/w := div_pos (by exact_mod_cast hq) (by exact_mod_cast hw')
  let a : Budget t ε := ⟨1,fun _ => i,fun _ => q/w,fun _ => hp,by
    simpa [hw,hw'.ne'] using (show ((q/w : ℚ) : ℝ)*t i < ε by
      rw [Rat.cast_div,hw,div_mul_cancel₀ _ hw'.ne']
      exact hq')⟩
  refine ⟨a,fun r d h => ?_⟩
  have h' := mul_lt_mul_of_pos_left h (show (0:ℝ) < ((q/w : ℚ) : ℝ) by exact_mod_cast hp)
  refine lt_of_eq_of_lt ?_ (h'.trans_eq ?_)
  · rw [Rat.cast_div,hw]
    field_simp
  · simp [value,a]

end Budget

theorem spend [IsAlgClosed k] [Uncountable k] (hf : ProjectiveOver π)
    (hx : IsNormal X.S) (A : Divisor X) (ha : VeryAmple A)
    (G : ℕ → Polarized π) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (htp : ∀ i, 0 < t i) (htq : ∀ i, ∃ q : ℚ, t i = q)
    (hdom : ∀ i, Dominates (G i) A (t i))
    (x : X.S) (hcl : IsClosed ({x} : Set X.S))
    (hr : ∀ i, IsoAt (G i).a.f x) (hp : EventuallyPositive G x)
    (R ε : ℝ) (he : 0 < ε) :
    ∃ a : Budget t ε, ∀ C : Curve X, C.Vertical π → Meets C x →
      ∀ r, pointOrder C x r → ∀ d, (∀ j, GraphDegree (G j) C (d j)) →
        (∀ j, 0 ≤ d j) → R*r < a.value d := by
  have : CompactSpace X.S := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have := isProper_of_isProjectiveMorphism π hf.1
  have hz : IsClosed ({π x} : Set U.S) := by rw [← Set.image_singleton]; exact π.isClosedMap _ hcl
  let P (V : Closeds X.S) := ∀ ε : ℝ, 0 < ε → ∃ a : Budget t ε,
    ∀ C : Curve X, Meets C x → Set.range C.f ⊆ V →
      ∀ r, pointOrder C x r → ∀ d, (∀ j, GraphDegree (G j) C (d j)) →
        (∀ j, 0 ≤ d j) → R*r < a.value d
  have h (V : Closeds X.S) : (V : Set X.S) ⊆ π ⁻¹' {π x} → P V := by
    apply wellFounded_lt.induction V
    clear V
    intro V ih hV ε he
    by_cases hm : x ∈ V
    · by_cases hs : (V : Set X.S) = {x}
      · refine ⟨Budget.zero he,fun C _ hc => ?_⟩
        obtain ⟨u,v,huv⟩ := C.nonconstant
        rw [hs] at hc
        exact (huv ((show C.f u = x from hc (Set.mem_range_self _)).trans
          (show C.f v = x from hc (Set.mem_range_self _)).symm)).elim
      have hε := half_pos he
      by_cases hi : IsPreirreducible (V : Set X.S)
      · obtain ⟨T,hT⟩ := Budget.one htp htq R hε
        obtain ⟨i,F,hF,hfs,hc⟩ :=
          dominatingAtPoint hf hx ha G t ht htp hdom x hcl hr hp _ hm V.isClosed
            ⟨⟨x,hm⟩,hi⟩ hs hV T
        obtain ⟨a,ha⟩ := hT i
        obtain ⟨b,hb⟩ := ih ⟨F,hF⟩ hfs (hfs.1.trans hV) _ hε
        refine ⟨a.add b,fun C hC huv r ho d hd hn => ?_⟩
        rw [Budget.value_add]
        by_cases hv : Set.range C.f ⊆ F
        · exact (hb C hC hv r ho d hd hn).trans_le (le_add_of_nonneg_left (a.nonneg hn))
        exact (ha r d (hc C hC huv hv r ho _ (hd i))).trans_le
          (le_add_of_nonneg_right (b.nonneg hn))
      simp only [isPreirreducible_iff_isClosed_union_isClosed,not_forall,not_or] at hi
      obtain ⟨a,b,ha,hb,hab,hna,hnb⟩ := hi
      lift a to Closeds X.S using ha
      lift b to Closeds X.S using hb
      obtain ⟨A,hA⟩ := ih (V ⊓ a) (inf_lt_left.2 hna) (Set.inter_subset_left.trans hV) _ hε
      obtain ⟨B,hB⟩ := ih (V ⊓ b) (inf_lt_left.2 hnb) (Set.inter_subset_left.trans hV) _ hε
      refine ⟨A.add B,fun C hC huv r ho d hd hn => ?_⟩
      rw [Budget.value_add]
      have hirr : IsPreirreducible (Set.range C.f) := by
        rw [← Set.image_univ]
        exact PreirreducibleSpace.isPreirreducible_univ.image _ C.f.continuous.continuousOn
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr _ _
          a.isClosed b.isClosed (huv.trans hab) with h|h
      · exact (hA C hC (Set.subset_inter huv h) r ho d hd hn).trans_le
          (le_add_of_nonneg_right (B.nonneg hn))
      exact (hB C hC (Set.subset_inter huv h) r ho d hd hn).trans_le
        (le_add_of_nonneg_left (A.nonneg hn))
    exact ⟨Budget.zero he,fun _ hC hc => (hm (hc hC)).elim⟩
  obtain ⟨a,ha⟩ := h ⟨_,hz.preimage π.continuous⟩ le_rfl _ he
  refine ⟨a,fun C hv hm => ha C hm ?_⟩
  obtain ⟨y,rfl⟩ := hm
  rintro _ ⟨u,rfl⟩
  exact hv u y

end BCHM.NV.MovingJet
end

/-! Finite sums of positive combinations suffice. Each step in a
Noetherian induction spends less than half the remaining allowance. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem smallCost [IsAlgClosed k] [Uncountable k] (hf : ProjectiveOver π)
    (hx : IsNormal X.S) (A : Divisor X) (ha : VeryAmple A)
    (G : ℕ → Polarized π) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (htp : ∀ i, 0 < t i) (htq : ∀ i, ∃ q : ℚ, t i = q)
    (hdom : ∀ i, ∃ L H : Divisor (G i).W, Restricts (G i).b (G i).L L ∧
      PullsTo (G i).a A H ∧ Nef ((G i).a.f ≫ π) (L - t i • H))
    (hpos : VeryGeneral X fun x => ∀ C : Curve X, C.Vertical π → Meets C x →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∃ d, GraphDegree (G i) C d ∧ δ ≤ d)
    (R ε : ℝ) (hr : 0 < R) (he : 0 < ε) :
    ∃ (n : ℕ) (i : Fin n → ℕ) (m : Fin n → ℚ), (∀ j, 0 < m j) ∧
      ∑ j, (m j : ℝ) * t (i j) < ε ∧
      VeryGeneral X (fun x => ∀ C : Curve X, C.Vertical π → Meets C x →
        ∀ r : ℕ, pointOrder C x r → ∃ d : Fin n → ℝ, (∀ j, GraphDegree (G (i j)) C (d j)) ∧
          R*r < ∑ j, (m j : ℝ) * d j) := by
  have hi (i : ℕ) : VeryGeneral X (IsoAt (G i).a.f) := by
    have := isProper_of_isProjectiveMorphism (G i).a.f (G i).a.projective.1
    obtain ⟨O,hO,hi⟩ := isoOpenOfBirational (G i).a.f (G i).a.birational
    exact (VeryGeneral.ofOpen O hO).imp fun z hz => ⟨O,hz,hi⟩
  have h := (VeryGeneral.forallNat _ hi).inter hpos
  let P (a : Budget t ε) (r : ℕ) (d : ℕ → ℝ) := (∀ j, 0 ≤ d j) → R*r < a.value d
  obtain ⟨a,ha⟩ := uniformChoices hf G P (by
    obtain ⟨V,hV,hx'⟩ := h
    refine ⟨V,hV,fun x hc h => ?_⟩
    obtain ⟨hi,hp⟩ := hx' x hc h
    exact spend hf hx A ha G t ht htp htq hdom x hc hi hp R ε he)
  have hg := VeryGeneral.forallNat _ fun i => veryGeneralDegree hf (G i)
  refine ⟨a.n,a.i,a.m,a.positive,a.bound,(ha.inter hg).imp ?_⟩
  rintro x ⟨h,h'⟩ C hv hm r ho
  choose d hd using fun i => h' i C hm hv
  exact ⟨fun j => d (a.i j),fun j => (hd _).1,h C hv hm r ho d
    (fun i => (hd i).1) (fun i => (hd i).2)⟩

end BCHM.NV.MovingJet
end
