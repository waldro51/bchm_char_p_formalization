module

public import BCHM.Cone
public import BCHM.Session1.BaseEquations
public import BCHM.Divisors
public import BCHM.Session1.Linear
import BCHM.Session1.Lattice
import BCHM.Session1.ResidueFinite
import BCHM.Session1.RationalInterior
import BCHM.Session1.KleimanRelative
public import BCHM.Session1.Cover
public import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Linarith
import BCHM.Session1.Small
import Mathlib.Tactic.Abel
public import BCHM.Session1.BirationalBig
import BCHM.Session1.Exposed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
open Session1
variable {k : Type u} [Field k] {X Y W U : Variety k}

/-- A Cartier basis whose intersection matrix detects numerical equivalence.
Clearing denominators makes the coordinates of all Cartier classes integral. -/
structure CartierCoordinates (π : X.S ⟶ U.S) where
  rank : ℕ
  basis : Fin rank → Divisor X
  cartier : ∀ i, Cartier (basis i)
  coord : Divisor X →ₗ[ℝ] (Fin rank → ℝ)
  expression : ∀ D, RCartier D → NumEq π D (∑ i, coord D i • basis i)
  detects : ∀ D G, RCartier D → RCartier G → (NumEq π D G ↔ coord D = coord G)
  independent : ∀ i j, coord (basis i) j = if i = j then 1 else 0
  lattice : ∃ m : ℕ, 0 < m ∧ ∀ D, Cartier D → ∀ i, ∃ a : ℤ, (m : ℝ) * coord D i = a

def AbsAmple (D : Divisor X) : Prop :=
  ∃ (T : Variety k) (f : X.S ⟶ T.S), IsIso T.toSpec ∧ ProjectiveOver f ∧ Ample f D

def AbsBig (D : Divisor X) : Prop := ∃ A : Divisor X, AbsAmple A ∧ A ≤ D
def AbsNef (D : Divisor X) : Prop :=
  RCartier D ∧ ∀ C : Curve X, 0 ≤ degree C D

def SmallMap {π : X.S ⟶ U.S} (φ : BirationalContraction π) : Prop :=
  ∀ E : Prime φ.W, Order.coheight (φ.a.f E.val) = 1 → Order.coheight (φ.b.f E.val) = 1

def IsMobile (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  QCartier D ∧ ∃ m : ℕ, 0 < m ∧ Cartier (m • D) ∧
    ∀ P : Prime X, ∃ V : U.S.affineOpens, π P.val ∈ V.1 ∧
      ∃ t, IsSection D (π ⁻¹ᵁ V.1) m t ∧ GeneratesAt D m t P.val

def Movable (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  RCartier D ∧ ∀ A : Divisor X, Ample π A →
    ∃ (n : ℕ) (r : Fin n → ℝ) (F : Fin n → Divisor X),
      (∀ i, 0 ≤ r i ∧ IsMobile π (F i)) ∧ NumEq π (D+A) (∑ i, r i • F i)

variable [alg : IsAlgClosed k]
include alg
variable (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hx : IsNormal X.S)

-- @proof num:degree | 269 | hard
/-- The sum of coefficients on the normalization of a curve is independent of
the chosen Cartier equations and computes the intersection degree. -/
theorem degreeRestriction (C : Curve X) (D : Divisor X) (hd : RCartier D)
    (hn : IsNormal X.S) : (∃ G, Restricts C.f D G) ∧
    ∀ G, Restricts C.f D G → degree C D = G.sum (fun _ x => x) := by
  constructor
  · obtain ⟨n, c, A, hA, eq⟩ := hd
    choose B hB using fun i => restrictCartier_exists hn C.f (hA i)
    exact ⟨_, n, c, A, B, hB, eq, rfl⟩
  · exact fun _ hg => degree_value hn C hg

-- @proof num:linearity | 270 | standard
/-- Degree on a parametrized curve is real linear on real Cartier divisors. -/
theorem linearDegree (hn : IsNormal X.S) (C : Curve X) (A B : Divisor X) (c : ℝ)
    (ha : RCartier A) (hb : RCartier B) :
    degree C (A + c • B) = degree C A + c * degree C B := by
  obtain ⟨G, hg⟩ := (degreeRestriction C A ha hn).1
  obtain ⟨H, hh⟩ := (degreeRestriction C B hb hn).1
  rw [(degreeRestriction C _ (realAdd ha (realSmul hb c)) hn).2 _ (restrictLinear hg hh c),
    (degreeRestriction C A ha hn).2 _ hg, (degreeRestriction C B hb hn).2 _ hh]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_smul_index (fun _ => rfl)]
  simp only [Finsupp.sum, Finset.mul_sum]

namespace Session1

omit alg in
theorem curve_mem {π : X.S ⟶ U.S} {C : Curve X} (h : C.Vertical π) : C.cls ∈ Cone π := by
  apply subset_closure
  exact ⟨1, fun _ => C, fun _ => 1,
    fun _ => ⟨h, Set.subset_univ _, zero_le_one⟩, by simp⟩

omit alg in
theorem cone_scale {π : X.S ⟶ U.S} {α : CurveClass X} (hα : α ∈ Cone π)
    {r : ℝ} (hr : 0 ≤ r) : r • α ∈ Cone π := by
  exact cone_on_scale hα hr

omit alg in
theorem cone_nonneg {π : X.S ⟶ U.S} {D : Divisor X} (hd : RCartier D)
    (h : ∀ C : Curve X, C.Vertical π → 0 ≤ degree C D)
    {α : CurveClass X} (hα : α ∈ Cone π) : 0 ≤ α D := by
  refine closure_minimal ?_ (isClosed_le continuous_const (continuous_apply D)) hα
  rintro _ ⟨n, C, c, hv, rfl⟩
  change 0 ≤ (∑ i, c i • (C i).cls) D
  rw [Finset.sum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  simpa [Curve.cls, hd] using mul_nonneg (hv i).2.2 (h (C i) (hv i).1)

omit alg in
theorem cone_eq {π : X.S ⟶ U.S} {D E : Divisor X} (hd : RCartier D) (he : RCartier E)
    (h : ∀ C : Curve X, C.Vertical π → degree C D = degree C E)
    {α : CurveClass X} (hα : α ∈ Cone π) : α D = α E := by
  refine closure_minimal ?_ (isClosed_eq (continuous_apply D) (continuous_apply E)) hα
  rintro _ ⟨n, C, c, hv, rfl⟩
  change (∑ i, c i • (C i).cls) D = (∑ i, c i • (C i).cls) E
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Curve.cls, hd, he, h (C i) (hv i).1]

theorem cone_linear {π : X.S ⟶ U.S} (hn : IsNormal X.S) {A D : Divisor X}
    (ha : RCartier A) (hd : RCartier D) (t : ℝ) {α : CurveClass X} (hα : α ∈ Cone π) :
    α (A + t • D) = α A + t * α D := by
  refine closure_minimal ?_ (isClosed_eq (continuous_apply (A + t • D))
    ((continuous_apply A).add (continuous_const.mul (continuous_apply D)))) hα
  rintro _ ⟨n, C, c, hv, rfl⟩
  change (∑ i, c i • (C i).cls) (A + t • D) =
    (∑ i, c i • (C i).cls) A + t * (∑ i, c i • (C i).cls) D
  simp only [Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Curve.cls, ite_eq_left ha, ite_eq_left hd,
    ite_eq_left (realAdd ha (realSmul hd t)), linearDegree hn _ _ _ t ha hd]
  ring

theorem degree_zero (hn : IsNormal X.S) (C : Curve X) : degree C 0 = 0 := by
  have h := linearDegree hn C 0 0 1 realZero realZero
  simpa using h.symm

theorem degree_smul (hn : IsNormal X.S) (C : Curve X) {D : Divisor X}
    (hd : RCartier D) (t : ℝ) : degree C (t • D) = t * degree C D := by
  simpa [degree_zero hn] using linearDegree hn C 0 D t realZero hd

theorem degree_sum (hn : IsNormal X.S) (C : Curve X) {ι : Type*} (s : Finset ι)
    (A : ι → Divisor X) (h : ∀ i, RCartier (A i)) :
    degree C (∑ i ∈ s, A i) = ∑ i ∈ s, degree C (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [degree_zero hn]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simpa using linearDegree hn C _ _ 1 (h i) (realSum s A h)

theorem degree_eq (hn : IsNormal X.S) {π : X.S ⟶ U.S} {D E : Divisor X}
    (hd : RCartier D) (he : RCartier E) (h : NumEq π D E)
    {C : Curve X} (hv : C.Vertical π) : degree C D = degree C E := by
  have h' : degree C (D - E) = degree C D - degree C E := by
    simpa [sub_eq_add_neg] using linearDegree hn C D E (-1) hd he
  exact sub_eq_zero.mp (h'.symm.trans (h.2 C hv))

end Session1

-- @proof num:integral | 271 | standard
/-- A Cartier divisor has integral degree on every parametrized curve. -/
theorem integralDegree (hn : IsNormal X.S) (C : Curve X) (D : Divisor X) (h : Cartier D) :
    ∃ z : ℤ, degree C D = z := by
  obtain ⟨G, hg⟩ := restrictCartier_exists hn C.f h
  have hu : Restricts C.f D G :=
    ⟨1, fun _ => 1, fun _ => D, fun _ => G, fun _ => hg, by simp, by simp⟩
  rw [(degreeRestriction C D (realCartier h) hn).2 _ hu]
  exact total_integer hg.2.1

-- @proof num:projection | 8698 | hard
/-- Degrees on two normal projective curve parametrizations of the same image
differ by the full covering degree, including any inseparable factor. -/
theorem degreeCover (hn : IsNormal X.S) (C C' : Curve X) (g : C'.T.S ⟶ C.T.S)
    (hg : g ≫ C.f = C'.f) (d : ℕ) (e : C.T.F →+* C'.T.F)
    (he : C'.T.S.fromSpecStalk (genericPoint C'.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ C.T.S.fromSpecStalk (genericPoint C.T.S))
    (hd : letI := e.toAlgebra; Module.finrank C.T.F C'.T.F = d)
    (D : Divisor X) (hD : RCartier D) : degree C' D = (d : ℝ) * degree C D := by
  obtain ⟨n,c,A,hA,hD'⟩ := hD
  choose B hB using fun i => restrictCartier_exists hn C.f (hA i)
  choose E hE using fun i => restrictCartier_exists hn C'.f (hA i)
  have h : RCartier D := ⟨n,c,A,hA,hD'⟩
  have hr : Restricts C.f D (∑ i, c i • B i) := ⟨n,c,A,B,hB,hD',rfl⟩
  have hr' : Restricts C'.f D (∑ i, c i • E i) := ⟨n,c,A,E,hE,hD',rfl⟩
  rw [(degreeRestriction C D h hn).2 _ hr, (degreeRestriction C' D h hn).2 _ hr',
    ← total_eq, ← total_eq, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' : RestrictsCartier (g ≫ C.f) (A i) (E i) := by rw [hg]; exact hE i
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    total_cover C C' g hg d e he hd (B i) (E i) (restrictCartierThrough hn (hB i) h'),
    mul_left_comm]

include hπ hx

namespace Session1

omit hπ in
/-- The rank bound is needed only on integral Cartier divisors.
The degree functions on all relative curves then determine rational
coordinates, with one denominator for the full Cartier subgroup. -/
theorem latticeOfRank {n : ℕ}
    (bound : ∀ a : Fin n → {D : Divisor X // Cartier D},
      ¬ LinearIndependent ℝ (fun i (C : {C : Curve X // C.Vertical π}) => degree C.val (a i).val)) :
    Nonempty (CartierCoordinates π) := by
  let T := {C : Curve X // C.Vertical π}
  let A := {D : Divisor X // Cartier D}
  let v (D : A) (C : T) := degree C.val D.val
  obtain ⟨r,a,hi,he⟩ := Lattice.chooseBasis v (n := n) bound
  obtain ⟨p,hp,hr,hm⟩ := Lattice.coordinates (v ∘ a) hi
    (fun i C => integralDegree hx C.val _ (a i).property)
  let V : Submodule ℝ (Divisor X) :=
    { carrier := {D | RCartier D}
      zero_mem' := realZero
      add_mem' := fun ha hb => realAdd ha hb
      smul_mem' := fun t _ ha => realSmul ha t }
  let f : V →ₗ[ℝ] T → ℝ :=
    { toFun := fun D C => degree C.val D.val
      map_add' := fun D E => by
        ext C
        simpa using linearDegree hx C.val D.val E.val 1 D.property E.property
      map_smul' := fun c D => by
        ext C
        exact degree_smul hx C.val D.property c }
  obtain ⟨g,hg⟩ := f.exists_extend
  have eg (D : Divisor X) (hd : RCartier D) (C : T) : g D C = degree C.val D :=
    congrFun (DFunLike.congr_fun hg (⟨D,hd⟩ : V)) C
  have hv (D : A) : g D.val = v D := funext (eg D.val (realCartier D.property))
  have hs (D : Divisor X) (hd : RCartier D) :
      g D ∈ Submodule.span ℝ (Set.range (v ∘ a)) := by
    obtain ⟨m,c,B,hB,rfl⟩ := hd
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨B i,hB i⟩,(hv ⟨B i,hB i⟩).symm⟩
  have num (D E : Divisor X) (hd : RCartier D) (he : RCartier E) :
      NumEq π D E ↔ g D = g E := by
    rw [← sub_eq_zero,← map_sub]
    have hr := realSub hd he
    constructor
    · intro h
      ext C
      rw [eg _ hr, h.2 _ C.property]
      rfl
    intro h
    exact ⟨hr,fun C hc => (eg _ hr ⟨C,hc⟩).symm.trans (congrFun h ⟨C,hc⟩)⟩
  refine ⟨⟨r,fun i => (a i).val,fun i => (a i).property,p.comp g,?_,?_,?_,?_⟩⟩
  · intro D hd
    rw [num _ _ hd (realSum _ _ (fun i => realSmul (realCartier (a i).property) _)), map_sum]
    simpa only [Function.comp_apply,map_smul,LinearMap.comp_apply,hv] using hr _ (hs D hd)
  · intro D E hd he
    rw [num D E hd he]
    refine ⟨fun h => congrArg p h,fun h => ?_⟩
    change p (g D) = p (g E) at h
    refine (hr _ (hs D hd)).trans ?_
    rw [h]
    exact (hr _ (hs E he)).symm
  · intro i j
    rw [LinearMap.comp_apply,hv]
    exact hp i j
  obtain ⟨m,hm,hm'⟩ := hm
  refine ⟨m,hm,fun D hd => hm' _ (fun C => ?_)⟩
  rw [eg _ (realCartier hd)]
  exact integralDegree hx C.val D hd

end Session1

-- @proof num:lattice | 272 | research
/-- The relative numerical Cartier space is finite-dimensional and admits
integral coordinates up to a common denominator. -/
theorem numericalLattice : Nonempty (CartierCoordinates π) := by
  obtain ⟨_,h⟩ := Session1.Lattice.relative_rank π hπ hx
  exact Session1.latticeOfRank π hx h

namespace Session1

omit hπ in
/-- Evaluate a Cartier presentation on a limit of vertical curve classes. -/
theorem cone_presentation {D : Divisor X} {n : ℕ} (c : Fin n → ℝ)
    (A : Fin n → Divisor X) (ha : ∀ i, Cartier (A i))
    (he : D = ∑ i, c i • A i) {α : CurveClass X} (hα : α ∈ Cone π) :
    α D = ∑ i, c i * α (A i) := by
  have hd : RCartier D := ⟨n,c,A,ha,he⟩
  have hv (C : Curve X) : C.cls D = ∑ i, c i * C.cls (A i) := by
    simp only [Curve.cls, ite_eq_left hd]
    rw [he, degree_sum hx C _ _ (fun i => realSmul (realCartier (ha i)) _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degree_smul hx C (realCartier (ha i)), if_pos (realCartier (ha i))]
  refine closure_minimal ?_ (isClosed_eq (continuous_apply D) (continuous_finsetSum _
    fun i _ => continuous_const.mul (continuous_apply (A i)))) hα
  rintro _ ⟨m,C,r,hc,rfl⟩
  change (∑ j, r j • (C j).cls) D = ∑ i, c i * (∑ j, r j • (C j).cls) (A i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem ample_positive {D : Divisor X} (h : Ample π D) (α : CurveClass X)
    (hα : α ∈ Cone π) (hn : α ≠ 0) : 0 < α D := by
  obtain ⟨n,c,A,ha,he⟩ := h
  rw [cone_presentation π hx c A (fun i => (ha i).2.1) he hα]
  exact Finset.sum_pos (fun i _ => mul_pos (ha i).1
    ((compactBase hx π hπ _ (ha i).2).2 α hα hn)) Finset.univ_nonempty

end Session1

namespace Session1

/-- Strict positivity on the closed cone gives a uniform positive
lower bound relative to any prescribed ample polarization. -/
theorem uniformOfSlice {H D : Divisor X} (hh : AmpleCartier π H) (hd : RCartier D)
    (h : ∀ α : CurveClass X, α ∈ Cone π → α H = 1 → 0 < α D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : Curve X, C.Vertical π → ε * degree C H ≤ degree C D := by
  let S := {α : CurveClass X | α ∈ Cone π ∧ α H = 1}
  have hs : IsCompact S := (compactBase hx π hπ H hh).1
  have hm : ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ S, ε ≤ α D := by
    rcases S.eq_empty_or_nonempty with he|he
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨α,ha,hm⟩ := hs.exists_isMinOn he (continuous_apply D).continuousOn
    exact ⟨α D,h α ha.1 ha.2,fun β hb => hm hb⟩
  obtain ⟨ε,hε,hl⟩ := hm
  refine ⟨ε,hε,fun C hC => ?_⟩
  have hpos : 0 < degree C H := ample_degree hx hh hC
  have hm' : (degree C H)⁻¹ • C.cls ∈ S := by
    refine ⟨cone_scale (curve_mem hC) (inv_nonneg.mpr hpos.le),?_⟩
    simp [Curve.cls,realCartier hh.1,hpos.ne']
  have hh' := hl _ hm'
  rw [Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hpos,mul_comm] at hh'
  simpa [Curve.cls,hd] using hh'

theorem ampleOfIntegralCriterion
    (hi : ∀ D H : Divisor X, Cartier D → AmpleCartier π H →
      ∀ ε : ℝ, 0 < ε → (∀ C : Curve X, C.Vertical π → ε * degree C H ≤ degree C D) →
      Ample π D)
    (D : Divisor X) (hd : RCartier D)
    (h : ∀ α ∈ Cone π, α ≠ 0 → 0 < α D) : Ample π D := by
  obtain ⟨H,hh,_⟩ := effectiveAmple hx hπ
  obtain ⟨n,c,A,ha,rfl⟩ := hd
  apply ampleInterior π c A ha (compactBase hx π hπ H hh).1
    (fun α i => α (A i)) (fun i => continuous_apply _)
  · intro α hα
    rw [← cone_presentation π hx c A ha rfl hα.1]
    apply h _ hα.1
    intro hz
    exact zero_ne_one ((congrFun hz H).symm.trans hα.2)
  · intro b hb hpos
    obtain ⟨ε,hε,hb'⟩ := uniformOfSlice π hπ hx hh (realCartier hb) (fun α hα hs => by
      rw [cone_presentation π hx b A ha rfl hα]
      exact hpos α ⟨hα,hs⟩)
    exact hi _ _ hb hh ε hε hb'

end Session1

-- @proof num:kleiman | 8805 | research
/-- A real Cartier class is relatively ample exactly when it is strictly
positive on every nonzero class of the closed relative curve cone. -/
theorem ampleConeCriterion (D : Divisor X) (hd : RCartier D) :
    Ample π D ↔ ∀ α ∈ Cone π, α ≠ 0 → 0 < α D := by
  refine ⟨Session1.ample_positive π hπ hx, ?_⟩
  refine Session1.ampleOfIntegralCriterion π hπ hx ?_ D hd
  intro E H he hh ε hε h
  exact ampleOfCartier (Session1.Kleiman.relative π hπ hx E H he hh ε hε h)

namespace Session1

theorem ample_twist_coord (b : CartierCoordinates π) {D : Divisor X} (h : Ample π D) :
    ∃ E : Divisor X, RCartier E ∧ 0 ≤ E ∧ b.coord E = b.coord D := by
  obtain ⟨n,c,A,hA,rfl⟩ := h
  choose L hL m hm hp using fun i => ample_effective_twist hx (hA i).2
  let F := fun i => m i • A i + L i
  let d := fun i => c i / (m i : ℝ)
  have hF (i) : Cartier (F i) := by
    have h' : Cartier (m i • A i) := by
      obtain ⟨_,hg⟩ := restrictCartier_exists hx (𝟙 X.S) (hA i).2.1
      exact (restrict_nat hg (m i)).1
    exact cartier_add h' (hL i).1
  have heq (i) : b.coord (d i • F i) = b.coord (c i • A i) := by
    have hzero : b.coord (L i) = 0 := by
      have ht : NumEq π (L i) 0 := by
        rw [NumEq,sub_zero]
        exact ⟨realCartier (hL i).1,(hL i).degree_eq_zero hx⟩
      rw [(b.detects _ _ (realCartier (hL i).1) realZero).mp ht, map_zero]
    have hmi : (m i : ℝ) ≠ 0 := by exact_mod_cast (hm i).ne'
    simp only [d,F,map_smul,map_add,map_nsmul,hzero,add_zero]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ hmi]
  refine ⟨∑ i, d i • F i, ⟨_,d,F,hF,rfl⟩,
    Finset.sum_nonneg (fun i _ => smul_nonneg (div_nonneg (hA i).1.le (Nat.cast_nonneg _))
      (hp i)), ?_⟩
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => heq i

theorem big_twist_coord (b : CartierCoordinates π) {D : Divisor X} (h : RCartier D)
    (hb : Big π D) : b.coord D ∈ b.coord '' {E | RCartier E ∧ 0 ≤ E} := by
  obtain ⟨A,ha,hle⟩ := hb
  obtain ⟨F,hF,hF0,hcoord⟩ := ample_twist_coord π hπ hx b ha
  exact ⟨D-A+F,⟨realAdd (realSub h (ampleReal ha)) hF,add_nonneg (sub_nonneg.mpr hle) hF0⟩,
    by rw [map_add,map_sub,hcoord,sub_add_cancel]⟩

theorem cone_coordinates (b : CartierCoordinates π) {D : Divisor X} (hd : RCartier D)
    {α : CurveClass X} (hα : α ∈ Cone π) :
    α D = ∑ i, b.coord D i * α (b.basis i) := by
  have hs := realSum Finset.univ (fun i => b.coord D i • b.basis i)
    (fun i => realSmul (realCartier (b.cartier i)) _)
  rw [cone_eq hd hs (fun C hv => degree_eq hx hd hs (b.expression _ hd) hv) hα]
  exact cone_presentation π hx _ _ b.cartier rfl hα

/-- On a compact Cartier slice an arbitrary positive functional is bounded away
from zero. Using the ratio avoids having to choose a new Cartier slice. -/
theorem coneBound {A : Divisor X} (ha : Ample π A) (D : Divisor X) :
    ∃ M : ℝ, 0 < M ∧ ∀ α ∈ Cone π, |α D| ≤ M * α A := by
  have pos := ample_positive π hπ hx ha
  obtain ⟨n, c, L, hL, _⟩ := ha
  let H := L 0
  obtain ⟨hc, hp⟩ := compactBase hx π hπ H (hL 0).2
  let S := {α ∈ Cone π | α H = 1}
  have hpA (α : CurveClass X) (h : α ∈ S) : 0 < α A := by
    apply pos α h.1
    intro he
    have h1 := h.2
    simp [he] at h1
  have hf : ContinuousOn (fun α : CurveClass X => |α D| / α A) S :=
    (continuous_apply D).abs.continuousOn.div (continuous_apply A).continuousOn
      fun α h => (hpA α h).ne'
  obtain ⟨M, hM⟩ := hc.bddAbove_image hf
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun α hα => ?_⟩
  by_cases h0 : α = 0
  · simp [h0]
  have hH := hp α hα h0
  let β := (α H)⁻¹ • α
  have hb : β ∈ S := ⟨cone_scale hα (inv_pos.mpr hH).le, inv_mul_cancel₀ hH.ne'⟩
  have b : |β D| / β A ≤ max M 1 := le_trans (hM ⟨β, hb, rfl⟩) (le_max_left _ _)
  have hb' := (div_le_iff₀ (hpA β hb)).mp b
  have hp' := inv_pos.mpr hH
  simp only [β, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hp'] at hb'
  rw [mul_left_comm (max M 1)] at hb'
  exact (mul_le_mul_iff_right₀ hp').mp hb'

omit hπ in
/-- The coordinates of a vertical curve on a Cartier basis determine all
its evaluations, including the prescribed zero values off the Cartier span. -/
theorem curve_ext (b : CartierCoordinates π) (C E : Curve X)
    (hc : C.Vertical π) (he : E.Vertical π)
    (h : ∀ i, degree C (b.basis i) = degree E (b.basis i)) : C.cls = E.cls := by
  funext D
  by_cases hd : RCartier D
  · simp only [Curve.cls, ite_eq_left hd]
    let A := fun i => b.coord D i • b.basis i
    have hA : ∀ i, RCartier (A i) := fun i => realSmul (realCartier (b.cartier i)) _
    have hs := realSum Finset.univ A hA
    rw [degree_eq hx hd hs (b.expression D hd) hc,
      degree_eq hx hd hs (b.expression D hd) he, degree_sum hx C _ A hA, degree_sum hx E _ A hA]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (degree_smul hx C (realCartier (b.cartier i)) _).trans
      ((congrArg (b.coord D i * ·) (h i)).trans
        (degree_smul hx E (realCartier (b.cartier i)) _).symm)
  · simp [Curve.cls, hd]

end Session1

-- @proof num:boundedClasses | 273 | hard
/-- There are only finitely many vertical curve classes of bounded ample degree. -/
theorem boundedCurveClasses (H : Divisor X) (ha : Ample π H) (r : ℝ) :
    {α | ∃ C : Curve X, C.Vertical π ∧ α = C.cls ∧ degree C H ≤ r}.Finite := by
  obtain ⟨b⟩ := numericalLattice π hπ hx
  let f := fun α : CurveClass X => fun i => α (b.basis i)
  have hf (i : Fin b.rank) :
      {x : ℝ | ∃ C : Curve X, C.Vertical π ∧ x = C.cls (b.basis i) ∧ degree C H ≤ r}.Finite := by
    obtain ⟨M, hp, hb⟩ := coneBound π hπ hx ha (b.basis i)
    obtain ⟨N, hN⟩ := exists_int_gt (M * r)
    refine ((Set.finite_Icc (-N) N).image (fun z : ℤ => (z : ℝ))).subset ?_
    rintro _ ⟨C, hv, rfl, hr⟩
    obtain ⟨z, hz⟩ := integralDegree hx C _ (b.cartier i)
    have hz' : C.cls (b.basis i) = z := by
      simp [Curve.cls, realCartier (b.cartier i), hz]
    have hh : C.cls H ≤ r := by simpa [Curve.cls, ampleReal ha] using hr
    have bound := (hb _ (curve_mem hv)).trans ((mul_le_mul_of_nonneg_left hh hp.le).trans hN.le)
    rw [hz', abs_le] at bound
    exact ⟨z, ⟨Int.cast_le (R := ℝ) |>.mp (by simpa using bound.1),
      Int.cast_le.mp bound.2⟩, hz'.symm⟩
  apply Set.Finite.of_finite_image (f := f)
  · refine (Set.Finite.pi' hf).subset ?_
    rintro _ ⟨_, ⟨C, hv, rfl, hr⟩, rfl⟩ i
    exact ⟨C, hv, rfl, hr⟩
  · rintro _ ⟨C, hc, rfl, _⟩ _ ⟨E, he, rfl, _⟩ h
    refine curve_ext π hx b C E hc he fun i => ?_
    simpa [f, Curve.cls, realCartier (b.cartier i)] using congrFun h i

-- @proof num:nef | 266 | hard
/-- The ample perturbation definition of nef agrees with testing vertical curves. -/
theorem nefCurveCriterion (D : Divisor X) (hd : RCartier D) :
    Nef π D ↔ ∀ C : Curve X, C.Vertical π → 0 ≤ degree C D := by
  constructor
  · intro h C hc
    by_contra! hn
    obtain ⟨H, hH, _⟩ := effectiveAmple hx hπ
    have hm := curve_mem hc
    have hz : C.cls ≠ 0 := by
      intro e
      have eq : degree C D = 0 := by simpa [Curve.cls, hd] using congrFun e D
      exact hn.ne eq
    have hA := ampleOfCartier hH
    have hp := (ampleConeCriterion π hπ hx H (realCartier hH.1)).mp hA C.cls hm hz
    let ε := -C.cls D / C.cls H
    have hh : C.cls D < 0 := by simpa [Curve.cls, hd] using hn
    have hε : 0 < ε := div_pos (neg_pos.mpr hh) hp
    have Hpos := (ampleConeCriterion π hπ hx _
      (realAdd hd (realSmul (realCartier hH.1) ε))).mp (h.2 H hA ε hε) C.cls hm hz
    rw [cone_linear hx hd (realCartier hH.1) ε hm, show ε * C.cls H = -C.cls D from
      div_mul_cancel₀ _ hp.ne', add_neg_cancel] at Hpos
    exact lt_irrefl _ Hpos
  · intro h
    refine ⟨hd, fun A ha ε he => ?_⟩
    apply (ampleConeCriterion π hπ hx _ (realAdd hd (realSmul (ampleReal ha) ε))).mpr
    intro α hα h0
    rw [cone_linear hx hd (ampleReal ha) ε hα]
    exact add_pos_of_nonneg_of_pos (cone_nonneg hd h hα)
      (mul_pos he ((ampleConeCriterion π hπ hx A (ampleReal ha)).mp ha α hα h0))

-- @proof num:open | 268 | standard
/-- A sufficiently small real perturbation in a fixed Cartier direction
preserves relative ampleness. -/
theorem ampleOpen (A D : Divisor X) (ha : Ample π A) (hd : RCartier D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → Ample π (A + t • D) := by
  obtain ⟨M, hm, bound⟩ := coneBound π hπ hx ha D
  have ha' := ampleReal ha
  refine ⟨M⁻¹, inv_pos.mpr hm, fun t ht => ?_⟩
  apply (ampleConeCriterion π hπ hx _ (realAdd ha' (realSmul hd t))).mpr
  intro α hα h0
  rw [cone_linear hx ha' hd t hα]
  have hpos := (ampleConeCriterion π hπ hx _ ha').mp ha α hα h0
  have hlt : |t * α D| < α A := by
    rw [abs_mul]
    calc
      _ ≤ |t| * (M * α A) := mul_le_mul_of_nonneg_left (bound α hα) (abs_nonneg _)
      _ = |t| * M * α A := (mul_assoc _ _ _).symm
      _ < 1 * α A := mul_lt_mul_of_pos_right ((lt_div_iff₀ hm).mp (by rwa [one_div])) hpos
      _ = _ := one_mul _
  linarith [(abs_lt.mp hlt).1]

-- @proof num:ampleNef | 9407 | standard
/-- Adding a nef real Cartier divisor to an ample divisor preserves ampleness. -/
theorem ampleAddNef (A D : Divisor X) (ha : Ample π A) (hd : Nef π D) :
    Ample π (A+D) := by
  simpa only [one_smul, add_comm D] using hd.2 A ha 1 one_pos

-- @proof num:lin | 211 | standard
/-- Relative real linear equivalence implies relative numerical equivalence. -/
theorem numericalOfLinear (A D : Divisor X) (he : RelLinEq π A D) : NumEq π A D := by
  obtain ⟨n, c, L, hb, heq⟩ := he
  have h : RCartier (A - D) := ⟨n, c, L, fun i => (hb i).1, heq⟩
  refine ⟨h, fun C hv => ?_⟩
  have hz : Restricts C.f (A - D) 0 :=
    ⟨n, c, L, fun _ => 0, fun i => restrictBase (hb i) hv, heq, by simp⟩
  simpa using (degreeRestriction C _ h hx).2 _ hz

-- @proof num:big | 8810 | hard
/-- The big cone is invariant under numerical equivalence. -/
theorem bigOfNumerical (A D : Divisor X) (he : NumEq π A D) (ha : Big π A) :
    Big π D := by
  obtain ⟨H, hH, hle⟩ := ha
  refine ⟨H - (A - D), ?_, sub_le_iff_le_add.mpr ?_⟩
  · have h := realSub (ampleReal hH) he.1
    apply (ampleConeCriterion π hπ hx _ h).mpr
    intro α hα h0
    have htest (C : Curve X) (hv : C.Vertical π) :
        degree C (H - (A - D)) = degree C H := by
      simpa only [neg_one_smul, ← sub_eq_add_neg, he.2 C hv, mul_zero, add_zero] using
        linearDegree hx C H (A - D) (-1) (ampleReal hH) he.1
    rw [cone_eq h (ampleReal hH) htest hα]
    exact (ampleConeCriterion π hπ hx H (ampleReal hH)).mp hH α hα h0
  · rwa [add_comm, sub_add_cancel]

-- @proof num:psef | 10637 | hard
/-- Pseudo-effectivity is closure of the effective classes in the finite-dimensional
numerical coordinates. -/
theorem effectiveClosure (c : CartierCoordinates π) (D : Divisor X) (h : RCartier D) :
    PseudoEffective π D ↔ c.coord D ∈ closure (c.coord '' {E | RCartier E ∧ 0 ≤ E}) := by
  constructor
  · intro hD
    obtain ⟨H,hH,_⟩ := effectiveAmple hx hπ
    have hcont : Continuous (fun r : ℝ => c.coord (D + r • H)) := by
      simp only [map_add,map_smul]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hm : (0 : ℝ) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact le_rfl
    have hlim := Set.MapsTo.closure (f := fun r : ℝ => c.coord (D + r • H))
      (t := c.coord '' {E | RCartier E ∧ 0 ≤ E})
      (fun r hr => big_twist_coord π hπ hx c (realAdd h (realSmul (realCartier hH.1) r))
        (hD.2 H (ampleOfCartier hH) r hr)) hcont hm
    simpa only [zero_smul, add_zero] using hlim
  · intro hD
    refine ⟨h,fun A ha ε hε => ?_⟩
    choose M _ hb using fun i => coneBound π hπ hx ha (c.basis i)
    let f (x : Fin c.rank → ℝ) := ∑ i, |c.coord D i - x i| * M i
    have hf : Continuous f := continuous_finsetSum _ fun i _ =>
      (continuous_const.sub (continuous_apply i)).abs.mul continuous_const
    have ho : IsOpen {x | f x < ε} := isOpen_lt hf continuous_const
    have hh : c.coord D ∈ {x | f x < ε} := by simpa [f] using hε
    obtain ⟨_,hlt,E,⟨he,he0⟩,rfl⟩ :=
      mem_closure_iff.mp hD _ ho hh
    change f (c.coord E) < ε at hlt
    refine ⟨(D-E) + ε • A, ?_, add_le_add_left (sub_le_self _ he0) _⟩
    have hde := realSub h he
    apply (ampleConeCriterion π hπ hx _ (realAdd hde (realSmul (ampleReal ha) ε))).mpr
    intro α hα hn
    have hp := ample_positive π hπ hx ha α hα hn
    have hb' : |α (D-E)| ≤ f (c.coord E) * α A := by
      rw [cone_coordinates π hπ hx c hde hα, map_sub]
      unfold f
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Pi.sub_apply, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb i α hα) (abs_nonneg _)
    rw [cone_linear hx hde (ampleReal ha) ε hα]
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp ((neg_le_abs _).trans_lt
      (hb'.trans_lt (mul_lt_mul_of_pos_right hlt hp)))

namespace Session1

theorem big_of_clearable {D A : Divisor X} (ha : Ample π A)
    (hc : Clearable π (D-A)) : Big π D := by
  obtain ⟨n,c,F,hF,h⟩ := hc
  have ht (i) : TrivialOnCurves π (F i) := by
    obtain ⟨t,ht⟩ := hF i
    exact TrivialOnCurves.of_principal ht
  let R := ∑ i, c i • F i
  obtain ⟨E,hE,he⟩ := dominate_vertical hx π (D-A+R)
    (fun P hn eq => hn.not_ge (h P eq))
  have hFi (i) := realSmul (realCartier (ht i).1) (c i)
  have hR : RCartier R := realSum Finset.univ _ hFi
  have hnum : NumEq π (D+(R+E)) D := by
    rw [NumEq,add_sub_cancel_left]
    refine ⟨realAdd hR (realCartier hE.1),fun C hv => ?_⟩
    have hz : degree C R = 0 := by
      unfold R
      rw [degree_sum hx C _ _ hFi]
      apply Finset.sum_eq_zero
      intro i _
      rw [degree_smul hx C (realCartier (ht i).1),(ht i).degree_eq_zero hx C hv,mul_zero]
    simpa only [one_smul, hz, hE.degree_eq_zero hx C hv,mul_zero,add_zero] using
      linearDegree hx C R E 1 hR (realCartier hE.1)
  apply bigOfNumerical π hπ hx _ _ hnum
  refine ⟨A,ha,?_⟩
  rwa [add_assoc,sub_add_eq_add_sub,sub_nonneg] at he

theorem big_sub_small {D : Divisor X} (hb : Big π D) {E : Divisor X}
    (he : RCartier E) : ∃ t : ℝ, 0 < t ∧ Big π (D + (-t) • E) := by
  obtain ⟨A,ha,hA⟩ := hb
  obtain ⟨ε,hε,hs⟩ := ampleOpen π hπ hx A E ha he
  refine ⟨ε/2,half_pos hε,_,hs _ ?_,add_le_add_left hA _⟩
  rw [abs_neg,abs_of_pos (half_pos hε)]
  exact half_lt_self hε

omit alg hπ hx in
private theorem psef_add_big {D A : Divisor X} (hd : PseudoEffective π D)
    (ha : Big π A) : Big π (D+A) := by
  obtain ⟨B,hb,hB⟩ := ha
  obtain ⟨L,hL,hl⟩ := hd.2 B hb 1 one_pos
  rw [one_smul] at hl
  exact ⟨L,hL,hl.trans (add_le_add_right hB _)⟩

private theorem big_modification (a : Modification W X) (hw : IsNormal W.S)
    {D : Divisor X} {G : Divisor W} (hg : PullsTo a D G) :
    Big π D ↔ Big (a.f ≫ π) G := by
  have hρ := projective_composite a hπ
  constructor
  · intro hb
    obtain ⟨H,hH,_⟩ := effectiveAmple hw hρ
    obtain ⟨E,J,hE,hJ,hHJ⟩ := dominate_pull hx hw a H
    obtain ⟨t,ht,hb'⟩ := big_sub_small π hπ hx hb hE
    have hc := Clearable.pull hx a (clear_big hb') (pullbackLinear a _ _ _ _ hg hJ (-t))
    rw [neg_smul,← sub_eq_add_neg] at hc
    exact big_of_clearable _ hρ hw (scale_ample _ (ampleOfCartier hH) ht)
      (hc.mono (sub_le_sub_left (smul_le_smul_of_nonneg_left hHJ ht.le) _))
  · intro hb
    obtain ⟨A,hA,_⟩ := effectiveAmple hx hπ
    obtain ⟨B,hB,hbB⟩ := hA.1.pull hx a
    obtain ⟨t,ht,hb'⟩ := big_sub_small _ hρ hw hb (realCartier hbB)
    have hc := Clearable.push hx hw a (clear_big hb') (pullbackLinear a _ _ _ _ hg hB (-t))
    rw [neg_smul,← sub_eq_add_neg] at hc
    exact big_of_clearable _ hπ hx (scale_ample _ (ampleOfCartier hA) ht) hc

end Session1

-- @proof num:birational | 12256 | hard
/-- Under a normal projective birational pullback, both relative bigness and
relative pseudo-effectivity are preserved and reflected. -/
theorem birationalPositivity (a : Modification W X) (hw : IsNormal W.S)
    (D : Divisor X) (G : Divisor W) (hd : RCartier D) (hg : PullsTo a D G) :
    (Big π D ↔ Big (a.f ≫ π) G) ∧
    (PseudoEffective π D ↔ PseudoEffective (a.f ≫ π) G) := by
  have hρ := projective_composite a hπ
  have hG : RCartier G := by
    obtain ⟨G',hG',hr,_⟩ := pullbackExists hx hw a D hd
    rwa [show G = G' from Finsupp.ext fun P => (hg P).unique (hG' P) hx]
  refine ⟨big_modification π hπ hx a hw hg,?_,?_⟩
  · intro hp
    refine ⟨hG,fun A ha t ht => ?_⟩
    obtain ⟨H,hH,_⟩ := effectiveAmple hx hπ
    obtain ⟨B,hB,hb⟩ := hH.1.pull hx a
    have hta := scale_ample _ ha ht
    have hbig : Big (a.f ≫ π) (t • A) := ⟨_,hta,le_rfl⟩
    obtain ⟨r,hr,hsmall⟩ := big_sub_small _ hρ hw hbig (realCartier hb)
    have hDb := (big_modification π hπ hx a hw (pullbackLinear a _ _ _ _ hg hB r)).mp
      (hp.2 H (ampleOfCartier hH) r hr)
    obtain ⟨F,hF,hf⟩ := hDb
    obtain ⟨L,hL,hl⟩ := hsmall
    have h := add_le_add hf hl
    rw [neg_smul,add_add_add_comm,add_neg_cancel,add_zero] at h
    exact ⟨F+L,ample_sum _ hF hL,h⟩
  · intro hp
    refine ⟨hd,fun A ha t ht => ?_⟩
    obtain ⟨B,hB,_⟩ := pullbackExists hx hw a A (ampleReal ha)
    have hb : Big (a.f ≫ π) (t • B) := by
      have hz : PullsTo a 0 0 := fun P => ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,
        fun i => Fin.elim0 i,fun _ _ => by simp,by simp⟩
      have h := pullbackLinear a _ _ _ _ hz hB t
      rw [zero_add,zero_add] at h
      exact (big_modification π hπ hx a hw h).mp ⟨_,scale_ample _ ha ht,le_rfl⟩
    exact (big_modification π hπ hx a hw (pullbackLinear a _ _ _ _ hg hB t)).mpr
      (psef_add_big _ hp hb)

namespace Session1
variable {ρ : Y.S ⟶ U.S} {ψ : BirationalContraction π}

omit hπ hx in
private theorem zero_on_pull (hn : IsNormal Y.S) (hw : IsNormal W.S)
    (a : Modification W Y) {D : Divisor Y} {G : Divisor W}
    (hd : RCartier D) (hg : RCartier G) (hr : Restricts a.f D G)
    (hd0 : ∀ C : Curve Y, C.Vertical ρ → degree C D = 0)
    (C : Curve W) (hC : C.Vertical (a.f ≫ ρ)) : degree C G = 0 := by
  obtain ⟨α,hα,he⟩ := push_curve_class hn hw a.projective C hC
  have hz : α 0 = 0 := by simpa using cone_linear hn realZero realZero 1 hα
  have h := he D G hr
  rw [Curve.cls,if_pos hg,cone_eq hd realZero
    (fun E hv => (hd0 E hv).trans (degree_zero hn E).symm) hα,hz] at h
  exact h

omit hπ hx in
private theorem trivial_contracted (hn : IsNormal Y.S) (hw : IsNormal W.S)
    (a : Modification W Y) {D : Divisor Y} {G : Divisor W}
    (hd : RCartier D) (hg : RCartier G) (hr : Restricts a.f D G)
    (C : Curve W) (hC : C.Vertical a.f) : degree C G = 0 := by
  apply zero_on_pull (ρ := 𝟙 Y.S) hn hw a hd hg hr _ C
  · rwa [Category.comp_id]
  · intro E hE
    obtain ⟨x,y,hxy⟩ := E.nonconstant
    exact (hxy (hE x y)).elim

omit hπ hx in
private theorem same_over_target (hn : IsNormal Y.S) (hw : IsNormal W.S)
    (a : Modification W Y) (P Q : Divisor W) (D : Divisor Y)
    (hp : RCartier P) (hq : RCartier Q)
    (hp' : PushesTo a P D) (hq' : PushesTo a Q D)
    (h₁ : ∀ C : Curve W, C.Vertical a.f → degree C P = 0)
    (h₂ : ∀ C : Curve W, C.Vertical a.f → degree C Q = 0) : P = Q := by
  have aux (A B : Divisor W) (ha : RCartier A) (hb : RCartier B)
      (ha' : PushesTo a A D) (hb' : PushesTo a B D)
      (ha0 : ∀ C : Curve W, C.Vertical a.f → degree C A = 0)
      (hb0 : ∀ C : Curve W, C.Vertical a.f → degree C B = 0) : B ≤ A := by
    apply sub_nonneg.mp
    apply negativity a hn hw _ 0 _ _ le_rfl
    · rw [neg_sub]
      apply (nefCurveCriterion a.f a.projective hw _ (realSub hb ha)).mpr
      intro C hC
      have h : degree C (B-A) = 0 := by
        simpa only [neg_one_smul,← sub_eq_add_neg,hb0 C hC,ha0 C hC,mul_zero,add_zero] using
          linearDegree hw C B A (-1) hb ha
      exact h.ge
    · intro R E hE
      rw [Finsupp.sub_apply,ha' R E hE,hb' R E hE,sub_self,Finsupp.zero_apply]
  exact le_antisymm (aux Q P hq hp hq' hp' h₂ h₁) (aux P Q hp hq hp' hq' h₁ h₂)

omit hπ in
theorem numerical_transform {φ : BirationalContraction π}
    (hy : QFactorial φ.Y) {D E : Divisor X} {G H : Divisor φ.Y}
    (hd : TransformsTo φ D G) (he : TransformsTo φ E H)
    (h : NumEq π D E) : NumEq φ.ρ G H := by
  obtain ⟨P,hP,hR,hp⟩ := pull_representative φ.a hx h.1
  have hgh := realCartierOfFactorial hy (G-H)
  obtain ⟨Q,hQ,hS,hq⟩ := pull_representative φ.b φ.normal hgh
  have hpush : PushesTo φ.b P (G-H) := by
    intro V Z hv
    let L : Prime X := ⟨_,φ.noExtraction Z (by rw [hv,V.property])⟩
    rw [hP.pushesTo hx φ.normalW L Z rfl,Finsupp.sub_apply,Finsupp.sub_apply,
      hd Z L V rfl hv,he Z L V rfl hv]
  have h0 (C : Curve φ.W) (hv : C.Vertical (φ.b.f ≫ φ.ρ)) : degree C P = 0 := by
    apply zero_on_pull hx φ.normalW φ.a h.1 hp hR h.2 C
    rwa [φ.overBase]
  have heq : P = Q := same_over_target φ.normal φ.normalW φ.b P Q (G-H) hp hq
    hpush (hQ.pushesTo φ.normal φ.normalW)
    (fun C hv => h0 C (fun x y => congrArg φ.ρ (hv x y)))
    (trivial_contracted φ.normal φ.normalW φ.b hgh hq hS)
  rw [← heq] at hS
  refine ⟨hgh,fun C hv => ?_⟩
  have hC := curve_mem hv
  unfold Cone at hC
  rw [← Set.range_eq_univ.mpr (Resolution.surjective φ.b)] at hC
  obtain ⟨β,hβ,hβ'⟩ := pushClosedCone φ.normal φ.normalW φ.ρ φ.projective φ.b.f
    φ.b.projective C.cls hC
  have hz : β 0 = 0 := by simpa using cone_linear φ.normalW realZero realZero 1 hβ
  have hb := hβ' _ _ hS
  rw [Curve.cls,if_pos hgh,cone_eq hp realZero
    (fun T ht => (h0 T ht).trans (degree_zero φ.normalW T).symm) hβ,hz] at hb
  exact hb.symm

omit hπ hx alg in
private theorem move_presentation {D A : Divisor X} (h : Movable π D)
    (ha : Ample π A) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Divisor X),
      (∀ i, 0 ≤ c i ∧ FreeAtPrimes π (L i)) ∧ NumEq π (D+A) (∑ i, c i • L i) := by
  obtain ⟨n,c,L,hL,he⟩ := h.2 A ha
  exact ⟨n,c,L,fun i => ⟨(hL i).1,(hL i).2.2⟩,he⟩

private theorem move_transform {φ : BirationalContraction π}
    (hy : QFactorial φ.Y) {D : Divisor X} {G : Divisor φ.Y}
    (hd : TransformsTo φ D G) (hm : Movable π D) : Movable φ.ρ G := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hπ
  obtain ⟨J,hJ,_⟩ := transformUnique hx φ H
  refine ⟨realCartierOfFactorial hy _,fun A ha => ?_⟩
  obtain ⟨ε,hε,hsmall⟩ := ampleOpen φ.ρ φ.projective φ.normal A J ha (realCartierOfFactorial hy J)
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have hat : Ample φ.ρ (A + (-t) • J) :=
    hsmall _ (by rw [abs_neg,abs_of_pos ht]; exact half_lt_self hε)
  obtain ⟨n,c,L,hL,he⟩ := move_presentation π hm (scale_ample π (ampleOfCartier hH) ht)
  choose M hM _ using fun i => transformUnique hx φ (L i)
  have htr : TransformsTo φ (∑ i, c i • L i) (∑ i, c i • M i) := by
    intro E P Q hp hq
    rw [Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hM i E P Q hp hq]
  have htr' : TransformsTo φ (D + t • H) (G + t • J) := by
    intro E P Q hp hq
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hd E P Q hp hq,hJ E P Q hp hq]
  have hnum := numerical_transform π hx hy htr' htr he
  obtain ⟨m,d,B,hB,hA⟩ := hat
  refine ⟨n+(m+1),Fin.append c d,Fin.append M B,?_,?_⟩
  · have free {E : Divisor φ.Y} (hf : FreeAtPrimes φ.ρ E) : IsMobile φ.ρ E := by
      obtain ⟨r,hr,hc,hg⟩ := hf
      exact ⟨⟨r,hr,hc⟩,r,hr,hc,hg⟩
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact ⟨(hL j).1, free (free_at_primes_transform hx hy (hM j) (hL j).2)⟩
    · intro j
      simp only [Fin.append_right]
      exact ⟨(hB j).1.le,free (ample_free_at_primes (hB j).2)⟩
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,← hA,neg_smul]
  unfold NumEq
  rw [show G + A - ((∑ i, c i • M i) + (A + -(t • J))) =
    G + t • J - ∑ i, c i • M i from by abel]
  exact hnum

end Session1

-- @proof num:small | 736 | hard
/-- Small Q-factorial marked models identify numerical equivalence and the
closed movable cones by strict transform. -/
theorem smallNumerical (φ : BirationalContraction π) (hs : SmallMap φ)
    (hf : QFactorial X) (hg : QFactorial φ.Y) (D E : Divisor X) (G H : Divisor φ.Y)
    (hd : TransformsTo φ D G) (he : TransformsTo φ E H) :
    (NumEq π D E ↔ NumEq φ.ρ G H) ∧ (Movable π D ↔ Movable φ.ρ G) := by
  let ψ : BirationalContraction φ.ρ :=
    ⟨X,hx,π,hπ,φ.W,φ.normalW,φ.b,φ.a,φ.overBase.symm,hs⟩
  have hg' : TransformsTo ψ G D := fun F Q P hq hp => (hd F P Q hp hq).symm
  have hh' : TransformsTo ψ H E := fun F Q P hq hp => (he F P Q hp hq).symm
  exact ⟨⟨numerical_transform π hx hg hd he,numerical_transform φ.ρ φ.normal hf hg' hh'⟩,
    ⟨move_transform π hπ hx hg hd,move_transform φ.ρ φ.projective φ.normal hf hg'⟩⟩

-- @proof num:birBig | 10319 | hard
/-- Every real Cartier divisor is relatively big for a birational projective morphism. -/
theorem bigOverBirational (f : Modification X U) (he : π = f.f)
    (D : Divisor X) (h : RCartier D) : Big π D := by
  subst π
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hπ
  obtain ⟨E,hE,he⟩ := dominate_vertical hx f.f (D-H) (fun P _ => prime_non_dominant hx f P)
  have hnum : NumEq f.f (D+E) D := by
    rw [NumEq, add_sub_cancel_left]
    exact ⟨realCartier hE.1, hE.degree_eq_zero hx⟩
  apply bigOfNumerical f.f hπ hx _ _ hnum
  refine ⟨H, ampleOfCartier hH, ?_⟩
  rwa [sub_add_eq_add_sub, sub_nonneg] at he

namespace Session1

/-- The finite coordinate evaluations still separate points of the *closed*
cone. Coordinates on divisors that are not real Cartier vanish by definition. -/
private theorem expose_slice {H : Divisor X} (ha : AmpleCartier π H)
    {α : CurveClass X} (he : Extremal π α) (hh : α H = 1)
    (V : Set (CurveClass X)) (ho : IsOpen V) (hα : α ∈ V) :
    ∃ β ∈ V, β ∈ Cone π ∧ β H = 1 ∧ ∃ A : Divisor X, RCartier A ∧
      ∀ γ ∈ Cone π, γ H = 1 → γ ≠ β → γ A < β A := by
  obtain ⟨b⟩ := numericalLattice π hπ hx
  let F : CurveClass X →ₗ[ℝ] (Fin b.rank → ℝ) :=
    ⟨⟨fun γ i => γ (b.basis i),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hf : Continuous F := continuous_pi fun i => continuous_apply (b.basis i)
  let S := {γ ∈ Cone π | γ H = 1}
  have hs : IsCompact S := (compactBase hx π hπ H ha).1
  have hi : Set.InjOn F S := by
    intro γ hγ δ hδ heq
    funext D
    by_cases hd : RCartier D
    · rw [cone_coordinates π hπ hx b hd hγ.1, cone_coordinates π hπ hx b hd hδ.1]
      exact Finset.sum_congr rfl fun i _ => congrArg (b.coord D i * ·) (congrFun heq i)
    rw [vanishes_off_cartier hγ.1 hd, vanishes_off_cartier hδ.1 hd]
  have hv : Convex ℝ S := by
    intro γ hγ δ hδ s t h1 h2 h3
    refine ⟨cone_add_closed (cone_scale hγ.1 h1) (cone_scale hδ.1 h2), ?_⟩
    change s * γ H + t * δ H = 1
    rwa [hγ.2,hδ.2,mul_one,mul_one]
  have hαS : α ∈ S := ⟨he.1,hh⟩
  have hex : F α ∈ (F '' S).extremePoints ℝ := by
    apply mem_extremePoints_iff_left.mpr
    refine ⟨⟨α,hαS,rfl⟩,?_⟩
    rintro _ ⟨γ,hγ,rfl⟩ _ ⟨δ,hδ,rfl⟩ ⟨s,t,hs',ht,hst,eq⟩
    have e : s • γ + t • δ = α := hi (hv hγ hδ hs'.le ht.le hst) hαS
      (by rw [map_add,map_smul,map_smul,eq])
    obtain ⟨u,_,hu⟩ := (he.2.2 _ (cone_scale hγ.1 hs'.le)
      _ (cone_scale hδ.1 ht.le) e.symm).1
    have hsu : s = u := by
      have e' : s * γ H = u * α H := congrFun hu H
      rwa [hγ.2,hh,mul_one,mul_one] at e'
    rw [← hsu] at hu
    exact congrArg F (smul_right_injective _ hs'.ne' hu)
  have ht : F α ∉ F '' (S \ V) := by
    rintro ⟨γ,hγ,eq⟩
    exact hγ.2 ((hi hγ.1 hαS eq).symm ▸ hα)
  obtain ⟨_,⟨β,hβ,rfl⟩,hβ',c,hc⟩ := exposed_near (hs.image hf) (hv.linear_image F)
    hex ((hs.diff ho).image hf) (Set.image_mono Set.sdiff_subset) ht
  let A := ∑ i, c i • b.basis i
  have hA : RCartier A := realSum _ _ fun i => realSmul (realCartier (b.cartier i)) _
  refine ⟨β,Classical.byContradiction fun e => hβ' ⟨β,⟨hβ,e⟩,rfl⟩,hβ.1,hβ.2,A,hA,?_⟩
  intro γ hγ hg hne
  rw [cone_presentation π hx c b.basis b.cartier (show A = _ from rfl) hγ,
    cone_presentation π hx c b.basis b.cartier (show A = _ from rfl) hβ.1]
  exact hc _ ⟨γ,⟨hγ,hg⟩,rfl⟩ (fun e => hne (hi ⟨hγ,hg⟩ hβ e))

private theorem support_ray {H A : Divisor X} (ha : AmpleCartier π H) (hd : RCartier A)
    {β : CurveClass X} (hβ : β ∈ Cone π) (hh : β H = 1)
    (hmax : ∀ γ ∈ Cone π, γ H = 1 → γ ≠ β → γ A < β A) :
    Extremal π β ∧ ∃ N, Nef π N ∧ ∀ γ ∈ Cone π, γ N = 0 ↔ OnRay β γ := by
  let N := (0 + β A • H) + (-1 : ℝ) • A
  have hH := realCartier ha.1
  have hB := realAdd realZero (realSmul hH (β A))
  have hN : RCartier N := realAdd hB (realSmul hd (-1))
  have hn (γ) (hγ : γ ∈ Cone π) : γ N = β A * γ H - γ A := by
    have hz : γ 0 = 0 := by simpa using cone_linear hx realZero realZero 1 hγ
    unfold N
    rw [cone_linear hx hB hd (-1) hγ, cone_linear hx realZero hH (β A) hγ, hz,
      zero_add, neg_one_mul, sub_eq_add_neg]
  have hz : β N = 0 := by rw [hn _ hβ,hh,mul_one,sub_self]
  have hpos (γ) (hγ : γ ∈ Cone π) : 0 ≤ γ N ∧ (γ N = 0 ↔ OnRay β γ) := by
    by_cases he : OnRay β γ
    · obtain ⟨t,ht,eq⟩ := he
      have h : γ N = 0 := by rw [eq, Pi.smul_apply, smul_eq_mul, hz, mul_zero]
      exact ⟨h.ge,iff_of_true h ⟨t,ht,eq⟩⟩
    have hne : γ ≠ 0 := fun eq => he ⟨0,le_rfl,by rw [eq,zero_smul]⟩
    have hp := (compactBase hx π hπ H ha).2 _ hγ hne
    have hg : (γ H)⁻¹ • γ ≠ β := by
      intro e
      exact he ⟨γ H,hp.le,by rw [← e,smul_inv_smul₀ hp.ne']⟩
    have hlt := hmax _ (cone_scale hγ (inv_pos.mpr hp).le) (inv_mul_cancel₀ hp.ne') hg
    change (γ H)⁻¹ * γ A < β A at hlt
    have h : 0 < γ N := by
      rw [hn _ hγ,sub_pos,mul_comm]
      exact (inv_mul_lt_iff₀ hp).mp hlt
    exact ⟨h.le,iff_of_false h.ne' he⟩
  refine ⟨⟨hβ,fun e => by simp [e] at hh,?_⟩, N, ?_, fun γ hγ => (hpos γ hγ).2⟩
  · intro γ hγ δ hδ eq
    have e : γ N + δ N = 0 := (congrFun eq.symm N).trans hz
    obtain ⟨a,a'⟩ := hpos γ hγ
    obtain ⟨b,b'⟩ := hpos δ hδ
    exact ⟨a'.mp (by linarith),b'.mp (by linarith)⟩
  apply (nefCurveCriterion π hπ hx N hN).mpr
  intro C hc
  simpa [Curve.cls,hN] using (hpos _ (curve_mem hc)).1

end Session1

-- @proof num:compact | 8851 | hard
/-- Each negative extremal class is a limit on the normalized ample slice
of exposed negative classes. -/
theorem exposedApproximation (H D : Divisor X) (ha : AmpleCartier π H)
    (hd : RCartier D) (α : CurveClass X) (he : Extremal π α) (hh : α H = 1)
    (hn : α D < 0) :
    α ∈ closure {β | Extremal π β ∧ β H = 1 ∧ β D < 0 ∧
      ∃ N, Nef π N ∧ ∀ γ ∈ Cone π, γ N = 0 ↔ OnRay β γ} := by
  refine mem_closure_iff.mpr fun V ho hv => ?_
  have hneg : IsOpen {γ : CurveClass X | γ D < 0} :=
    isOpen_lt (continuous_apply D) continuous_const
  obtain ⟨β,⟨hb,hbD⟩,hβ,hβH,A,hA,hm⟩ := expose_slice π hπ hx ha he hh _
    (ho.inter hneg) ⟨hv,hn⟩
  obtain ⟨he',hs⟩ := support_ray π hπ hx ha hA hβ hβH hm
  exact ⟨β,hb,he',hβH,hbD,hs⟩

end BCHM
end
end

