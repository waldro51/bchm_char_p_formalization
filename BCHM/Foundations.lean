module

public import BCHM.Intersection
public import BCHM.Resolution
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import BCHM.Session2.FoundationsBound
import BCHM.Session2.FoundationsCech
import BCHM.Session2.FoundationsFormula
import BCHM.Session2.FoundationsCurveEuler
import BCHM.Session2.FoundationsFiberDimension
import BCHM.Session2.FoundationsGenericPull
import BCHM.Session2.FoundationsComponent
import BCHM.Session2.FoundationsFamilyDegree
import StacksFrontier.AlgebraicGeometry.ComponentDegreeDevissage.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LowerSemicontinuity
import BCHM.Session2.FoundationsPicardFrames
import BCHM.Session2.FoundationsPicard
import BCHM.Session2.FoundationsNonvanishing
import BCHM.Session2.FoundationsDuality
import BCHM.Session2.FoundationsDifferent
import BCHM.Session2.FoundationsGeneric
import BCHM.Session2.FoundationsGeometric
import BCHM.Session2.FoundationsLift
import BCHM.Session2.FoundationsDegree
import BCHM.Session2.FoundationsTests
import BCHM.Session2.FoundationsCompact
import Mathlib.Data.Nat.Prime.Infinite
import BCHM.Session1.BBRestriction
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-!
# Shared inputs for the numerical and intersection arguments

The Kummer and cohomology comparisons are stated at the level needed for
the chosen divisor frames. A finite list of representatives describes
a quotient by multiples. In particular the degree image is reduced modulo
multiples of itself. On curves over nonclosed fields, closed points carry
their residue degrees and the dualizing divisor is characterized by duality.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Foundations
variable {k : Type u} [Field k] {X Y W U : Variety k}
attribute [local instance] Variety.scalars

def Regular (X : Variety k) : Prop :=
  ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x)

/-! ### Numerical rank and integral coordinates -/

def PicRepresentatives (ℓ : ℕ) {r : ℕ} (D : Fin r → Divisor X) : Prop :=
  (∀ i, Cartier (D i)) ∧ ∀ E : Divisor X, Cartier E →
    ∃ (i : Fin r) (G : Divisor X), Cartier G ∧ LinEq E (D i + ℓ • G)

private theorem normalRegular (h : Regular X) : IsNormal X.S :=
  ⟨fun _ => inferInstance, fun x => by
    have := h x
    exact isIntegrallyClosed_of_isRegularLocalRing _⟩

-- @proof found:kummer | 272 | research
/-- The Kummer exact sequence and étale finiteness on a proper smooth
variety give finitely many representatives of its Picard group modulo
a prime different from the characteristic, in Cartier divisor frames. -/
theorem finitePicardModulo [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (X : Variety k) (hx : Regular X) (hproj : IsHProjective X.toSpec)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ p) :
    ∃ (r : ℕ) (D : Fin r → Divisor X), PicRepresentatives ℓ D := by
  have hn := normalRegular hx
  have := isProper_of_isProjectiveMorphism _ hproj
  have := X.compact
  obtain ⟨T,hT,c,h⟩ := Picard.classes X.toSpec hp ℓ hℓ hne
  exact Picard.frame_reps hn ℓ c h

-- @proof found:imageModulo | 272 | standard
/-- If the image of an integral degree map modulo its own prime multiples
has at most r representatives, any independent list of its real vectors
has length d satisfying the prime-power bound. -/
theorem imageRankBound {n d r : ℕ} (ℓ : ℕ) (hp : ℓ.Prime)
    (M : AddSubgroup (Fin n → ℤ)) (a : Fin r → M)
    (h : ∀ x : M, ∃ (i : Fin r) (y : M), x = a i + ℓ • y)
    (v : Fin d → M)
    (hi : LinearIndependent ℝ (fun i j => ((v i).val j : ℝ))) : ℓ^d ≤ r := by
  have : Module.Finite ℤ M := inferInstanceAs (Module.Finite ℤ ↥M.toIntSubmodule)
  have : Module.Free ℤ M := inferInstanceAs (Module.Free ℤ ↥M.toIntSubmodule)
  let cast : M →ₗ[ℤ] (Fin n → ℝ) :=
    { toFun := fun x j => (x.val j : ℝ)
      map_add' := by intro x y; ext j; simp
      map_smul' := by intro c x; ext j; simp [zsmul_eq_mul] }
  have hiv : LinearIndependent ℤ v :=
    LinearIndependent.of_comp cast (hi.restrict_scalars (by simp [Function.Injective]))
  have hrank : d ≤ Module.finrank ℤ M := by simpa using hiv.fintype_card_le_finrank
  let N := (nsmulAddMonoidHom (α := M) ℓ).range
  have hs : Function.Surjective (fun i => QuotientAddGroup.mk' N (a i)) := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N z
    obtain ⟨i, y, rfl⟩ := h x
    refine ⟨i, Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)⟩
    exact ⟨y, by simp⟩
  refine (pow_le_pow_right₀ hp.one_le hrank).trans ?_
  rw [← AddSubgroup.index_range_nsmul, AddSubgroup.index_eq_card]
  simpa using Nat.card_le_card_of_surjective _ hs

-- @proof found:finiteTests | 272 | standard
/-- Independence of finitely many real-valued functions is detected on a
finite set of arguments of the same cardinality. -/
theorem finiteTests {T : Type*} {d : ℕ} (v : Fin d → T → ℝ)
    (hi : LinearIndependent ℝ v) :
    ∃ t : Fin d → T, LinearIndependent ℝ (fun i j => v i (t j)) := by
  let col : T → Fin d → ℝ := fun t i => v i t
  have hspan : Submodule.span ℝ (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let b := Pi.basisFun ℝ (Fin d)
    apply hf
    apply b.ext
    apply Fintype.linearIndependent_iff.mp hi (fun i => f (b i))
    ext t
    have ht : f (col t) = 0 := hker (Submodule.subset_span (Set.mem_range_self t))
    rw [← b.sum_repr (col t), map_sum] at ht
    simpa [b, col, Finset.sum_apply, mul_comm] using ht
  have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range col)
  rw [hspan, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  obtain ⟨w, hw, -, hw'⟩ := h
  choose t ht using hw
  refine ⟨t, Matrix.linearIndependent_col_iff_row (A := Matrix.of fun i j => v i (t j)) |>.mp ?_⟩
  have he : (Matrix.of fun i j => v i (t j)).col = w := funext ht
  exact he.symm ▸ hw'

private theorem cartierZero : Cartier (0 : Divisor X) := by
  intro x
  exact ⟨⊤, 1, by simp, one_ne_zero, fun P _ => by simp [ord]⟩

private theorem cartierAdd {D E : Divisor X} (h : Cartier D) (g : Cartier E) :
    Cartier (D + E) := by
  intro x
  obtain ⟨V, f, hx, hf, hv⟩ := h x
  obtain ⟨W, t, hy, ht, hw⟩ := g x
  refine ⟨V ⊓ W, f*t, ⟨hx, hy⟩, mul_ne_zero hf ht, fun P hp => ?_⟩
  rw [Finsupp.add_apply, hv P hp.1, hw P hp.2]
  simp [ord, Scheme.ord_mul hf ht]

private theorem cartierNeg {D : Divisor X} (h : Cartier D) : Cartier (-D) := by
  intro x
  obtain ⟨V, f, hx, hf, hv⟩ := h x
  refine ⟨V, f⁻¹, hx, inv_ne_zero hf, fun P hp => ?_⟩
  simp [hv P hp, ord]

private theorem cartierMul {D : Divisor X} (n : ℕ) (h : Cartier D) : Cartier (n • D) := by
  intro x
  obtain ⟨V, f, hx, hf, hv⟩ := h x
  refine ⟨V, f^n, hx, pow_ne_zero n hf, fun P hp => ?_⟩
  simp [hv P hp, ord, nsmul_eq_mul]

private theorem cartierReal {D : Divisor X} (h : Cartier D) : RCartier D :=
  ⟨1, fun _ => 1, fun _ => D, fun _ => h, by simp⟩

private theorem degreeZero [IsAlgClosed k] (hn : IsNormal X.S) (C : Curve X) :
    degree C 0 = 0 := by
  have hz : RCartier (0 : Divisor X) := cartierReal cartierZero
  simpa using (linearDegree hn C 0 0 1 hz hz).symm

private theorem principalDegree [IsAlgClosed k] (hn : IsNormal X.S) (C : Curve X)
    {D : Divisor X} {f : X.F} (h : Principal D f) : degree C D = 0 := by
  have hc : Cartier D := fun _ => ⟨⊤, f, by simp, h.1, fun P _ => h.2 P⟩
  have he : ∀ x : X.S, LocalEquation D x f :=
    fun _ => ⟨⊤, by simp, h.1, fun P _ => h.2 P⟩
  have hr : RestrictsCartier C.f D 0 := by
    refine ⟨hc, cartierZero, f, 1, he _, one_ne_zero, fun P => ?_⟩
    refine ⟨f, 1, he _, ⟨1, ?_, ?_⟩, one_ne_zero, ?_⟩
    · simp [div_self h.1]
    · simp
    · simp [ord]
  have hR : Restricts C.f D 0 :=
    ⟨1, fun _ => 1, fun _ => D, fun _ => 0, fun _ => hr, by simp, by simp⟩
  simpa using (degreeRestriction C D (cartierReal hc) hn).2 0 hR

private theorem degreesAdd [IsAlgClosed k] (hn : IsNormal X.S) (C : Curve X)
    {D E : Divisor X} (hd : Cartier D) (he : Cartier E) :
    degree C (D + E) = degree C D + degree C E := by
  simpa using linearDegree hn C D E 1 (cartierReal hd) (cartierReal he)

-- @proof found:degreeRank | 272 | hard
/-- The finite Picard quotient bounds the rank of any list of numerically
independent Cartier divisors, uniformly in the curves used to test them. -/
theorem degreeRank [IsAlgClosed k] (hx : IsNormal X.S) (hproj : IsHProjective X.toSpec)
    {r d : ℕ} (ℓ : ℕ) (hp : ℓ.Prime) (D : Fin r → Divisor X) (h : PicRepresentatives ℓ D)
    (A : Fin d → Divisor X) (ha : ∀ i, Cartier (A i))
    (hi : LinearIndependent ℝ (fun i (C : Curve X) => degree C (A i))) :
    ℓ^d ≤ r := by
  obtain ⟨C, hC⟩ := finiteTests _ hi
  let M : AddSubgroup (Fin d → ℤ) :=
    { carrier := {z | ∃ E : Divisor X, Cartier E ∧ ∀ i, degree (C i) E = z i}
      zero_mem' := ⟨0, cartierZero, fun i => by simp [degreeZero hx]⟩
      add_mem' := by
        rintro x y ⟨E, he, hx'⟩ ⟨F, hf, hy'⟩
        exact ⟨E+F, cartierAdd he hf, fun i => by
          simp [degreesAdd hx _ he hf, hx', hy']⟩
      neg_mem' := by
        rintro x ⟨E, he, hx'⟩
        refine ⟨-E, cartierNeg he, fun i => ?_⟩
        have h0 := degreesAdd hx (C i) he (cartierNeg he)
        rw [add_neg_cancel, degreeZero hx, hx'] at h0
        simp only [Pi.neg_apply, Int.cast_neg]
        linarith }
  have hz (E : Divisor X) (he : Cartier E) :
      ∃ z : M, ∀ i, degree (C i) E = z.val i := by
    choose z hzi using fun i => integralDegree hx (C i) E he
    exact ⟨⟨z, E, he, hzi⟩, hzi⟩
  choose z hzi using hz
  refine imageRankBound ℓ hp M (fun i => z (D i) (h.1 i)) ?_
    (fun i => z (A i) (ha i)) ?_
  · intro x
    obtain ⟨E, he, hx'⟩ := x.property
    obtain ⟨i, G, hg, f, hf⟩ := h.2 E he
    refine ⟨i, z G hg, Subtype.ext (funext fun j => ?_)⟩
    change x.val j = (z (D i) (h.1 i)).val j + ℓ • (z G hg).val j
    apply Int.cast_injective (α := ℝ)
    rw [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ← hzi, ← hzi, ← hx']
    have hb := cartierAdd (h.1 i) (cartierMul ℓ hg)
    have ha' := cartierAdd he (cartierNeg hb)
    rw [← sub_eq_add_neg] at ha'
    have hs := degreesAdd hx (C j) ha' hb
    rw [sub_add_cancel, principalDegree hx _ hf, zero_add,
      degreesAdd hx _ (h.1 i) (cartierMul ℓ hg)] at hs
    have hm := linearDegree hx (C j) 0 G ℓ (cartierReal cartierZero) (cartierReal hg)
    rw [zero_add, degreeZero hx, zero_add, Nat.cast_smul_eq_nsmul] at hm
    exact hs.trans (by rw [hm])
  · have hv : (fun i j => ((z (A i) (ha i)).val j : ℝ)) =
        fun i j => degree (C j) (A i) := by
      funext i j
      exact (hzi _ _ j).symm
    rw [hv]
    exact hC

-- @proof found:compactification | 272 | research
/-- A normal quasi-projective variety has a projective resolution inside
a regular projective compactification. Every pulled-back Cartier divisor
extends to that compactification by closure. -/
theorem compactifiedResolution [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (X : Variety k) (hx : IsNormal X.S) (hd : InRange p X) :
    ∃ (W Y : Variety k) (g : Modification W X) (j : W.S ⟶ Y.S),
      Regular W ∧ Regular Y ∧ IsHProjective Y.toSpec ∧ IsOpenImmersion j ∧
      j ≫ Y.toSpec = W.toSpec ∧ ∀ D : Divisor X, Cartier D →
        ∃ (G : Divisor W) (E : Divisor Y), PullsTo g D G ∧ Cartier E ∧
          ∀ (P : Prime W) (Q : Prime Y), j P.val = Q.val → G P = E Q := by
  exact compactModel hp X hx

-- @proof found:liftCurve | 8089 | hard
/-- A complete parametrized curve lifts through a surjective projective
morphism after a finite surjective cover of its normalization. The lifted
curve remains vertical over the original base. -/
theorem liftCurve [IsAlgClosed k] (π : X.S ⟶ U.S) (g : W.S ⟶ X.S)
    (hp : ProjectiveOver g) (hs : Function.Surjective g)
    (C : Curve X) (hc : C.Vertical π) :
    ∃ (A : Curve W) (f : A.T.S ⟶ C.T.S), IsFinite f ∧ Function.Surjective f ∧
      f ≫ C.f = A.f ≫ g ∧ A.Vertical (g ≫ π) := by
  obtain ⟨A, f, hf, hs', he⟩ := coverLift g hp hs C
  refine ⟨A, f, hf, hs', he, fun x y => ?_⟩
  change π ((A.f ≫ g) x) = π ((A.f ≫ g) y)
  rw [← he]
  exact hc (f x) (f y)

/-- A uniform bound on independent families gives finitely many test
arguments for every function in the span, including real combinations. -/
private theorem detection {T A : Type*} (v : A → T → ℝ) (r : ℕ)
    (h : ∀ a : Fin r → A, ¬ LinearIndependent ℝ (v ∘ a)) :
    ∃ d : ℕ, ∃ t : Fin d → T, ∀ w ∈ Submodule.span ℝ (Set.range v),
      (∀ i, w (t i) = 0) → w = 0 := by
  obtain ⟨κ,a,_,he,hi⟩ := exists_linearIndependent' ℝ v
  have : Finite κ := by
    by_contra hne
    have : Infinite κ := ⟨hne⟩
    let e : Fin r ↪ κ := Fin.valEmbedding.trans (Infinite.natEmbedding κ)
    exact h (a ∘ e) (hi.comp e e.injective)
  let := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  let u := (v ∘ a) ∘ e
  obtain ⟨t,ht⟩ := finiteTests u (hi.comp e e.injective)
  refine ⟨_,t,fun w hw hz => ?_⟩
  have hu : Set.range u = Set.range (v ∘ a) := by
    rw [show u = (v ∘ a) ∘ e from rfl, Set.range_comp, e.surjective.range_eq, Set.image_univ]
  rw [← he, ← hu] at hw
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  have hc : ∀ i, c i = 0 := by
    apply Fintype.linearIndependent_iff.mp ht c
    ext j
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using hz j
  simp [hc]

-- @proof found:relativeTests | 272 | hard
/-- A finite set of vertical curves detects all relative numerical classes.
Their intersection degrees supply integral tests on the Cartier subgroup. -/
theorem relativeTests [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (π : X.S ⟶ U.S) (hx : IsNormal X.S) (hd : InRange p X) (hproj : ProjectiveOver π) :
    ∃ (d : ℕ) (C : Fin d → Curve X), (∀ i, (C i).Vertical π) ∧
      (∀ D : Divisor X, RCartier D → (NumEq π D 0 ↔ ∀ i, degree (C i) D = 0)) ∧
      (∀ D : Divisor X, Cartier D → ∀ i, ∃ z : ℤ, degree (C i) D = (z : ℝ)) := by
  obtain ⟨W,Y,g,j,hw,hy,hpY,hj,hk,hExt⟩ := compactifiedResolution hp X hx hd
  have hn := normalRegular hy
  obtain ⟨ℓ,hℓ,hpr⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨r,R,hR⟩ := finitePicardModulo hp Y hy hpY ℓ hpr (by omega)
  let T := {C : Curve X // C.Vertical π}
  let A := {D : Divisor X // Cartier D}
  let v : A → T → ℝ := fun D C => degree C.val D.val
  have hbound (a : Fin r → A) (hi : LinearIndependent ℝ (v ∘ a)) : False := by
    choose G E hG hE hcoeff using fun i => hExt (a i).val (a i).property
    have hi' : LinearIndependent ℝ (fun i (C : Curve Y) => degree C (E i)) := by
      apply Fintype.linearIndependent_iff.mpr
      intro b hb
      apply Fintype.linearIndependent_iff.mp hi b
      ext C
      obtain ⟨L,f,hf,hs,he,_⟩ := liftCurve π g.f g.projective
        (Resolution.surjective g) C.val C.property
      obtain ⟨B,d,hd',hB⟩ := transferCurve hx (normalRegular hw) hn g j hk C.val L f hf hs he
      have eq (i : Fin r) : degree B (E i) = d * v (a i) C :=
        hB _ (G i) _ (a i).property (hG i) (hE i) (hcoeff i)
      have H := congrFun hb B
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,eq,
        mul_left_comm (b _) d, ← Finset.mul_sum] at H
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Function.comp_apply]
        using (mul_eq_zero.mp H).resolve_left hd'
    have hle := degreeRank hn hpY ℓ hpr R hR E hE hi'
    exact r.lt_two_pow_self.not_ge ((Nat.pow_le_pow_left hpr.two_le r).trans hle)
  obtain ⟨d,t,ht⟩ := detection v r hbound
  refine ⟨d,fun i => (t i).val,fun i => (t i).property,?_,
    fun D hD i => integralDegree hx _ D hD⟩
  intro D hD
  simp only [NumEq,sub_zero,and_iff_right hD]
  refine ⟨fun h i => h _ (t i).property,fun h C hc => ?_⟩
  have hv : (fun C : T => degree C.val D) ∈ Submodule.span ℝ (Set.range v) := by
    obtain ⟨n,c,L,hL,rfl⟩ := hD
    have he : (fun C : T => degree C.val (∑ i, c i • L i)) =
        ∑ i, c i • v ⟨L i,hL i⟩ := by
      ext B
      rw [Session1.degree_sum hx _ _ _ (fun i => Session1.realSmul (cartierReal (hL i)) _),
        Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Session1.degree_smul hx _ (cartierReal (hL i)) _
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self _))
  exact congrFun (ht _ hv h) ⟨C,hc⟩

/-! ### Cohomology on curves and surfaces -/

structure Cover (X : Variety k) (r : ℕ) where
  V : Fin r → X.S.affineOpens
  nonempty : ∀ i, Nonempty (V i).1
  covers : ∀ x : X.S, ∃ i, x ∈ (V i).1

variable {r : ℕ}

private theorem finiteCover (X : Variety k) : ∃ r, Nonempty (Cover X r) := by
  have := X.compact
  choose U hu hx _ using fun x : X.S =>
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X.S)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  refine ⟨s.card, ⟨fun j => ⟨U (e j), hu _⟩, fun j => ⟨⟨_, hx (e j)⟩⟩, fun x => ?_⟩⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
  exact ⟨j, by change x ∈ U (e j); rw [hj]; exact hxy⟩

/-- Dimension of the quotient of two spaces of cochains, expressed by
representatives which span and are independent modulo coboundaries. -/
def QuotientDimension {M : Type u} [AddCommGroup M] [Module k M]
    (Z B : Set M) (n : ℕ) : Prop :=
  ∃ w : Fin n → M, (∀ i, w i ∈ Z) ∧
    (∀ z ∈ Z, ∃ c : Fin n → k, z - ∑ i, c i • w i ∈ B) ∧
    ∀ c : Fin n → k, (∑ i, c i • w i) ∈ B → ∀ i, c i = 0

def CechOne (V : Cover X r) (D : Divisor X) (n : ℕ) : Prop :=
  QuotientDimension (k := k)
    {z : Fin r → Fin r → X.F |
      (∀ i j, IsSection D ((V.V i).1 ⊓ (V.V j).1) 1 (z i j)) ∧
      ∀ i j l, z i j + z j l = z i l}
    {z | ∃ b : Fin r → X.F, (∀ i, IsSection D (V.V i).1 1 (b i)) ∧
      ∀ i j, z i j = b j - b i} n

def CechTwo (V : Cover X r) (D : Divisor X) (n : ℕ) : Prop :=
  QuotientDimension (k := k)
    {z : Fin r → Fin r → Fin r → X.F |
      (∀ i j l, IsSection D ((V.V i).1 ⊓ (V.V j).1 ⊓ (V.V l).1) 1 (z i j l)) ∧
      ∀ i j l m, z j l m - z i l m + z i j m - z i j l = 0}
    {z | ∃ b : Fin r → Fin r → X.F,
      (∀ i j, IsSection D ((V.V i).1 ⊓ (V.V j).1) 1 (b i j)) ∧
      ∀ i j l, z i j l = b j l - b i l + b i j} n

def pointDegree (P : Prime X) : ℕ :=
  let s := X.S.fromSpecResidueField P.val ≫ X.toSpec
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appTop ≫
    (Scheme.ΓSpecIso (X.S.residueField P.val)).hom
  letI := e.hom.toAlgebra
  Module.finrank k (X.S.residueField P.val)

def curveDegree (D : Divisor X) : ℝ := D.sum (fun P a => a * pointDegree P)

def DualizingCurve (K : Divisor X) : Prop :=
  Cartier K ∧ ∀ D : Divisor X, Cartier D →
    ∀ (r : ℕ) (V : Cover X r), CechOne V D (hZero (K-D))

abbrev Cochain (X : Variety k) (r n : ℕ) := (Fin (n+1) → Fin r) → X.F

def OnIntersections (V : Cover X r) (D : Divisor X) {n : ℕ} (z : Cochain X r n) : Prop :=
  ∀ i : Fin (n+1) → Fin r, IsSection D (⨅ j, (V.V (i j)).1) 1 (z i)

def differential {n : ℕ} (z : Cochain X r n) : Cochain X r (n+1) :=
  fun i => ∑ j : Fin (n+2), (-1 : X.F)^j.val * z (i ∘ j.succAbove)

/-- Top cohomology in positive dimension s+1, computed by a finite affine cover. -/
def TopDimension (V : Cover X r) (D : Divisor X) (s n : ℕ) : Prop :=
  QuotientDimension (k := k)
    {z : Cochain X r (s+1) | OnIntersections V D z ∧ differential z = 0}
    {z | ∃ b : Cochain X r s, OnIntersections V D b ∧ differential b = z} n

/-- Numerical consequence of Serre duality defining the needed class of
canonical divisors on the normal source, even over an imperfect field. -/
def TopDuality (s : ℕ) (K : Divisor X) : Prop :=
  IntegralDiv K ∧ ∀ (D : Divisor X), Cartier D → ∀ (r : ℕ) (V : Cover X r),
    TopDimension V D s (hZero (K-D))

def Free (M : Divisor X) : Prop :=
  Cartier M ∧ ∀ x : X.S, ∃ f : X.F, IsSection M ⊤ 1 f ∧ GeneratesAt M 1 f x

private def pairs : Cochain X r 1 ≃ₗ[k] (Fin r → Fin r → X.F) where
  toFun z i j := z ![i,j]
  invFun z i := z (i 0) (i 1)
  left_inv z := funext fun _ => congrArg z (funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem twoOpens (V : Cover X r) (a : Fin 2 → Fin r) :
    (⨅ j, (V.V (a j)).1) = (V.V (a 0)).1 ⊓ (V.V (a 1)).1 := by
  exact le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
    (le_iInf (Fin.forall_fin_two.mpr ⟨inf_le_left, inf_le_right⟩))

private theorem differentialOne (z : Cochain X r 1) (a : Fin 3 → Fin r) :
    differential z a = pairs z (a 1) (a 2) - pairs z (a 0) (a 2) + pairs z (a 0) (a 1) := by
  have h (j : Fin 3) :
      z (a ∘ j.succAbove) = pairs z (a (j.succAbove 0)) (a (j.succAbove 1)) :=
    congrFun ((pairs (X := X) (r := r)).symm_apply_apply z).symm _
  unfold differential
  rw [Fin.sum_univ_three, h, h, h]
  simp [Fin.succAbove, sub_eq_add_neg]

private theorem differentialZero (z : Cochain X r 0) (a : Fin 2 → Fin r) :
    differential z a = z (fun _ => a 1) - z (fun _ => a 0) := by
  have h (j : Fin 2) : a ∘ j.succAbove = fun _ => a (j.succAbove 0) :=
    funext fun t => by rw [Subsingleton.elim t (0 : Fin 1)]; rfl
  unfold differential
  rw [Fin.sum_univ_two, h, h]
  simp [Fin.succAbove, sub_eq_add_neg]

private theorem topOne (V : Cover X r) (D : Divisor X) (m : ℕ) (ht : TopDimension V D 0 m) :
    CechOne V D m := by
  let e := pairs (X := X) (r := r)
  obtain ⟨w, hw, hs, hi⟩ := ht
  refine ⟨fun i => e (w i), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j l
    have h := (hw i).1 ![j,l]
    rw [twoOpens] at h
    exact h
  · intro j l t
    have h := congrFun (hw i).2 ![j,l,t]
    rw [differentialOne, Pi.zero_apply] at h
    change e (w i) l t - e (w i) j t + e (w i) j l = 0 at h
    exact sub_eq_zero.mp (by rw [← h]; abel)
  · intro z hz
    have h1 : OnIntersections V D (e.symm z) := by
      intro a
      rw [twoOpens]
      exact hz.1 _ _
    have h2 : differential (e.symm z) = 0 := by
      funext a
      rw [differentialOne, Pi.zero_apply]
      change z (a 1) (a 2) - z (a 0) (a 2) + z (a 0) (a 1) = 0
      rw [← hz.2 (a 0) (a 1) (a 2)]
      abel
    obtain ⟨c, b, hb, he⟩ := hs _ ⟨h1,h2⟩
    refine ⟨c, fun i => b (fun _ => i), fun i => ?_, fun i j => ?_⟩
    · simpa using hb (fun _ => i)
    · have h := congrArg e he
      rw [map_sub, e.apply_symm_apply, map_sum] at h
      simp only [map_smul] at h
      rw [← h]
      exact differentialZero b ![i,j]
  · rintro c ⟨b, hb, he⟩
    refine hi c ⟨fun a => b (a 0), fun a => ?_, ?_⟩
    · have heq : (⨅ j, (V.V (a j)).1) = (V.V (a 0)).1 :=
        le_antisymm (iInf_le _ 0) (le_iInf fun j => by
          have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
          rw [hj])
      rw [heq]
      exact hb _
    · apply e.injective
      rw [map_sum]
      simp only [map_smul]
      funext i j
      rw [he]
      exact differentialZero (X := X) (fun a => b (a 0)) ![i,j]

private def triples : Cochain X r 2 ≃ₗ[k] (Fin r → Fin r → Fin r → X.F) where
  toFun z i j l := z ![i,j,l]
  invFun z i := z (i 0) (i 1) (i 2)
  left_inv z := funext fun _ =>
    congrArg z (funext (Fin.forall_fin_succ.mpr ⟨rfl,Fin.forall_fin_two.mpr ⟨rfl,rfl⟩⟩))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem threeOpens (V : Cover X r) (a : Fin 3 → Fin r) :
    (⨅ j, (V.V (a j)).1) = (V.V (a 0)).1 ⊓ (V.V (a 1)).1 ⊓ (V.V (a 2)).1 := by
  exact le_antisymm (le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2))
    (le_iInf (Fin.forall_fin_succ.mpr ⟨inf_le_left.trans inf_le_left,
      Fin.forall_fin_two.mpr ⟨inf_le_left.trans inf_le_right,inf_le_right⟩⟩))

private theorem differentialTwo (z : Cochain X r 2) (a : Fin 4 → Fin r) :
    differential z a =
      triples z (a 1) (a 2) (a 3) - triples z (a 0) (a 2) (a 3) +
      triples z (a 0) (a 1) (a 3) - triples z (a 0) (a 1) (a 2) := by
  have h (j : Fin 4) :
      z (a ∘ j.succAbove) =
        triples z (a (j.succAbove 0)) (a (j.succAbove 1)) (a (j.succAbove 2)) :=
    congrFun ((triples (X := X) (r := r)).symm_apply_apply z).symm _
  unfold differential
  rw [Fin.sum_univ_four,h,h,h,h]
  simp [Fin.succAbove,sub_eq_add_neg,pow_succ]

private theorem topTwo (V : Cover X r) (D : Divisor X) (m : ℕ) (ht : TopDimension V D 1 m) :
    CechTwo V D m := by
  let e := triples (X := X) (r := r)
  obtain ⟨w, hw, hs, hi⟩ := ht
  refine ⟨fun i => e (w i), fun i => ⟨?_,?_⟩, ?_,?_⟩
  · intro j l t
    have h := (hw i).1 ![j,l,t]
    rw [threeOpens] at h
    exact h
  · intro j l t u
    have h := congrFun (hw i).2 ![j,l,t,u]
    rw [differentialTwo,Pi.zero_apply] at h
    exact h
  · intro z hz
    have h1 : OnIntersections V D (e.symm z) := by
      intro a
      rw [threeOpens]
      exact hz.1 _ _ _
    have h2 : differential (e.symm z) = 0 := by
      funext a
      rw [differentialTwo,Pi.zero_apply]
      exact hz.2 _ _ _ _
    obtain ⟨c,b,hb,he⟩ := hs _ ⟨h1,h2⟩
    refine ⟨c,pairs b,fun i j => ?_,fun i j l => ?_⟩
    · have h := hb ![i,j]
      rw [twoOpens] at h
      exact h
    · have h := congrArg e he
      rw [map_sub,e.apply_symm_apply,map_sum] at h
      simp only [map_smul] at h
      rw [← h]
      exact differentialOne b ![i,j,l]
  · rintro c ⟨b,hb,he⟩
    refine hi c ⟨pairs.symm b,fun a => ?_,?_⟩
    · rw [twoOpens]
      exact hb _ _
    · apply e.injective
      rw [map_sum]
      simp only [map_smul]
      funext i j l
      rw [he]
      exact differentialOne (X := X) (pairs.symm b) ![i,j,l]

-- @proof found:cohomology | 1591 | hard
/-- The first two Čech cohomology spaces of a Cartier sheaf on a normal
projective variety are finite-dimensional and independent of the finite
affine cover. -/
theorem finiteCohomology (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (D : Divisor X) (hc : Cartier D) :
    ∃ i j : ℕ, ∀ (r : ℕ) (V : Cover X r), CechOne V D i ∧ CechTwo V D j := by
  refine ⟨Rational.dimension hx D 1,Rational.dimension hx D 2,fun r V => ?_⟩
  let W : Rational.Atlas X r :=
    ⟨fun i => (V.V i).1,fun i => (V.V i).2,V.nonempty,V.covers⟩
  exact ⟨topOne V D _ (Rational.finite hx D W hp hc 0),
    topTwo V D _ (Rational.finite hx D W hp hc 1)⟩

-- @proof found:lowestDuality | 6096 | research
/-- The lowest cohomology of the dualizing complex of a normal projective
variety is represented by an integral Weil divisor and gives duality with
top cohomology of each Cartier twist, without a Cohen–Macaulay hypothesis. -/
theorem lowestDuality (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (s : ℕ) (hd : topologicalKrullDim X.S = (s+1 : ℕ)) :
    ∃ K : Divisor X, TopDuality s K := by
  obtain ⟨K,hi,hK⟩ := Projection.canonical_exists hx hp s hd
  refine ⟨K,hi,fun D hc r V => ?_⟩
  let W : Rational.Atlas X r :=
    ⟨fun i => (V.V i).1,fun i => (V.V i).2,V.nonempty,V.covers⟩
  rw [hK D hc]
  exact Rational.finite hx D W hp hc s

private theorem primeClosed (hd : topologicalKrullDim X.S = 1) (P : Prime X) :
    IsClosed ({P.val} : Set X.S) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hx)
  by_contra hne
  have hlt : x < P.val := ⟨hle, fun h => hne
    ((Scheme.le_iff_specializes.mp h).antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩
  have hx' : (Order.coheight x : WithBot ℕ∞) ≤ 1 := by
    rw [← hd, topologicalKrullDim,
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
    exact Order.coheight_le_krullDim x
  have h : Order.coheight x ≤ 1 := by exact_mod_cast hx'
  have h' := (Order.coheight_add_one_le hlt).trans h
  rw [P.property] at h'
  norm_num at h'

/-- On a normal curve, prescribe the order at the chosen point and remove the
finitely many other points where the resulting rational function has wrong order. -/
private theorem curveCartier (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = 1)
    {D : Divisor X} (h : IntegralDiv D) : Cartier D := by
  intro x
  have ex : ∃ f : X.F, f ≠ 0 ∧ ∀ P : Prime X, P.val = x → D P = (ord P f : ℝ) := by
    by_cases hp : Order.coheight x = 1
    · let P : Prime X := ⟨x, hp⟩
      have := primeStalkDVR hx P
      obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
      obtain ⟨n, hn⟩ := h P
      refine ⟨(algebraMap (X.S.presheaf.stalk P.val) X.S.functionField a)^n,
        zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ha.ne_zero), fun Q hQ => ?_⟩
      rw [show Q = P from Subtype.ext hQ, hn, ord, Scheme.ord_zpow_algebraMap_irreducible ha]
    · exact ⟨1, one_ne_zero, fun Q hQ => (hp (hQ ▸ Q.property)).elim⟩
  obtain ⟨f, hf, hfx⟩ := ex
  obtain ⟨G, hg, _⟩ := principalExists f hf
  let T := (D-G).support
  have ht : IsClosed (⋃ P ∈ T, ({P.val} : Set X.S)) :=
    isClosed_biUnion_finset fun P _ => primeClosed hd P
  refine ⟨⟨_, ht.isOpen_compl⟩, f, ?_, hf, fun P hP => ?_⟩
  · intro hm
    obtain ⟨P, hP, he⟩ := Set.mem_iUnion₂.mp hm
    exact Finsupp.mem_support_iff.mp hP (by
      rw [Finsupp.sub_apply, hfx P (Eq.symm he), hg.2, sub_self])
  · have hn : P ∉ T := fun hT => hP (Set.mem_iUnion₂.mpr ⟨P, hT, rfl⟩)
    have he := Finsupp.notMem_support_iff.mp hn
    rw [Finsupp.sub_apply, sub_eq_zero, hg.2] at he
    exact he

-- @proof found:curveDuality | 10494 | research
/-- A normal projective curve over an arbitrary field has a dualizing
divisor realizing the first cohomology dimensions by complementary sections.
This includes regular curves over imperfect generic fields. -/
theorem curveDuality (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) : ∃ K : Divisor X, DualizingCurve K := by
  obtain ⟨K, hK, h⟩ := lowestDuality hx hp 0 (by simpa using hd)
  exact ⟨K, curveCartier hx hd hK, fun D hc r V => topOne V D _ (h _ hc r V)⟩

private def sections (hx : IsNormal X.S) (D : Divisor X) (U : X.S.Opens) :
    Submodule k X.F where
  carrier := {x | IsSection D U 1 x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx' hy'
    rcases hx' with h|h
    · simpa [h] using hy'
    rcases hy' with g|g
    · rw [g, add_zero]
      exact Or.inr h
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    refine Or.inr fun P hP => ?_
    have := primeStalkDVR hx P
    have hmin := Scheme.ord_add (x := P.val) hxy
    have h1 := h P hP
    have h2 := g P hP
    unfold ord at *
    omega
  smul_mem' := by
    intro c x h
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    rcases h with rfl | h
    · exact Or.inl (smul_zero _)
    by_cases hx' : x = 0
    · exact Or.inl (by simp [hx'])
    refine Or.inr fun P hP => ?_
    let r := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
    have hu : IsUnit (r c) := (isUnit_iff_ne_zero.mpr hc).map r.hom
    have he : Scheme.ord (algebraMap k X.F c) P.val = 0 :=
      Scheme.ord_of_isUnit hu (TopologicalSpace.Opens.mem_top _)
    rw [Algebra.smul_def, ord, Scheme.ord_mul ((map_ne_zero (algebraMap k X.F)).mpr hc) hx',
      he, zero_add]
    exact h P hP

private theorem finrankSections (hx : IsNormal X.S) (D : Divisor X) :
    hZero D = Module.finrank k (sections hx D ⊤) := by
  unfold hZero
  change Module.finrank k (Submodule.span k (sections hx D ⊤ : Set X.F)) = _
  rw [Submodule.span_eq]

/-- The exact sequence of a single point in cochain representatives. Here
`p` is evaluation at the point, `i` restriction of global sections, and
`d` takes the coboundary of a local lift supported at the chosen chart. -/
private theorem exactEuler {M N R V : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup R] [Module k R] [Module.Finite k R] [AddCommGroup V] [Module k V]
    (i : V →ₗ[k] M) (p : M →ₗ[k] R) (d : M →ₗ[k] N)
    (Z B : Submodule k N) (B' : Set N) (hp : Function.Surjective p)
    (hd : ∀ x, d x ∈ Z) (hker : ∀ x, d x ∈ B ↔ ∃ v, p x = p (i v))
    (hb : ∀ z, z ∈ B' ↔ ∃ x, z - d x ∈ B) {n m : ℕ}
    (hsmall : QuotientDimension (k := k) (M := N) Z B m)
    (hbig : QuotientDimension (k := k) (M := N) Z B' n) :
    (Module.Finite k V ↔ Module.Finite k (LinearMap.ker (p.comp i))) ∧
    (Module.Finite k V → Module.finrank k V + m =
      Module.finrank k (LinearMap.ker (p.comp i)) + Module.finrank k R + n) := by
  let f := p.comp i
  have hfinite : Module.Finite k V ↔ Module.Finite k (LinearMap.ker f) := by
    constructor
    · intro h
      infer_instance
    intro h
    obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
    have hright : Function.RightInverse s f.rangeRestrict := LinearMap.ext_iff.mp hs
    apply Module.Finite.of_surjective (s.coprod (LinearMap.ker f).subtype)
    intro x
    have hxx : x - s (f.rangeRestrict x) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact (congrArg Subtype.val (hright (f.rangeRestrict x))).symm
    refine ⟨(f.rangeRestrict x, ⟨_, hxx⟩),?_⟩
    change s (f.rangeRestrict x) + (x - s (f.rangeRestrict x)) = x
    rw [add_comm, sub_add_cancel]
  refine ⟨hfinite, fun hV => ?_⟩
  obtain ⟨a,ha,has,hai⟩ := hsmall
  obtain ⟨b,hb',hbs,hbi⟩ := hbig
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hps : Function.RightInverse s p := LinearMap.ext_iff.mp hs
  let q := B.mkQ
  have qzero (x : N) : q x = 0 ↔ x ∈ B := by
    rw [← LinearMap.mem_ker,show LinearMap.ker q = B from B.ker_mkQ]
  let G := q.comp ((d.comp s).coprod (Fintype.linearCombination k b))
  have Gval (r : R) (c : Fin n → k) : G (r,c) = q (d (s r) + ∑ i, c i • b i) := rfl
  have hkg : LinearMap.ker G =
      (LinearMap.range f).map (LinearMap.inl k R (Fin n → k)) := by
    ext ⟨r,c⟩
    rw [LinearMap.mem_ker,Gval,qzero]
    constructor
    · intro h
      have hc : c = 0 := funext (hbi c ((hb _).mpr ⟨-s r, by
        rw [map_neg,sub_neg_eq_add,add_comm]
        exact h⟩))
      subst c
      simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero] at h
      obtain ⟨v,hv⟩ := (hker _).mp h
      rw [hps] at hv
      exact ⟨r,⟨v,hv.symm⟩,rfl⟩
    · rintro ⟨z,⟨v,rfl⟩,h⟩
      change (f v,0) = (r,c) at h
      rcases Prod.mk.inj h with ⟨rfl,rfl⟩
      simpa only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero]
        using (hker _).mpr ⟨v,hps (f v)⟩
  have hlin : LinearIndependent k (q ∘ a) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    apply hai c
    apply (qzero _).mp
    simpa only [map_sum,map_smul,Function.comp_apply] using h
  have hrg : LinearMap.range G = Submodule.span k (Set.range (q ∘ a)) := by
    apply le_antisymm
    · rintro _ ⟨⟨r,c⟩,rfl⟩
      have hz := Z.add_mem (hd (s r)) (Z.sum_mem (t := Finset.univ)
        (fun j _ => Z.smul_mem (c j) (hb' j)))
      obtain ⟨u,hu⟩ := has _ hz
      have hq := (qzero _).mpr hu
      rw [map_sub, sub_eq_zero, map_sum] at hq
      rw [Gval,hq]
      exact Submodule.sum_mem _ fun j _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      obtain ⟨u,hu⟩ := hbs _ (ha j)
      obtain ⟨x,hx⟩ := (hb _).mp hu
      have hh : d (x - s (p x)) ∈ B := (hker _).mpr ⟨0,by rw [map_sub,hps,sub_self,map_zero,map_zero]⟩
      have hh' := B.add_mem hx hh
      have hm : a j - (d (s (p x)) + ∑ l, u l • b l) ∈ B := by
        convert hh' using 1
        rw [map_sub]
        abel
      rw [← qzero,map_sub,sub_eq_zero] at hm
      exact ⟨(p x,u),hm.symm⟩
  have h1 := G.finrank_range_add_finrank_ker
  rw [hrg,finrank_span_eq_card hlin,Fintype.card_fin,hkg,
    ← (Submodule.equivMapOfInjective (LinearMap.inl k R (Fin n → k))
      LinearMap.inl_injective (LinearMap.range f)).finrank_eq,
    Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at h1
  have h2 := f.finrank_range_add_finrank_ker
  change Module.finrank k V + m = Module.finrank k (LinearMap.ker f) + Module.finrank k R + n
  omega

private theorem pointedCover (hd : topologicalKrullDim X.S = 1) (P : Prime X)
    {U : X.S.Opens} (hu : P.val ∈ U) :
    ∃ (r : ℕ) (V : Cover X r) (p : Fin r),
      (V.V p).1 ≤ U ∧ ∀ i, P.val ∈ (V.V i).1 ↔ i = p := by
  have := X.compact
  let W : X.S.Opens := ⟨({P.val} : Set X.S)ᶜ,(primeClosed hd P).isOpen_compl⟩
  let O (x : X.S) := if x = P.val then U else W
  have hx (x : X.S) : x ∈ O x := by
    by_cases h : x = P.val
    · simpa [O,h] using hu
    · simp only [O,ite_eq_right h]
      exact h
  choose A ha hxa hsub using fun x => exists_isAffineOpen_mem_and_subset (hx x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (A x : Set X.S)) (fun x => (A x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hxa x⟩)
  let e := (Finset.equivFin s).symm
  have hcov (x : X.S) : ∃ i : Fin s.card, x ∈ A (e i) := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    exact ⟨i,by rw [hi]; exact hxy⟩
  have hpoint (i : Fin s.card) (h : P.val ∈ A (e i)) : (e i).val = P.val := by
    by_contra hn
    have hh := hsub _ h
    simp only [O,ite_eq_right hn] at hh
    exact hh rfl
  obtain ⟨p,hp⟩ := hcov P.val
  refine ⟨s.card,⟨fun i => ⟨A (e i),ha _⟩,fun i => ⟨⟨_,hxa _⟩⟩,hcov⟩,p,?_,fun i =>
    ⟨fun h => e.injective (Subtype.ext ((hpoint i h).trans (hpoint p hp).symm)),
      fun h => h.symm ▸ hp⟩⟩
  intro x h
  have h' : x ∈ O (e p) := hsub (e p) h
  simpa only [O,ite_eq_left (hpoint p hp)] using h'

private theorem pointEvaluation (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (P : Prime X) {D : Divisor X} (hc : Cartier D) :
    ∃ U : X.S.Opens, P.val ∈ U ∧ ∀ V : X.S.Opens, P.val ∈ V → V ≤ U →
      ∃ e : sections hx D V →ₗ[k] (Fin (pointDegree P) → k), Function.Surjective e ∧
        ∀ t, e t = 0 ↔ IsSection (D-P.divisor) V 1 t.val := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := primeStalkDVR hx P
  let R := X.S.presheaf.stalk P.val
  let E := IsLocalRing.ResidueField R
  let g := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
  let : Algebra k R := (g ≫ X.S.presheaf.germ ⊤ P.val trivial).hom.toAlgebra
  have : Module.Finite k E := Session1.residueFinite X P.val (primeClosed hd P)
  have hdeg : Module.finrank k E = pointDegree P := by
    rw [← show X.toSpec.residueDegree P.val = pointDegree P from specDegree P]
    exact (X.toSpec.residueDegree_eq_finrank P.val).symm
  let b := Module.finBasisOfFinrankEq k E hdeg
  let res := (IsScalarTower.toAlgHom k R E).toLinearMap
  obtain ⟨W,f,hw,hf,he⟩ := hc P.val
  have hlift (j : Fin (pointDegree P)) : ∃ (U : X.S.Opens) (a : R), P.val ∈ U ∧
      res a = b j ∧ ∀ Q : Prime X, Q.val ∈ U → 0 ≤ ord Q (algebraMap R X.F a) := by
    obtain ⟨a,ha⟩ := IsLocalRing.residue_surjective (R := R) (b j)
    obtain ⟨V,hv,z,hz⟩ := X.S.presheaf.exists_germ_eq a
    refine ⟨V,a,hv,ha,fun Q hQ => ?_⟩
    have : Nonempty V := ⟨⟨_,hv⟩⟩
    have := primeStalkDVR hx Q
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
    refine ⟨X.S.presheaf.germ V _ hQ z,?_⟩
    rw [← hz, X.S.algebraMap_germ_eq_germToFunctionField hQ,
      X.S.algebraMap_germ_eq_germToFunctionField hv]
  choose U a hu ha hpos using hlift
  let A : X.S.Opens := ⟨⋂ j, (U j : Set X.S), isOpen_iInter_of_finite fun j => (U j).isOpen⟩
  refine ⟨W ⊓ A, ⟨hw,Set.mem_iInter.mpr hu⟩, fun V hv hV => ?_⟩
  let S := sections hx D V
  have hex (t : S) : ∃ u : R, algebraMap R X.F u = t.val * f := by
    by_cases ht : t.val = 0
    · exact ⟨0, by rw [map_zero,ht,zero_mul]⟩
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
    have h := (unroundedSectionTest D V 1 t.val ht).mp t.property P hv
    rw [he P hw,Nat.cast_one,one_mul] at h
    rw [Scheme.ord_mul ht hf]
    exact_mod_cast h
  choose u hu' using hex
  have hinj := FaithfulSMul.algebraMap_injective R X.F
  let l : S →ₗ[k] R :=
    { toFun := u
      map_add' := fun t v => hinj (by rw [hu',map_add,hu',hu',Submodule.coe_add,add_mul])
      map_smul' := fun c t => hinj (by
        change algebraMap R X.F (u (c • t)) = algebraMap R X.F (c • u t)
        have hsc : algebraMap R X.F (algebraMap k R c) = algebraMap k X.F c :=
          X.S.algebraMap_germ_eq_germToFunctionField (show P.val ∈ (⊤ : X.S.Opens) from trivial)
            (g c)
        rw [hu',Algebra.smul_def,map_mul,hsc,hu',Submodule.coe_smul_of_tower,
          Algebra.smul_def,mul_assoc]) }
  have hs : Function.Surjective (res.comp l) := by
    apply LinearMap.range_eq_top.mp
    rw [← top_le_iff,← b.span_eq,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    let t := algebraMap R X.F (a j) / f
    have ht : IsSection D V 1 t := by
      by_cases h : t = 0
      · exact Or.inl h
      refine (unroundedSectionTest D V 1 t h).mpr fun Q hQ => ?_
      have ha0 : algebraMap R X.F (a j) ≠ 0 := fun e => h (by unfold t; rw [e,zero_div])
      rw [he Q (hV hQ).1,Nat.cast_one,one_mul,ord,Scheme.ord_div _ ha0 hf,Int.cast_sub,ord,sub_add_cancel]
      exact_mod_cast hpos j Q (Set.mem_iInter.mp (hV hQ).2 j)
    let z : S := ⟨t,ht⟩
    have hz : l z = a j := hinj ((hu' z).trans (div_mul_cancel₀ _ hf))
    exact ⟨z,by rw [LinearMap.comp_apply,hz,ha]⟩
  refine ⟨b.equivFun.toLinearMap.comp (res.comp l),b.equivFun.surjective.comp hs,fun t => ?_⟩
  change b.equivFun (res (l t)) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  by_cases ht : t.val = 0
  · have ht' : t = 0 := Subtype.ext ht
    exact iff_of_true (by rw [ht',map_zero,map_zero]) (Or.inl ht)
  have ht' : l t ≠ 0 := fun hz => mul_ne_zero ht hf ((hu' t).symm.trans (by
    change algebraMap R X.F (l t) = 0
    rw [hz,map_zero]))
  change IsLocalRing.residue R (l t) = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff,Scheme.mem_maximalIdeal_iff_one_le_ord ht',
    show algebraMap R X.F (l t) = _ from hu' t,Scheme.ord_mul ht hf,
    unroundedSectionTest _ _ 1 _ ht]
  constructor
  · intro h Q hQ
    by_cases h' : Q = P
    · subst Q
      simp only [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same,Nat.cast_one,one_mul,he P hw,ord]
      have hreal : (1 : ℝ) ≤ (X.S.ord t.val P.val : ℝ) + X.S.ord f P.val := by exact_mod_cast h
      linarith
    · simpa [Prime.divisor, Finsupp.single_apply, Ne.symm h'] using
        (unroundedSectionTest _ _ 1 _ ht).mp t.property Q hQ
  · intro h
    have hP := h P hv
    simp only [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same,Nat.cast_one,one_mul,he P hw,ord] at hP
    exact_mod_cast (show (1 : ℝ) ≤ (X.S.ord t.val P.val : ℝ) + X.S.ord f P.val by linarith)

private def cocycles (hx : IsNormal X.S) (V : Cover X r) (D : Divisor X) :
    Submodule k (Fin r → Fin r → X.F) where
  carrier := {z | (∀ i j, z i j ∈ sections hx D ((V.V i).1 ⊓ (V.V j).1)) ∧
      ∀ i j l, z i j + z j l = z i l}
  zero_mem' := ⟨fun _ _ => zero_mem _,by simp⟩
  add_mem' := by
    rintro z w ⟨hz,he⟩ ⟨hw,hf⟩
    refine ⟨fun i j => Submodule.add_mem _ (hz i j) (hw i j),fun i j l => ?_⟩
    simp only [Pi.add_apply,add_add_add_comm (z i j),he,hf]
  smul_mem' := by
    rintro c z ⟨hz,he⟩
    refine ⟨fun i j => Submodule.smul_mem _ c (hz i j),fun i j l => ?_⟩
    simp only [Pi.smul_apply,← smul_add,he]

private def boundaries (hx : IsNormal X.S) (V : Cover X r) (D : Divisor X) :
    Submodule k (Fin r → Fin r → X.F) where
  carrier := {z | ∃ b : Fin r → X.F, (∀ i, b i ∈ sections hx D (V.V i).1) ∧
      ∀ i j, z i j = b j - b i}
  zero_mem' := ⟨0,fun _ => zero_mem _,by simp⟩
  add_mem' := by
    rintro z w ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    refine ⟨a+b,fun i => Submodule.add_mem _ (ha i) (hb i),fun i j => ?_⟩
    simp only [Pi.add_apply,he,hf]
    abel
  smul_mem' := by
    rintro c z ⟨a,ha,he⟩
    refine ⟨c • a,fun i => Submodule.smul_mem _ c (ha i),fun i j => ?_⟩
    simp only [Pi.smul_apply,he,smul_sub]

private theorem sectionMono {D : Divisor X} {U V : X.S.Opens} (h : V ≤ U)
    {t : X.F} (ht : IsSection D U 1 t) : IsSection D V 1 t := by
  rcases ht with rfl|ht
  · exact Or.inl rfl
  exact Or.inr fun P hp => ht P (h hp)

private theorem pointMono {D : Divisor X} {U : X.S.Opens} {P : Prime X}
    {t : X.F} (ht : IsSection (D-P.divisor) U 1 t) : IsSection D U 1 t := by
  by_cases h : t = 0
  · exact Or.inl h
  refine (unroundedSectionTest _ _ _ _ h).mpr fun Q hQ => ?_
  have h' := (unroundedSectionTest _ _ _ _ h).mp ht Q hQ
  have hq : 0 ≤ P.divisor Q := by
    by_cases he : P = Q <;> simp [Prime.divisor,he]
  simp only [Nat.cast_one,one_mul,Finsupp.sub_apply] at *
  linarith

private theorem pointOff {D : Divisor X} {U : X.S.Opens} {P : Prime X}
    {t : X.F} (hp : P.val ∉ U) (ht : IsSection D U 1 t) :
    IsSection (D-P.divisor) U 1 t := by
  rcases ht with rfl|ht
  · exact Or.inl rfl
  refine Or.inr fun Q hQ => ?_
  have hn : P ≠ Q := fun h => hp (h.symm ▸ hQ)
  simpa [Prime.divisor,Finsupp.single_apply,hn] using ht Q hQ

private theorem eulerStep (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (P : Prime X) {D K : Divisor X} (hc : Cartier D)
    (hk : DualizingCurve K) :
    let E := D - P.divisor
    (Module.Finite k (sections hx D ⊤) ↔ Module.Finite k (sections hx E ⊤)) ∧
    (Module.Finite k (sections hx D ⊤) → hZero D + hZero (K-E) =
      hZero E + pointDegree P + hZero (K-D)) := by
  let E := D - P.divisor
  have hp' : Cartier P.divisor := curveCartier hx hd (by
    intro Q
    exact ⟨if P = Q then 1 else 0,by simp [Prime.divisor,Finsupp.single_apply]⟩)
  have hE : Cartier E := by
    rw [show E = D + -P.divisor from sub_eq_add_neg _ _]
    exact cartierAdd hc (cartierNeg hp')
  obtain ⟨U,hU,hEval⟩ := pointEvaluation hx hp hd P hc
  obtain ⟨r,V,p,hpV,hpoint⟩ := pointedCover hd P hU
  let W (i : Fin r) := (V.V i).1
  have hP : P.val ∈ W p := (hpoint p).mpr rfl
  obtain ⟨q,hq,hker⟩ := hEval (W p) hP hpV
  let M := sections hx D (W p)
  let S := sections hx D ⊤
  let i : S →ₗ[k] M := Submodule.inclusion (fun _ h => sectionMono le_top h)
  let u (x : M) (j : Fin r) : X.F := if j = p then x.val else 0
  have hu (x : M) (j : Fin r) : u x j ∈ sections hx D (W j) := by
    by_cases h : j = p
    · subst j
      simp [u]
    · simp [u,h]
  let δ : M →ₗ[k] (Fin r → Fin r → X.F) :=
    { toFun := fun x j l => u x l - u x j
      map_add' := by
        intro x y
        funext j l
        by_cases hj : j = p <;> by_cases hl : l = p <;>
          simp [u,hj,hl]
        abel
      map_smul' := by
        intro c x
        funext j l
        by_cases hj : j = p <;> by_cases hl : l = p <;>
          simp [u,hj,hl] }
  have hδ (x : M) (j l : Fin r) : δ x j l = u x l - u x j := rfl
  have hZ : cocycles hx V E = cocycles hx V D := by
    apply le_antisymm
    · exact fun z h => ⟨fun j l => pointMono (h.1 j l),h.2⟩
    intro z h
    refine ⟨fun j l => ?_,h.2⟩
    by_cases he : j = l
    · subst l
      have he := h.2 j j j
      have hz : z j j = 0 := add_left_cancel (he.trans (add_zero _).symm)
      rw [hz]
      exact zero_mem _
    exact pointOff (fun h => he (((hpoint j).mp h.1).trans ((hpoint l).mp h.2).symm)) (h.1 j l)
  have hdδ (x : M) : δ x ∈ cocycles hx V D := by
    refine ⟨fun j l => ?_,fun j l m => ?_⟩
    · exact Submodule.sub_mem _ (sectionMono inf_le_right (hu x l)) (sectionMono inf_le_left (hu x j))
    · simp only [hδ]
      abel
  have hB (z : Fin r → Fin r → X.F) :
      z ∈ boundaries hx V D ↔ ∃ x, z - δ x ∈ boundaries hx V E := by
    constructor
    · rintro ⟨b,hb,he⟩
      let x : M := ⟨b p,hb p⟩
      refine ⟨x, b - u x,fun j => ?_,fun j l => ?_⟩
      · by_cases h : j = p
        · subst j
          simp [u,x]
        · exact pointOff (mt (hpoint j).mp h) (Submodule.sub_mem _ (hb j) (hu x j))
      · simp only [Pi.sub_apply,hδ,he]
        abel
    · rintro ⟨x,b,hb,he⟩
      refine ⟨b + u x,fun j => Submodule.add_mem _ (pointMono (hb j)) (hu x j),fun j l => ?_⟩
      have h := he j l
      simp only [Pi.sub_apply,hδ] at h
      simp only [Pi.add_apply,sub_eq_iff_eq_add.mp h]
      abel
  have hK (x : M) : δ x ∈ boundaries hx V E ↔ ∃ v, q x = q (i v) := by
    constructor
    · rintro ⟨b,hb,he⟩
      have hrep (j : Fin r) : x.val - b p = u x j - b j := by
        have h := he p j
        rw [hδ,show u x p = x.val from ite_eq_left rfl] at h
        exact (sub_eq_sub_iff_sub_eq_sub.mp h).symm
      have hv : x.val - b p ∈ S := by
        by_cases hz : x.val - b p = 0
        · exact Or.inl hz
        refine Or.inr fun Q _ => ?_
        obtain ⟨j,hj⟩ := V.covers Q.val
        have hs : IsSection D (W j) 1 (x.val - b p) := by
          rw [hrep j]
          exact Submodule.sub_mem (sections hx D _) (hu x j) (pointMono (hb j))
        exact hs.resolve_left hz Q hj
      let v : S := ⟨_,hv⟩
      refine ⟨v,sub_eq_zero.mp ?_⟩
      rw [← map_sub,hker]
      change IsSection E (W p) 1 (x.val - (x.val - b p))
      rw [sub_sub_cancel]
      exact hb p
    · rintro ⟨v,hv⟩
      refine ⟨fun j => u x j - v.val,fun j => ?_,fun j l => ?_⟩
      · by_cases h : j = p
        · subst j
          change u x p - v.val ∈ sections hx E (W p)
          rw [show u x p = x.val from ite_eq_left rfl]
          exact (hker (x-i v)).mp (by rw [map_sub,hv,sub_self])
        exact pointOff (mt (hpoint j).mp h) (Submodule.sub_mem (sections hx D (W j))
          (hu x j) (sectionMono le_top v.property))
      · change δ x j l = (u x l - v.val) - (u x j - v.val)
        rw [hδ,sub_sub_sub_cancel_right]
  have he : QuotientDimension (k := k) (M := Fin r → Fin r → X.F) (cocycles hx V D) (boundaries hx V E) (hZero (K-E)) := by
    rw [← hZ]
    exact hk.2 E hE r V
  obtain ⟨hfin,hnum⟩ := exactEuler i q δ (cocycles hx V D) (boundaries hx V E)
    (boundaries hx V D) hq hdδ hK hB he (hk.2 D hc r V)
  have hmem (v : S) : v ∈ LinearMap.ker (q.comp i) ↔ v.val ∈ sections hx E ⊤ := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hker]
    constructor
    · intro h
      by_cases hv : v.val = 0
      · exact Or.inl hv
      refine Or.inr fun Q _ => ?_
      by_cases he : Q = P
      · subst Q
        exact h.resolve_left hv _ hP
      have he' : P ≠ Q := Ne.symm he
      simpa [E,Prime.divisor,Finsupp.single_apply,he'] using v.property.resolve_left hv Q trivial
    · exact sectionMono le_top
  let e : LinearMap.ker (q.comp i) ≃ₗ[k] sections hx E ⊤ :=
    { toFun := fun v => ⟨_,(hmem v.val).mp v.property⟩
      invFun := fun v => ⟨⟨_,pointMono v.property⟩,(hmem _).mpr v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨hfin.trans ⟨fun h => Module.Finite.of_surjective e.toLinearMap e.surjective,
    fun h => Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective⟩,fun h => ?_⟩
  have hn := hnum h
  rw [e.finrank_eq,Module.finrank_pi,Fintype.card_fin] at hn
  rwa [finrankSections hx D,finrankSections hx E]

private theorem rr_general (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1)
    (K D : Divisor X) (hk : DualizingCurve K) (hD : Cartier D) :
    (hZero D : ℝ) - hZero (K-D) = curveDegree D + hZero (0 : Divisor X) - hZero K := by
  let Good (G : Divisor X) := Cartier G ∧ Module.Finite k (sections hx G ⊤) ∧
    (hZero G : ℝ) - hZero (K-G) = curveDegree G + hZero (0 : Divisor X) - hZero K
  have base : Good 0 := by
    refine ⟨cartierZero,Module.finite_of_finrank_pos ?_,?_⟩
    · have := isProper_of_isProjectiveMorphism X.toSpec hp
      rw [← finrankSections hx]
      exact Rational.hZero_zero_pos hx
    · simp [curveDegree]
  have prime (P : Prime X) : Cartier P.divisor := curveCartier hx hd (by
    intro Q
    exact ⟨if P = Q then 1 else 0,by simp [Prime.divisor,Finsupp.single_apply]⟩)
  have step (G : Divisor X) (hg : Cartier G) (P : Prime X) : Good G ↔ Good (G-P.divisor) := by
    obtain ⟨hfin,he⟩ := eulerStep hx hp hd P hg hk
    have hc' : Cartier (G-P.divisor) := by
      rw [sub_eq_add_neg]
      exact cartierAdd hg (cartierNeg (prime P))
    have heq : curveDegree (G-P.divisor) = curveDegree G - pointDegree P := by
      unfold curveDegree
      rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)]
      simp [Prime.divisor]
    constructor
    · rintro ⟨_,hf,hr⟩
      refine ⟨hc',hfin.mp hf,?_⟩
      have h := congrArg (Nat.cast : ℕ → ℝ) (he hf)
      push_cast at h
      linarith
    · rintro ⟨_,hf,hr⟩
      refine ⟨hg,hfin.mpr hf,?_⟩
      have h := congrArg (Nat.cast : ℕ → ℝ) (he (hfin.mpr hf))
      push_cast at h
      linarith
  have add (G : Divisor X) (hg : Good G) (P : Prime X) (m : ℤ) :
      Good (G + Finsupp.single P (m : ℝ)) := by
    induction m using Int.induction_on with
    | zero => simpa using hg
    | succ n ih =>
      have h := (step _ (cartierAdd ih.1 (prime P)) P).mpr (by simpa using ih)
      rwa [Int.cast_add,Int.cast_one,Finsupp.single_add,← add_assoc]
    | pred n ih =>
      have h := (step _ ih.1 P).mp ih
      rwa [Int.cast_sub,Int.cast_one,Finsupp.single_sub,← add_sub_assoc]
  have sum (s : Finset (Prime X)) : Good (∑ P ∈ s, Finsupp.single P (D P)) := by
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert P s h ih =>
      obtain ⟨n,hn⟩ := Session1.coeff_integer hD P
      rw [Finset.sum_insert h,add_comm,hn]
      exact add _ ih P n
  have h : Good D := (Finsupp.sum_single D) ▸ (sum D.support)
  exact h.2.2

-- @proof found:curveRR | 10494 | hard
/-- On a normal projective curve with the given field of constants,
Riemann–Roch computes the difference of section dimensions using degrees
weighted by residue-field degrees and the dimension of dualizing sections. -/
theorem curveRiemannRoch (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hc : hZero (0 : Divisor X) = 1)
    (K D : Divisor X) (hk : DualizingCurve K) (hD : Cartier D) :
    (hZero D : ℝ) - hZero (K-D) = curveDegree D + 1 - hZero K := by
  simpa only [hc,Nat.cast_one] using rr_general hx hp hd K D hk hD

-- @proof found:curveCanonical | 10495 | standard
/-- The canonical degree of a normal projective curve with no extension
of constants is twice the arithmetic genus minus two, hence at least minus two. -/
theorem canonicalLowerBound (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hc : hZero (0 : Divisor X) = 1)
    (K : Divisor X) (hk : DualizingCurve K) :
    curveDegree K = 2 * (hZero K : ℝ) - 2 ∧ -2 ≤ curveDegree K := by
  have h := curveRiemannRoch hx hp hd hc K K hk hk.1
  rw [sub_self, hc, Nat.cast_one] at h
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (hZero K)]

private theorem constants [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) : hZero (0 : Divisor X) = 1 := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let r := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
  have hr : Function.Bijective r.hom := by
    apply IsAlgClosed.ringHom_bijective_of_isIntegral
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed X.toSpec
  have he : sections hx 0 ⊤ = Submodule.span k ({1} : Set X.F) := by
    apply le_antisymm
    · intro z hz
      rcases hz with h|h
      · exact h.symm ▸ Submodule.zero_mem _
      have h' : ∀ P : Prime X, P.val ∈ (⊤ : X.S.Opens) → 0 ≤ ord P z := by
        intro P hP
        simpa using h P hP
      obtain ⟨a, ha, _⟩ := regularInCodimensionOne hx ⊤ z h'
      obtain ⟨b,hb⟩ := hr.2 a
      refine Submodule.mem_span_singleton.mpr ⟨b, ?_⟩
      rw [Algebra.smul_def, mul_one]
      exact (congrArg (X.S.germToFunctionField ⊤) hb).trans ha
    · apply Submodule.span_le.mpr
      rintro x (rfl : x = 1)
      exact Or.inr fun _ _ => by simp [ord]
  rw [finrankSections hx, he, finrank_span_singleton one_ne_zero]

private theorem residueOne [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (P : Prime X) : pointDegree P = 1 := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := isClosed_singleton_iff_isClosedImmersion.mp (primeClosed hd P)
  let f := X.S.fromSpecResidueField P.val ≫ X.toSpec
  let e := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
    (Scheme.ΓSpecIso (X.S.residueField P.val)).hom
  let := e.hom.toAlgebra
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  apply RingHom.isIntegral_respectsIso.2
    (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
  apply RingHom.isIntegral_respectsIso.1
    (e := (Scheme.ΓSpecIso (X.S.residueField P.val)).commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed f

private theorem canonicalSectionsFinite [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = 1)
    (K : Divisor X) (hk : DualizingCurve K) : Module.Finite k (sections hx K ⊤) := by
  by_cases hP : Nonempty (Prime X)
  · obtain ⟨P⟩ := hP
    let E : Divisor X := Finsupp.single P (-2)
    have he : Cartier E := by
      apply curveCartier hx hd
      intro Q
      by_cases h : P = Q
      · exact ⟨-2, by simp [E,h]⟩
      · exact ⟨0, by simp [E,h]⟩
    have hg : curveDegree E = -2 := by
      unfold curveDegree E
      rw [Finsupp.sum_single_index (by simp), residueOne hp hd]
      simp
    have hrr := curveRiemannRoch hx hp hd (constants hx hp) K E hk he
    rw [hg, finrankSections hx (K - E)] at hrr
    have hpos : 0 < Module.finrank k (sections hx (K - E) ⊤) := by
      have hnonneg := Nat.cast_nonneg (α := ℝ) (hZero E)
      have hk0 := Nat.cast_nonneg (α := ℝ) (hZero K)
      exact_mod_cast (show (0 : ℝ) < Module.finrank k (sections hx (K - E) ⊤) by linarith)
    have := Module.finite_of_finrank_pos hpos
    have hle : sections hx K ⊤ ≤ sections hx (K-E) ⊤ := by
      intro x h
      refine h.imp_right fun g Q hQ => (g Q hQ).trans (add_le_add le_rfl (Int.floor_mono ?_))
      simp only [Nat.cast_one, one_mul, Finsupp.sub_apply, E, Finsupp.single_apply]
      split <;> linarith
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · have he : K = 0 := Finsupp.ext fun P => (hP ⟨P⟩).elim
    rw [he]
    exact Module.finite_of_finrank_pos (by rw [← finrankSections hx, constants hx hp]; decide)

private theorem complementSections [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = 1)
    (K D : Divisor X) (hk : DualizingCurve K) (hD : hZero D ≠ 0) :
    hZero (K-D) ≤ hZero K := by
  rw [finrankSections hx] at hD
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hD)
  obtain ⟨t, ht⟩ := exists_ne (0 : sections hx D ⊤)
  have ht' : t.val ≠ 0 := fun h => ht (Subtype.ext h)
  have := canonicalSectionsFinite hx hp hd K hk
  let L : sections hx (K-D) ⊤ →ₗ[k] sections hx K ⊤ :=
    { toFun := fun x => ⟨t.val * x.val, by
        by_cases hz : x.val = 0
        · exact Or.inl (by rw [hz, mul_zero])
        refine (unroundedSectionTest K ⊤ 1 _ (mul_ne_zero ht' hz)).mpr fun P hP => ?_
        have h1 := (unroundedSectionTest D ⊤ 1 _ ht').mp t.property P hP
        have h2 := (unroundedSectionTest (K-D) ⊤ 1 _ hz).mp x.property P hP
        simp only [ord, Scheme.ord_mul ht' hz, Nat.cast_one, one_mul, Int.cast_add,
          Finsupp.sub_apply] at *
        linarith⟩
      map_add' := fun x y => Subtype.ext (mul_add t.val x.val y.val)
      map_smul' := fun c x => Subtype.ext (mul_smul_comm _ _ _) }
  have hi : Function.Injective L :=
    fun x y he => Subtype.ext (mul_left_cancel₀ ht' (congrArg Subtype.val he))
  rw [finrankSections hx, finrankSections hx]
  exact LinearMap.finrank_le_finrank_of_injective hi

-- @proof found:curveSectionBound | 1593 | standard
/-- A Cartier divisor on a projective integral curve over an algebraically
closed field has no more sections than the positive part of one plus its degree. -/
theorem curveSectionBound [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (D : Divisor X) (hc : Cartier D) :
    (hZero D : ℝ) ≤ max 0 (1 + curveDegree D) := by
  by_cases h : hZero D = 0
  · rw [h, Nat.cast_zero]
    exact le_max_left _ _
  obtain ⟨K, hk⟩ := curveDuality hx hp hd
  have hrr := curveRiemannRoch hx hp hd (constants hx hp) K D hk hc
  have hle : (hZero (K-D) : ℝ) ≤ hZero K := by
    exact_mod_cast complementSections hx hp hd K D hk h
  exact le_max_of_le_right (by linarith)

/-! ### The surface index calculation -/

-- @proof found:surfaceDuality | 1593 | research
/-- On a smooth projective surface the second cohomology dimension of a
Cartier divisor equals the dimension of sections of its canonical complement. -/
theorem surfaceDuality [IsAlgClosed k] (hx : Regular X) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 2) (K D : Divisor X) (hk : IsCanonical K)
    (hc : Cartier D) (V : Cover X r) : CechTwo V D (hZero (K-D)) := by
  have hn := normalRegular hx
  rw [Projection.canonical_duality hn hp (s := 1) (by simpa using hd) hk hc]
  let W : Rational.Atlas X r :=
    ⟨fun i => (V.V i).1,fun i => (V.V i).2,V.nonempty,V.covers⟩
  exact topTwo V D _ (Rational.finite hn D W hp hc 1)

def SurfaceEuler (D : Divisor X) (z : ℤ) : Prop :=
  ∀ (r : ℕ) (V : Cover X r), ∃ i j : ℕ,
    CechOne V D i ∧ CechTwo V D j ∧ z = (hZero D : ℤ) - i + j

-- @proof found:surfaceEuler | 1593 | hard
/-- In the Hilbert polynomial normalization of the intersection form,
twice the Euler characteristic of all multiples of a Cartier divisor is
a quadratic polynomial with leading quadratic coefficient its self-intersection. -/
theorem surfaceEuler [IsAlgClosed k] (hx : Regular X) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X 2) (D : Divisor X) (hc : Cartier D) :
    ∃ b c : ℤ, ∀ m : ℕ, ∃ z : ℤ, SurfaceEuler (m • D) z ∧
      2*(z : ℝ) = (m : ℝ)^2 * I.pair D D D + (m : ℝ)*b + c := by
  have hn := normalRegular hx
  obtain ⟨b,c,h⟩ := Rational.eulerArithmetic hn hp hx I D hc
  refine ⟨b,c,fun m => ⟨Rational.chi hn (m • D),?_,h m⟩⟩
  intro r V
  let W : Rational.Atlas X r :=
    ⟨fun i => (V.V i).1,fun i => (V.V i).2,V.nonempty,V.covers⟩
  have hm := cartierMul m hc
  exact ⟨_,_,topOne V _ _ (Rational.finite hn _ W hp hm 0),
    topTwo V _ _ (Rational.finite hn _ W hp hm 1),rfl⟩

-- @proof found:orthogonalSections | 1593 | hard
/-- For an integral Cartier divisor orthogonal to an ample class on a smooth
projective surface, its nonnegative multiples have at most one section and
their canonical complements have uniformly bounded section dimension. -/
theorem orthogonalSections [IsAlgClosed k] (hx : Regular X) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X 2) (H D K : Divisor X)
    (ha : AbsAmple H) (hh : Cartier H) (hc : Cartier D) (hk : IsCanonical K)
    (ho : I.pair H H D = 0) :
    ∃ N : ℕ, ∀ m : ℕ, hZero (m • D) ≤ 1 ∧ hZero (K - m • D) ≤ N := by
  have hn := normalRegular hx
  simpa only [constants hn hp] using Surface.orthogonal hn hp hx I H D K ha hh hc hk ho

private def twoBoundaries (hx : IsNormal X.S) (V : Cover X r) (D : Divisor X) :
    Submodule k (Fin r → Fin r → Fin r → X.F) where
  carrier := {z | ∃ b : Fin r → Fin r → X.F,
      (∀ i j, IsSection D ((V.V i).1 ⊓ (V.V j).1) 1 (b i j)) ∧
      ∀ i j l, z i j l = b j l - b i l + b i j}
  zero_mem' := ⟨0, fun _ _ => Or.inl rfl, by simp⟩
  add_mem' := by
    rintro z w ⟨b,hb,eb⟩ ⟨c,hc,ec⟩
    refine ⟨b+c, fun i j => (sections hx D _).add_mem (hb i j) (hc i j), fun i j l => ?_⟩
    simp only [Pi.add_apply, eb, ec]
    abel
  smul_mem' := by
    rintro a z ⟨b,hb,eb⟩
    refine ⟨a • b, fun i j => (sections hx D _).smul_mem _ (hb i j), fun i j l => ?_⟩
    simp [eb, smul_sub, smul_add]

private theorem quotientBound {M : Type u} [AddCommGroup M] [Module k M]
    {n m : ℕ} {Z : Set M} (B : Submodule k M)
    (hn : QuotientDimension (k := k) Z B n) (hm : QuotientDimension (k := k) Z B m) :
    n ≤ m := by
  obtain ⟨v, hv, -, hi⟩ := hn
  obtain ⟨w, -, hs, -⟩ := hm
  choose u hu using fun i => hs (v i) (hv i)
  have hli : LinearIndependent k u := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => hi c ?_
    let L := Fintype.linearCombination k w
    have he : ∑ i, c i • L (u i) = 0 := by
      rw [← show L (∑ i, c i • u i) = ∑ i, c i • L (u i) by simp, hc, map_zero]
    have hsum : ∑ i, c i • (v i - L (u i)) ∈ B := by
      exact B.sum_mem fun i _ => B.smul_mem _ (hu i)
    simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero] at hsum
    exact hsum
  simpa [Module.finrank_pi] using hli.fintype_card_le_finrank

private theorem leadingNonpositive (a b c N : ℝ) (hn : 0 ≤ N)
    (h : ∀ m : ℕ, (m : ℝ)^2*a + (m : ℝ)*b + c ≤ N) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((|b| + |c| + N)/a))
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hm
  have h3 := (div_lt_iff₀ ha).mp h2
  have h4 := mul_lt_mul_of_pos_left h3 (zero_lt_one.trans h1)
  have h5 := mul_le_mul_of_nonneg_left (neg_le_abs b)
    (Nat.cast_nonneg (α := ℝ) m)
  have h6 := mul_le_mul_of_nonneg_right h1.le (add_nonneg (abs_nonneg c) hn)
  linarith [h m, neg_le_abs c]

-- @proof found:integralIndex | 1593 | standard
/-- The quadratic Euler term of an integral Cartier divisor orthogonal to
an ample Cartier divisor on a smooth projective surface is nonpositive. -/
theorem integralIndex [IsAlgClosed k] (hx : Regular X) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X 2) (H D : Divisor X)
    (ha : AbsAmple H) (hh : Cartier H) (hc : Cartier D) (ho : I.pair H H D = 0) :
    I.pair H D D ≤ 0 := by
  have hn : IsNormal X.S :=
    ⟨fun _ => inferInstance, fun x => by
      have := hx x
      exact isIntegrallyClosed_of_isRegularLocalRing _⟩
  obtain ⟨K, hk⟩ := canonicalExists X hn
  obtain ⟨N, hN⟩ := orthogonalSections hx hp I H D K ha hh hc hk ho
  obtain ⟨b, c, hbc⟩ := surfaceEuler hx hp I D hc
  obtain ⟨r, ⟨V⟩⟩ := finiteCover X
  have hd : topologicalKrullDim X.S = 2 := by simpa using I.dimension
  have he : I.pair H D D = I.pair D D D := by
    unfold IntersectionForm.pair
    congr 3
    exact funext fun i => Fin.elim0 i
  rw [he]
  refine leadingNonpositive _ b c (2 * (1 + (N : ℝ))) (by positivity) fun m => ?_
  obtain ⟨z, hz, heq⟩ := hbc m
  obtain ⟨i, j, -, hj, hzij⟩ := hz r V
  have htop := surfaceDuality hx hp hd K _ hk (cartierMul m hc) V
  have hj' : j ≤ hZero (K - m • D) := quotientBound (twoBoundaries hn V _) hj htop
  have hb : z ≤ 1 + (N : ℤ) := by
    obtain ⟨h0, hK⟩ := hN m
    omega
  rw [← heq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by norm_num)

private theorem realCombination {D E : Divisor X} (hd : RCartier D) (he : RCartier E)
    (t : ℝ) : RCartier (D + t • E) := by
  obtain ⟨m, c, A, ha, rfl⟩ := hd
  obtain ⟨n, d, B, hb, rfl⟩ := he
  refine ⟨m+n, Fin.append c (fun i => t * d i), Fin.append A B, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa using ha i
    | right i => simpa using hb i
  · rw [Fin.sum_univ_add]
    simp [Finset.smul_sum, mul_smul]

private theorem swapPair (I : IntersectionForm X 2) (H D G : Divisor X) :
    I.pair H D G = I.pair H G D := by
  let A : Fin 2 → Divisor X := Fin.cons G (Fin.cons D (fun _ => H))
  have he : A ∘ Equiv.swap 0 1 = Fin.cons D (Fin.cons G (fun _ => H)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [A]
    · have hj := Subsingleton.elim j (0 : Fin 1)
      rw [hj, show (0 : Fin 1).succ = (1 : Fin 2) by rfl]
      simp [A]
  unfold IntersectionForm.pair
  rw [← he]
  exact I.symmetric A _

private theorem linearPair (I : IntersectionForm X 2) {H A D G : Divisor X}
    (ha : RCartier A) (hd : RCartier D) (hg : RCartier G) (t : ℝ) :
    I.pair H (D + t • G) A = I.pair H D A + t * I.pair H G A := by
  let v : Fin 2 → Divisor X := Fin.cons A (Fin.cons A (fun _ => H))
  have hv : ∀ i, RCartier (v i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [v] using ha
    · rw [Subsingleton.elim j (0 : Fin 1)]
      simpa [v] using ha
  simpa only [v, Fin.update_cons_zero, IntersectionForm.pair] using
    I.linear v 0 D G t hv hd hg

-- @proof found:polarization | 1593 | standard
/-- In the real ample perpendicular the index inequality gives the
Cauchy–Schwarz bound and a vector of square zero pairs trivially with
the entire perpendicular. -/
theorem perpendicularPolarization (I : IntersectionForm X 2) (H D G : Divisor X)
    (hh : RCartier H) (hd : RCartier D) (hg : RCartier G)
    (ho : I.pair H H D = 0) (ho' : I.pair H H G = 0)
    (h : ∀ A, RCartier A → I.pair H H A = 0 → I.pair H A A ≤ 0) :
    (I.pair H D G)^2 ≤ I.pair H D D * I.pair H G G ∧
      (I.pair H D D = 0 → I.pair H D G = 0) := by
  have hq (t : ℝ) :
      I.pair H G G * (t * t) + (2 * I.pair H D G) * t + I.pair H D D ≤ 0 := by
    have hc := realCombination hd hg t
    have ht : I.pair H H (D + t • G) = 0 := by
      rw [swapPair, linearPair I hh hd hg, swapPair I H D H, swapPair I H G H, ho, ho']
      simp
    have hle := h _ hc ht
    rw [linearPair I hc hd hg, swapPair I H D _, swapPair I H G _,
      linearPair I hd hd hg, linearPair I hg hd hg, swapPair I H G D] at hle
    linarith
  have hs : (I.pair H D G)^2 ≤ I.pair H D D * I.pair H G G := by
    have hdis := discrim_le_zero_of_nonpos hq
    unfold discrim at hdis
    linarith
  refine ⟨hs, fun hz => ?_⟩
  rw [hz, zero_mul] at hs
  exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))

/-! ### Degree after restriction to a generic fibre -/

structure GenericCurve (π : X.S ⟶ U.S) where
  C : Variety U.F
  i : C.S ⟶ X.S
  cartesian : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S))
  dim : topologicalKrullDim C.S = 1
  normal : IsNormal C.S
  projective : IsHProjective C.toSpec

variable {π : X.S ⟶ U.S}

def GenericCurve.traces (G : GenericCurve π) (D : Divisor X) (E : Divisor G.C) : Prop :=
  ∀ (P : Prime G.C) (Q : Prime X), G.i P.val = Q.val → E P = D Q

private theorem degree_eq_weighted (D : Divisor X) : curveDegree D = weighted X D := by
  rw [weighted_eq]
  unfold curveDegree
  refine Finsupp.sum_congr ?_
  intro P _
  rw [show X.toSpec.residueDegree P.val = pointDegree P from specDegree P]

-- @proof found:genericDualizing | 10495 | research
/-- Localizing a canonical divisor on the normal total space of a curve
fibration yields a dualizing divisor on the generic curve. This uses
duality rather than smoothness over the generic field. -/
theorem localizeDualizing [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
    (G : GenericCurve π) (K : Divisor X) (hk : IsCanonical K) :
    hZero (0 : Divisor G.C) = 1 ∧
    ∃ D : Divisor G.C, G.traces K D ∧ DualizingCurve D := by
  have h₀ := Localization.constants hx hc G.cartesian
  have := Localization.dominant hc G.cartesian
  have : IsPreimmersion G.i := MorphismProperty.of_isPullback G.cartesian.flip inferInstance
  have hdual (D : Divisor G.C) (hD : Localization.CurveDual G.normal D) :
      DualizingCurve D := by
    refine ⟨curveCartier G.normal G.dim hD.1,fun E he r V => ?_⟩
    rw [hD.2 E he]
    let W : Rational.Atlas G.C r :=
      ⟨fun i => (V.V i).1,fun i => (V.V i).2,V.nonempty,V.covers⟩
    exact topOne V E _ (Rational.finite G.normal E W G.projective he 0)
  have ht : ∃ D : Divisor G.C, Localization.CurveDual G.normal D ∧
      ∀ P : Prime G.C, D P = K (Localization.primeImage G.i P) := by
    by_cases hu : Nonempty (Prime U)
    · obtain ⟨J,hJ⟩ := curveDuality G.normal G.projective G.dim
      refine Localization.all_orders hx hc G.cartesian G.normal G.projective G.dim
        (primeClosed G.dim) (J := J) (fun E he => ?_) hk hu.some (fun D hD => ?_)
      · rw [← degree_eq_weighted]
        exact curveRiemannRoch G.normal G.projective G.dim h₀ J E hJ
          (curveCartier G.normal G.dim he)
      · rw [← degree_eq_weighted]
        exact (canonicalLowerBound G.normal G.projective G.dim h₀ D (hdual D hD)).1
    exact Localization.base_zero hc G.cartesian G.normal G.projective G.dim hk hu
  obtain ⟨D,hD,he⟩ := ht
  refine ⟨h₀,D,fun P Q h => ?_,hdual D hD⟩
  exact (he P).trans (congrArg K (Subtype.ext h))

/-- A closed fibre cycle with normalized components, including the generic
lengths of the scheme fibre before reduction. -/
structure FibreCycle (π : X.S ⟶ U.S) (y : U.S) (n : ℕ) where
  pt : Fin n → π.fiber y
  distinct : Function.Injective pt
  components : Set.range (fun i => closure ({pt i} : Set (π.fiber y))) =
    irreducibleComponents (π.fiber y)
  curves : Fin n → Curve X
  finite : ∀ i, IsFinite (curves i).f
  generic : ∀ i, (curves i).f (genericPoint (curves i).T.S) = π.fiberι y (pt i)
  birational : ∀ i, ∀ s : (curves i).T.F, ∃ f : X.F, RestrictsFunction (curves i).f f s

def FibreCycle.total {y : U.S} {n : ℕ} (F : FibreCycle π y n) (D : Divisor X) : ℝ :=
  ∑ i, let R := (π.fiber y).presheaf.stalk (F.pt i)
       ((Module.length R R).toNat : ℝ) * degree (F.curves i) D

private theorem curve_degree_as_euler (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    [IsProper X.toSpec] (hd : topologicalKrullDim X.S = 1) (D : Divisor X) (hc : Cartier D) :
    curveDegree D = (@invertibleCurveDegree k _ X.S X.toSpec _ hd.le (Rational.sheaf hx D)
      (Rational.invertible hx D hc) : ℝ) := by
  obtain ⟨K,hK⟩ := curveDuality hx hp hd
  obtain ⟨r,⟨V⟩⟩ := finiteCover X
  let W : Rational.Atlas X r :=
    ⟨fun i => (V.V i).1,fun i => (V.V i).2,V.nonempty,V.covers⟩
  have h₁ (E : Divisor X) (he : Cartier E) : Rational.dimension hx E 1 = hZero (K-E) := by
    have h := topOne V E _ (Rational.finite hx E W hp he 0)
    have g := hK.2 E he r V
    exact le_antisymm (quotientBound (boundaries hx V E) h g)
      (quotientBound (boundaries hx V E) g h)
  rw [Rational.curve_degree_formula hx D hd hc,h₁ D hc,h₁ 0 cartierZero,sub_zero]
  push_cast
  linarith [rr_general hx hp hd K D hK hc]

section FlatDegree
open Stacks.AlgebraicGeometry.ComponentDegrees
open Stacks.InvertibleRankOneScheme
open FlatFamily

private theorem degree_pulled {K : Type u} [Field K] {T : Variety K}
    (hx : IsNormal X.S) (ht : IsNormal T.S) (hp : IsHProjective T.toSpec)
    [IsProper T.toSpec] (hdim : topologicalKrullDim T.S = 1)
    (i : T.S ⟶ X.S) (D : Divisor X) (E : Divisor T) (hc : Cartier E)
    [FlatFamily.RankOne (show X.S.Modules from Rational.sheaf hx D)]
    (e : (Scheme.Modules.pullback i).obj (Rational.sheaf hx D) ≅ Rational.sheaf ht E) :
    curveDegree E = (pulledDegree T.toSpec hdim.le i (Rational.sheaf hx D) : ℝ) := by
  have hi := Rational.invertible ht E hc
  have hE : FlatFamily.RankOne (show T.S.Modules from Rational.sheaf ht E) :=
    (stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one T.S _).mp hi
  have hM : FlatFamily.RankOne ((Scheme.Modules.pullback i).obj (Rational.sheaf hx D)) :=
    isFiniteLocallyFreeOfRank_pullback i _ 1
  rw [curve_degree_as_euler ht hp hdim E hc]
  have h := @invertibleCurveDegree_eq_curveDegree K _ T.S T.toSpec _ hdim.le
    (Rational.sheaf ht E) hi hE
  exact congrArg Int.cast (h.trans (curveDegree_eq_of_iso K T.toSpec hdim.le 1 e.symm))

private theorem component_pulled [IsAlgClosed k] (hx : IsNormal X.S) (D : Divisor X)
    (hd : Cartier D) [FlatFamily.RankOne (show X.S.Modules from Rational.sheaf hx D)]
    (C : Curve X) [IsProper C.T.toSpec] :
    degree C D = (pulledDegree C.T.toSpec C.dim.le C.f (Rational.sheaf hx D) : ℝ) := by
  obtain ⟨F,hF,⟨e⟩⟩ := FlatFamily.pulled hx C.normal C.f D hd
  have h := Session1.KleimanFrames.induced (hx := hx) (hy := C.normal) C.f hd e
  rw [Session1.degree_cartier hx C (h.restricts hd hF),
    ← degree_pulled hx C.normal C.proper C.dim C.f D F hF e,
    Session1.total_eq, curveDegree]
  refine Finsupp.sum_congr fun P _ => ?_
  simp [residueOne C.proper C.dim P]

private theorem generic_pulled [IsDominant π] (hx : IsNormal X.S) (G : GenericCurve π)
    [IsProper G.C.toSpec] (D : Divisor X) (E : Divisor G.C) (hd : Cartier D)
    (he : G.traces D E) [FlatFamily.RankOne (show X.S.Modules from Rational.sheaf hx D)] :
    curveDegree E = (pulledDegree G.C.toSpec G.dim.le G.i (Rational.sheaf hx D) : ℝ) := by
  have := FlatFamily.dominant G.cartesian
  have : IsPreimmersion G.i := MorphismProperty.of_isPullback G.cartesian.flip inferInstance
  have ht (P : Prime G.C) : E P = D (Localization.primeImage G.i P) := he P _ rfl
  have hE : Cartier E := curveCartier G.normal G.dim (fun P => by
    rw [ht]; exact Session1.coeff_integer hd _)
  obtain ⟨e⟩ := FlatFamily.trace_iso hx G.normal hd ht
  exact degree_pulled hx G.normal G.projective G.dim G.i D E hE e

private theorem closed_pulled [IsAlgClosed k] (hx : IsNormal X.S)
    (D : Divisor X) (hd : Cartier D) [FlatFamily.RankOne (show X.S.Modules from Rational.sheaf hx D)]
    (y : U.S) (f : π.fiber y ⟶ Spec (.of k))
    [IsProper f] (hp : IsHProjective f) [IsClosedImmersion (π.fiberι y)]
    (hj : π.fiberι y ≫ X.toSpec = f) (hY : topologicalKrullDim (π.fiber y) ≤ 1)
    (hC : Set.range (fun x : genericPointsOne (π.fiber y) =>
      closure ({x.val} : Set (π.fiber y))) = irreducibleComponents (π.fiber y))
    (hsum : pulledDegree f hY (π.fiberι y) (Rational.sheaf hx D) =
      ∑ᶠ ξ : genericPointsOne (π.fiber y), (componentMultiplicity (π.fiber y) ξ : ℤ) *
        @componentDegree k _ (π.fiber y) f _ hY
          ((Scheme.Modules.pullback (π.fiberι y)).obj (Rational.sheaf hx D)) 1
          (isFiniteLocallyFreeOfRank_pullback (π.fiberι y) _ 1) ξ) :
    ∃ (n : ℕ) (F : FibreCycle π y n),
      (pulledDegree f hY (π.fiberι y) (Rational.sheaf hx D) : ℝ) = F.total D := by
  let L : X.S.Modules := Rational.sheaf hx D
  let I := genericPointsOne (π.fiber y)
  have : Finite I := (finite_genericPointsOne_of_isProper k f).to_subtype
  letI := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  choose A ha hη hb hdeg using FlatFamily.component (X := X) f hp (π.fiberι y) hj hY L
  let F : FibreCycle π y (Fintype.card I) := {
    pt := fun i => (e i).val
    distinct := Subtype.val_injective.comp e.injective
    components := by
      rw [← hC]
      exact e.surjective.range_comp (fun x : I => closure ({x.val} : Set (π.fiber y)))
    curves := fun i => A (e i)
    finite := fun i => ha (e i)
    generic := fun i => hη (e i)
    birational := fun i => hb (e i) }
  refine ⟨_,F,?_⟩
  rw [hsum,finsum_eq_sum_of_fintype,← Equiv.sum_comp e,Int.cast_sum,FibreCycle.total]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := isProper_of_isProjectiveMorphism _ (A (e i)).proper
  rw [Int.cast_mul,Int.cast_natCast,← hdeg (e i)]
  exact congrArg (fun t : ℝ => ((componentMultiplicity (π.fiber y) (e i) : ℕ) : ℝ) * t)
    (component_pulled hx D hd (A (e i))).symm

-- @proof found:flatDegree | 8091 | research
/-- In a flat projective family of curves, the generic degree equals the
sum of the degrees on normalized closed-fibre components weighted by generic
lengths. Nilpotents and purely inseparable residue degrees are retained. -/
theorem flatDegree [IsAlgClosed k] (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hf : Flat π) (hs : Function.Surjective π) (G : GenericCurve π)
    (D : Divisor X) (E : Divisor G.C) (hd : Cartier D) (he : G.traces D E)
    (y : U.S) (hy : IsClosed ({y} : Set U.S)) :
    ∃ (n : ℕ) (F : FibreCycle π y n), curveDegree E = F.total D := by
  have := isProper_of_isProjectiveMorphism π hp.1
  have : Surjective π := ⟨hs⟩
  have hfp : FinitePresentation π := ⟨inferInstance,inferInstance,inferInstance⟩
  have hL : FlatFamily.RankOne (show X.S.Modules from Rational.sheaf hx D) :=
    (stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X.S _).mp (Rational.invertible hx D hd)
  obtain ⟨p,f,pb,hpy,hp',hj,hcomp⟩ := FlatFamily.closed_model hp y hy
  have := isProper_of_isProjectiveMorphism f hp'
  have := isProper_of_isProjectiveMorphism _ G.projective
  obtain ⟨hY,hC⟩ := FlatFamily.pure (lowerSemicontinuous_fiberDimension π hfp) G.cartesian G.dim y
  let L : X.S.Modules := Rational.sheaf hx D
  have : FlatFamily.RankOne ((Scheme.Modules.pullback (π.fiberι y)).obj L) :=
    isFiniteLocallyFreeOfRank_pullback (π.fiberι y) L 1
  have hsum := Stacks.AlgebraicGeometry.ComponentDegreeDevissage.curveDegree_eq_finsum_componentDegree
    k f hY ((Scheme.Modules.pullback (π.fiberι y)).obj L) 1
  have : Stacks.Ample.IsInvertibleModule X.S L := Rational.invertible hx D hd
  have h := FlatFamily.degree_eq (X := X) G.cartesian Scheme.fromSpecStalk_closedPoint
    G.dim.le y f pb hpy hY L
  obtain ⟨n,F,hF⟩ := closed_pulled hx D hd y f hp' hcomp hY hC hsum
  exact ⟨n,F,(generic_pulled hx G D E hd he).trans ((congrArg Int.cast h).trans hF)⟩

end FlatDegree

-- @proof found:finiteCurveDegree | 8094 | hard
/-- Pullback of a Cartier weight under a finite cover of normal projective
curves multiplies its residue-weighted degree by the full function-field
degree, including the inseparable part. -/
theorem finiteCurveDegree (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hd : topologicalKrullDim X.S = 1) (hd' : topologicalKrullDim Y.S = 1)
    (hp : IsHProjective X.toSpec) (hq : IsHProjective Y.toSpec)
    (f : Y.S ⟶ X.S) (hf : IsFinite f) (hs : Function.Surjective f)
    (hk : f ≫ X.toSpec = Y.toSpec) (e : X.F →+* Y.F)
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (D : Divisor X) (E : Divisor Y) (h : RestrictsCartier f D E) :
    letI := e.toAlgebra
    curveDegree E = (Module.finrank X.F Y.F : ℝ) * curveDegree D := by
  letI := e.toAlgebra
  rw [degree_eq_weighted, degree_eq_weighted]
  exact weighted_cover hx hy hd hd' hp hq f hf hs hk e he D E h

private theorem restrictionDegreeZero [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (v : Y.S ⟶ W.S) (f : X.S ⟶ Y.S) (hk : f ≫ Y.toSpec = X.toSpec)
    {D : Divisor Y} {M : Divisor X} (hn : NumEq v D 0) (hm : RestrictsCartier f D M)
    (C : Curve X) (hc : C.Vertical (f ≫ v)) : degree C M = 0 := by
  have aux (G : Divisor C.T) (hG : RestrictsCartier (C.f ≫ f) D G) :
      degree C M = G.sum (fun _ x => x) := by
    exact (degreeRestriction C M (cartierReal hm.2.1) hx).2 G
      ⟨1, fun _ => 1, fun _ => M, fun _ => G,
        fun _ => Session1.restrictCartierThrough hy hm hG, by simp, by simp⟩
  by_cases he : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y
  · let B : Curve Y := ⟨C.T, C.normal, C.dim, C.proper, C.f ≫ f,
      by rw [Category.assoc, hk, C.overK], he⟩
    obtain ⟨G, hG⟩ := Session1.restrictCartier_exists hy (C.f ≫ f) hm.1
    have hb : degree B D = G.sum (fun _ x => x) :=
      (degreeRestriction B D (cartierReal hm.1) hy).2 G
        ⟨1, fun _ => 1, fun _ => D, fun _ => G, fun _ => hG, by simp, by simp⟩
    rw [aux G hG, ← hb]
    simpa using hn.2 B hc
  · push Not at he
    obtain ⟨V, t, hu, ht, hV⟩ := hm.1 ((C.f ≫ f) (genericPoint C.T.S))
    have heq (x : C.T.S) : LocalEquation D ((C.f ≫ f) x) t := by
      rw [he x (genericPoint C.T.S)]
      exact ⟨V,hu,ht,hV⟩
    have h0 : RestrictsCartier (C.f ≫ f) D 0 :=
      ⟨hm.1, cartierZero, t, 1, heq _, one_ne_zero, fun P =>
        ⟨t, 1, heq _, ⟨1, by rw [map_one, div_self ht], map_one ((C.f ≫ f).stalkMap _).hom⟩,
          one_ne_zero, by simp [ord]⟩⟩
    simpa using aux 0 h0

-- @proof found:spreadNumerical | 8096 | hard
/-- A numerically trivial divisor remains degree zero on a contracted
generic curve after spreading the curve over an integral base. The curve
may map to a moving section of the original target. -/
theorem spreadDegreeZero [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : ProjectiveOver π) (hflat : Flat π) (hs : Function.Surjective π)
    (G : GenericCurve π) (v : Y.S ⟶ W.S) (hv : ProjectiveOver v)
    (f : X.S ⟶ Y.S) (hk : f ≫ Y.toSpec = X.toSpec)
    (t : U.S ⟶ W.S) (h : f ≫ v = π ≫ t)
    (D : Divisor Y) (hd : Cartier D) (hn : NumEq v D 0)
    (M : Divisor X) (hm : RestrictsCartier f D M)
    (E : Divisor G.C) (he : G.traces M E) : curveDegree E = 0 := by
  have := U.compact
  obtain ⟨y, _, hyc⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := U.S))
  obtain ⟨n, F, hF⟩ := flatDegree hx hf hflat hs G M E hm.2.1 he y hyc
  rw [hF]
  unfold FibreCycle.total
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  apply restrictionDegreeZero hx hy v f hk hn hm
  let C := F.curves i
  have hπ : ∀ x, π (C.f x) = y := by
    have hη : π (C.f (genericPoint C.T.S)) = y := by
      rw [show C.f (genericPoint C.T.S) = π.fiberι y (F.pt i) from F.generic i]
      have hmem : π.fiberι y (F.pt i) ∈ Set.range (π.fiberι y) := Set.mem_range_self _
      rw [π.range_fiberι] at hmem
      exact hmem
    intro x
    have hsp := (genericPoint_specializes x).map (π.continuous.comp C.f.continuous)
    change π (C.f (genericPoint C.T.S)) ⤳ π (C.f x) at hsp
    rw [hη] at hsp
    exact hsp.mem_closed hyc rfl
  intro x z
  rw [h, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hπ, hπ]

/-! ### Power descent for finite maps -/

/-- The two pointwise requirements on a finite map, tested over all
algebraically closed fields. They include arbitrary inseparable residue
extensions and ignore nilpotent differences. -/
def GeometricBijection {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K],
    Function.Bijective (fun g : S →+* K => g.comp f)

-- @proof found:finitePower | 997 | hard
/-- A finite universal homeomorphism of noetherian affine schemes of
positive characteristic factors a uniform Frobenius power on both rings,
also when the rings contain nilpotents. -/
theorem finitePower {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] {p : ℕ} [CharP R p] [CharP S p] (hp : p.Prime)
    (f : R →+* S) (hf : f.Finite) (hb : GeometricBijection f) :
    ∃ (e : ℕ) (g : S →+* R), (∀ x, g (f x) = x^(p^e)) ∧ (∀ y, f (g y) = y^(p^e)) := by
  exact frobeniusFactor hp f hf hb

-- @proof found:powerSections | 9790 | hard
/-- For a finite map inducing a bijection on geometric points over the
ground field, a uniform Frobenius power sends local functions back to
the target on every affine open. -/
theorem powerSections [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (f : Y.S ⟶ X.S) (hf : IsFinite f) (hk : f ≫ X.toSpec = Y.toSpec)
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (CommRingCat.of K) ⟶ Y.S => g ≫ f)) :
    ∃ e : ℕ, ∀ V : X.S.affineOpens, ∀ b : Γ(Y.S, f ⁻¹ᵁ V.1),
      ∃ a : Γ(X.S, V.1), f.app V.1 a = b^(p^e) := by
  obtain ⟨r, ⟨U⟩⟩ := finiteCover X
  obtain ⟨e, he⟩ := allOpenPowers hp X.toSpec hb U.V U.nonempty U.covers
  exact ⟨e, fun V => he V.val⟩

/-! ### Finite projection -/

-- @proof found:projection | 6059 | research
/-- For a generated ample polarization in dimension s plus one, finite
projection and the graded retraction give nonzero top cohomology after
twisting by the negative of (s + 2) copies of the polarization. -/
theorem finiteProjectionCohomology {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hproj : IsHProjective X.toSpec)
    (s : ℕ) (hd : topologicalKrullDim X.S = (s+1 : ℕ)) (M : Divisor X)
    (hc : Free M) (ha : AbsAmple M) (V : Cover X r) :
    ∃ n : ℕ, 0 < n ∧ TopDimension V (-((s+2) • M)) s n := by
  let W : Rational.Atlas X r :=
    ⟨fun i => (V.V i).1,fun i => (V.V i).2,V.nonempty,V.covers⟩
  have hh := cartierNeg (cartierMul (s+2) hc.1)
  exact ⟨_,Projection.positive hp hx hproj hd M hc.1 ha hc.2 hh,
    Rational.finite hx _ W hproj hh s⟩

-- @proof found:adjointSection | 6052 | hard
/-- In dimension d over an arbitrary positive-characteristic field, the
dualizing sheaf twisted by d plus one copies of a generated ample bundle
has a nonzero section. -/
theorem adjointSection {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hproj : IsHProjective X.toSpec)
    (s : ℕ) (hd : topologicalKrullDim X.S = (s+1 : ℕ)) (K M : Divisor X)
    (hk : TopDuality s K) (hc : Free M) (ha : AbsAmple M) :
    ∃ f : X.F, f ≠ 0 ∧ IsSection (K + (s+2) • M) ⊤ 1 f := by
  obtain ⟨r, ⟨V⟩⟩ := finiteCover X
  obtain ⟨n, hn, w, hw, -, hind⟩ := finiteProjectionCohomology hp hx hproj s hd M hc ha V
  have ht := hk.2 _ (cartierNeg (cartierMul (s+2) hc.1)) r V
  rw [sub_neg_eq_add] at ht
  by_contra! h
  have hz : hZero (K + (s+2) • M) = 0 := by
    have he : Submodule.span k {t : X.F | IsSection (K + (s+2) • M) ⊤ 1 t} = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      exact fun t ht => by
        change t = 0
        exact by_contradiction fun hne => h t hne ht
    unfold hZero
    rw [he]
    simp
  rw [hz] at ht
  obtain ⟨_, _, hsp, _⟩ := ht
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨c, hc'⟩ := hsp (w i) (hw i)
  have h1 := hind (Pi.single i 1) (by simpa [Pi.single_apply] using hc') i
  simp at h1

end BCHM.Foundations
end
end
