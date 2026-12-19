module

import BCHM.Session1.BoundedEquations
import BCHM.Session1.BoundedHasse
public import BCHM.Session1.BoundedAdic
import BCHM.Session3.Frames
public import BCHM.Types.Bounded
public import BCHM.Session1.BoundedDescent
public import BCHM.Session1.BoundedOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BCHM.Session1.BoundedTensor
import BCHM.Session1.BoundedCoordinates
import BCHM.Session1.BoundedRegular
import BCHM.Session1.BoundedDegree
import BCHM.Session1.BoundedEmbedding
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BoundedJets
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedLoss
import BCHM.Session1.BoundedGraphChange
import Mathlib.Tactic.Abel
import BCHM.Session1.BoundedPairing
import BCHM.Session1.BoundedSheaf
import BCHM.Session1.BoundedParameters
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import BCHM.Session1.BoundedMonomials
public import BCHM.Session1.BoundedGraph
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The parameter graph, jets and the degree descent

Supporting statements for §5. The local ring at the generic graph is the
localization of the tensor of the two fields at the kernel of multiplication.
The coefficients of the restricted series come from the second field.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical TensorProduct
universe u
namespace BCHM.Bounded

variable {k : Type u} [Field k] {X : Variety k} {r d b p : ℕ}
attribute [local instance] Variety.scalars

/-- A tuple whose power monomials give unique expansions over q-th powers. -/
def PowerBasis {F : Type u} [Field F] (t : Fin b → F) (q : ℕ) : Prop :=
  ∀ z : F, ∃! c : (Fin b → Fin q) → F,
    z = ∑ i, c i ^ q * ∏ j, t j ^ (i j).val

variable {A : Type u} [CommRing A] {K : Divisor X} {L : IntermediateField k X.F}

/-- Local presentation at the graph inside X times a model of the parameter field. -/
structure GraphRing (X : Variety k) (L : IntermediateField k X.F) (A : Type u) [CommRing A] where
  left : X.F →+* A
  right : L →+* A
  ρ : A →+* X.F
  tensor : (X.F ⊗[k] L) →+* A
  pure : ∀ x y, tensor (x ⊗ₜ[k] y) = left x * right y
  inj : Function.Injective tensor
  first : ∀ x, ρ (left x) = x
  second : ∀ y, ρ (right y) = y.val
  localize : ∀ z, ρ (tensor z) ≠ 0 → IsUnit (tensor z)
  fractions : ∀ a : A, ∃ z s, ρ (tensor s) ≠ 0 ∧ a * tensor s = tensor z

def GraphRing.w (G : GraphRing X L A) (t : Fin b → L) : Fin b → A :=
  fun i => G.right (t i) - G.left (t i).val

def GraphRing.sections (G : GraphRing X L A) (K : Divisor X) (j : ℕ) : Set A :=
  {z | ∃ (n : ℕ) (x : Fin n → X.F) (y : Fin n → L),
    (∀ i, x i ∈ complete (-K) j) ∧ z = ∑ i, G.left (x i) * G.right (y i)}

private theorem GraphRing.sections_zero (G : GraphRing X L A) (K : Divisor X) (j : ℕ) :
    0 ∈ G.sections K j :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

private theorem GraphRing.sections_pure (G : GraphRing X L A) {j : ℕ}
    {x : X.F} (hx : x ∈ complete (-K) j) (y : L) :
    G.left x * G.right y ∈ G.sections K j :=
  ⟨1, fun _ => x, fun _ => y, fun _ => hx, by simp⟩

private theorem GraphRing.sections_add (G : GraphRing X L A) {j : ℕ}
    {x y : A} (hx : x ∈ G.sections K j) (hy : y ∈ G.sections K j) :
    x + y ∈ G.sections K j := by
  obtain ⟨n, a, b, ha, rfl⟩ := hx
  obtain ⟨m, c, d, hc, rfl⟩ := hy
  refine ⟨n+m, Fin.append a c, Fin.append b d, ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using ha i) (fun i => by simpa using hc i)
  · simp [Fin.sum_univ_add]

private theorem GraphRing.sections_sum (G : GraphRing X L A) {j n : ℕ}
    (s : Fin n → A) (hs : ∀ i, s i ∈ G.sections K j) : (∑ i, s i) ∈ G.sections K j := by
  induction n with
  | zero => simpa using G.sections_zero K j
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact G.sections_add (ih (fun i => s i.castSucc) (fun i => hs _)) (hs _)

private theorem GraphRing.sections_graded (G : GraphRing X L A) (K : Divisor X) :
    Multiplicative (G.sections K) := by
  constructor
  · have h : (1 : X.F) ∈ complete (-K) 0 := by
      exact Or.inr fun P _ => by simp [ord]
    simpa using G.sections_pure h 1
  · rintro i j _ ⟨n,x,y,hx,rfl⟩ _ ⟨m,u,v,hu,rfl⟩
    rw [Finset.sum_mul]
    refine G.sections_sum _ fun a => ?_
    rw [Finset.mul_sum]
    refine G.sections_sum _ fun b => ?_
    have h : x a * u b ∈ complete (-K) (i+j) :=
      sectionMul (-K) ⊤ i j _ _ (hx a) (hu b)
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
    exact G.sections_pure h (y a * v b)

private theorem GraphRing.sections_image (G : GraphRing X L A) {W : Variety L}
    (τ : X.F ≃+* W.F) (hτ : ∀ x : L, τ x.val = algebraMap L W.F x)
    (K : Divisor X) (j : ℕ) :
    τ '' (G.ρ '' G.sections K j) = RestrictedSeries K τ j := by
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨n,x,y,hx,rfl⟩,rfl⟩,rfl⟩
    simp only [map_sum, map_mul, G.first, G.second, hτ]
    apply Submodule.sum_mem
    intro i _
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hx i,rfl⟩)
  · intro hz
    change z ∈ Submodule.span L (τ '' complete (-K) j) at hz
    induction hz using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x,hx,rfl⟩ := ht
      exact ⟨_,⟨_,G.sections_pure hx 1,rfl⟩,by simp [G.first]⟩
    | zero => exact ⟨_,⟨_,G.sections_zero K j,rfl⟩,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hx
      obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hy
      exact ⟨_,⟨_,G.sections_add hx hy,rfl⟩,by simp⟩
    | smul a x _ hx =>
      obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hx
      have ha : G.right a ∈ G.sections K 0 := by
        have h : (1 : X.F) ∈ complete (-K) 0 := Or.inr fun _ _ => by simp [ord]
        simpa using G.sections_pure h a
      have hx' := (G.sections_graded K).2 _ _ _ ha _ hx
      rw [zero_add] at hx'
      exact ⟨_,⟨_,hx',rfl⟩,by rw [map_mul, G.second, map_mul, hτ, Algebra.smul_def]⟩

def parameterField (L : IntermediateField k X.F) : Prop :=
  (∃ s : Finset X.F, IntermediateField.adjoin k (s : Set X.F) = L) ∧
  ∀ z : X.F, IsAlgebraic L z → z ∈ L

private theorem graphLocalization {R F : Type u} [CommRing R] [IsDomain R] [Field F]
    (μ : R →+* F) :
    ∃ (A : Type u) (_ : CommRing A) (ι : R →+* A) (ρ : A →+* F),
      Function.Injective ι ∧ (∀ x, ρ (ι x) = μ x) ∧
      (∀ x, ρ (ι x) ≠ 0 → IsUnit (ι x)) ∧
      ∀ a : A, ∃ z s, ρ (ι s) ≠ 0 ∧ a * ι s = ι z := by
  let I := RingHom.ker μ
  have hI : I.IsPrime := RingHom.ker_isPrime μ
  let A := Localization.AtPrime I
  have hμ : ∀ s : I.primeCompl, IsUnit (μ s) :=
    fun s => isUnit_iff_ne_zero.mpr s.property
  let ρ : A →+* F := IsLocalization.lift hμ
  have hρ (x : R) : ρ (algebraMap R A x) = μ x := IsLocalization.lift_eq hμ _
  refine ⟨A, inferInstance, algebraMap R A, ρ, IsLocalization.injective A
    I.primeCompl_le_nonZeroDivisors, hρ, ?_, ?_⟩
  · intro z hz
    rw [hρ] at hz
    exact IsLocalization.map_units A (⟨z,hz⟩ : I.primeCompl)
  · intro a
    obtain ⟨⟨z,s⟩,hs⟩ := IsLocalization.surj I.primeCompl a
    exact ⟨z,s,by rw [hρ]; exact s.property,hs⟩

-- @supports bir:graphData bir:coordinates
-- @proof bir:localGraph | 1250 | hard
/-- Localizing the tensor product of the function and parameter fields at
the multiplication kernel realizes the generic graph with residue field k(X). -/
theorem localGraph [IsAlgClosed k] (X : Variety k) (L : IntermediateField k X.F) :
    ∃ (A : Type u) (_ : CommRing A), Nonempty (GraphRing X L A) := by
  let R := X.F ⊗[k] L
  have : IsDomain R := tensorDomain k X.F L
  let μ : R →+* X.F := (AlgHom.liftEquiv k X.F L X.F L.val).toRingHom
  obtain ⟨A, hA, ι, ρ, hinj, hρ, hloc, hfrac⟩ :=
    graphLocalization (R := R) μ
  refine ⟨A, inferInstance, ⟨{
    left := ι.comp (Algebra.TensorProduct.includeLeftRingHom)
    right := ι.comp Algebra.TensorProduct.includeRight.toRingHom
    ρ := ρ
    tensor := ι
    pure := ?_
    inj := hinj
    first := ?_
    second := ?_
    localize := hloc
    fractions := hfrac }⟩⟩
  · intro x y
    change ι (x ⊗ₜ[k] y) = ι (x ⊗ₜ[k] (1 : L)) * ι ((1 : X.F) ⊗ₜ[k] y)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · intro x
    change ρ (ι (x ⊗ₜ[k] (1 : L))) = x
    rw [hρ]
    change x * L.val 1 = x
    rw [map_one,mul_one]
  · intro y
    change ρ (ι ((1 : X.F) ⊗ₜ[k] y)) = y.val
    rw [hρ]
    change (1 : X.F) * y.val = y.val
    exact one_mul _

private theorem GraphRing.param_eq (G : GraphRing X L A) (t : Fin b → L) :
    (fun i => G.right (t i) - G.left (G.ρ (G.right (t i)))) = G.w t := by
  funext i
  rw [G.second]
  rfl

-- @supports bir:graphData bir:coordinates
-- @proof bir:parameters | 1288 | hard
/-- A separating tuple on the parameter field gives regular parameters by
subtracting its values in k(X), even for inseparable generic fibres. -/
theorem graphParameters [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hL : parameterField L) (G : GraphRing X L A)
    (t : Fin b → L) (ht : PowerBasis t p) :
    IsRegularLocalRing A ∧ ringKrullDim A = b ∧
      Ideal.span (Set.range (G.w t)) = RingHom.ker G.ρ := by
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.mpr hL.1
  obtain ⟨hl,hn⟩ := Powers.graph_local G.tensor G.ρ G.inj G.localize G.fractions
  have hw := Powers.graph_kernel (k := k) hp G.left G.right G.tensor G.ρ G.pure G.first
    G.localize G.fractions t ht
  rw [G.param_eq t] at hw
  have hm := hw.trans (IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective G.ρ (fun x => ⟨_,G.first x⟩)))
  have htop (n : ℕ) : ∃ q > n, topMonomial (G.w t) q ∉ frobeniusIdeal (G.w t) q := by
    let e := n
    have he : n < p ^ e := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le n)
    obtain ⟨U,S,_,h₀,h₁⟩ := Powers.graph (k := k) hp G.left G.right G.tensor G.ρ
      G.pure G.first G.inj G.localize G.fractions t ht e e (AddMonoidHom.id _) (by simp)
    rw [G.param_eq t] at h₀ h₁
    refine ⟨_,he,fun h => ?_⟩
    have h' := h₁ 1
    rw [one_mul,h₀ _ h,map_one] at h'
    exact zero_ne_one h'
  obtain ⟨hr,hd⟩ := Parameters.regular _ hm htop
  exact ⟨hr,hd,hw⟩

private theorem tensorPoles (G : GraphRing X L A) (K : Divisor X) (z : X.F ⊗[k] L) :
    ∃ B : Divisor X, ∀ (m : ℕ) (t : X.F), t ≠ 0 →
      (∀ Q, B Q ≤ (ord Q t : ℝ) + m*(-K) Q) → G.left t * G.tensor z ∈ G.sections K m := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    by_cases hx : x = 0
    · exact ⟨0,fun m t _ _ => by simpa [hx] using G.sections_zero K m⟩
    obtain ⟨D,hD,_⟩ := principalExists x hx
    refine ⟨-D,fun m t ht h => ?_⟩
    have htx : t*x ∈ complete (-K) m := by
      apply (unroundedSectionTest _ _ _ _ (mul_ne_zero ht hx)).mpr
      intro Q _
      specialize h Q
      rw [Finsupp.neg_apply,hD.2] at h
      unfold ord at h ⊢
      rw [Scheme.ord_mul ht hx,Int.cast_add]
      linarith
    rw [G.pure, ← mul_assoc, ← map_mul]
    exact G.sections_pure htx y
  | add a b ha hb =>
    obtain ⟨D,hD⟩ := ha
    obtain ⟨E,hE⟩ := hb
    refine ⟨D ⊔ E,fun m t ht h => ?_⟩
    rw [map_add,mul_add]
    exact G.sections_add (hD _ _ ht (fun Q => ((show D ≤ D ⊔ E from le_sup_left) Q).trans (h Q)))
      (hE _ _ ht (fun Q => ((show E ≤ D ⊔ E from le_sup_right) Q).trans (h Q)))

private theorem finitePoles (G : GraphRing X L A) (K : Divisor X)
    (S : Set A) (hs : S.Finite) (h : S ⊆ Set.range G.tensor) :
    ∃ B : Divisor X, ∀ (m : ℕ) (t : X.F), t ≠ 0 →
      (∀ Q, B Q ≤ (ord Q t : ℝ) + m*(-K) Q) → ∀ z ∈ S, G.left t * z ∈ G.sections K m := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert z S _ _ ih =>
    obtain ⟨w,rfl⟩ := h (Set.mem_insert z S)
    obtain ⟨D,hD⟩ := tensorPoles G K w
    obtain ⟨E,hE⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) h)
    refine ⟨D ⊔ E, fun m t ht hcost x hx => ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hD _ _ ht (fun Q => ((show D ≤ D ⊔ E from le_sup_left) Q).trans (hcost Q))
    · exact hE _ _ ht (fun Q => ((show E ≤ D ⊔ E from le_sup_right) Q).trans (hcost Q)) x hx

-- @supports bir:graphData bir:trace
-- @proof bir:poleClearer | 1324 | hard
/-- One section clears the poles of all bounded parameter monomials at
once. It remains a unit at the generic graph. -/
theorem clearGraphPoles [IsAlgClosed k] {ε : ℝ} (h : Fano K d ε)
    (hr : 0 < r) (G : GraphRing X L A) (t : Fin b → L) (D : ℕ) :
    ∃ (l : ℕ) (z : A), G.ρ z ≠ 0 ∧ ∀ e : Fin b → ℕ, ∑ i, e i < D →
      z * monomial (G.w t) e ∈ G.sections K (l*r) := by
  let f (e : Fin b → Fin D) := monomial (G.w t) (fun i => (e i).val)
  have hw (i : Fin b) : G.w t i ∈ G.tensor.range := by
    have hu : G.right (t i) ∈ G.tensor.range :=
      ⟨(1 : X.F) ⊗ₜ[k] (t i),by rw [G.pure,map_one,one_mul]⟩
    have hv : G.left (t i).val ∈ G.tensor.range :=
      ⟨(t i).val ⊗ₜ[k] (1 : L),by rw [G.pure,map_one,mul_one]⟩
    exact G.tensor.range.sub_mem hu hv
  have hf : Set.range f ⊆ Set.range G.tensor := by
    rintro _ ⟨e,rfl⟩
    exact G.tensor.range.prod_mem fun i _ => G.tensor.range.pow_mem (hw i) _
  obtain ⟨B,hB⟩ := finitePoles G K _ (Set.finite_range f) hf
  have hlim : Tendsto (fun l : ℕ => l*r) atTop atTop := tendsto_atTop_mono
    (fun l => Nat.le_mul_of_pos_right l hr) tendsto_id
  obtain ⟨l,z,hz,he⟩ := (hlim.eventually (ampleDominates h.1 h.2.2.2.2.2.1 B)).exists
  refine ⟨l,G.left z,by rwa [G.first],fun e ho => hB _ _ hz he _ ?_⟩
  exact ⟨fun i => ⟨e i,lt_of_le_of_lt
    (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ho⟩,rfl⟩

/-- The specialization to the high component identifies the old factor with
the generic point of X and the parameter factor with the new constants. -/
structure GraphExtension (C : Diagonal K r) (y : C.Y.S) (G : GraphRing X L A) where
  a : A →+* C.Y.S.presheaf.stalk y
  first : C.Y.S.fromSpecStalk y ≫ C.π =
    Spec.map (CommRingCat.ofHom (a.comp G.left)) ≫ X.S.fromSpecStalk (genericPoint X.S)
  second : C.Y.S.fromSpecStalk y ≫ C.Y.toSpec ≫ Spec.map (CommRingCat.ofHom L.subtype) =
    Spec.map (CommRingCat.ofHom (a.comp G.right))
  localMap : ∀ x, a x ∈ IsLocalRing.maximalIdeal _ ↔ G.ρ x = 0

def GraphRing.kernelJets (G : GraphRing X L A) (K : Divisor X) (j v : ℕ) : Set A :=
  G.sections K j ∩ ((RingHom.ker G.ρ ^ v : Ideal A) : Set A)

-- @supports bir:graphData
-- @proof bir:graphJets | 1262 | research
/-- With generic length at most D, jet order at least Dv places the high
sections in the extended graph kernel of order v. The ideal comparison
takes place in the local ring of the component, before reduction. -/
theorem graphJetContainment [IsAlgClosed k] (C : Diagonal K r) (y : C.Y.S)
    (hL : parameterField L) (G : GraphRing X L A) (g : GraphExtension C y G)
    (D m v t : ℕ) (hd : 0 < D)
    (he : IsLocalRing.maximalIdeal _ ^ D ≤ (RingHom.ker G.ρ).map g.a)
    (hm : Cartier (m • C.L))
    (hv : ∀ z ∈ jets C.L C.x t m, Vanishes C.L m z y (D*v)) :
    ∀ z ∈ jets C.L C.x t m,
      ∃ w ∈ (Ideal.span (G.kernelJets K (m*r) v)).map g.a,
        algebraMap (C.Y.S.presheaf.stalk y) C.Y.S.functionField w = z := by
  let R := C.Y.S.presheaf.stalk y
  letI := GrowthBound.stalkScalar C.Y y
  letI : Algebra L A := G.right.toAlgebra
  let T := A ⊗[L] X.F
  let i := algebraMap A T
  let j := (Algebra.TensorProduct.includeRight : X.F →ₐ[L] T).toRingHom
  let α := g.a.comp G.left
  let β := algebraMap X.F R
  let ι := algebraMap R C.Y.S.functionField
  let τ := ι.comp α
  have hβ : C.Y.S.fromSpecStalk y ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom β) :=
    GraphChange.scalar_map C.Y y
  have heq (x : L) : g.a (algebraMap L A x) = β (algebraMap L X.F x) := by
    have he' := g.second
    rw [← Category.assoc,hβ,← Spec.map_comp] at he'
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Spec.map_injective he')) x).symm
  obtain ⟨p,hp⟩ := GraphChange.tensor_hom L g.a β heq
  have hpi : p.comp i = g.a := by
    apply RingHom.ext
    intro a
    change p (a ⊗ₜ[L] (1:X.F)) = _
    rw [hp,map_one,mul_one]
  have hpj : p.comp j = β := by
    apply RingHom.ext
    intro a
    change p ((1:A) ⊗ₜ[L] a) = _
    rw [hp,map_one,one_mul]
  obtain ⟨t',ht',ht''⟩ := GraphChange.extension_tensor G.left G.tensor G.pure
    (fun a => by
      obtain ⟨z,s,hs,hz⟩ := G.fractions a
      exact ⟨z,s,G.localize _ hs,hz⟩)
  have hflat : p.Flat :=
    GraphChange.flat_over_tensor C y p (i.comp G.left) j t' ht' ht''
      (by rw [← RingHom.comp_assoc,hpi]; exact g.first) (by rw [hpj]; exact hβ)
  have hcommon (c : k) : α (algebraMap k X.F c) = β (algebraMap k X.F c) := by
    unfold α
    rw [RingHom.comp_apply,GraphChange.common G.left G.right G.tensor G.pure]
    exact heq (algebraMap k L c)
  obtain ⟨θ,hθ,hθ'⟩ := GraphChange.ambient C y α β g.first hβ hcommon
  have hθ₀ (a b) : (ι.comp θ) (a ⊗ₜ[k] b) = algebraMap X.F C.Y.F a * τ b := by
    rw [RingHom.comp_apply,hθ',map_mul]
    exact congrArg (· * τ b) ((GrowthBound.stalkInclusion C.Y y).commutes a)
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  let σ : A →ₐ[L] X.F := { G.ρ with commutes' := G.second }
  have hgen : C.π y = genericPoint X.S := by
    let z : Spec (C.Y.S.presheaf.stalk y) := IsLocalRing.closedPoint (C.Y.S.presheaf.stalk y)
    rw [← show C.Y.S.fromSpecStalk y z = y from Scheme.fromSpecStalk_closedPoint,
      ← Scheme.Hom.comp_apply,g.first,Scheme.Hom.comp_apply]
    exact (congrArg (X.S.fromSpecStalk (genericPoint X.S))
      (Subsingleton.elim (α := PrimeSpectrum X.S.functionField)
        _ (IsLocalRing.closedPoint X.S.functionField))).trans Scheme.fromSpecStalk_closedPoint
  have : Infinite L := Infinite.of_injective (algebraMap k L) (algebraMap k L).injective
  have halg (x : X.F) (hx : IsAlgebraic L x) : x ∈ Set.range (algebraMap L X.F) :=
    ⟨⟨x,hL.2 x hx⟩,rfl⟩
  intro z hz
  by_cases h : z = 0
  · exact ⟨0,Ideal.zero_mem _,by rw [map_zero,h]⟩
  obtain ⟨s,b,hb,hs⟩ := GraphChange.full_sections C τ
    (GraphChange.fields C y α g.first) (ι.comp θ) hθ₀ (hι.comp hθ) m z hz.1 h
  let w := ∑ a ∈ s,G.left (b a) ⊗ₜ[L] a
  have hw : ι (p w) = z := by
    unfold w
    rw [map_sum,map_sum,hs]
    apply Finset.sum_congr rfl
    intro a _
    rw [hp,map_mul,mul_comm]
    exact congrArg (· * τ (b a)) ((GrowthBound.stalkInclusion C.Y y).commutes a)
  refine ⟨p w,?_,hw⟩
  unfold GraphRing.kernelJets
  rw [← hpi]
  refine GraphChange.powered halg G.left σ G.first p hflat
    (fun a ha => by rw [← RingHom.comp_apply,hpi]; exact (g.localMap a).mpr ha)
    v _ (G.sections_zero _ _) (fun _ hx _ hy => G.sections_add hx hy) s b
    (fun a ha c => G.sections_pure (hb a ha) c) ?_
  change p w ∈ (RingHom.ker G.ρ ^ v).map (p.comp i)
  rw [hpi,Ideal.map_pow]
  obtain ⟨f,⟨hf,U,hU,hf'⟩,u,hu,hu'⟩ := hv z hz
  obtain ⟨a,_,ha⟩ := Session1.ratio_unit C.normal (GraphChange.genericFrame C y hgen m)
    (show LocalEquation (m • C.L) y f from ⟨U,hU,hf,hf'⟩)
  have he' : p w = a*u := by
    apply hι
    change ι a = 1/f at ha
    change ι u = f*z at hu'
    rw [hw,map_mul,ha,hu',← mul_assoc,div_mul_cancel₀ _ hf,one_mul]
  rw [he']
  apply Ideal.mul_mem_left
  rw [pow_mul] at hu
  exact Ideal.pow_right_mono he v hu

-- @supports bir:graphData
-- @proof bir:primary | 1276 | research
/-- At a stable high jet component the descended kernel contains a power of
the maximal ideal, at some degree with order at least m times c divided by 2D. -/
theorem primaryGraphSystem [IsAlgClosed k] (C : Diagonal K r) (y : C.Y.S)
    (t : ℕ) (hy : componentAt (stableBase C.L C.x t) C.x y)
    (hL : parameterField L) (G : GraphRing X L A) (g : GraphExtension C y G)
    (D : ℕ) (hd : 0 < D)
    (he : IsLocalRing.maximalIdeal _ ^ D ≤ (RingHom.ker G.ρ).map g.a)
    (c : ℝ) (hc : 0 < c)
    (hv : ∀ m : ℕ, 0 < m → Cartier (m • C.L) → ∀ z ∈ jets C.L C.x t m,
      z ≠ 0 → Vanishes C.L m z y (⌊(m : ℝ)*c⌋₊ + 1)) :
    ∃ m v n : ℕ, 0 < m ∧ (m : ℝ)*(c/(2*D)) ≤ v ∧
      RingHom.ker G.ρ ^ n ≤ Ideal.span (G.kernelJets K (m*r) v) := by
  have hgen : C.π y = genericPoint X.S := by
    let z : Spec (C.Y.S.presheaf.stalk y) := IsLocalRing.closedPoint (C.Y.S.presheaf.stalk y)
    rw [← show C.Y.S.fromSpecStalk y z = y from Scheme.fromSpecStalk_closedPoint,
      ← Scheme.Hom.comp_apply,g.first,Scheme.Hom.comp_apply]
    exact (congrArg (X.S.fromSpecStalk (genericPoint X.S))
      (Subsingleton.elim (α := PrimeSpectrum X.S.functionField)
        _ (IsLocalRing.closedPoint X.S.functionField))).trans Scheme.fromSpecStalk_closedPoint
  obtain ⟨j,hj,hc',_⟩ := C.pull
  obtain ⟨N,hN,hstab⟩ := GraphChange.stable C.L C.x t hj hc'
  have ht : Tendsto (fun n : ℕ => (((n*N : ℕ):ℝ)*c/D)) atTop atTop := by
    have hm : Tendsto (fun n : ℕ => n*N) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hN) tendsto_id
    exact ((tendsto_natCast_atTop_atTop.comp hm).atTop_mul_const hc).atTop_div_const
      (by exact_mod_cast hd)
  obtain ⟨l,hl,hle⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_ge_atTop 2))).exists
  let m := l*N
  let v := ⌊(m:ℝ)*c/D⌋₊
  have hm : 0 < m := Nat.mul_pos hl hN
  obtain ⟨hmc,hbase⟩ := hstab m hm (dvd_mul_left _ _)
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have hfloor : (v:ℝ) ≤ (m:ℝ)*c/D := Nat.floor_le (by positivity)
  have hlow : (m:ℝ)*(c/(2*D)) ≤ v := by
    have hv' : (m:ℝ)*c/D < (v:ℝ)+1 := Nat.lt_floor_add_one _
    have h' : (2:ℝ) ≤ m*c/D := hle
    rw [show (m:ℝ)*(c/(2*D)) = ((m:ℝ)*c/D)/2 by ring]
    linarith
  have hhigh : D*v ≤ ⌊(m:ℝ)*c⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_mul]; exact (le_div_iff₀' hD).mp hfloor)
  have hjet (z) (hz : z ∈ jets C.L C.x t m) : Vanishes C.L m z y (D*v) := by
    by_cases h : z = 0
    · obtain ⟨U,hU,h₁,h₂⟩ := GraphChange.genericFrame C y hgen m
      exact ⟨1,⟨h₁,U,hU,h₂⟩,0,Ideal.zero_mem _,by simp [h]⟩
    obtain ⟨u,hu,w,hw,hw'⟩ := hv m hm hmc z hz h
    exact ⟨u,hu,w,Ideal.pow_le_pow_right (Nat.le_succ_of_le hhigh) hw,hw'⟩
  rw [hbase] at hy
  have hjets := graphJetContainment C y hL G g D m v t hd he hmc hjet
  obtain ⟨n,hn⟩ := Loss.primary C.normal (GraphChange.genericFrame C y hgen m)
    (jets C.L C.x t m) (fun _ h => h.1) hy
  have hf : g.a.Flat := GraphChange.flat L.val C G.left G.right G.tensor G.pure
    (fun a => by
      obtain ⟨z,s,hs,hz⟩ := G.fractions a
      exact ⟨z,s,G.localize s hs,hz⟩) y g.a g.first g.second
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.mpr hL.1
  obtain ⟨hl,_⟩ := Powers.graph_local G.tensor G.ρ G.inj G.localize G.fractions
  have hker := IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective G.ρ (fun x => ⟨_,G.first x⟩))
  refine ⟨m,v,n,hm,hlow,GraphChange.descent g.a hf (fun z => by rw [← hker]; exact g.localMap z) _ _ ?_⟩
  rw [Ideal.map_pow]
  have hle : (RingHom.ker G.ρ).map g.a ≤ IsLocalRing.maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.mpr (fun z hz => (g.localMap z).mpr hz)
  refine (Ideal.pow_right_mono hle n).trans (hn.trans (Ideal.span_le.mpr ?_))
  rintro x ⟨z,hz,hx⟩
  obtain ⟨w,hw,hw'⟩ := hjets z hz
  rw [one_mul] at hx
  rwa [show x = w from FaithfulSMul.algebraMap_injective _ _ (hx.trans hw'.symm)]

private theorem GraphRing.sections_map (G : GraphRing X L A) (K : Divisor X)
    (T : X.F →+ X.F) (U : L →+ L) (S : A →+ A)
    (hS : ∀ x y, S (G.left x * G.right y) = G.left (T x) * G.right (U y))
    (i j : ℕ) (hT : T '' complete (-K) i ⊆ complete (-K) j) :
    S '' G.sections K i ⊆ G.sections K j := by
  rintro _ ⟨_,⟨n,a,b,ha,rfl⟩,rfl⟩
  exact ⟨n,fun l => T (a l),fun l => U (b l),
    fun l => hT ⟨_,ha l,rfl⟩,by simp only [map_sum,hS]⟩

-- @supports bir:coordinates
-- @proof bir:hasse | 1326 | hard
/-- Taking the Hasse coefficient of highest surviving multiorder in the
second factor kills the Frobenius ideal and preserves restricted sections. -/
theorem graphHasse [IsAlgClosed k] [CharP k p] (hp : p.Prime) (K : Divisor X)
    (G : GraphRing X L A) (hL : parameterField L) (t : Fin b → L) (ht : PowerBasis t p)
    (e : ℕ) :
    ∃ H : A →+ X.F, (∀ j, H '' G.sections K j ⊆ G.ρ '' G.sections K j) ∧
      (∀ z ∈ frobeniusIdeal (G.w t) (p^e), H z = 0) ∧
      ∀ z, H (z * topMonomial (G.w t) (p^e)) = G.ρ z := by
  obtain ⟨U,S,hS,h₀,h₁⟩ := Powers.graph (k := k) hp G.left G.right G.tensor G.ρ
    G.pure G.first G.inj G.localize G.fractions t ht e e (AddMonoidHom.id _) (by simp)
  rw [G.param_eq t] at h₀ h₁
  refine ⟨G.ρ.toAddMonoidHom.comp S,fun j => ?_,h₀,h₁⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨S z,G.sections_map K _ _ _ hS j j (by simp) ⟨_,hz,rfl⟩,rfl⟩

-- @supports bir:coordinates
-- @proof bir:productTrace | 1333 | hard
/-- The product of a Frobenius-linear map on k(X) with coordinate trace on
the parameter field localizes to the graph. Its residue on the socle agrees
with the original map, and it respects the indicated graded pieces. -/
theorem graphProductTrace [IsAlgClosed k] [CharP k p] (hp : p.Prime) (K : Divisor X)
    (G : GraphRing X L A) (hL : parameterField L) (t : Fin b → L) (ht : PowerBasis t p)
    (e : ℕ) (T : X.F →+ X.F) (hf : ∀ a z, T (a^(p^e)*z) = a*T z)
    (hs : ∀ j, T '' complete (-K) (p^e*(j+1)-1) ⊆ complete (-K) j) :
    ∃ S : A →+ A, (∀ j, S '' G.sections K (p^e*(j+1)-1) ⊆ G.sections K j) ∧
      (∀ z ∈ frobeniusIdeal (G.w t) (p^e), G.ρ (S z) = 0) ∧
      ∀ z, G.ρ (S (z * topMonomial (G.w t) (p^e))) = T (G.ρ z) := by
  obtain ⟨U,S,hS,h₀,h₁⟩ := Powers.graph (k := k) hp G.left G.right G.tensor G.ρ
    G.pure G.first G.inj G.localize G.fractions t ht e 0 T (by simpa using hf)
  rw [G.param_eq t] at h₀ h₁
  exact ⟨S,fun j => G.sections_map K _ _ _ hS _ _ (hs j),h₀,h₁⟩

/-- On the possibly singular Fano source, trace is tested for perfect
pairing only in the regular locus. The statement for global sections uses
the height-one tests on this locus. -/
def RegularTrace (K : Divisor X) (q : ℕ) (T : X.F →+ X.F) : Prop :=
  (∀ z t, T (z^q*t) = z*T t) ∧
  (∀ j, T '' complete (-K) (q*(j+1)-1) ⊆ complete (-K) j) ∧
  ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x) →
    ∀ t, LocalEquation K x t →
      let R := X.S.presheaf.stalk x
      let a := algebraMap R X.S.functionField
      (∀ u : R, T (t^(q-1)*a u) ∈ Set.range a) ∧
      (∀ u : R, u ∉ Ideal.span {z : R | ∃ y ∈ IsLocalRing.maximalIdeal R, z = y^q} →
        ∃ v : R, T (t^(q-1)*a (v*u)) = 1)

-- @supports bir:trace bir:main
-- @proof bir:coordinates | 1336 | hard
/-- A canonical frame gives absolute traces on the function field which
are perfect on the regular locus and admit the required graph coordinates
for every Frobenius power. -/
theorem buildCoordinates [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hk : IsCanonical K) (G : GraphRing X L A)
    (hL : parameterField L) (t : Fin b → L) (ht : PowerBasis t p) :
    ∃ T : ℕ → X.F →+ X.F, ∀ e, RegularTrace K (p^e) (T e) ∧
      TraceCoordinates (G.w t) G.ρ (G.sections K) (p^e) (T e) := by
  have := X.locallyFiniteType
  obtain ⟨n,hd,ω,hω,hK⟩ := hk
  let D : Comparison.Frame X n := ⟨hd,ω,hω,K,hK⟩
  have hK' : IntegralDiv K := by
    intro P
    obtain ⟨m,hm,_⟩ := hK P
    exact ⟨m,hm⟩
  have hex (e : ℕ) : ∃ T : X.F →+ X.F, RegularTrace K (p^e) T := by
    by_cases he : e = 0
    · subst e
      rw [pow_zero]
      refine ⟨AddMonoidHom.id _,by simp,by simp,fun x _ f _ => ?_⟩
      refine ⟨fun r => ⟨r,by simp⟩,fun r hr => ?_⟩
      have hu : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp
        (fun h => hr (Ideal.subset_span ⟨r,h,(pow_one _).symm⟩))
      obtain ⟨v,hv⟩ := hu.exists_left_inv
      exact ⟨v,by simp [hv]⟩
    have hpos := Nat.pos_of_ne_zero he
    obtain ⟨x,_,hs,hc⟩ := Operator.closed_regular (X := X) (genericPoint X.S)
      (inferInstanceAs (IsRegularLocalRing X.F))
    obtain ⟨T,hT⟩ := BB.rationalOperator hp D e hpos x hs hc
    have hr := Operator.pairing hx hp D e hpos T hT
    refine ⟨T,hT.1,?_,hr⟩
    exact absoluteTraceAtPrimes K hK' _ (pow_pos hp.pos e) hx T hT.1 (fun P f hf => by
      have := primeStalkDVR hx P
      exact (hr P.val inferInstance f hf).1)
  choose T hT using hex
  refine ⟨T,fun e => ⟨hT e,?_⟩⟩
  obtain ⟨H,hH,hH₀,hH₁⟩ := graphHasse hp K G hL t ht e
  obtain ⟨S,hS,hS₀,hS₁⟩ := graphProductTrace hp K G hL t ht e _ (hT e).1 (hT e).2.1
  exact ⟨H,S,hH,hS,fun z hz => ⟨hH₀ z hz,hS₀ z hz⟩,fun z => ⟨hH₁ z,hS₁ z⟩⟩

-- @supports bir:trace
-- @proof bir:socle | 1314 | hard
/-- A longest surviving product of primary jets can be moved into the
socle by multiplying by a parameter monomial of degree less than D. -/
theorem longestProduct {F : Type u} [Field F] (w : Fin b → A) (ρ : A →+* F)
    (R : ℕ → Set A) (c : ℝ) (hc : 0 < c) (G : GraphData w ρ R r c)
    (q : ℕ) (hq : 0 < q) (hd : 0 < G.D) :
    ∃ (m : ℕ) (s : Fin m → A) (a : Fin b → ℕ) (z : A),
      (∀ i, s i ∈ G.J) ∧ m*G.a ≤ b*(q-1) ∧ ∑ i, a i < G.D ∧
      ρ z ≠ 0 ∧ (∏ i, s i) * monomial w a - z * topMonomial w q ∈ frobeniusIdeal w q := by
  have := G.reg
  have hw : Ideal.span (Set.range w) = IsLocalRing.maximalIdeal A :=
    G.parameters.trans (IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective ρ G.surj))
  let I := frobeniusIdeal w q
  let S : Set ℕ := {m | ∃ s : Fin m → A, (∀ i, s i ∈ G.J) ∧ (∏ i, s i) ∉ I}
  have h₀ : S.Nonempty := by
    refine ⟨0,Fin.elim0,fun i => i.elim0,?_⟩
    rw [Finset.prod_of_isEmpty]
    intro h1
    apply Parameters.box_top_nonzero w hw G.dim hq
    simpa using I.mul_mem_left (topMonomial w q) h1
  have hbound (m : ℕ) (hm : m ∈ S) : m*G.a ≤ b*(q-1) := by
    obtain ⟨s,hs,h⟩ := hm
    by_contra! hb
    apply h (Parameters.power_le_frobenius w _ _ hb ?_)
    rw [G.parameters, Nat.mul_comm, pow_mul]
    simpa using (Ideal.prod_mem_prod (s := Finset.univ) (x := s)
      (I := fun _ => RingHom.ker ρ ^ G.a) (fun i _ => (G.jets (hs i)).2))
  have ha : 0 < G.a := Nat.cast_pos (α := ℝ) |>.mp <|
    (mul_pos (Nat.cast_pos.mpr G.pos) hc).trans_le G.slope
  have hbd : BddAbove S := ⟨b*(q-1),fun m hm =>
    (Nat.le_mul_of_pos_right m ha).trans (hbound m hm)⟩
  let m := sSup S
  have hm : m ∈ S := Nat.sSup_mem h₀ hbd
  obtain ⟨s,hs,h⟩ := hm
  have hstop (y : A) (hy : y ∈ Ideal.span G.J) : (∏ i, s i) * y ∈ I := by
    unfold Ideal.span at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      by_contra hn
      have hmm : m+1 ∈ S := by
        refine ⟨Fin.cons x s,?_,?_⟩
        · exact Fin.cases (by simpa) (fun i => by simpa using hs i)
        · rwa [Fin.prod_univ_succ,Fin.cons_zero,mul_comm]
      exact Nat.not_succ_le_self _ (le_csSup hbd hmm)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact I.add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul,mul_left_comm]; exact I.mul_mem_left _ hx
  obtain ⟨a,u,hu,_,_,ht⟩ := Parameters.socle w hw h
  refine ⟨m,s,_,u,hs,hbound m (Nat.sSup_mem h₀ hbd),?_,(hu.map ρ).ne_zero,ht⟩
  by_contra! hn
  apply Parameters.socle_survives w hw G.dim hq hu ht
  apply hstop _ (G.primary _)
  rw [← G.parameters]
  exact Ideal.pow_le_pow_right hn (Parameters.monomial_mem _ _)

private theorem gradedProduct {R : ℕ → Set A} (hR : Multiplicative R)
    {n j : ℕ} (s : Fin n → A) (hs : ∀ i, s i ∈ R j) :
    (∏ i, s i) ∈ R (n*j) := by
  induction n with
  | zero => simpa using hR.1
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Nat.succ_mul]
    exact hR.2 _ _ _ (ih (fun i => s i.castSucc) (fun i => hs _)) _ (hs _)

/-- Apply the Hasse and trace coordinates to the same cleared socle product.
This calculation works separately for each power for which coordinates exist. -/
theorem traceFromProduct {F : Type u} [Field F] {w : Fin b → A} {ρ : A →+* F}
    {R : ℕ → Set A} {c : ℝ} (hc : 0 < c) (G : GraphData w ρ R r c)
    {q : ℕ} (hq : 0 < q) {T : F →+ F} (ht : TraceCoordinates w ρ R q T) :
    ∃ (m : ℕ) (P z : A), P ∈ R (m*r) ∧ ρ z ≠ 0 ∧ ρ z ∈ ρ '' R (m*r) ∧
      (m : ℝ) ≤ (b : ℝ)*(q-1 : ℕ)/c + G.l ∧ P - z * topMonomial w q ∈ frobeniusIdeal w q ∧
      ∀ i j : ℕ, i + m*r = q*(j+1)-1 → ∀ u ∈ ρ '' R i, T (ρ z * u) ∈ ρ '' R j := by
  have ha : 0 < G.a := Nat.cast_pos (α := ℝ) |>.mp <|
    (mul_pos (Nat.cast_pos.mpr G.pos) hc).trans_le G.slope
  have hd : 0 < G.D := by
    by_contra! hD
    have hj : Ideal.span G.J ≤ RingHom.ker ρ :=
      Ideal.span_le.mpr fun _ hx => Ideal.pow_le_self ha.ne' (G.jets hx).2
    have h1 : (1 : A) ∈ RingHom.ker ρ := hj (G.primary (by simp [Nat.eq_zero_of_le_zero hD]))
    simp [RingHom.mem_ker] at h1
  obtain ⟨n, s, a, z, hs, hn, ha', hz, hz'⟩ := longestProduct w ρ R c hc G q hq hd
  obtain ⟨v, hv, hv'⟩ := G.clears
  let P := (∏ i, s i) * (v * monomial w a)
  have hP : P ∈ R ((n*G.m+G.l)*r) := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact G.graded.2 _ _ _ (gradedProduct G.graded s (fun i => (G.jets (hs i)).1))
      _ (hv' a ha')
  have hcong : P - (v*z) * topMonomial w q ∈ frobeniusIdeal w q := by
    convert (frobeniusIdeal w q).mul_mem_left v hz' using 1
    dsimp [P]
    ring
  obtain ⟨H,S,hH,hS,h0,hT⟩ := ht
  refine ⟨n*G.m+G.l, P, v*z, hP, by rw [map_mul]; exact mul_ne_zero hv hz, ?_, ?_, hcong, ?_⟩
  · have h := (h0 _ hcong).1
    rw [map_sub, (hT _).1, sub_eq_zero] at h
    exact hH _ ⟨P,hP,h⟩
  · push_cast
    refine add_le_add_left ?_ _
    rw [le_div_iff₀ hc, mul_assoc]
    have hn' : (n : ℝ)*G.a ≤ (b : ℝ)*(↑(q-1 : ℕ) : ℝ) := by exact_mod_cast hn
    exact le_trans (mul_le_mul_of_nonneg_left G.slope (Nat.cast_nonneg n)) hn'
  · rintro i j hij _ ⟨x,hx,rfl⟩
    have hxP : P * x ∈ R (q*(j+1)-1) := by
      rw [← hij, Nat.add_comm]
      exact G.graded.2 _ _ _ hP _ hx
    refine ⟨S (P*x), hS _ ⟨_,hxP,rfl⟩, ?_⟩
    have h := (h0 _ ((frobeniusIdeal w q).mul_mem_right x hcong)).2
    rw [sub_mul, mul_right_comm (v*z), map_sub, map_sub, (hT _).2, sub_eq_zero, map_mul ρ (v*z) x] at h
    exact h

/-! ## Arithmetic, vanishing and the local cut -/

def markCount (ε : ℝ) (q : ℕ) := ⌊(1-ε/2)*((q : ℝ)-1)⌋₊

def mixedDeg {f : ℕ} (I : IntersectionForm X (f+1)) (H D : Divisor X) : ℝ :=
  I.value (Fin.cons D (fun _ => H))

def FrobeniusGenerated (D : Divisor X) (q : ℕ) : Prop :=
  ∀ x : X.S, let R := X.S.presheaf.stalk x
    ∀ t, LocalEquation D x t → ∀ u : R,
      ∃ (m : ℕ) (a : Fin m → R) (z : Fin m → X.F), (∀ i, z i ∈ complete D 1) ∧
        algebraMap R X.S.functionField u =
          ∑ i, (algebraMap R X.S.functionField (a i))^q * (t * z i)

def Survives (D : Divisor X) (q : ℕ) : Prop :=
  ∀ x : X.S, ∃ z : X.S.presheaf.stalk x,
    LocalEquation D x (algebraMap (X.S.presheaf.stalk x) X.S.functionField z) ∧
    z ∉ Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x), w = y^q}

structure DescentFrame (X : Variety k) (p f : ℕ) where
  infinite : Infinite k
  finite : ∃ b : ℕ, pRankBound k p b
  projective : IsHProjective X.toSpec
  I : IntersectionForm X (f+1)
  K : Divisor X
  H : Divisor X
  S : Divisor X
  canon : Cartier K
  ample : CanEmbed (complete H 1) H
  snc : ∀ x : X.S, SNCAt S x
  reduced : ∀ E : Prime X, S E = 0 ∨ S E = 1
  ε : ℚ
  δ : ℚ
  margin : 0 < ε ∧ ε < 1
  small : 0 < δ ∧ δ < 1 ∧ (δ : ℝ) * mixedDeg I H H < ε/4

variable {f h l : ℕ}

def VanishingSlopes (F : DescentFrame X p f) (J : Divisor X) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ f+1 →
    AbsoluteAmple (J - F.K - (1+(i : ℝ)+F.δ) • F.H - (1-(F.ε : ℝ)/2) • F.S)

-- @supports bir:constructStep
-- @proof bir:residues | 1670 | standard
/-- Once the trace degree consumes at most half the available lower degree,
the remainder has an expression with bounded large residue and arbitrarily
large product exponent at most q. -/
theorem chooseResidue (h' r N T : ℕ) (hh : h' < h) (hp : 0 < h') :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, 2*(m*r) ≤ q*h' →
      ∃ t u : ℕ, T ≤ t ∧ t < T+h ∧ N ≤ u ∧ u ≤ q ∧
        q*(h'+1) = m*r + t + u*h + 1 := by
  have hh' : 0 < h := hp.trans hh
  filter_upwards [eventually_ge_atTop (T + 1 + N*h)] with q hq
  intro m hm
  let w := q*(h'+1) - (m*r + T + 1)
  have hw : N*h ≤ w := by unfold w; rw [Nat.mul_add, Nat.mul_one]; omega
  have hwh : w ≤ q*h := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left q hh)
  refine ⟨T + w%h, w/h, Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hh') _,
    (Nat.le_div_iff_mul_le hh').mpr hw, ?_, ?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self w h).trans hwh) hh'
  · have hs := Nat.mod_add_div w h
    rw [Nat.mul_comm h _] at hs
    unfold w at *
    rw [Nat.mul_add, Nat.mul_one] at *
    omega

-- @supports bir:constructStep
-- @proof bir:cutCost | 1684 | standard
/-- The signed division cost after a degree step is bounded by the rounded
marking and the two effective section errors. This uses the approximation
margin and the sign of the old marking. -/
theorem cutCost (F : DescentFrame X p f) (D Γ γ : Divisor X)
    (hl : 0 < l) (hm : Γ ≤ (1-(F.ε : ℝ)) • F.S)
    (ha : l • (γ-Γ) ≤ ((F.ε : ℝ)/8) • F.S)
    (hs : h • Γ ≤ D) (hh : l < h) :
    ∀ᶠ q : ℕ in atTop, ∀ m r t u : ℕ, u ≤ q → q*(h-l+1) = m*r + t + u*h + 1 →
      ∀ P : Divisor X, u • D + P - (m*r+t) • F.K - q • (D - l • γ) ≤
        markCount F.ε q • F.S + (P - (m*r+t) • (F.K+Γ)) := by
  have hε : 0 < (F.ε : ℝ) := by exact_mod_cast F.margin.1
  have hε' : (F.ε : ℝ) < 1 := by exact_mod_cast F.margin.2
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (F.ε : ℝ))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with q hq hq'
  have hb : 4 < (q : ℝ) * F.ε :=
    (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hq))
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq'
  have hmark : ((q : ℝ)-1)*(1-F.ε) + q*(F.ε/8) ≤ (markCount F.ε q : ℝ) := by
    unfold markCount
    linarith [Nat.lt_floor_add_one ((1-(F.ε : ℝ)/2)*((q : ℝ)-1))]
  intro m r t u hu he P E
  have he' : (q : ℝ) * ((h : ℝ) - l + 1) = m*r + t + u*h + 1 := by
    have hh' := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast [Nat.cast_sub hh.le] at hh'
    exact hh'
  have hS : 0 ≤ F.S E := by rcases F.reduced E with x|x <;> rw [x] <;> norm_num
  specialize hm E
  specialize ha E
  specialize hs E
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_add, Nat.cast_mul] at hm ha hs ⊢
  have hu' : (u : ℝ) ≤ q := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right hmark hS,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hq₁),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu'), congrArg (· * Γ E) he']

-- @supports bir:constructStep
-- @proof bir:enlargeCut | 1708 | hard
/-- A nonnegative integral divisor of degree at most m can be enlarged
to a member of mH by finite linear projection. -/
theorem enlargeCut (F : DescentFrame X p f) (m : ℕ) (E : Divisor X)
    (he : IntegralDiv E) (hp : 0 ≤ E) (hd : mixedDeg F.I F.H E ≤ m) :
    ∃ Z : Divisor X, E ≤ Z ∧ Cartier Z ∧ LinEq Z (m • F.H) := by
  have hreg : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x) := fun x => (F.snc x).1
  have hn := Pairing.normal hreg
  obtain ⟨deg,_,hdeg⟩ := Cost.monotone_degree hn F.projective hreg F.I F.H F.ample
  exact GrowthBound.enlargement hn F.projective hreg F.I F.ample deg hdeg m he hp
    (by rw [hdeg]; exact hd)

-- @supports bir:constructStep bir:sheaf
-- @proof bir:localCut | 1740 | hard
/-- For sufficiently large Frobenius powers every effective cut of the
prescribed small degree survives with the rounded SNC marking at every point. -/
theorem localCut [CharP k p] (hp : p.Prime) (F : DescentFrame X p f) :
    ∀ᶠ e : ℕ in atTop, ∀ Z : Divisor X, 0 ≤ Z → Cartier Z →
      LinEq Z (⌊(F.δ : ℝ)*(p:ℝ)^e⌋₊ • F.H) →
      Survives (markCount F.ε (p^e) • F.S + Z) (p^e) := by
  refine Eventually.of_forall fun e Z hZ _ hlin x => ?_
  let q := p^e
  let m := ⌊(F.δ : ℝ)*(p:ℝ)^e⌋₊
  let n := markCount F.ε q
  have hε : (0:ℝ) < F.ε := by exact_mod_cast F.margin.1
  have hε' : (F.ε:ℝ) < 1 := by exact_mod_cast F.margin.2
  have hδ : (0:ℝ) < F.δ := by exact_mod_cast F.small.1
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from pow_pos hp.pos _)
  have hmark : (n:ℝ) ≤ (1-(F.ε:ℝ)/2)*((q:ℝ)-1) :=
    Nat.floor_le (mul_nonneg (by linarith) (by linarith))
  have hhalf : (n:ℝ) ≤ (1-(F.ε:ℝ)/2)*q :=
    hmark.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hn : n < q := by
    exact_mod_cast (show (n:ℝ) < q by nlinarith)
  have hreg : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x) := fun x => (F.snc x).1
  have hnorm := Pairing.normal hreg
  let c := F.I.value (fun _ => F.H)
  have hc : c = mixedDeg F.I F.H F.H := by
    unfold c mixedDeg
    congr 1
    funext i
    exact Fin.cases (by simp) (fun _ => by simp) i
  have hc' : (F.δ : ℝ) * c < F.ε/4 := by rw [hc]; exact F.small.2.2
  have hpos : 0 ≤ c := by
    rw [hc]
    exact zero_le_one.trans
      (GrowthBound.mixedDegree hnorm F.projective hreg F.I F.ample F.ample)
  have hm : (m:ℝ) ≤ (F.δ : ℝ)*q := by
    rw [show q = p^e from rfl,Nat.cast_pow]
    exact Nat.floor_le (by positivity)
  have hcost : (m:ℝ)*c < ((q-n : ℕ):ℝ) := by
    rw [Nat.cast_sub hn.le]
    have h₁ := mul_le_mul_of_nonneg_right hm hpos
    have h₂ := mul_lt_mul_of_pos_right hc' (show (0:ℝ)<q by linarith)
    nlinarith
  obtain ⟨z,hz,he⟩ := hlin
  have hz' : z ∈ complete (m • F.H) 1 := by
    apply (unroundedSectionTest _ _ _ _ hz).mpr
    intro P _
    have := he P
    change (Z-m • F.H) P = _ at this
    rw [Finsupp.sub_apply] at this
    rw [Nat.cast_one,one_mul]
    have : 0 ≤ Z P := hZ P
    linarith
  obtain ⟨_,s,hs,_⟩ := F.ample
  obtain ⟨i,hi⟩ := hs.2.2.1 x
  obtain ⟨r,hr,h⟩ := Jets.order hnorm F.projective F.I (Nat.succ_pos _) hs x i hi m z hz' hz
  refine Jets.marking hp (F.snc x) F.reduced hn r ?_ (fun h' => hcost.not_ge (h _ h'))
  obtain ⟨hs₀,V,hV,hgen⟩ := hi
  rw [hr]
  refine ⟨V,hV,div_ne_zero hz (pow_ne_zero _ hs₀),fun P hP => ?_⟩
  have h₁ := he P
  change (Z-m • F.H) P = _ at h₁
  rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul] at h₁
  have h₂ := hgen P hP
  rw [Nat.cast_one,one_mul] at h₂
  rw [ord,Scheme.ord_div _ hz (pow_ne_zero _ hs₀),Scheme.ord_pow,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  unfold ord at h₁ h₂
  linarith only [h₁,congrArg (fun a : ℝ => (m:ℝ)*a) h₂]

-- @supports bir:constructStep bir:sheaf
-- @proof bir:regularity | 1761 | research
/-- Ample rational slopes give generation after twisting the trace source
down by H. The finite residue twists allow the same lower exponent for every
cut in the specified linear system. -/
theorem generateTraceSource [CharP k p] (hp : p.Prime) (F : DescentFrame X p f)
    (J : Divisor X) (hj : Cartier J) (ha : VanishingSlopes F J) :
    ∀ᶠ e : ℕ in atTop, ∀ Z : Divisor X, Cartier Z →
      LinEq Z (⌊(F.δ : ℝ)*(p:ℝ)^e⌋₊ • F.H) →
      FrobeniusGenerated
        (cutTrace F.K J F.S Z (p^e) (markCount F.ε (p^e)) - (p^e) • F.H) (p^e) := by
  have hreg : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x) := fun x => (F.snc x).1
  have hn := Pairing.normal hreg
  have hS : Cartier F.S := by
    apply Session1.cartier_of_frames
    intro x
    obtain ⟨_,n,t,_,_,j,hj,ht⟩ := F.snc x
    obtain ⟨I,hI⟩ := Jets.snc_equation F.reduced t j hj ht 1
    exact ⟨_,by simpa only [one_smul] using hI⟩
  obtain ⟨n,s,hs,_⟩ := F.ample
  let d := f+1
  obtain ⟨B,hB⟩ := Generation.free_of_frobenius hn F.I.dimension hs
  let c := 1-(F.ε:ℝ)/2
  let A := J-F.K-(1+(d:ℝ)+F.δ) • F.H-c • F.S
  have hA : AbsoluteAmple A := ha d (Nat.succ_pos _) le_rfl
  let m (q : ℕ) := ⌊(F.δ:ℝ)*q⌋₊
  let u (q : ℕ) := markCount F.ε q
  let D (q : ℕ) := F.K - q • F.K + q • J - u q • F.S - m q • F.H - q • F.H - (d*q+B) • F.H
  have hD (q : ℕ) : Cartier (D q) :=
    Generation.cartier_sub (Generation.cartier_sub (Generation.cartier_sub
      (Generation.cartier_sub (Session1.cartier_add
        (Generation.cartier_sub F.canon (Generation.cartier_nat F.canon _))
        (Generation.cartier_nat hj _)) (Generation.cartier_nat hS _))
        (Generation.cartier_nat hs.1 _)) (Generation.cartier_nat hs.1 _))
        (Generation.cartier_nat hs.1 _)
  let C := (F.K ⊔ -F.K) + ((B:ℝ)+1) • (F.H ⊔ -F.H) + (2:ℝ) • (F.S ⊔ -F.S)
  have hC (q : ℕ) (P : Prime X) : |D q P - q*A P| ≤ C P := by
    have he : D q P - q*A P =
        (F.K P + ((F.δ:ℝ)*q-m q-B)*F.H P) + (c*q-u q)*F.S P := by
      simp only [D,A,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,
        smul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
      ring
    have hδ : (0:ℝ) < F.δ := by exact_mod_cast F.small.1
    have hε : (0:ℝ) < F.ε := by exact_mod_cast F.margin.1
    have hε' : (F.ε:ℝ) < 1 := by exact_mod_cast F.margin.2
    have hm : |(F.δ:ℝ)*q-m q-B| ≤ (B:ℝ)+1 := by
      unfold m
      apply abs_le.mpr
      constructor <;> linarith only [Nat.floor_le (show 0 ≤ (F.δ:ℝ)*q by positivity),
        Nat.lt_floor_add_one ((F.δ:ℝ)*q),Nat.cast_nonneg (α := ℝ) B]
    have hu : |c*q-u q| ≤ 2 := by
      by_cases hq : q = 0
      · have hu : u 0 = 0 := Nat.floor_eq_zero.mpr (by rw [Nat.cast_zero]; linarith)
        simp [hq,hu]
      have hq' : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq
      have h₀ : 0 ≤ c*((q:ℝ)-1) := mul_nonneg (by unfold c; linarith) (by linarith)
      have h₁ : (u q:ℝ) ≤ c*((q:ℝ)-1) := Nat.floor_le h₀
      have h₂ : c*((q:ℝ)-1) < (u q:ℝ)+1 := Nat.lt_floor_add_one _
      have h₃ : 0 ≤ c := by unfold c; linarith
      have h₄ : c ≤ 1 := by unfold c; linarith
      exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,h₄])
    rw [he]
    simp only [C,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sup_apply,Finsupp.neg_apply,
      smul_eq_mul,← abs_eq_max_neg]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add le_rfl ?_)) ?_) <;> rw [abs_mul]
    · exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hlim := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  filter_upwards [hlim.eventually (Generation.ample_shift hn hA D hD C hC)] with e he Z _ hZ
  let q := p^e
  have hz : LinEq Z (m q • F.H) := by simpa only [m,q,Nat.cast_pow] using hZ
  obtain ⟨z,hz⟩ := hz
  apply hB q (pow_pos hp.pos _) _
  have h := he.principal hz
  have heq : cutTrace F.K J F.S Z q (u q) - q • F.H - (d*q+B) • F.H =
      D q - (Z-m q • F.H) := by
    unfold D cutTrace
    rw [sub_smul,one_zsmul,natCast_zsmul]
    abel
  rw [heq]
  exact h

def ControlledSeries (F : DescentFrame X p f) (V : ℕ → Set X.F) (Γ : Divisor X)
    (r : ℕ) (C : ℝ) : Prop :=
  (∀ᶠ j : ℕ in atTop, ∃ z ∈ V j, z ≠ 0) ∧
    ∀ j, ∀ z ∈ V j, z ≠ 0 → ∃ R : Divisor X,
      Principal (R + j • (F.K+Γ)) z ∧ 0 ≤ R ∧ mixedDeg F.I F.H R ≤ C*j/r

theorem signOfEmbedding (V : Set X.F) (K D Γ : Divisor X) (h : ℕ)
    (hemb : CanEmbed V (embeddingDiv K D h))
    (he : ∀ z ∈ V, z ≠ 0 → ∀ E : Prime X, (h : ℝ) * (K+Γ) E ≤ (ord E z : ℝ)) :
    h • Γ ≤ D := by
  obtain ⟨n, s, ⟨_, _, generates, _⟩, sub⟩ := hemb
  intro E
  obtain ⟨i, hi, V, hV, eqn⟩ := generates E.val
  have h₁ := eqn E hV
  have h₂ := he (s i) (sub ⟨i, rfl⟩) hi E
  simp only [embeddingDiv, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply,
    Finsupp.add_apply, nsmul_eq_mul, Nat.cast_one] at h₁ h₂ ⊢
  linarith

def TraceSupply (F : DescentFrame X p f) (V : ℕ → Set X.F) (r : ℕ) (η : ℝ) : Prop :=
  ∀ᶠ e : ℕ in atTop, ∃ (m : ℕ) (α : X.F) (T : X.F →+ X.F),
    (m : ℝ) ≤ η*(p:ℝ)^e ∧ α ≠ 0 ∧ α ∈ V (m*r) ∧ PerfectTrace F.K (p^e) T ∧
    ∀ i j : ℕ, i + m*r = p^e*(j+1)-1 → ∀ z ∈ V i, T (α*z) ∈ V j

-- @supports bir:main
-- @proof bir:lastDegree | 1788 | standard
/-- Every free restricted embedding forces the degree of a section error
to be at least one. This excludes a final degree with C times h less than r. -/
theorem excludeLastDegree (F : DescentFrame X p f) (V : ℕ → Set X.F)
    (Γ D : Divisor X) (C : ℝ) (hr : 0 < r) (hv : ControlledSeries F V Γ r C)
    (he : CanEmbed (V h) (embeddingDiv F.K D h)) :
    (r : ℝ) ≤ C*h := by
  have hreg : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x) := fun x => (F.snc x).1
  have hn := Pairing.normal hreg
  obtain ⟨deg,hmono,hdeg⟩ := Cost.monotone_degree hn F.projective hreg F.I F.H F.ample
  have hm : h • Γ ≤ D := by
    refine signOfEmbedding _ _ _ _ _ he ?_
    intro z hz hz0 E
    obtain ⟨R,hp,hR,_⟩ := hv.2 h z hz hz0
    have he' := hp.2 E
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at he'
    exact le_trans (le_add_of_nonneg_left (hR E)) he'.le
  obtain ⟨n,s,hs,hV⟩ := he
  obtain ⟨i,hi⟩ := hs.2.2.1 (genericPoint X.S)
  obtain ⟨R,hp,hR,hC⟩ := hv.2 h _ (hV (Set.mem_range_self i)) hi.1
  let J := embeddingDiv F.K D h
  let L := -(R + h • (F.K + Γ))
  have hl : Principal L (s i)⁻¹ := by
    refine ⟨inv_ne_zero hi.1,fun P => ?_⟩
    unfold L
    rw [Finsupp.neg_apply,hp.2,ord,ord,Scheme.ord_inv,Int.cast_neg]
  have ht : CanEmbed (complete (J-L) 1) (J-L) := by
    have hb := twistEmbedding hl hs
    refine ⟨n,_,hb,?_⟩
    rintro _ ⟨a,rfl⟩
    exact (hb.2.1 a).2
  have hle : J - L ≤ R := by
    unfold J L embeddingDiv
    rw [sub_neg_eq_add,smul_add]
    exact le_trans (le_of_eq (show -(h • F.K) - D + (R + (h • F.K + h • Γ)) =
      R + (h • Γ - D) by abel)) (add_le_of_nonpos_right (sub_nonpos.mpr hm))
  have hd : 1 ≤ deg (J-L) := by
    rw [hdeg]
    exact GrowthBound.mixedDegree hn F.projective hreg F.I F.ample ht
  have h₁ : 1 ≤ deg R := hd.trans (hmono hle)
  rw [hdeg] at h₁
  have h₂ := (le_div_iff₀ (show (0 : ℝ) < r by exact_mod_cast hr)).mp (h₁.trans hC)
  simpa using h₂

/-! ## Separating the two parts of the jet calculation -/

-- @supports bir:orders
-- @proof bir:taylor | 1101 | standard
/-- The inverse Taylor recursion pays for the extra pole of a derivative
of order at least two from the sum of the Jacobian and hyperplane orders. -/
theorem taylorPoleCost (d c j h : ℤ) (hd : 2 ≤ d) (hc : 2 ≤ c)
    (hj : 0 ≤ j) (hh : 0 ≤ h) :
    j + (d-3)*h + (c+1)*h ≤ (c-1)*(j+d*h) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc)
    (add_nonneg hj (mul_nonneg (sub_nonneg.mpr hd) hh)),
    mul_nonneg (sub_nonneg.mpr hc) hh]

-- @supports bir:orders
-- @proof bir:hasseSeparation | 1114 | research
/-- A high jet of exact component order a supplies a lower jet nonvanishing
at that component, after the pole correction. Hence the low stable base
condition forces the strict order inequality. -/
theorem separateComponent [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    {ε : ℝ} (h : Fano K d ε) (hr : FirstDegree K r) (hd : 2 ≤ d)
    (C : Diagonal K r) (y : C.Y.S) (B t m a : ℕ)
    (hy : C.x ∈ closure ({y} : Set C.Y.S)) (hm : 0 < m) (hq : Cartier (m • C.L))
    (s : C.Y.F) (hs : s ∈ jets C.L C.x t m) (hne : s ≠ 0)
    (ha : Vanishes C.L m s y a) (ha' : ¬ Vanishes C.L m s y (a+1))
    (hb : B*(m+2*a*(2*d+1)) + a ≤ m*t) :
    ∃ m' : ℕ, 0 < m' ∧ Cartier (m' • C.L) ∧
      ∃ z ∈ jets C.L C.x B m', GeneratesAt C.L m' z y := by
  exact Hasse.separate hp h hr hd C y B t m a hy hm hq s hs hne ha ha' hb

-- @supports bir:orders
-- @proof bir:multiplicity | 1151 | research
/-- The loss of top moving degree bounds the component degree times the
appropriate power of the generic vanishing order, by the multiplicity
of the primary ideal in the regular local ring. -/
theorem jetMultiplicity [Infinite k] (L : Divisor X) (x y : X.S)
    (hp : IsHProjective X.toSpec) (hn : IsNormal X.S)
    (hd : topologicalKrullDim X.S = d) (hf : topologicalKrullDim (closure ({y} : Set X.S)) = f)
    (hs : IsRegularLocalRing (X.S.presheaf.stalk y)) (ha : AbsoluteAmple L)
    (t m a : ℕ) (hm : 0 < m) (hc : Cartier (m • L))
    (V D v : ℝ) (hv : Volume L d V) (hcdeg : DegreeAt L y f v)
    (hdeg : MovingDegree X (jets L x t m) d D)
    (hy : componentAt {z | ∀ s ∈ jets L x t m, ¬ GeneratesAt L m s z} x y)
    (ho : ∀ s ∈ jets L x t m, Vanishes L m s y a) :
    (m : ℝ)^f * v * (a : ℝ)^(d-f) ≤ (m : ℝ)^d * V - D := by
  exact Loss.multiplicity L x y hp hn hd hf ha t m a hm hc V D v hv hcdeg hdeg hy ho

/-! ## The descent and uniformity arguments -/

-- @supports bir:deg
-- @proof bir:perfectClosure | 1209 | hard
/-- If the nilradical after extending scalars is killed by Q-th powers,
membership in the reduced ideal is tested by membership of the Q-th power
in the extended ideal, in every polynomial degree. -/
theorem radicalPower {n : ℕ} (I : Ideal (Poly n k)) (Q : ℕ) (hq : 0 < Q)
    (h : ∀ z : Poly n k, IsNilpotent (Ideal.Quotient.mk I z) →
      (Ideal.Quotient.mk I z)^Q = 0) (g : Poly n k) :
    g ∈ I.radical ↔ g^Q ∈ I := by
  constructor
  · rintro ⟨n, hn⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow]
    exact h g ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  · exact fun h => ⟨Q, h⟩

-- @supports bir:deg bir:graphData
-- @proof bir:fieldIntersection | 1228 | hard
/-- Intersection of the field of definition of the reduced component
with the original function field contains all Q-th powers. The resulting
extension degree is bounded by the Q-rank of the parameter field. -/
theorem parameterIntersection {E : Type u} [Field E] [Algebra k E]
    (P F : IntermediateField k E) (Q b : ℕ)
    (h : ∀ x : P, x.val ^ Q ∈ F)
    (hQ : ∃ s : Fin (Q^b) → P, ∀ z : P, ∃ c : Fin (Q^b) → P,
      z = ∑ i, c i ^ Q * s i) :
    ∃ s : Fin (Q^b) → P, ∀ z : P, ∃ c : Fin (Q^b) → ↥(P ⊓ F),
      z.val = ∑ i, (c i).val * (s i).val := by
  obtain ⟨s, hs⟩ := hQ
  refine ⟨s, fun z => ?_⟩
  obtain ⟨c, hc⟩ := hs z
  refine ⟨fun i => ⟨(c i).val ^ Q, pow_mem (c i).property Q, h (c i)⟩, ?_⟩
  have h' := congrArg P.subtype hc
  rw [map_sum] at h'
  simp only [map_mul, map_pow] at h'
  exact h'

-- @supports bir:regular
-- @proof bir:equationBound | 1367 | research
/-- A bound on projective degree gives bounded polynomial presentations
on all standard affine charts, uniformly over infinite fields. -/
theorem degreeToEquations (d : ℕ) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] [Infinite k] (X : Variety k)
      (n : ℕ) (H : Divisor X) (s : Fin n → X.F), IsHProjective X.toSpec →
      n ≤ d → EmbeddedDegree H s d → ∀ i, Equations
        (RingHom.ker (MvPolynomial.aeval (fun j => s j / s i) :
          Poly n k →ₐ[k] X.F).toRingHom) B := by
  obtain ⟨N,hN⟩ := EquationsBound.all_charts.{u} d
  exact ⟨N,fun k _ _ X n H s _ hn he => hN k X n H s hn he⟩

-- @supports bir:regular
-- @proof bir:graphBound | 1417 | hard
/-- On any fixed resolved graph a single multiple of its big pulled-back
hyperplane dominates the chosen embedding, and a common bound suffices for
all equations on the finitely many graph charts. -/
theorem singleGraphBound {Y : Variety k} {n m : ℕ}
    (a : Modification Y X) (hp : IsHProjective X.toSpec) (hy : IsNormal Y.S)
    (H : Divisor X) (s : Fin n → X.F) (he : Embedding H s)
    (G M : Divisor Y) (t : Fin m → Y.F) (ht : Embedding G t)
    (hm : RestrictsCartier a.f H M) (hx : IsNormal X.S) :
    ∃ B c : ℕ, BoundedGraph a s t B ∧ 0 < c ∧ c ≤ B ∧
      ∃ z ∈ complete (c • M - G) 1, z ≠ 0 := by
  obtain ⟨c,hc,hz⟩ := graphDomination a hx hy hm he G
  obtain ⟨B,hB,hg⟩ := ((eventually_ge_atTop c).and (eventuallyBoundedGraph a s t)).exists
  exact ⟨B,c,hg,hc,hB,hz⟩

/-! ## Compatibility of the generic fibre and the graph computation -/

-- @supports bir:graphData
-- @proof bir:extendGraph | 1251 | research
/-- The descended fibre over the parameter field identifies the local
graph after extension to the high component. The generic length bounds
the power of the maximal ideal contained in the extended graph ideal. -/
theorem extendParameterGraph [IsAlgClosed k] (C : Diagonal K r)
    (hL : parameterField L) (G : GraphRing X L A) (y : C.Y.S)
    (S : Variety L) (π : S.S ⟶ X.S) (e : X.F ≃+* S.F)
    (T : Scheme.{u}) (a : T ⟶ S.S) (i : T ⟶ C.Y.S) (z : T) (D : ℕ)
    (hk : π ≫ X.toSpec = S.toSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (hπ : S.S.fromSpecStalk (genericPoint S.S) ≫ π =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (he : ∀ x : L, e x.val = algebraMap L S.F x)
    (ht : IsPullback a (i ≫ C.Y.toSpec) S.toSpec (Spec.map (CommRingCat.ofHom L.subtype)))
    (hi : i ≫ C.π = a ≫ π) (hc : IsClosedImmersion i)
    (him : Set.range i = closure ({y} : Set C.Y.S)) (hz : i z = y)
    (hd : Module.length (T.presheaf.stalk z) (T.presheaf.stalk z) ≤ D) :
    ∃ g : GraphExtension C y G,
      IsLocalRing.maximalIdeal _ ^ D ≤ (RingHom.ker G.ρ).map g.a := by
  subst y
  let R := C.Y.S.presheaf.stalk (i z)
  letI := GrowthBound.stalkScalar C.Y (i z)
  let β := algebraMap X.F R
  let b := β.comp L.val.toRingHom
  obtain ⟨α,δ,hα,hc',h₁,h₂⟩ := GraphChange.maps C S π e T a i z hπ he ht hi hc him
  obtain ⟨j,hj,hb,hl⟩ := GraphChange.extend G.left G.right G.tensor G.ρ
    G.pure G.inj G.localize G.fractions α b (i.stalkMap z).hom δ hc'
    (fun x => by rw [G.first]; exact h₁ x) (fun x => by rw [G.second]; exact h₂ x)
  have hβ : C.Y.S.fromSpecStalk (i z) ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom β) :=
    GraphChange.scalar_map C.Y (i z)
  refine ⟨⟨j,by rw [hj]; exact hα,?_,hl⟩,?_⟩
  · rw [hb,← Category.assoc,hβ,← Spec.map_comp]
    rfl
  let I := (RingHom.ker G.ρ).map j
  have hle : I ≤ IsLocalRing.maximalIdeal R :=
    Ideal.map_le_iff_le_comap.mpr (fun x hx => (hl x).mpr hx)
  let q := Ideal.Quotient.mk I
  let v := Spec.map (CommRingCat.ofHom q) ≫ C.Y.S.fromSpecStalk (i z)
  have hm (x : L) : (q.comp α) x.val = (q.comp β) x.val := by
    change q (α x.val) = q (b x)
    rw [← hj,← hb,RingHom.comp_apply,RingHom.comp_apply,← sub_eq_zero,
      ← map_sub,← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker,map_sub,G.first,G.second,sub_self]
  obtain ⟨f,hf⟩ := GraphChange.through C S π e T a i hπ he ht hi v
    (q.comp α) (q.comp β)
    (by unfold v; rw [Category.assoc,hα,← Spec.map_comp_assoc]; rfl)
    (by unfold v; rw [Category.assoc,hβ,← Spec.map_comp]; rfl) hm
  exact GraphChange.graph_length i i.isClosedEmbedding.injective z D hd I hle f hf

-- @supports bir:constructStep bir:main
-- @proof bir:traceSupply | 1671 | hard
/-- Transport the graph trace formula to a regular generic model in its
compatible canonical frame. Every slope strictly larger than the codimension
divided by the jet slope eventually supplies the required traces. -/
theorem restrictedTraceSupply [CharP X.F p] [CharP A p] (hp : p.Prime)
    (hr : 0 < r) (G : GraphRing X L A) (s : Fin b → L)
    (c η : ℝ) (hc : 0 < c) (hη : (b : ℝ)/c < η)
    (hd : GraphData (G.w s) G.ρ (G.sections K) r c)
    (T : ℕ → X.F →+ X.F)
    (ht : ∀ e, TraceCoordinates (G.w s) G.ρ (G.sections K) (p^e) (T e))
    (W : Variety L) (F : DescentFrame W p f) (τ : X.F ≃+* W.F)
    (hτ : ∀ x : L, τ x.val = algebraMap L W.F x)
    (U : ℕ → W.F →+ W.F)
    (hu : ∀ e, PerfectTrace F.K (p^e) (U e) ∧ ∀ z, U e (τ z) = τ (T e z)) :
    TraceSupply F (RestrictedSeries K τ) r η := by
  have htend : Tendsto (fun e : ℕ => (p : ℝ)^e) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt)
  filter_upwards [htend.eventually (eventually_ge_atTop
    ((hd.l : ℝ) / (η - b/c)))] with e he
  obtain ⟨m, P, z, hP, hz, hα, hm, _, hmul⟩ :=
    traceFromProduct hc hd (pow_pos hp.pos e) (ht e)
  refine ⟨m, τ (G.ρ z), U e, hm.trans ?_, (map_ne_zero_iff τ τ.injective).mpr hz,
    ?_, (hu e).1, ?_⟩
  · have h₁ : (↑(p^e-1 : ℕ) : ℝ) ≤ (p : ℝ)^e := by exact_mod_cast Nat.sub_le (p^e) 1
    have h₂ := (div_le_iff₀ (sub_pos.mpr hη)).mp he
    have h₃ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg b)) hc.le
    rw [mul_comm (b : ℝ) ((p : ℝ)^e), mul_div_assoc ((p : ℝ)^e)] at h₃
    linarith only [h₂,h₃]
  · rw [← G.sections_image τ hτ]
    exact ⟨_,hα,rfl⟩
  · intro i j hij v hv
    rw [← G.sections_image τ hτ] at hv ⊢
    obtain ⟨u,hu',rfl⟩ := hv
    rw [← map_mul, (hu e).2]
    exact ⟨_,hmul i j hij u hu',rfl⟩

-- @supports bir:trace bir:main
-- @proof bir:graphData | 1280 | research
/-- The actual parameter graph supplies all the primary-jet and pole-clearing
data of the socle construction, with the loss of slope controlled by the
generic length bound D. -/
theorem buildGraphData [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    {ε : ℝ} (h : Fano K d ε) (hr : FirstDegree K r)
    (C : Diagonal K r) (y : C.Y.S) (t : ℕ)
    (hy : componentAt (stableBase C.L C.x t) C.x y)
    (hL : parameterField L) (G : GraphRing X L A) (g : GraphExtension C y G)
    (D : ℕ) (hd : 0 < D)
    (he : IsLocalRing.maximalIdeal _ ^ D ≤ (RingHom.ker G.ρ).map g.a)
    (c : ℝ) (hc : 0 < c)
    (hv : ∀ m : ℕ, 0 < m → Cartier (m • C.L) → ∀ z ∈ jets C.L C.x t m,
      z ≠ 0 → Vanishes C.L m z y (⌊(m : ℝ)*c⌋₊ + 1))
    (s : Fin b → L) (hs : PowerBasis s p) :
    Nonempty (GraphData (G.w s) G.ρ (G.sections K) r (c/(2*D))) := by
  obtain ⟨reg, dim, par⟩ := graphParameters hp hL G s hs
  obtain ⟨m, v, n, hm, hv', hn⟩ :=
    primaryGraphSystem C y t hy hL G g D hd he c hc hv
  obtain ⟨l, z, hz, hclear⟩ := clearGraphPoles h hr.1.1 G s n
  exact ⟨{
    localRing := reg.toIsLocalRing
    reg := reg
    surj := fun x => ⟨_,G.first x⟩
    parameters := par
    dim := dim
    graded := G.sections_graded K
    m := m
    pos := hm
    a := v
    slope := hv'
    J := G.kernelJets K (m*r) v
    jets := Set.Subset.rfl
    D := n
    primary := hn
    l := l
    clears := ⟨z,hz,hclear⟩ }⟩

private theorem cut_size {C η δ : ℝ} (hc : 0 < C) (hη : 0 < η)
    (hd : 2*C*η < δ) (hr : 0 < r) (T : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ m t : ℕ, (m : ℝ) ≤ η*q → t < T →
      C*(m*r)/r + C*t/r ≤ (⌊δ*q⌋₊ : ℝ) := by
  have hpos : 0 < δ - C*η := by linarith [mul_pos hc hη]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨N,hN⟩ := exists_nat_gt ((C*T/r + 1)/(δ - C*η))
  filter_upwards [eventually_ge_atTop N] with q hq m t hm ht
  have hb := (div_lt_iff₀ hpos).mp (hN.trans_le (Nat.cast_le.mpr hq))
  have ht' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr ht.le) hc.le) hr'.le
  rw [← mul_assoc,mul_div_cancel_right₀ _ hr'.ne']
  linarith only [hb,ht',mul_le_mul_of_nonneg_left hm hc.le,Nat.lt_floor_add_one (δ*q)]

-- @supports bir:step bir:main
-- @proof bir:constructStep | 1705 | research
/-- For a restricted series with the crepant degree bound and graph traces
of sufficiently small slope, the degree identity, marking inequality and
sheaf generation produce actual step data for arbitrarily large products. -/
theorem constructStep [CharP k p] (hp : p.Prime) (F : DescentFrame X p f)
    (V : ℕ → Set X.F) (Γ γ D : Divisor X) (C η : ℝ) (hc : 0 < C)
    (hr : 0 < r) (hl : 0 < l) (hh : l < h) (hη : 0 < η)
    (hs : 2*η*r ≤ (h-l : ℕ)) (hd : 2*C*η < F.δ)
    (hv : ControlledSeries F V Γ r C) (ht : TraceSupply F V r η)
    (hm : Γ ≤ (1-(F.ε : ℝ)) • F.S) (ha : l • (γ-Γ) ≤ ((F.ε : ℝ)/8) • F.S)
    (he : CanEmbed (V h) (embeddingDiv F.K D h))
    (hj : Cartier (embeddingDiv F.K (D-l • γ) (h-l)))
    (hslope : VanishingSlopes F (embeddingDiv F.K (D-l • γ) (h-l))) :
    ∀ N : ℕ, ∃ u ≥ N, StepData F.K D (D-l • γ) V p h (h-l) r u := by
  intro N
  have hreg : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x) := fun x => (F.snc x).1
  have hn := Pairing.normal hreg
  obtain ⟨deg,hmono,hdeg⟩ := Cost.monotone_degree hn F.projective hreg F.I F.H F.ample
  have hm' : h • Γ ≤ D := by
    refine signOfEmbedding _ _ _ _ _ he ?_
    intro z hz hz0 E
    obtain ⟨R,hp,hR,_⟩ := hv.2 h z hz hz0
    have he' := hp.2 E
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at he'
    exact le_trans (le_add_of_nonneg_left (hR E)) he'.le
  obtain ⟨T,hT⟩ := eventually_atTop.1 hv.1
  have htend : Tendsto (fun e : ℕ => p^e) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  let J := embeddingDiv F.K (D-l • γ) (h-l)
  obtain ⟨e,htrace,hres,hcost,hsize,hcut,hgen⟩ :=
    (ht.and ((htend.eventually (chooseResidue (h := h) (h-l) r N T
      (by omega) (by omega))).and
      ((htend.eventually (cutCost F D Γ γ hl hm ha hm' hh)).and
      ((htend.eventually (cut_size hc hη hd hr (T+h))).and
      ((localCut hp F).and (generateTraceSource hp F J hj hslope)))))).exists
  let q := p^e
  obtain ⟨m,α,A,hm,hα,hα',hA,hmap⟩ := htrace
  have hmq : (m : ℝ) ≤ η*q := by simpa only [q,Nat.cast_pow] using hm
  have hsmall : 2*(m*r) ≤ q*(h-l) := by
    have hh' : (2 : ℝ)*(m*r) ≤ q*(↑(h-l : ℕ) : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right hmq (Nat.cast_nonneg r),
        mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q)]
    exact_mod_cast hh'
  obtain ⟨t,u,ht₀,ht₁,hu₀,hu₁,heq⟩ := hres m hsmall
  obtain ⟨z,hz,hz₀⟩ := hT t ht₀
  obtain ⟨R,hR,hR₀,hR'⟩ := hv.2 _ _ hα' hα
  obtain ⟨B,hB,hB₀,hB'⟩ := hv.2 _ _ hz hz₀
  obtain ⟨P,hP,_⟩ := principalExists _ (mul_ne_zero hα hz₀)
  have he' : P - (m*r+t) • (F.K+Γ) = R+B := by
    ext E
    have h₁ := hR.2 E
    have h₂ := hB.2 E
    rw [Finsupp.sub_apply,hP.2,ord,Scheme.ord_mul hα hz₀,Int.cast_add]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,ord,Nat.cast_add] at h₁ h₂ ⊢
    linarith
  let n := markCount F.ε q
  let cost := u • D + P - (m*r+t) • F.K - q • (D - l • γ)
  let E := (cost - n • F.S) ⊔ 0
  have hE : 0 ≤ E := le_sup_right
  have hE' : IntegralDiv E := by
    obtain ⟨_,_,H,_⟩ := he
    exact Cost.integral_cost F.canon (Cost.integral_mark F.canon H.1)
      (Cost.integral_mark F.canon hj) F.reduced hP u (m*r+t) q n
  have hbound : E ≤ R+B := by
    have hh' := hcost m r t u hu₁ heq P
    rw [he',add_comm (_ • F.S)] at hh'
    exact sup_le (sub_le_iff_le_add.mpr hh') (add_nonneg hR₀ hB₀)
  have hdeg' : mixedDeg F.I F.H E ≤ (⌊(F.δ : ℝ)*(p:ℝ)^e⌋₊ : ℝ) := by
    rw [mixedDeg,← hdeg]
    apply (hmono hbound).trans
    rw [map_add,hdeg,hdeg]
    apply (add_le_add hR' hB').trans
    simpa only [Nat.cast_mul,Nat.cast_pow] using hsize m t hmq ht₁
  obtain ⟨Z,hEZ,hZ,hZ'⟩ := enlargeCut F _ _ hE' hE hdeg'
  have hz' := hE.trans hEZ
  have hsur := hcut Z hz' hZ hZ'
  have hc' : Cartier (n • F.S + Z) := by
    intro x
    obtain ⟨z,⟨U,hU,he⟩,_⟩ := hsur x
    exact ⟨U,_,hU,he⟩
  have hS : 0 ≤ F.S := fun Q => by
    rcases F.reduced Q with h|h <;> rw [h] <;> norm_num
  refine ⟨u,hu₀,e,m,t,n,α,z,A,F.S,Z,P,heq,hα,hα',hz₀,hz,?_,hP,?_,?_⟩
  · apply hmap
    omega
  · have hle : cost - n • F.S ≤ Z := le_sup_left.trans hEZ
    rwa [sub_le_iff_le_add,add_comm] at hle
  · exact traceEmbeddingFromPairing p e n hp F.K J F.H F.S Z hreg F.canon hj hc'
      (add_nonneg (nsmul_nonneg hS n) hz') F.ample A hA hsur (hgen Z hZ hZ')

end BCHM.Bounded
end
end
