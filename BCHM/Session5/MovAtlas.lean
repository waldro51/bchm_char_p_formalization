module

public import BCHM.Session1.FrameRelations
public import BCHM.Session1.Restriction
public import BCHM.Session5.AffineProjection
public import BCHM.Session5.MovActions
public import BCHM.Session5.MovAsymptotic
import BCHM.Session5.MovVolume
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Descent by minimizing the support of a vector. For a stable linear
system we can choose a solution over the fixed field while avoiding any
specified proper subspace. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.NV.Specialize
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι]

def supportSet (a : ι → k) : Finset ι := Finset.univ.filter (fun i => a i ≠ 0)

@[simp] theorem supportMem (a : ι → k) (i : ι) : i ∈ supportSet a ↔ a i ≠ 0 := by
  simp [supportSet]

theorem fixedSolution (S : Set (k ≃+* k))
    (P Q : Submodule k (ι → k))
    (hP : ∀ σ ∈ S, ∀ a ∈ P, σ ∘ a ∈ P)
    (h : ∃ a ∈ P, a ∉ Q) :
    ∃ b ∈ P, b ∉ Q ∧ ∀ σ ∈ S, ∀ i, σ (b i) = b i := by
  let R (n : ℕ) := ∃ a ∈ P, a ∉ Q ∧ (supportSet a).card = n
  have hR : ∃ n, R n := by obtain ⟨a,ha,ha'⟩ := h; exact ⟨_,a,ha,ha',rfl⟩
  obtain ⟨a,ha,ha',he⟩ := Nat.find_spec hR
  have hn (v : ι → k) (hv : v ∈ P) (hs : supportSet v ⊂ supportSet a) : v ∈ Q := by
    by_contra hv'
    have hm := Nat.find_min' hR (show R (supportSet v).card from ⟨v,hv,hv',rfl⟩)
    exact (Finset.card_lt_card hs).not_ge (he.trans_le hm)
  have he' : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha' ((show a = 0 from funext h).symm ▸ Q.zero_mem)
  obtain ⟨j,hj⟩ := he'
  let b := (a j)⁻¹ • a
  have hb : b ∈ P := P.smul_mem _ ha
  have hb' : b ∉ Q := fun h => ha' (by simpa [b,smul_inv_smul₀ hj] using Q.smul_mem (a j) h)
  have hbj : b j = 1 := inv_mul_cancel₀ hj
  refine ⟨b,hb,hb',fun σ hσ i => ?_⟩
  let w := b - σ ∘ b
  have hw : w ∈ P := P.sub_mem hb (hP σ hσ b hb)
  have hzero (l) (hl : a l = 0) : b l = 0 ∧ w l = 0 := by simp [w,b,hl]
  have hsmall : supportSet w ⊂ supportSet a := by
    constructor
    · intro t ht
      exact (supportMem a t).mpr fun e => ((supportMem w t).mp ht) (hzero t e).2
    intro h
    exact ((supportMem w j).mp (h ((supportMem a j).mpr hj))) (by simp [w,hbj])
  have hw' := hn w hw hsmall
  by_contra hne
  have hi : w i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let t := b i / w i
  have hs : supportSet (b-t • w) ⊂ supportSet a := by
    constructor
    · intro l hl
      exact (supportMem a l).mpr fun e => ((supportMem _ l).mp hl)
        (by simp [(hzero l e).1,(hzero l e).2])
    intro h
    have ha' : a i ≠ 0 := fun hi' => hi (hzero i hi').2
    exact ((supportMem _ i).mp (h ((supportMem a i).mpr ha')))
      (by simp [t,div_mul_cancel₀ _ hi])
  have h' := Q.add_mem (hn _ (P.sub_mem hb (P.smul_mem t hw)) hs) (Q.smul_mem t hw')
  exact hb' (by simpa using h')

end BCHM.NV.Specialize
end

/-! Descent of a simultaneous solution to the compatibility equations for
a section in finitely many charts. Taking one common Frobenius power
suffices to descend the coefficients to the base field. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.NV.Specialize
variable {k L E : Type u} [Field k] [Field L] [Field E] [Algebra k L]
variable {ι : Type u} [Fintype ι]

def compute (a : ι → k) (b : ι → L) : L := ∑ i, algebraMap k L (a i) * b i

def Invariant (K : Subfield k) (φ : E →+* L) : Prop :=
  ∀ σ : k ≃ₐ[K] k, ∀ {ι κ : Type u} [Fintype ι] [Fintype κ]
    (a : ι → k) (b : κ → k) (s : ι → E) (t : κ → E),
    compute a (φ ∘ s) = compute b (φ ∘ t) →
      compute (σ ∘ a) (φ ∘ s) = compute (σ ∘ b) (φ ∘ t)

variable [IsAlgClosed k] {K : Subfield k} {φ : E →+* L}

theorem fixedFamily [Nonempty ι] (h : Invariant K φ) {J : ι → Type u} [∀ i, Fintype (J i)]
    (r : ∀ i, J i → E) (a : ∀ i, J i → k)
    (s : L) (hs : s ≠ 0) (he : ∀ i, compute (a i) (φ ∘ r i) = s) :
    ∃ (b : ∀ i, J i → k) (t : L), t ≠ 0 ∧ (∀ i, compute (b i) (φ ∘ r i) = t) ∧
      ∀ σ : k ≃ₐ[K] k, ∀ i j, σ (b i j) = b i j := by
  let F (i : ι) : ((Σ i, J i) → k) →ₗ[k] L :=
    { toFun := fun c => compute (fun j => c ⟨i,j⟩) (φ ∘ r i)
      map_add' := by intros; simp only [compute,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [compute,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,
          RingHom.id_apply,Algebra.smul_def,Finset.mul_sum] }
  let i₀ : ι := Classical.arbitrary ι
  let P := ⨅ i, LinearMap.ker (F i - F i₀)
  have hP (c : (Σ i, J i) → k) : c ∈ P ↔ ∀ i, F i c = F i₀ c := by
    simp only [P,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  let S := Set.range (fun σ : k ≃ₐ[K] k => σ.toRingEquiv)
  have hp (σ : k ≃+* k) (hσ : σ ∈ S) (c : (Σ i, J i) → k) (hc : c ∈ P) :
      σ ∘ c ∈ P := by
    obtain ⟨σ,rfl⟩ := hσ
    exact (hP _).mpr fun i => h σ (fun j => c ⟨i,j⟩) (fun j => c ⟨i₀,j⟩) _ _
      ((hP _).mp hc i)
  have hz : ∃ c ∈ P, c ∉ LinearMap.ker (F i₀) := by
    refine ⟨fun p => a p.1 p.2,(hP _).mpr fun i => (he i).trans (he i₀).symm,?_⟩
    exact fun h => hs ((he i₀).symm.trans ((LinearMap.mem_ker.mp h)))
  obtain ⟨c,hc,hc',he'⟩ := fixedSolution S P _ hp hz
  exact ⟨fun i j => c ⟨i,j⟩,F i₀ c,fun h => hc' (LinearMap.mem_ker.mpr h),
    (hP _).mp hc,fun σ i j => he' _ (Set.mem_range_self σ) ⟨i,j⟩⟩

theorem descendFamily [Nonempty ι] (h : Invariant K φ) {J : ι → Type u} [∀ i, Fintype (J i)]
    (r : ∀ i, J i → E) (a : ∀ i, J i → k)
    (s : L) (hs : s ≠ 0) (he : ∀ i, compute (a i) (φ ∘ r i) = s)
    (B : Subfield E) (hB : ∀ c ∈ K, ∃ d ∈ B, φ d = algebraMap k L c) :
    ∃ (m : ℕ) (b : ∀ i, J i → B) (t : E), 0 < m ∧ t ≠ 0 ∧
      ∀ i, ∑ j, (b i j : E) * (r i j)^m = t := by
  obtain ⟨c,t,ht,hc,hfix⟩ := fixedFamily h r a s hs he
  obtain ⟨q,hq⟩ := ExpChar.exists k
  letI := Subfield.expChar K q
  letI := expChar_of_injective_algebraMap (algebraMap k L).injective q
  choose l hl using fun p : Σ i, J i =>
    NR.fixedPower K q (c p.1 p.2) (fun σ => hfix σ p.1 p.2)
  obtain ⟨N,hN⟩ := (Set.finite_range l).bddAbove
  have hpow (i : ι) (j : J i) : (c i j)^(q^N) ∈ K := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (hN (Set.mem_range_self (Sigma.mk i j)))
    rw [hd,pow_add,pow_mul]
    apply K.pow_mem
    obtain ⟨v,hv⟩ := hl ⟨i,j⟩
    exact hv ▸ v.property
  choose b hb hb' using fun i j => hB _ (hpow i j)
  let f (i : ι) := ∑ j, b i j * (r i j)^(q^N)
  have hf (i : ι) : φ (f i) = t^(q^N) := by
    rw [← hc i,← iterateFrobenius_def]
    simp only [f,compute,map_sum,map_mul,map_pow,hb',Function.comp_apply,
      iterateFrobenius_def]
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨q^N,fun i j => ⟨b i j,hb i j⟩,f i₀,pow_pos (expChar_pos k q) _,?_,
    fun i => φ.injective ((hf i).trans (hf i₀).symm)⟩
  exact fun h => pow_ne_zero (q^N) ht ((hf i₀).symm.trans (by rw [h,map_zero]))

end BCHM.NV.Specialize
end

/-! A divisor of positive volume has sections in high multiples even
after paying a fixed divisorial cost, for example one coming from the
conductor of the normalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.Specialize
open Growth
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {n : ℕ}

theorem afterCost (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = n) {v : Divisor X → ℝ} (hv : IsVolume X n v)
    {D : Divisor X} (hc : Cartier D) (h : 0 < v D) (F : Divisor X) :
    ∃ (m : ℕ) (s : X.F), 0 < m ∧ s ≠ 0 ∧
      ∀ P, 0 ≤ (ord P s : ℝ) + (m:ℝ) * D P - F P := by
  obtain ⟨_,hpack,hctl⟩ := geometricInput hx hp hd
  have hv' : 0 < vol n D := by
    have he := (converges hctl hpack D).const_mul (n.factorial : ℝ)
    simp only [rate,← mul_div_assoc] at he
    rw [tendsto_nhds_unique (hv.1 D hc) he] at h
    exact pos_of_mul_pos_right h (Nat.cast_nonneg _)
  suffices hh : ∃ m : ℕ, 0 < m ∧ 0 < hZero (m • D - F) by
    obtain ⟨m,hm,hh⟩ := hh
    obtain ⟨s,hs,hsec⟩ := hasSectionOfPositive hh
    refine ⟨m,s,hm,hs,fun P => ?_⟩
    simpa only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,add_sub_assoc] using
      (sectionTest hx hs).mp hsec P
  by_contra! hn
  let S := D.support ∪ F.support
  have hd' : Approaches S (fun m : ℕ => m • D) D :=
    approaches fun P hP => Finsupp.notMem_support_iff.mp fun h => hP (Finset.mem_union_left _ h)
  have hf : Approaches S (fun m : ℕ => m • D - F) D := by
    constructor
    · intro m P hP
      rw [Finsupp.sub_apply,hd'.1 m P hP,Finsupp.notMem_support_iff.mp
        (show P ∉ F.support from fun h => hP (Finset.mem_union_right _ h)),sub_zero]
    intro P hP
    simpa only [sub_zero,← sub_div,Finsupp.sub_apply] using
      (hd'.2 P hP).sub (tendsto_const_nhds (x := F P) |>.div_atTop tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun m : ℕ => rate n m (m • D - F)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp [rate,Nat.eq_zero_of_le_zero (hn m hm)]
  exact hv'.not_ge (compareSame hctl (converges hctl hpack D) h0 hd' hf)

end BCHM.NV.Specialize
end

/-! On a finite birational model of a closed subvariety, sections with
a fixed extra vanishing order lift to the ambient affine charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.Specialize

theorem conductor {A R F : Type u} [CommRing A] [CommRing R] [Field F]
    (j : A →+* R) (g : R →+* F) (h : j.Finite)
    (hr : ∀ z, ∃ b c, g (j b) / g (j c) = z) :
    ∃ d : F, d ≠ 0 ∧ ∀ r, ∃ a, g (j a) = d * g r := by
  let := j.toAlgebra
  have : Module.Finite A R := h
  obtain ⟨T,hT⟩ := Module.Finite.fg_top (R := A) (M := R)
  let f := g.comp j
  have hd (r : R) : ∃ b : A, f b ≠ 0 ∧ f b * g r ∈ f.range := by
    by_cases hz : g r = 0
    · exact ⟨1,by simp,by rw [hz,mul_zero]; exact f.range.zero_mem⟩
    obtain ⟨a,b,hb⟩ := hr (g r)
    have hn : g (j b) ≠ 0 := fun h => hz (by rw [← hb,h,div_zero])
    exact ⟨b,hn,a,by exact (div_eq_iff hn).mp hb |>.trans (mul_comm _ _)⟩
  choose b hb hb' using hd
  refine ⟨∏ r ∈ T, f (b r),Finset.prod_ne_zero_iff.mpr (fun r _ => hb r),fun r => ?_⟩
  let d := ∏ r ∈ T, f (b r)
  change d * g r ∈ f.range
  have hr' : r ∈ Submodule.span A (T : Set R) := by rw [hT]; trivial
  induction hr' using Submodule.span_induction with
  | mem r hr =>
    unfold d
    rw [← Finset.prod_erase_mul _ _ (show r ∈ T from hr),mul_assoc]
    exact f.range.mul_mem (Subring.prod_mem _ fun r _ => ⟨_,rfl⟩) (hb' r)
  | zero => rw [map_zero,mul_zero]; exact f.range.zero_mem
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact f.range.add_mem hx hy
  | smul a r _ hr =>
    rw [Algebra.smul_def,map_mul,mul_left_comm]
    exact f.range.mul_mem ⟨a,rfl⟩ hr

open NR.Projection
variable {k : Type u} [Field k] {X Y W : Variety k}
variable {f : W.S ⟶ X.S} {U : X.S.Opens}

def FiniteModel (f : W.S ⟶ X.S) : Prop :=
  AlgebraicGeometry.IsFinite f ∧ ∃ (Y : Variety k) (i : Y.S ⟶ X.S) (a : Modification W Y),
    IsClosedImmersion i ∧ i ≫ X.toSpec = Y.toSpec ∧ a.f ≫ i = f

attribute [local instance] Variety.scalars

theorem chartCost (h : FiniteModel f) (hf : f ≫ X.toSpec = W.toSpec)
    (hw : IsNormal W.S) (hU : IsAffineOpen U) [Nonempty (f ⁻¹ᵁ U)] :
    ∃ H : Divisor W, 0 ≤ H ∧ ∀ s : W.F, s ≠ 0 →
      (∀ P : Prime W, f P.val ∈ U → H P ≤ (ord P s : ℝ)) → ∃ b, onModel hf U b = s := by
  obtain ⟨hfin,Y,i,a,hi,hk,rfl⟩ := h
  let f := a.f ≫ i
  let V := f ⁻¹ᵁ U
  have : Nonempty V := ‹Nonempty ((a.f ≫ i) ⁻¹ᵁ U)›
  obtain ⟨d,hd,h⟩ := conductor (f.app U).hom (W.S.germToFunctionField V).hom
    (f.finite_app U hU) (fractions hk a hU)
  obtain ⟨D,hD,_⟩ := principalExists d hd
  refine ⟨|D|,abs_nonneg _,fun s hs h' => ?_⟩
  have hc (P : Prime W) (hP : P.val ∈ V) : 0 ≤ ord P (s/d) := by
    have he := (le_abs_self D P).trans (h' P hP)
    rw [hD.2] at he
    rw [ord,Scheme.ord_div _ hs hd]
    exact sub_nonneg.mpr (by exact_mod_cast he)
  obtain ⟨r,hr,_⟩ := regularInCodimensionOne hw V _ hc
  obtain ⟨b,hb⟩ := h r
  exact ⟨b,hb.trans (by rw [hr,mul_div_cancel₀ _ hd])⟩

theorem chartSection [IsAlgClosed k] (h : FiniteModel f) (hf : f ≫ X.toSpec = W.toSpec)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    {n : ℕ} (hd : topologicalKrullDim W.S = n) {v : Divisor W → ℝ} (hv : IsVolume W n v)
    {D : Divisor W} (hc : Cartier D) (hpos : 0 < v D)
    {ι : Type u} [Fintype ι] (U : ι → X.S.Opens) (hU : ∀ i, IsAffineOpen (U i))
    [∀ i, Nonempty (f ⁻¹ᵁ U i)]
    (t : ι → W.F) (ht : ∀ i, t i ≠ 0)
    (hD : ∀ i (P : Prime W), f P.val ∈ U i → D P = (ord P (t i) : ℝ)) :
    ∃ (m : ℕ) (s : W.F), 0 < m ∧ s ≠ 0 ∧ ∀ i, ∃ b, onModel hf (U i) b = s * t i ^ m := by
  choose H he hH using fun i => chartCost h hf hw (hU i)
  obtain ⟨m,s,hm,hs,hs'⟩ := afterCost hw hp hd hv hc hpos (∑ i, H i)
  refine ⟨m,s,hm,hs,fun i => hH i _ (mul_ne_zero hs (pow_ne_zero _ (ht i))) (fun P hP => ?_)⟩
  have hh : H i ≤ ∑ i, H i := Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ i)
  have hv := (hh P).trans (sub_nonneg.mp (hs' P))
  rw [hD i P hP] at hv
  rw [ord,Scheme.ord_mul hs (pow_ne_zero _ (ht i)),Scheme.ord_pow]
  push_cast
  exact hv

end BCHM.NV.Specialize
end

/-! Simultaneous local frames, marked affine generators, and their
specializations to a normalized fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.Specialize
open Session1 NR.Projection
variable {k : Type u} [Field k] {X Y W : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

theorem chartRows {U : X.S.Opens} (hU : IsAffineOpen U) :
    ∃ R : Set Γ(X.S,U), R.Countable ∧ ∀ s : Γ(X.S,U), ∃ (ι : Type u) (_ : Fintype ι)
      (r : ι → Γ(X.S,U)) (c : ι → k), (∀ i, r i ∈ R) ∧
        ∑ i, Row.scalar X U (c i) * r i = s := by
  let := (Row.scalar X U).toAlgebra
  have h : Algebra.FiniteType k Γ(X.S,U) := Row.scalarFinite X hU
  obtain ⟨S,hS⟩ := h.out
  let x : S → Γ(X.S,U) := Subtype.val
  let g (m : S →₀ ℕ) := m.prod (fun j n => x j ^ n)
  refine ⟨Set.range g,Set.countable_range _,fun s => ?_⟩
  have hs : s ∈ Algebra.adjoin k (Set.range x) := by
    rw [show Set.range x = (S : Set Γ(X.S,U)) from Subtype.range_val,hS]
    trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨p,rfl⟩ := hs
  refine ⟨p.support,inferInstance,fun i => g i.val,fun i => p.coeff i.val,
    fun i => Set.mem_range_self _,?_⟩
  change _ = MvPolynomial.aeval x p
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq]
  exact Finset.sum_attach p.support (fun m => Row.scalar X U (p.coeff m) * g m)

structure Atlas (D : Fin n → Divisor X) where
  I : Type u
  [finite : Fintype I]
  [inhabited : Nonempty I]
  U : I → X.S.Opens
  affine : ∀ i, IsAffineOpen (U i)
  [nonempty : ∀ i, Nonempty (U i)]
  cover : ∀ x : X.S, ∃ i, x ∈ U i
  frame : I → Fin n → X.F
  eqn : ∀ i j, EquationOn (D j) (U i) (frame i j)
  rows : ∀ i, Set Γ(X.S,U i)
  countable : ∀ i, (rows i).Countable
  generate : ∀ i, ∀ s : Γ(X.S,U i), ∃ (ι : Type u) (_ : Fintype ι)
    (r : ι → Γ(X.S,U i)) (c : ι → k), (∀ j, r j ∈ rows i) ∧
      ∑ j, Row.scalar X (U i) (c j) * r j = s

attribute [instance] Atlas.finite Atlas.inhabited Atlas.nonempty
variable {D : Fin n → Divisor X}

theorem charts (h : ∀ i, Cartier (D i)) : Nonempty (Atlas D) := by
  have localChart (x : X.S) : ∃ (U : X.S.Opens) (t : Fin n → X.F), IsAffineOpen U ∧
      x ∈ U ∧ ∀ j, EquationOn (D j) U (t j) := by
    choose V t hx he using fun j => h j x
    let W : X.S.Opens := ⟨⋂ j, (V j : Set X.S),isOpen_iInter_of_finite fun j => (V j).isOpen⟩
    obtain ⟨U,hu,hx',hw⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ W from Set.mem_iInter.mpr hx)
    exact ⟨U,t,hu,hx',fun j => ⟨(he j).1,fun P hp => (he j).2 P (Set.mem_iInter.mp (hw hp) j)⟩⟩
  choose U t hu hx he using localChart
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.S))
    (fun i => (U i).isOpen) fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩
  have hc (x : X.S) : ∃ i : s, x ∈ U i.val := by
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i,hi⟩,hx'⟩
  have : Nonempty s := ⟨(hc (genericPoint X.S)).choose⟩
  have : ∀ i : s, Nonempty (U i.val) := fun i => ⟨⟨_,hx i.val⟩⟩
  choose R hr hr' using fun i : s => chartRows (hu i.val)
  exact ⟨⟨s,fun i => U i.val,fun i => hu i.val,hc,fun i => t i.val,
    fun i => he i.val,R,hr,hr'⟩⟩

def Atlas.marks (A : Atlas D) : Set X.F :=
  ⋃ i, Set.range (A.frame i) ∪ (intoField X (A.U i) '' A.rows i)

theorem Atlas.countableMarks (A : Atlas D) : A.marks.Countable :=
  Set.countable_iUnion fun i => (Set.countable_range _).union ((A.countable i).image _)

structure Data (A : Atlas D) (π : X.S ⟶ Y.S) (f : W.S ⟶ X.S) where
  E : Subfield X.F
  K : Subfield k
  φ : E →+* W.F
  B : Subfield E
  marked : ∀ z ∈ A.marks, z ∈ E
  restrict : ∀ t : E, RestrictsFunction f t.val (φ t)
  invariant : Invariant K φ
  base : ∀ c ∈ K, ∃ d ∈ B, φ d = algebraMap k W.F c
  regular : ∀ (P : Prime X), π P.val = genericPoint Y.S →
    ∀ d ∈ B, (d : X.F) ∈ (algebraMap (X.S.presheaf.stalk P.val) X.F).range
  general : ∀ i, f (genericPoint W.S) ∈ A.U i

variable {A : Atlas D} {π : X.S ⟶ Y.S} {f : W.S ⟶ X.S}
namespace Data
variable (M : Data A π f)

def t (i : A.I) (j : Fin n) : M.E :=
  ⟨A.frame i j,M.marked _ (Set.mem_iUnion.mpr ⟨i,.inl (Set.mem_range_self _)⟩)⟩

theorem t_ne (i : A.I) (j : Fin n) : M.t i j ≠ 0 :=
  fun h => (A.eqn i j).1 (congrArg Subtype.val h)

theorem image_ne (i : A.I) (j : Fin n) : M.φ (M.t i j) ≠ 0 :=
  (map_ne_zero_iff _ M.φ.injective).mpr (M.t_ne i j)

theorem equations (hx : IsNormal X.S) (hd : ∀ j, Cartier (D j)) (j : Fin n) :
    ∃ G : Divisor W, RestrictsCartier f (D j) G ∧
      ∀ i (P : Prime W), f P.val ∈ A.U i → G P = (ord P (M.φ (M.t i j)) : ℝ) := by
  obtain ⟨G,_,hg,r,s,hr,hs,h⟩ := restrictCartier_exists hx f (hd j)
  let i₀ := Classical.arbitrary A.I
  let b := M.φ (M.t i₀ j)
  have hb : b ≠ 0 := M.image_ne _ _
  have h₀ : LocalEquation (D j) (f (genericPoint W.S)) (A.frame i₀ j) :=
    ⟨_,M.general _,A.eqn _ _⟩
  obtain ⟨z,hz,hz'⟩ := restrict_ratio hx h₀ hr
  let w := s*z/b
  have hw : w ≠ 0 := div_ne_zero (mul_ne_zero hs hz') hb
  obtain ⟨R,hR,_⟩ := principalExists w hw
  have hc : Cartier R := fun _ => ⟨⊤,w,trivial,hw,fun P _ => hR.2 P⟩
  have hm (i : A.I) : RestrictsFunction f (A.frame i j/r) (M.φ (M.t i j)/b*z) := by
    have h' := restrict_mul (restrict_mul (M.restrict (M.t i j))
      (restrict_inv (M.restrict (M.t i₀ j)) hb)) hz
    change RestrictsFunction f (A.frame i j * (A.frame i₀ j)⁻¹ * (A.frame i₀ j/r))
      (M.φ (M.t i j) * b⁻¹ * z) at h'
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_mul_div_cancel₀ (A.eqn i₀ j).1] at h'
    exact h'
  have he (i : A.I) (P : Prime W) (hP : f P.val ∈ A.U i) :
      (G-R) P = (ord P (M.φ (M.t i j)) : ℝ) := by
    obtain ⟨a,q,ha,hq,hq',he⟩ := h P
    have h' := M.image_ne i j
    have hq'' := order_agreement hx P ha ⟨_,hP,A.eqn i j⟩ (A.eqn i j).1 hq (hm i)
      (mul_ne_zero (div_ne_zero h' hb) hz')
    rw [Finsupp.sub_apply,he,hR.2,ord,Scheme.ord_mul hs hq']
    change Scheme.ord q P.val = _ at hq''
    rw [hq'']
    simp only [ord]
    rw [show w = s*z/b from rfl,Scheme.ord_div _ (mul_ne_zero hs hz') hb,
      Scheme.ord_mul hs hz',Scheme.ord_mul (div_ne_zero h' hb) hz',Scheme.ord_div _ h' hb]
    push_cast
    ring
  refine ⟨G-R,⟨hd j,by simpa only [sub_eq_add_neg] using cartier_add hg (cartier_neg hc),
    A.frame i₀ j,b,h₀,hb,fun P => ?_⟩,he⟩
  obtain ⟨i,hi⟩ := A.cover (f P.val)
  refine ⟨A.frame i j,M.φ (M.t i j)/b,⟨_,hi,A.eqn i j⟩,?_,div_ne_zero (M.image_ne i j) hb,?_⟩
  · rw [div_eq_mul_inv,div_eq_mul_inv]
    exact restrict_mul (M.restrict (M.t i j)) (restrict_inv (M.restrict (M.t i₀ j)) hb)
  rw [mul_div_cancel₀ _ hb]
  exact he i P hi

end Data
end BCHM.NV.Specialize
end
