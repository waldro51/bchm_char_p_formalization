module

import BCHM.Session3.Frames
public import BCHM.Types.Bounded
import StacksFrontier.RingTheory.HilbertSamuel.DimensionTheorem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import BCHM.Session1.JetLength
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import StacksFrontier.RingTheory.KrullDimension.BaseChange
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
public import BCHM.Session1.BoundedHilbert
import Mathlib.LinearAlgebra.Basis.VectorSpace
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import BCHM.Session1.BoundedMonomials
import BCHM.Session1.FrameRelations
import Mathlib.Algebra.CharP.Algebra

/-! Comparison of projective and local Hilbert functions. -/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Jets

theorem normalized_choose (i : ℕ) : Tendsto
    (fun n : ℕ => (i.factorial : ℝ)*n.choose i / (n : ℝ)^i) atTop (𝓝 1) := by
  have h (a : ℕ) : Tendsto (fun n : ℕ => ((n-a : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun n : ℕ => (1 : ℝ) - (a : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (a : ℝ))).mul hinv)
    apply h₁.congr'
    filter_upwards [eventually_ge_atTop a,eventually_gt_atTop 0] with n hn hn'
    rw [Nat.cast_sub hn,sub_div,div_self (by positivity : (n : ℝ) ≠ 0),div_eq_mul_inv]
  have hp := tendsto_finsetProd (Finset.range i) (fun a _ => h a)
  simp only [Finset.prod_const_one] at hp
  apply hp.congr'
  filter_upwards with n
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]

theorem normalized_sum (d : ℕ) (a : ℕ → ℤ) : Tendsto
    (fun n : ℕ => (d.factorial : ℝ)*(∑ i ∈ Finset.range (d+1), (n.choose i : ℝ)*a i) /
      (n : ℝ)^d) atTop (𝓝 (a d : ℝ)) := by
  have h (i : ℕ) (hi : i ∈ Finset.range d) : Tendsto
      (fun n : ℕ => (d.factorial : ℝ)*((n.choose i : ℝ)*a i) / (n : ℝ)^d) atTop (𝓝 0) := by
    have hd := Finset.mem_range.mp hi
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim := ((normalized_choose i).mul_const
      ((d.factorial : ℝ)*a i/i.factorial)).mul (hinv.pow (d-i))
    rw [zero_pow (by omega : d-i ≠ 0),mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show (n : ℝ)^d = (n : ℝ)^i * (n : ℝ)^(d-i) by rw [← pow_add,Nat.add_sub_of_le hd.le]]
    rw [inv_pow]
    field_simp
  have hz : Tendsto (fun n : ℕ => (d.factorial : ℝ)*
      (∑ i ∈ Finset.range d,(n.choose i : ℝ)*a i) / (n : ℝ)^d) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,Finset.mul_sum,Finset.sum_div] using
      tendsto_finsetSum (Finset.range d) h
  have ht : Tendsto (fun n : ℕ => (d.factorial : ℝ)*n.choose d/(n : ℝ)^d*a d)
      atTop (𝓝 (a d : ℝ)) := by simpa using (normalized_choose d).mul_const (a d : ℝ)
  simpa only [Finset.sum_range_succ,mul_add,add_div,mul_assoc,div_mul_eq_mul_div₀,zero_add]
    using hz.add ht

theorem samuel (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d : ℕ} (hd : ringKrullDim R = d) :
    ∃ v : ℝ, 1 ≤ v ∧ Growth
      (fun n => (Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ (n+1))).toNat) d v := by
  obtain ⟨a,ha,h⟩ := ((IsLocalRing.ringKrullDim_eq_tfae (R := R) d).out 1 2).mp hd
  have hn := normalized_sum d a
  have hv : 0 ≤ (a d : ℝ) := by
    apply ge_of_tendsto hn
    filter_upwards [h] with n hn
    obtain ⟨p,hp,hp'⟩ := hn
    have he : (p : ℝ) = ∑ i ∈ Finset.range (d+1), (n.choose i : ℝ)*a i := by exact_mod_cast hp'
    rw [← he]; positivity
  refine ⟨a d,?_,?_⟩
  · have : 0 ≤ a d := by exact_mod_cast hv
    exact_mod_cast (show 1 ≤ a d by omega)
  · apply hn.congr'
    filter_upwards [h] with n hn
    obtain ⟨p,hp,hp'⟩ := hn
    have he : (p : ℝ) = ∑ i ∈ Finset.range (d+1), (n.choose i : ℝ)*a i := by exact_mod_cast hp'
    rw [hp,ENat.toNat_coe,← he]

theorem offset {h : ℕ → ℕ} {d : ℕ} {c : ℝ} (hc : Growth h d c) (a : ℕ) :
    Tendsto (fun n : ℕ => (d.factorial : ℝ) * h (n+a) / (n : ℝ)^d) atTop (𝓝 c) := by
  have h₁ : Tendsto (fun n : ℕ => (((n+a : ℕ) : ℝ) / n)^d) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (a : ℝ))).pow d
    simp only [mul_zero,add_zero,one_pow] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_add,add_div,div_self (by positivity : (n : ℝ) ≠ 0),div_eq_mul_inv]
  have h₂ := (Tendsto.comp (show Tendsto _ atTop _ from hc)
    (show Tendsto (fun n : ℕ => n+a) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_add_right n a) tendsto_id)).mul h₁
  rw [mul_one] at h₂
  apply h₂.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,div_pow]
  field_simp

private theorem window {h : ℕ → ℕ} {d : ℕ} {c : ℝ} (hd : 0 < d) (hc : Growth h d c)
    (a b N : ℕ) :
    Tendsto (fun n : ℕ => (d.factorial : ℝ) *
      ((∑ i ∈ Finset.range b, h (n+a+i) : ℕ)+N : ℕ) / (n : ℝ)^d) atTop (𝓝 (b*c)) := by
  have h₀ : Tendsto (fun n : ℕ => (d.factorial : ℝ)*N/(n : ℝ)^d) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv,zero_pow hd.ne'] using (hinv.pow d).const_mul ((d.factorial : ℝ)*N)
  have h₁ := tendsto_finsetSum (Finset.range b) (fun i _ => offset hc (a+i))
  simpa only [Nat.add_assoc,Nat.cast_add,Nat.cast_sum,mul_add,Finset.mul_sum,Finset.sum_div,
    add_div,Finset.sum_const,Finset.card_range,nsmul_eq_mul,add_zero] using h₁.add h₀

theorem compare {d : ℕ} (hd : 0 < d) {c v : ℝ} {h H : ℕ → ℕ}
    (hc : Growth h d c) (hv : Growth H d v) (m b : ℕ)
    (hstep : ∀ n, H (n+m+b) + h (n+b) ≤ h (n+m+b) + H (n+m)) :
    b*v ≤ m*c := by
  have hsum (f : ℕ → ℕ) (a r : ℕ) :
      (∑ i ∈ Finset.range r, f (a+1+i)) + f a =
        (∑ i ∈ Finset.range r, f (a+i)) + f (a+r) := by
    have e := (Finset.sum_range_succ' (fun i => f (a+i)) r).symm.trans
      (Finset.sum_range_succ (fun i => f (a+i)) r)
    simpa [Nat.add_assoc,add_comm 1] using e
  have hwin (n : ℕ) :
      (∑ i ∈ Finset.range b, H (n+m+i)) + (∑ i ∈ Finset.range m, h (b+i)) ≤
      (∑ i ∈ Finset.range m, h (n+b+i)) + (∑ i ∈ Finset.range b, H (m+i)) := by
    induction n with
    | zero => simp [add_comm]
    | succ n ih =>
      rw [Nat.succ_add,Nat.succ_add,Nat.succ_eq_add_one (n+m),Nat.succ_eq_add_one (n+b)]
      have h₁ := hsum H (n+m) b
      have h₂ := hsum h (n+b) m
      rw [add_right_comm n b m] at h₂
      have := hstep n
      omega
  apply le_of_tendsto_of_tendsto (window hd hv m b (∑ i ∈ Finset.range m,h (b+i)))
    (window hd hc b m (∑ i ∈ Finset.range b,H (m+i)))
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hwin n)) (Nat.cast_nonneg _)) (by positivity)

end BCHM.Bounded.Jets
end
end

/-! Dimension estimates for jets of a linear system after extending scalars. -/

@[expose] public section
noncomputable section
open Module Submodule IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Jets

theorem rank_cost {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V W S U : Type u} [AddCommGroup V] [AddCommGroup W] [AddCommGroup S] [AddCommGroup U]
    [Module k S] [Module k W] [Module k V] [Module K V] [Module K U] [IsScalarTower k K V]
    [Module.Finite K V] [Module.Finite K U] [Module.Finite k W] [Module.Finite k S]
    (i : S →ₗ[k] W) (hi : Function.Injective i) (L : W →ₗ[k] V) (p : U →ₗ[K] V)
    (hp : ∀ s, L (i s) ∈ LinearMap.range p)
    (hL : span K (LinearMap.range L : Set V) = ⊤) :
    finrank K V + finrank k S ≤ finrank k W + finrank K U := by
  let B := LinearMap.range p
  let T := (B.mkQ.restrictScalars k).comp L
  have hs : LinearMap.range i ≤ LinearMap.ker T := by
    rintro _ ⟨s,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero B).mpr (hp s)
  have he : span K (LinearMap.range T : Set (V ⧸ B)) = ⊤ := by
    have he' : (LinearMap.range T : Set (V ⧸ B)) = B.mkQ '' (LinearMap.range L : Set V) := by
      exact Set.range_comp (fun x => B.mkQ x) (fun w => L w)
    rw [he',← Submodule.map_span,hL,Submodule.map_top,Submodule.range_mkQ]
  have h₁ := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hi] at h₁
  have h₂ := Submodule.finrank_span_le_finrank (K := K) (LinearMap.range T)
    (Module.Finite.iff_fg.mp inferInstance)
  rw [he,finrank_top] at h₂
  have h₃ : finrank K B ≤ finrank K U := LinearMap.finrank_range_le p
  have h₄ := T.finrank_range_add_finrank_ker
  have h₅ := B.finrank_quotient_add_finrank
  omega

variable {K T : Type u} [Field K] [CommRing T] [IsLocalRing T] [Algebra K T]

theorem length_eq_finrank (h : Module.length K (ResidueField T) = 1)
    [IsNoetherianRing T] (m : ℕ) :
    Module.Finite K (T ⧸ maximalIdeal T ^ m) ∧
    (Module.length T (T ⧸ maximalIdeal T ^ m)).toNat = finrank K (T ⧸ maximalIdeal T ^ m) := by
  have hl := Session1.jet_finite_length T m
  have he := Session1.length_over_field K T h (T ⧸ maximalIdeal T ^ m) hl
  have h' := Module.length_ne_top_iff.mp (show
      Module.length K (T ⧸ maximalIdeal T ^ m) ≠ ⊤ from he.symm ▸ Module.length_ne_top_iff.mpr hl)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h').1
  have : Module.Finite K (T ⧸ maximalIdeal T ^ m) :=
    ⟨IsNoetherian.noetherian _⟩
  exact ⟨this,by rw [← he,Module.length_eq_finrank,ENat.toNat_coe]⟩

end BCHM.Bounded.Jets
end
end

/-! Spanning successive local jets on an affine chart. -/

@[expose] public section
noncomputable section
open Module Submodule IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Jets

variable {K T : Type u} [Field K] [CommRing T] [IsLocalRing T] [Algebra K T]

theorem approximate (W : ℕ → Submodule K T)
    (hone : ∀ n, (1:T) ∈ W n)
    (hmono : ∀ n, W n ≤ W (n+1))
    {d : ℕ} (g : Fin d → T)
    (hg : ∀ n i t, t ∈ W n → g i * t ∈ W (n+1))
    (c : Fin d → K)
    (hgen : maximalIdeal T = Ideal.span (Set.range fun i => g i - algebraMap K T (c i)))
    (hres : ∀ t : T, ∃ a : K, t - algebraMap K T a ∈ maximalIdeal T)
    (n : ℕ) (x : T) :
    ∃ t ∈ W n, x - t ∈ maximalIdeal T ^ (n+1) := by
  have hconst (m : ℕ) (a : K) : algebraMap K T a ∈ W m :=
    Submodule.one_le.mpr (hone m) (Submodule.mem_one.mpr ⟨a,rfl⟩)
  induction n generalizing x with
  | zero =>
    obtain ⟨a,ha⟩ := hres x
    exact ⟨_,hconst 0 a,by simpa using ha⟩
  | succ n ih =>
    let y := fun i => g i - algebraMap K T (c i)
    have hy (i : Fin d) : y i ∈ maximalIdeal T := by
      rw [hgen]; exact Ideal.subset_span (Set.mem_range_self i)
    obtain ⟨a,ha⟩ := hres x
    rw [hgen,Ideal.mem_span_range_iff_exists_fun] at ha
    obtain ⟨r,hr⟩ := ha
    choose v hv hv' using fun i => ih (r i)
    refine ⟨algebraMap K T a + ∑ i, y i * v i,?_,?_⟩
    · apply (W _).add_mem (hconst _ _)
      apply (W _).sum_mem
      intro i _
      unfold y
      rw [sub_mul,← Algebra.smul_def]
      exact (W _).sub_mem (hg _ _ _ (hv i)) ((W _).smul_mem _ (hmono _ (hv i)))
    · rw [← sub_sub,← hr,← Finset.sum_sub_distrib,pow_succ']
      apply Ideal.sum_mem
      intro i _
      change r i * y i - y i * v i ∈ _
      rw [mul_comm (r i),← mul_sub]
      exact Ideal.mul_mem_mul (hy i) (hv' i)

theorem span_jet {k S : Type u} [Field k] [Algebra k K] [AddCommGroup S] [Module k S]
    [Algebra k T] [IsScalarTower k K T]
    (L : S →ₗ[k] T) (m : ℕ)
    (h : ∀ x : T, ∃ t ∈ span K (LinearMap.range L : Set T), x - t ∈ maximalIdeal T ^ m) :
    span K (LinearMap.range (((maximalIdeal T ^ m).mkQ.restrictScalars k).comp L) :
      Set (T ⧸ maximalIdeal T ^ m)) = ⊤ := by
  let p := (maximalIdeal T ^ m).mkQ.restrictScalars K
  have he : (LinearMap.range (((maximalIdeal T ^ m).mkQ.restrictScalars k).comp L) :
      Set (T ⧸ maximalIdeal T ^ m)) = p '' (LinearMap.range L : Set T) :=
    Set.range_comp (fun x => p x) (fun w => L w)
  rw [he,← Submodule.map_span]
  apply top_unique
  intro x _
  obtain ⟨t,rfl⟩ := (maximalIdeal T ^ m).mkQ_surjective x
  obtain ⟨u,hu,hu'⟩ := h t
  exact ⟨u,hu,(Submodule.Quotient.eq _).mpr hu' |>.symm⟩

end BCHM.Bounded.Jets
end
end

/-! The rational point of a base changed affine chart determined by an arbitrary point. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Jets

variable {k K T A : Type u} [Field k] [Field K] [CommRing T] [CommRing A]
    [Algebra k K] [Algebra k A]

theorem graph_kernel [IsLocalRing T] [Algebra K T] [Algebra k T] [IsScalarTower k K T]
    (u : A →ₐ[k] T) (ι : K ⊗[k] A →+* T) (ρ : T →+* K)
    (hι : ∀ x y, ι (x ⊗ₜ[k] y) = algebraMap K T x * u y)
    (hl : ∀ x, ρ (algebraMap K T x) = x)
    (hu : ∀ s, ρ (ι s) ≠ 0 → IsUnit (ι s))
    (h : ∀ a : T, ∃ z s, ρ (ι s) ≠ 0 ∧ a * ι s = ι z)
    {d : ℕ} (t : Fin d → A) (ht : Algebra.adjoin k (Set.range t) = ⊤) :
    maximalIdeal T = Ideal.span (Set.range fun i => u (t i) - algebraMap K T (ρ (u (t i)))) := by
  let l := algebraMap K T
  let I := Ideal.span (Set.range fun i => u (t i) - l (ρ (u (t i))))
  let π := Ideal.Quotient.mk I
  have he (i) : π (u (t i)) = π (l (ρ (u (t i)))) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  have hy (y : A) : π (u y) = π (l (ρ (u y))) := by
    have hm : y ∈ Algebra.adjoin k (Set.range t) := by rw [ht]; trivial
    induction hm using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact he i
    | algebraMap x =>
      rw [u.commutes,IsScalarTower.algebraMap_apply k K T,hl]
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,map_add]
    | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy,map_mul,map_mul,map_mul]
  have hz (z : K ⊗[k] A) : π (ι z) = π (l (ρ (ι z))) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,map_add]
    | tmul x y => rw [hι,map_mul π,map_mul ρ,hl,map_mul l,map_mul π,hy]
  have hm : RingHom.ker ρ = maximalIdeal T :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ (fun y => ⟨l y,hl y⟩))
  rw [← hm]
  symm
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub,hl,sub_self]
  · intro a ha
    obtain ⟨z,s,hs,he⟩ := h a
    apply Ideal.Quotient.eq_zero_iff_mem (I := I) |>.mp
    apply ((hu _ hs).map π).mul_right_cancel
    rw [zero_mul,← map_mul,he,hz,← he,map_mul ρ,RingHom.mem_ker.mp ha,zero_mul,map_zero,map_zero]

theorem point_dimension (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    (m : Ideal A) [hm : m.IsMaximal] :
    TopologicalSpace.localKrullDim (PrimeSpectrum A) ⟨m,hm.isPrime⟩ =
      ringKrullDim (Localization.AtPrime m) := by
  have hset : {I : Ideal A | I.IsMaximal ∧ m ≤ I} = {m} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hm,le_rfl⟩,fun _ h => (hm.eq_of_le h.1.ne_top h.2).symm⟩
  rw [(PrimeSpectrum.localKrullDim_eq_iSup_irreducibleComponents_and_eq_iInf_height k
    (⟨m,hm.isPrime⟩ : PrimeSpectrum A)).2,hset]
  simp only [Set.mem_singleton_iff,iInf_iInf_eq_left]
  exact (IsLocalization.AtPrime.ringKrullDim_eq_height m _).symm

theorem rational_residue [IsLocalRing T] [Algebra K T]
    (ρ : T →+* K) (hl : ∀ x, ρ (algebraMap K T x) = x) :
    Module.length K (ResidueField T) = 1 ∧ ∀ x : T, ∃ a : K, x-algebraMap K T a ∈ maximalIdeal T := by
  have hm : RingHom.ker ρ = maximalIdeal T :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ (fun y => ⟨_,hl y⟩))
  have hr (x : T) : x - algebraMap K T (ρ x) ∈ maximalIdeal T := by
    rw [← hm,RingHom.mem_ker,map_sub,hl,sub_self]
  refine ⟨?_,fun x => ⟨_,hr x⟩⟩
  have hs : Function.Surjective (algebraMap K (ResidueField T)) := by
    intro x
    obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective (R := T) x
    exact ⟨ρ a,(Ideal.Quotient.eq.mpr (hr a)).symm⟩
  have := Module.Finite.of_surjective (Algebra.linearMap K (ResidueField T)) hs
  rw [Module.length_eq_finrank,
    Module.finrank_of_bijective_algebraMap ⟨(algebraMap K _).injective,hs⟩]
  rfl

end BCHM.Bounded.Jets
end
end

/-! Localizing over a rational point. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Jets

variable {k K T A R : Type u} [Field k] [Field K] [CommRing T] [CommRing A] [CommRing R]
    [Algebra k K] [Algebra k A]

theorem power_at_localization (P : Ideal A) [P.IsPrime]
    [IsLocalRing R] [Algebra A R] [IsLocalization.AtPrime R P]
    [IsLocalRing T] (u : A →+* T)
    (h : ∀ a : A, u a ∈ maximalIdeal T ↔ a ∈ P)
    (x : A) (b : ℕ) (hx : algebraMap A R x ∈ maximalIdeal R ^ b) :
    u x ∈ maximalIdeal T ^ b := by
  have he : P.map (algebraMap A R) = maximalIdeal R := by
    conv_lhs => rw [← IsLocalization.AtPrime.under_maximalIdeal R P]
    exact IsLocalization.map_under P.primeCompl R _
  rw [← he,← Ideal.map_pow,IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hx
  obtain ⟨s,hs,hsx⟩ := hx
  have hy : IsUnit (u s) := notMem_maximalIdeal.mp ((h _).not.mpr hs)
  have hle : P.map u ≤ maximalIdeal T := Ideal.map_le_iff_le_comap.mpr (fun a ha => (h a).mpr ha)
  have hmem := Ideal.mem_map_of_mem u hsx
  rw [map_mul,Ideal.map_pow,Ideal.unit_mul_mem_iff_mem _ hy] at hmem
  exact Ideal.pow_right_mono hle b hmem

theorem graph_ring [Algebra.FiniteType k A] (ψ : A →ₐ[k] K)
    (x : PrimeSpectrum A) (hx : ∀ a, ψ a = 0 ↔ a ∈ x.asIdeal)
    {n : ℕ} (t : Fin n → A) (ht : Algebra.adjoin k (Set.range t) = ⊤) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsLocalRing T) (_ : IsNoetherianRing T)
      (_ : Algebra K T) (_ : Algebra k T) (_ : IsScalarTower k K T) (u : A →ₐ[k] T),
      ringKrullDim T = TopologicalSpace.localKrullDim (PrimeSpectrum A) x ∧
      Module.length K (ResidueField T) = 1 ∧
      (∀ a : T, ∃ b : K, a-algebraMap K T b ∈ maximalIdeal T) ∧
      (∀ a, u a ∈ maximalIdeal T ↔ a ∈ x.asIdeal) ∧
      (∃ c : Fin n → K, maximalIdeal T =
        Ideal.span (Set.range fun i => u (t i) - algebraMap K T (c i))) := by
  let B := K ⊗[k] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let μ : B →+* K := (AlgHom.liftEquiv k K A K ψ).toRingHom
  have hμ (a : A) : μ (algebraMap A B a) = ψ a := one_mul _
  have hμ' (c : K) : μ (algebraMap K B c) = c := by
    change c*ψ 1 = c
    rw [map_one,mul_one]
  let I := RingHom.ker μ
  have hm : I.IsMaximal := RingHom.ker_isMaximal_of_surjective μ (fun c => ⟨_,hμ' c⟩)
  have hi : I.IsPrime := hm.isPrime
  let y : PrimeSpectrum B := ⟨I,hi⟩
  have he : PrimeSpectrum.comap (algebraMap A B) y = x := by
    apply PrimeSpectrum.ext
    ext a
    change μ (algebraMap A B a) = 0 ↔ _
    rw [hμ,hx]
  let T := Localization.AtPrime I
  have hd : ringKrullDim T = TopologicalSpace.localKrullDim (PrimeSpectrum A) x := by
    rw [← he,Algebra.IsPushout.localKrullDim_comap_eq k K A B y]
    exact (point_dimension K I).symm
  have hN : IsNoetherianRing T := IsLocalization.isNoetherianRing I.primeCompl T
    (Algebra.FiniteType.isNoetherianRing K B)
  let ι := algebraMap B T
  let u : A →ₐ[k] T := (IsScalarTower.toAlgHom k B T).comp Algebra.TensorProduct.includeRight
  have hunit : ∀ s : I.primeCompl, IsUnit (μ s) := fun s => isUnit_iff_ne_zero.mpr s.property
  let ρ : T →+* K := IsLocalization.lift hunit
  have hρ (a : B) : ρ (ι a) = μ a := IsLocalization.lift_eq hunit _
  have hl (c : K) : ρ (algebraMap K T c) = c := by
    rw [IsScalarTower.algebraMap_apply K B T]
    exact (hρ _).trans (hμ' _)
  have hι (x : K) (y : A) : ι (x ⊗ₜ[k] y) = algebraMap K T x * u y := by
    rw [IsScalarTower.algebraMap_apply K B T]
    change ι _ = ι (x ⊗ₜ[k] (1:A)) * ι ((1:K) ⊗ₜ[k] y)
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  obtain ⟨hr,hs⟩ := rational_residue ρ hl
  refine ⟨T,inferInstance,inferInstance,hN,inferInstance,inferInstance,inferInstance,
    u,hd,hr,hs,?_,_,graph_kernel u ι ρ hι hl ?_ ?_ t ht⟩
  · intro a
    have hker := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ (fun c => ⟨_,hl c⟩))
    rw [← hker,RingHom.mem_ker]
    change ρ (ι (algebraMap A B a)) = 0 ↔ _
    rw [hρ,hμ,hx]
  · intro z hz
    rw [hρ] at hz
    exact IsLocalization.map_units T (⟨z,hz⟩ : I.primeCompl)
  · intro a
    obtain ⟨⟨z,s⟩,hs⟩ := IsLocalization.surj I.primeCompl a
    exact ⟨z,s,by rw [hρ]; exact s.property,hs⟩

end BCHM.Bounded.Jets
end
end

/-! Crossing an effective Cartier divisor in the jet filtration. -/

@[expose] public section
noncomputable section
open Module Submodule IsLocalRing AlgebraicGeometry Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Jets
open GrowthBound

variable {k K T A : Type u} [Field k] [Field K] [CommRing T] [CommRing A]
    [Algebra k K] [Algebra k A] [IsLocalRing T] [IsNoetherianRing T]
    [Algebra K T] [Algebra k T] [IsScalarTower k K T]
    {X : Variety k} {H : Divisor X} {d e : ℕ} {s : Fin e → X.F}
attribute [local instance] Variety.scalars

private abbrev system (H : Divisor X) (n : ℕ) := span k (complete (n • H) 1)

private def sectionMul (hx : IsNormal X.S) (m n : ℕ) (z : X.F)
    (hz : z ∈ complete (m • H) 1) (hz' : z ≠ 0) :
    system H n →ₗ[k] system H (n+m) :=
  (((shift k z hz').toLinearMap).comp (system H n).subtype).codRestrict _ fun t => by
    change z * t.val ∈ system H (n+m)
    apply Submodule.subset_span
    rw [add_comm,add_smul]
    exact multiply hz (Session1.section_span_mem hx _ _ t.property)

private theorem section_eval (hx : IsNormal X.S)
    (he : Embedding H s) (i : Fin e) (j : A →ₐ[k] X.F) (hj : Function.Injective j)
    (hsec : ∀ n, ∀ z ∈ complete (n • H) 1, ∃ a, j a = z / (s i)^n)
    (u : A →ₐ[k] T) :
    ∃ L : ∀ n, system H n →ₗ[k] T,
      (∀ n, ∀ x : system H n, ∃ a, j a = x.val / (s i)^n) ∧
      (∀ n, ∀ x : system H n, ∀ a, j a = x.val / (s i)^n → L n x = u a) := by
  obtain ⟨g,hg⟩ := j.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let h (n) := shift k ((s i)^n)⁻¹ (inv_ne_zero (pow_ne_zero _ (he.2.1 i).1))
  refine ⟨fun n => u.toLinearMap.comp (g.comp ((h n).toLinearMap.comp (system H n).subtype)),
    fun n x => hsec n _ (Session1.section_span_mem hx _ _ x.property),?_⟩
  intro n x a ha
  change u (g (((s i)^n)⁻¹ * x.val)) = u a
  rw [mul_comm,← div_eq_mul_inv,← ha]
  exact congrArg u (DFunLike.congr_fun hg a)

theorem order_bound (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (c₀ : ℝ) (hvol : Volume H d c₀) (hd : 0 < d)
    (he : Embedding H s) (i : Fin e) (j : A →ₐ[k] X.F) (hj : Function.Injective j)
    (hsec : ∀ n, ∀ z ∈ complete (n • H) 1, ∃ a, j a = z / (s i)^n)
    (t : Fin e → A) (ht : ∀ l, j (t l) = s l / s i)
    (u : A →ₐ[k] T)
    (hdim : ringKrullDim T = d)
    (hlen : Module.length K (ResidueField T) = 1)
    (hres : ∀ x : T, ∃ a : K, x - algebraMap K T a ∈ maximalIdeal T)
    (c : Fin e → K) (hc : maximalIdeal T =
      Ideal.span (Set.range fun l => u (t l) - algebraMap K T (c l)))
    (m b : ℕ) (z : X.F) (hz : z ∈ complete (m • H) 1) (hz' : z ≠ 0)
    (a : A) (ha : j a = z / (s i)^m) (hb : u a ∈ maximalIdeal T ^ b) :
    (b : ℝ) ≤ m * c₀ := by
  obtain ⟨L,hL,hL'⟩ := section_eval hx he i j hj hsec u
  let W (n) := span K (LinearMap.range (L n) : Set T)
  have hmul (m n : ℕ) (z : X.F) (hz : z ∈ complete (m • H) 1)
      (hz' : z ≠ 0) (a : A) (ha : j a = z / (s i)^m) (y : system H n) :
      L (n+m) (sectionMul hx m n z hz hz' y) = u a * L n y := by
    obtain ⟨r,hr⟩ := hL n y
    rw [hL' n y r hr,← map_mul]
    apply hL'
    rw [map_mul,ha,hr,div_mul_div_comm,pow_add,mul_comm ((s i)^n)]
    rfl
  have hone (n) : (1 : T) ∈ W n := by
    let y : system H n := ⟨_,subset_span (power (he.2.1 i).2 n)⟩
    refine subset_span ⟨y,(hL' _ _ 1 ?_).trans (map_one _)⟩
    exact (map_one j).trans (div_self (pow_ne_zero n (he.2.1 i).1)).symm
  have hstep (n) (l) (x : T) (hx' : x ∈ W n) : u (t l) * x ∈ W (n+1) := by
    induction hx' using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨y,rfl⟩ := hx'
      have hs := he.2.1 l
      exact subset_span ⟨_,hmul 1 n _ (by simpa using hs.2) hs.1 _ (by simpa using ht l) y⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c x _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
  have hmono (n) : W n ≤ W (n+1) := by
    have ht' : t i = 1 := hj (by rw [ht,div_self (he.2.1 i).1,map_one])
    intro x hx'
    simpa [ht'] using hstep n i x hx'
  have happ := approximate W hone hmono (fun l => u (t l)) hstep c hc hres
  obtain ⟨v,hv,hv'⟩ := samuel T hdim
  have hgr : Growth (fun n => finrank k (system H n)) d c₀ := by
    unfold system
    unfold Volume at hvol
    convert hvol using 1
    funext n
    rw [nsmul_complete]
  apply le_trans (show (b:ℝ) ≤ b*v by simpa using mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg b))
  apply compare hd hgr hv' m b
  intro n
  rw [show n+m+b = n+b+m from add_right_comm _ _ _]
  let N := n+b+m
  have hf (r) : Module.Finite k (system H r) := finite_all hx hp he _
  obtain ⟨h₁,e₁⟩ := length_eq_finrank hlen (n+m+1)
  obtain ⟨h₂,e₂⟩ := length_eq_finrank hlen (N+1)
  change (Module.length T (T ⧸ maximalIdeal T ^ (N+1))).toNat + _ ≤
    _ + (Module.length T (T ⧸ maximalIdeal T ^ (n+m+1))).toNat
  rw [e₁,e₂]
  have hN : n+m+1+b = N+1 := by unfold N; omega
  let J := maximalIdeal T ^ (N+1)
  let p : (T ⧸ maximalIdeal T ^ (n+m+1)) →ₗ[K] (T ⧸ J) :=
    (maximalIdeal T ^ (n+m+1)).liftQ (J.mkQ.comp (LinearMap.mulRight T (u a))) (by
      intro x hx'
      apply (Submodule.Quotient.mk_eq_zero J).mpr
      change x*(u a) ∈ maximalIdeal T ^ (N+1)
      rw [← hN,pow_add]
      exact Ideal.mul_mem_mul hx' hb) |>.restrictScalars K
  apply rank_cost (sectionMul hx m (n+b) z hz hz') ?_
    ((J.mkQ.restrictScalars k).comp (L N)) p ?_ (span_jet (L N) _ (happ N))
  · intro x y h
    exact Subtype.ext (mul_left_cancel₀ hz' (congrArg Subtype.val h))
  · intro y
    refine ⟨(maximalIdeal T ^ (n+m+1)).mkQ (L _ y),?_⟩
    change J.mkQ (L _ y * u a) = J.mkQ (L (n+b+m) _)
    rw [hmul m (n+b) _ hz hz' a ha y,mul_comm]

end BCHM.Bounded.Jets
end
end

/-! Order of vanishing of an effective member at every scheme point. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Jets
open GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {d e : ℕ} {s : Fin e → X.F}
attribute [local instance] Variety.scalars

theorem order_volume (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (c₀ : ℝ) (hvol : Volume H d c₀) (hdimX : topologicalKrullDim X.S = d)
    (hd : 0 < d) (he : Embedding H s)
    (x : X.S) (i : Fin e) (hi : GeneratesAt H 1 (s i) x)
    (m : ℕ) (z : X.F) (hz : z ∈ complete (m • H) 1) (hz' : z ≠ 0) :
    ∃ r : X.S.presheaf.stalk x,
      algebraMap (X.S.presheaf.stalk x) X.S.functionField r = z / (s i)^m ∧
      ∀ b : ℕ, r ∈ maximalIdeal _ ^ b → (b : ℝ) ≤ m * c₀ := by
  obtain ⟨U,hU,ha,hchart,hgen⟩ := he.2.2.2 i
  have hxU := (hchart x).mpr hi
  let v : U := ⟨x,hxU⟩
  let A := Γ(X.S,U)
  let g := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
  let r := X.S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  letI : Algebra k A := (g ≫ r).hom.toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen X.S U ha
  let j : A →ₐ[k] X.F := { (X.S.germToFunctionField U).hom with
    commutes' := fun a => TopCat.Presheaf.germ_res_apply _ _ _ _ (g a) }
  have hj : Function.Injective j := FaithfulSMul.algebraMap_injective A X.S.functionField
  have ht (l) : ∃ a, j a = s l / s i :=
    (Set.ext_iff.mp hgen _).mpr (Algebra.subset_adjoin (Set.mem_range_self l))
  choose t ht using ht
  have ht' : Algebra.adjoin k (Set.range t) = ⊤ := by
    apply top_unique
    intro a _
    have hm : j a ∈ (Algebra.adjoin k (Set.range t)).map j := by
      rw [AlgHom.map_adjoin,← Set.range_comp,show j ∘ t = _ from funext ht]
      exact (Set.ext_iff.mp hgen _).mp ⟨a,rfl⟩
    obtain ⟨b,hb,he⟩ := hm
    rwa [hj he] at hb
  have : Algebra.FiniteType k A := ⟨Subalgebra.fg_def.mpr
    ⟨Set.range t,Set.finite_range _,ht'⟩⟩
  have hsec (n) (a) (ha' : a ∈ complete (n • H) 1) : ∃ b, j b = a / (s i)^n := by
    apply ExistsUnique.exists
    apply regularInCodimensionOne hx
    intro P hP
    by_cases h0 : a = 0
    · simp [h0,ord]
    obtain ⟨hs,_,hV,h⟩ := (hchart P.val).mp hP
    have hP' := h P hV
    have hy := (unroundedSectionTest H ⊤ n a h0).mp
      (show a ∈ complete H n from (nsmul_complete H n) ▸ ha') P trivial
    rw [ord,Scheme.ord_div _ h0 (pow_ne_zero _ hs),Scheme.ord_pow]
    have h' : 0 ≤ (ord P a : ℝ) - n * (ord P (s i) : ℝ) := by
      rw [Nat.cast_one,one_mul] at hP'
      rw [show H P = -(ord P (s i) : ℝ) by linarith,mul_neg,← sub_eq_add_neg] at hy
      exact hy
    exact_mod_cast h'
  let R := X.S.presheaf.stalk x
  let := X.S.presheaf.algebra_section_stalk v
  have := ha.isLocalization_stalk v
  let p := ha.primeIdealOf v
  letI := stalkScalar X x
  letI := residueScalar X x
  let γ : A →ₐ[k] R := { (X.S.presheaf.germ U x hxU).hom with
    commutes' := fun a => TopCat.Presheaf.germ_res_apply _ _ _ _ (g a) }
  let ψ := (stalkResidue X x).comp γ
  have hψ (a : A) : ψ a = 0 ↔ a ∈ p.asIdeal := by
    rw [show p = _ from ha.primeIdealOf_eq_map_closedPoint v]
    exact IsLocalRing.residue_eq_zero_iff _
  obtain ⟨T,_,_,_,_,_,_,u,hT,hlen,hres,hu,c,hc⟩ := graph_ring ψ p hψ t ht'
  have := X.locallyFiniteType
  have hdim : ringKrullDim T = d := by
    rw [hT,← topologicalKrullDimAt_eq_affine_open x U hxU ha,
      ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x]
    exact hdimX
  obtain ⟨a,ha'⟩ := hsec m z hz
  refine ⟨γ a,(X.S.algebraMap_germ_eq_germToFunctionField hxU a).trans ha',fun b hb => ?_⟩
  exact order_bound hx hp c₀ hvol hd he i j hj hsec t ht u hdim hlen hres c hc m b z hz hz' a ha'
    (power_at_localization (R := R) p.asIdeal u.toRingHom hu a b hb)

theorem order (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X d) (hd : 0 < d) (he : Embedding H s)
    (x : X.S) (i : Fin e) (hi : GeneratesAt H 1 (s i) x)
    (m : ℕ) (z : X.F) (hz : z ∈ complete (m • H) 1) (hz' : z ≠ 0) :
    ∃ r : X.S.presheaf.stalk x,
      algebraMap (X.S.presheaf.stalk x) X.S.functionField r = z / (s i)^m ∧
      ∀ b : ℕ, r ∈ maximalIdeal _ ^ b → (b : ℝ) ≤ m * I.value (fun _ => H) := by
  refine order_volume hx hp _ ?_ I.dimension hd he x i hi m z hz hz'
  have hgr : Growth (fun n => Module.finrank k (Submodule.span k (complete (n • H) 1))) d
      (I.value fun _ => H) := I.normalized H he.1 (ample hp he)
  unfold Volume
  convert hgr using 1
  funext n
  rw [nsmul_complete]

end BCHM.Bounded.Jets
end
end

/-! Incorporating the reduced simple normal crossings marking into a local cut. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Jets
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {S Z : Divisor X}
    {d p e n : ℕ}

theorem equation_product {ι : Type u} (D : ι → Divisor X) (z : ι → X.F)
    (h : ∀ i, LocalEquation (D i) x (z i)) (T : Finset ι) :
    LocalEquation (∑ i ∈ T, D i) x (∏ i ∈ T, z i) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.prod_empty]
    exact ⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact Session1.frame_mul (h i) ih

theorem snc_equation (hred : ∀ Q, S Q = 0 ∨ S Q = 1)
    (t : Fin d → X.S.presheaf.stalk x)
    (j : {P : Prime X // S P ≠ 0 ∧ x ∈ P.locus} → Fin d)
    (hj : Function.Injective j)
    (he : ∀ P, LocalEquation P.val.divisor x
      (algebraMap (X.S.presheaf.stalk x) X.S.functionField (t (j P))))
    (n : ℕ) :
    ∃ A : Finset (Fin d), LocalEquation (n • S) x
      (algebraMap (X.S.presheaf.stalk x) X.S.functionField (∏ i ∈ A, t i ^ n)) := by
  let U := {P : Prime X // S P ≠ 0 ∧ x ∈ P.locus}
  letI : Fintype U := Fintype.ofInjective j hj
  let l := algebraMap (X.S.presheaf.stalk x) X.S.functionField
  let u (P : U) := l (t (j P))
  obtain ⟨V,hV,hn,h⟩ := equation_product (fun P : U => P.val.divisor) u he Finset.univ
  let A := S.support.filter (fun Q => x ∉ Q.locus)
  let W : X.S.Opens := ⟨⋂ Q ∈ A, Q.locusᶜ,
    isOpen_biInter_finset fun _ _ => isClosed_closure.isOpen_compl⟩
  have hw : x ∈ W := Set.mem_iInter₂.mpr fun _ hQ => (Finset.mem_filter.mp hQ).2
  have hh (Q : Prime X) (hQ : Q.val ∈ V ⊓ W) : S Q = (ord Q (∏ P, u P) : ℝ) := by
    rw [← h Q hQ.1,Finset.sum_apply']
    by_cases h0 : S Q = 0
    · rw [h0]
      exact (Finset.sum_eq_zero fun P _ => by
        have hn : P.val ≠ Q := fun heq => P.property.1 (heq.symm ▸ h0)
        simp [Prime.divisor,hn]).symm
    have hqx : x ∈ Q.locus := by
      by_contra hq'
      have hm : Q ∈ A := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0,hq'⟩
      exact Set.mem_iInter₂.mp hQ.2 Q hm (subset_closure (Set.mem_singleton _))
    let q : U := ⟨Q,h0,hqx⟩
    rw [Finset.sum_eq_single q]
    · simp [q,Prime.divisor,(hred Q).resolve_left h0]
    · intro P _ hp
      have hne : P.val ≠ Q := fun h => hp (Subtype.ext h)
      simp [Prime.divisor,hne]
    · simp
  refine ⟨Finset.univ.image j,?_⟩
  rw [Finset.prod_image hj.injOn,Finset.prod_pow,map_pow,map_prod]
  refine ⟨V ⊓ W,⟨hV,hw⟩,pow_ne_zero _ hn,fun P hP => ?_⟩
  rw [Finsupp.smul_apply,nsmul_eq_mul,hh P hP,ord,ord,Scheme.ord_pow,Int.cast_mul,
    Int.cast_natCast]

theorem frobenius_power {R : Type u} [CommRing R] [IsLocalRing R] [CharP R p]
    (hp : p.Prime) (t : Fin d → R) (ht : Ideal.span (Set.range t) = maximalIdeal R) (e : ℕ) :
    Ideal.span {w : R | ∃ y ∈ maximalIdeal R, w = y^(p^e)} ≤ frobeniusIdeal t (p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  have hm := Ideal.mem_map_of_mem (iterateFrobenius R p e) hy
  rw [← ht,Ideal.map_span,← Set.range_comp] at hm
  exact hm

theorem marking [CharP k p] (hp : p.Prime) (hs : SNCAt S x)
    (hred : ∀ Q, S Q = 0 ∨ S Q = 1)
    (hn : n < p^e) (z : X.S.presheaf.stalk x)
    (heq : LocalEquation Z x (algebraMap _ X.S.functionField z))
    (hz : z ∉ maximalIdeal _ ^ (p^e-n)) :
    ∃ a : X.S.presheaf.stalk x,
      LocalEquation (n • S + Z) x (algebraMap _ X.S.functionField a) ∧
      a ∉ Ideal.span {w | ∃ y ∈ maximalIdeal _, w = y^(p^e)} := by
  let R := X.S.presheaf.stalk x
  let g := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.presheaf.germ ⊤ x trivial
  have : CharP R p := CharP.of_ringHom_of_ne_zero g.hom p hp.ne_zero
  obtain ⟨_,d,t,hd,ht,j,hj,he⟩ := hs
  obtain ⟨A,hA⟩ := snc_equation hred t j hj he n
  refine ⟨z * ∏ i ∈ A, t i^n,?_,fun h => Parameters.survival t ht hd hn A z hz
    (frobenius_power hp t ht e h)⟩
  rw [map_mul,add_comm]
  exact Session1.frame_mul heq hA

end BCHM.Bounded.Jets
end
end
