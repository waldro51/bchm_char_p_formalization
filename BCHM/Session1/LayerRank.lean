module

public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rank estimates for a layer of the powers of the ideal of a curve.
The comparison is by simultaneous clearing of denominators at the generic
point. In a given degree only a complement to a fixed translate of the
restricted linear system has to be estimated separately. -/
@[expose] public noncomputable section
open Module Submodule
open scoped Pointwise Classical
universe u
namespace BCHM.Session1.Loss
variable {k R K : Type u} [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  {U V W Y Z : Submodule k R} {d r : ℕ}

lemma split_space (h : V ≤ U) (hu : U.FG) :
    ∃ L : Submodule k R, L.FG ∧ V ⊔ L = U ∧ Disjoint V L ∧
      finrank k V + finrank k L = finrank k U := by
  have := Module.Finite.of_fg hu
  obtain ⟨L,hl⟩ := (V.comap U.subtype).exists_isCompl
  have hv := Submodule.map_comap_subtype U V
  rw [inf_eq_right.mpr h] at hv
  have h₀ := congrArg (Submodule.map U.subtype) hl.sup_eq_top
  rw [Submodule.map_sup,hv,Submodule.map_subtype_top] at h₀
  have h₁ := congrArg (Submodule.map U.subtype) hl.inf_eq_bot
  rw [Submodule.map_inf _ U.subtype_injective,hv,Submodule.map_bot] at h₁
  have hfg := (Module.Finite.iff_fg.mp (inferInstance : Module.Finite k L)).map U.subtype
  refine ⟨_,hfg,h₀,disjoint_iff.mpr h₁,?_⟩
  have := Module.Finite.of_fg hfg
  have := Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  have he := Submodule.finrank_sup_add_finrank_inf_eq V (L.map U.subtype)
  rw [h₀,h₁,finrank_bot,add_zero] at he
  exact he.symm

def vanish (p : R →ₐ[k] K) (U : Submodule k R) := U ⊓ LinearMap.ker p.toLinearMap

def imageRank (p : R →ₐ[k] K) (U : Submodule k R) := finrank k (U.map p.toLinearMap)

lemma image_rank (p : R →ₐ[k] K) (hu : U.FG) :
    finrank k (vanish p U) + imageRank p U = finrank k U := by
  have := Module.Finite.of_fg hu
  have h := (p.toLinearMap.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,add_comm] at h
  exact h

def columns (L : Submodule k R) (b : Fin d → R) : (Fin d → L) →ₗ[k] R where
  toFun v := ∑ i, (v i).val * b i
  map_add' v w := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a v := by simp [smul_mul_assoc,Finset.smul_sum]

lemma range_columns (L : Submodule k R) (b : Fin d → R) :
    LinearMap.range (columns L b) = L * span k (Set.range b) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change (∑ i, (v i).val * b i) ∈ _
    apply Submodule.sum_mem
    exact fun i _ =>
      mul_mem_mul (v i).property (subset_span (Set.mem_range_self i))
  rw [Submodule.mul_le]
  intro x hx y hy
  induction hy using span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    refine ⟨fun j => if j = i then ⟨x,hx⟩ else 0,?_⟩
    simp [columns,apply_ite]

lemma rank_columns (hu : U.FG) (b : Fin d → R) :
    finrank k (U * span k (Set.range b) : Submodule k R) ≤ d * finrank k U := by
  have := Module.Finite.of_fg hu
  rw [← range_columns]
  simpa [Module.finrank_pi_fintype] using (columns U b).finrank_range_le

lemma rank_sup (hu : U.FG) (hv : V.FG) :
    finrank k (U ⊔ V : Submodule k R) ≤ finrank k U + finrank k V := by
  have := Module.Finite.of_fg hu
  have := Module.Finite.of_fg hv
  rw [← Submodule.finrank_sup_add_finrank_inf_eq U V]
  exact Nat.le_add_right _ _

lemma rank_product (hu : U.FG) (hz : Z.FG) :
    finrank k (U * Z : Submodule k R) ≤ finrank k Z * finrank k U := by
  have := Module.Finite.of_fg hz
  let b := Module.finBasis k Z
  let z : Fin (finrank k Z) → R := fun i => (b i).val
  have he : span k (Set.range z) = Z := by
    rw [show Set.range z = Z.subtype '' Set.range b by rw [← Set.range_comp]; rfl,
      ← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
  have h := rank_columns hu z
  rw [he] at h
  exact h

lemma finite_of_le (hu : U.FG) (h : V ≤ U) : V.FG := by
  have := Module.Finite.of_fg hu
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective _ (Submodule.inclusion_injective h))

lemma split_kernel (p : R →ₐ[k] K) (hu : U.FG) :
    ∃ L : Submodule k R, L.FG ∧ L ≤ U ∧ vanish p U ⊔ L = U ∧
      (∀ x ∈ L, p x = 0 → x = 0) ∧ finrank k L = imageRank p U := by
  obtain ⟨L,hl,he,h₀,hr⟩ := split_space (show vanish p U ≤ U from inf_le_left) hu
  have hle : L ≤ U := le_sup_right.trans he.le
  refine ⟨L,hl,hle,he,fun x hx hp => ?_,Nat.add_left_cancel (hr.trans (image_rank p hu).symm)⟩
  exact Submodule.disjoint_def.mp h₀ x ⟨hle hx,hp⟩ hx

lemma mul_mono {X : Submodule k R} (hu : U ≤ V) (hw : W ≤ X) : U*W ≤ V*X :=
  Submodule.mul_le.mpr fun _ hx _ hy => mul_mem_mul (hu hx) (hw hy)

lemma lower (p : R →ₐ[k] K) (hu : U.FG) (hz : Z.FG) (hy : Y ≤ Z)
    (b : Fin d → R) (hb : ∀ i, b i ∈ Z)
    (hind : ∀ c : Fin d → R, ∑ i, c i * b i ∈ U * Y → ∀ i, p (c i) = 0) :
    finrank k (U*Y : Submodule k R) + d * imageRank p U ≤ finrank k (U*Z : Submodule k R) := by
  obtain ⟨L,hl,hle,_,hinj,hr⟩ := split_kernel p hu
  have := Module.Finite.of_fg hl
  have := Module.Finite.of_fg (hu.mul (finite_of_le hz hy))
  have := Module.Finite.of_fg (hu.mul hz)
  let f := (U*Y : Submodule k R).subtype.coprod (columns L b)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,v⟩ h
    change x.val + ∑ i, (v i).val * b i = 0 at h
    have hs : ∑ i, (v i).val * b i ∈ U*Y :=
      by rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem x.property
    have hv : v = 0 := funext fun i =>
      Subtype.ext (hinj _ (v i).property (hind _ hs i))
    subst v
    simp at h
    exact Prod.ext h rfl
  have hle' : ∀ x, f x ∈ U*Z := by
    rintro ⟨x,v⟩
    change x.val + (∑ i, (v i).val * b i) ∈ U*Z
    refine add_mem (mul_mono le_rfl hy x.property) ?_
    exact Submodule.sum_mem _ (fun i _ => mul_mem_mul (hle (v i).property) (hb i))
  have h := LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict (U*Z) hle')
    (fun _ _ he => hf (congrArg Subtype.val he))
  simpa [Module.finrank_prod,Module.finrank_pi_fintype,hr] using h

lemma upper (p : R →ₐ[k] K) (hu : U.FG) (hz : Z.FG) (hy : Y ≤ Z)
    (b : Fin d → R) (hb : ∀ i, b i ∈ Z)
    (hk : vanish p U * Z ≤ U*Y) (hv : V ≤ U) (ht : V*Z ≤ U * span k (Set.range b)) :
    finrank k (U*Z : Submodule k R) ≤
      finrank k (U*Y : Submodule k R) + d * imageRank p U +
        finrank k Z * (imageRank p U - imageRank p V) := by
  obtain ⟨L,hl,hle,he,_,hr⟩ := split_kernel p hu
  let N := vanish p U ⊔ V
  have hn : N ≤ U := sup_le inf_le_left hv
  obtain ⟨E,hE,hU,_,hc⟩ := split_space hn hu
  have hdim : finrank k E ≤ imageRank p U - imageRank p V := by
    have h₀ := image_rank p hu
    have h₁ := image_rank p (finite_of_le hu hn)
    have h₂ : vanish p U ≤ vanish p N := le_inf le_sup_left inf_le_right
    have h₃ : V.map p.toLinearMap ≤ N.map p.toLinearMap := Submodule.map_mono le_sup_right
    have := Module.Finite.of_fg (finite_of_le (finite_of_le hu hn)
      (show vanish p N ≤ N from inf_le_left))
    have := Module.Finite.of_fg ((finite_of_le hu hn).map p.toLinearMap)
    have h₄ := Submodule.finrank_mono h₂
    have h₅ : imageRank p V ≤ imageRank p N := Submodule.finrank_mono h₃
    omega
  let B := span k (Set.range b)
  have hB : B ≤ Z := span_le.mpr (Set.range_subset_iff.mpr hb)
  have hnz : N*Z ≤ U*Y ⊔ L*B := by
    have hub : U*B ≤ U*Y ⊔ L*B := by
      calc
        U*B = (vanish p U ⊔ L)*B := by rw [he]
        _ ≤ _ := by rw [Submodule.sup_mul]; exact sup_le_sup ((mul_mono le_rfl hB).trans hk) le_rfl
    unfold N
    rw [Submodule.sup_mul]
    exact sup_le (hk.trans le_sup_left) (ht.trans hub)
  have hle' : U*Z ≤ (U*Y ⊔ L*B) ⊔ E*Z := by
    calc
      U*Z = (N ⊔ E)*Z := by rw [hU]
      _ ≤ _ := by rw [Submodule.sup_mul]; exact sup_le_sup hnz le_rfl
  have h₁ := hu.mul (finite_of_le hz hy)
  have h₂ := hl.mul (finite_of_le hz hB)
  have h₃ := hE.mul hz
  have := Module.Finite.of_fg ((h₁.sup h₂).sup h₃)
  apply (Submodule.finrank_mono hle').trans
  apply (rank_sup (h₁.sup h₂) h₃).trans
  refine Nat.add_le_add ((rank_sup h₁ h₂).trans (Nat.add_le_add_left ?_ _))
    ((rank_product hE hz).trans (Nat.mul_le_mul_left _ hdim))
  rw [← hr]
  exact rank_columns hl b

end BCHM.Session1.Loss
end
