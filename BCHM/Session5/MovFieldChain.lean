module

public import BCHM.Session5.MovFieldSpan
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-! Propagation of a finite family of evaluations along a chain. A link
allows an endpoint value to depend on a jet at the preceding point.
The constants in the bound depend only on the endpoint fields and
the link lengths, independently of the family of functions. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    {R S E : Type u} [Field R] [Field S] [Field E]
    [Algebra K R] [Algebra K S] [Algebra K E]

variable {ι : Type u} [Fintype ι]

def Link (x y : R →ₐ[K] Ω) (v : ι → R) (m : ℕ) :=
  ∀ c : ι → Ω, (∑ i, c i ⊗ₜ[K] v i) ∈ ideal x ^ m → ∑ i, c i * y (v i) = 0

def Independent (x y : R →ₐ[K] Ω) (v : ι → R) :=
  ∀ c : ι → R, ∑ i, x (c i) * y (v i) = 0 → ∀ i, c i = 0

def coeffMap (R : Type u) [Field R] [Algebra K R] (a : Ω →ₐ[K] E) :
    Ω ⊗[K] R →ₐ[K] E ⊗[K] R :=
  Algebra.TensorProduct.map a (AlgHom.id _ _)

lemma coeff_mem (x : R →ₐ[K] Ω) (a : Ω →ₐ[K] E) {m : ℕ} {z}
    (h : z ∈ ideal x ^ m) : coeffMap R a z ∈ ideal (a.comp x) ^ m := by
  have he : (ideal x).map (coeffMap R a) ≤ ideal (a.comp x) := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply ideal_le
    intro r
    change coeffMap R a (delta x r) ∈ ideal (a.comp x)
    rw [delta,map_sub]
    change a 1 ⊗ₜ[K] r - a (x r) ⊗ₜ[K] (1:R) ∈ ideal (a.comp x)
    rw [map_one]
    exact delta_mem (a.comp x) r
  have hm := Ideal.mem_map_of_mem (coeffMap R a) h
  rw [Ideal.map_pow] at hm
  exact (Ideal.pow_right_mono he _) hm

lemma Link.descent {x y : R →ₐ[K] Ω} {v : ι → R} {m : ℕ} (a : Ω →ₐ[K] E)
    (h : Link (a.comp x) (a.comp y) v m) : Link x y v m := by
  intro c hc
  have h' := coeff_mem x a hc
  rw [map_sum] at h'
  apply a.injective
  rw [map_sum,map_zero]
  simpa only [map_mul] using! h (fun i => a (c i)) h'

lemma jet_eq_zero {x : R →ₐ[K] Ω} {v : ι → R} {m : ℕ} {c : ι → Ω} :
    (∑ i, c i • jet x m (v i)) = 0 ↔ (∑ i, c i ⊗ₜ[K] v i) ∈ ideal x ^ m := by
  let q := Ideal.Quotient.mkₐ Ω (ideal x ^ m)
  have he (i) : c i • jet x m (v i) = q (c i ⊗ₜ[K] v i) := by
    change c i • q (1 ⊗ₜ[K] v i) = _
    rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  simp only [he,← map_sum]
  exact Ideal.Quotient.eq_zero_iff_mem

lemma Link.operator {x y : R →ₐ[K] Ω} {v : ι → R} {m : ℕ} (h : Link x y v m) :
    ∃ d : R →ₗ[K] Ω, OrderLt x m d ∧ ∀ i, d (v i) = y (v i) := by
  let q := Ideal.Quotient.mkₐ Ω (ideal x ^ m)
  let f := Fintype.linearCombination Ω (fun i => jet x m (v i))
  let l := Fintype.linearCombination Ω (fun i => y (v i))
  obtain ⟨L,hL⟩ := linearTransfer f l (fun z hz => h z (jet_eq_zero.mp hz))
  refine ⟨fromScalar (L.comp q.toLinearMap),?_,fun i => ?_⟩
  · intro z hz
    rw [eval_fromScalar,LinearMap.comp_apply]
    have he : q.toLinearMap z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [he,map_zero]
  have he := LinearMap.congr_fun hL (Pi.single i 1)
  change L (jet x m _) = y _
  simpa [f,l,Fintype.linearCombination_apply,Pi.single_apply,ite_smul] using he

lemma Independent.linear {x y : R →ₐ[K] Ω} {v : ι → R}
    (h : Independent x y v) {m : ℕ} (d : R →ₗ[K] Ω) (hd : OrderLt x m d)
    (he : ∀ i, d (v i) = y (v i)) :
    LinearIndependent R (fun i => jet (AlgHom.id K R) m (v i)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => h c ?_
  have h' := hd _ (coeff_mem (AlgHom.id K R) x (jet_eq_zero.mp hc))
  rw [map_sum,map_sum] at h'
  change (∑ i, eval d (x (c i) ⊗ₜ[K] v i)) = 0 at h'
  simpa only [eval_tmul,he] using h'

lemma linkBound [Algebra.EssFiniteType K Ω] (x : R →ₐ[K] Ω) :
    ∃ M : ℕ, 0 < M ∧ ∀ {ι : Type u} [Fintype ι] (v : ι → R) (m : ℕ)
      (y : R →ₐ[K] Ω), Link x y v m →
      ∃ d : Ω →ₗ[K] Ω, OrderLt (AlgHom.id K Ω) (M*m) d ∧ ∀ i, d (x (v i)) = y (v i) := by
  letI := x.toRingHom.toAlgebra
  have : IsScalarTower K R Ω := IsScalarTower.of_algebraMap_eq fun a => (x.commutes a).symm
  obtain ⟨M,hM,h⟩ := reflectsExists (R := R) (AlgHom.id K Ω)
  refine ⟨M,hM,fun v m y hl => ?_⟩
  obtain ⟨e,he,he'⟩ := hl.operator
  obtain ⟨d,hd,hd'⟩ := h.extend (m := m) (d := e) he
  exact ⟨d,hd,fun i => (hd' _).trans (he' i)⟩

lemma chainField [Algebra.EssFiniteType K R] {n : ℕ}
    (x : Fin n → R →ₐ[K] Ω) :
    ∃ (A : IntermediateField K Ω) (z : Fin n → R →ₐ[K] A),
      Algebra.EssFiniteType K A ∧ ∀ i, A.val.comp (z i) = x i := by
  obtain ⟨U,hU⟩ := IntermediateField.fg_top_iff.mpr (inferInstance : Algebra.EssFiniteType K R)
  let T := ⋃ i, (x i) '' (U : Set R)
  let A := IntermediateField.adjoin K T
  have ha (i : Fin n) (r : R) : x i r ∈ A := by
    have h : (x i).fieldRange ≤ A := by
      rw [← IntermediateField.map_top,← hU,IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.mpr fun z hz =>
        IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.mpr ⟨i,hz⟩)
    exact h (show x i r ∈ (x i).fieldRange from ⟨r,rfl⟩)
  have ht : T.Finite := Set.finite_iUnion fun _ => U.finite_toSet.image _
  exact ⟨A,fun i => (x i).codRestrict A.toSubalgebra (ha i),
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite ht),
    fun i => rfl⟩

theorem chainBound [Algebra.EssFiniteType K R] {n : ℕ}
    (x : Fin (n+1) → R →ₐ[K] Ω) (b : Fin n → ℕ)
    {r : ℕ} (hr : Algebra.trdeg K R ≤ r) :
    ∃ B : ℕ, ∀ m : ℕ, 0 < m → ∀ {ι : Type u} [Fintype ι] (v : ι → R),
      Independent (x 0) (x (Fin.last n)) v →
      (∀ i, Link (x i.castSucc) (x i.succ) v (b i*m)) →
      Fintype.card ι ≤ m^r * B := by
  obtain ⟨A,z,hA,hz⟩ := chainField x
  choose N _ hN using fun i => linkBound (z i)
  have hd : ∃ s : ℕ, Algebra.trdeg K R = s ∧ s ≤ r := by
    obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K R
    have := finite_of_isTranscendenceBasis hs
    let _ := Fintype.ofFinite s
    have he := hs.cardinalMk_eq_trdeg.symm
    rw [Cardinal.mk_fintype] at he
    exact ⟨_,he,by exact_mod_cast (he.ge.trans hr)⟩
  obtain ⟨s,hs,hs'⟩ := hd
  obtain ⟨a,ha⟩ := jet_size (AlgHom.id K R) hs
  have ht (i : Fin (n+1)) : ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      ∀ {ι : Type u} [Fintype ι] (v : ι → R),
      (∀ j, Link (x j.castSucc) (x j.succ) v (b j*m)) →
      ∃ d : R →ₗ[K] A, OrderLt (z 0) (C*m) d ∧ ∀ j, d (v j) = z i (v j) := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨1,one_pos,fun m hm ι _ v _ => ⟨(z 0).toLinearMap,?_,fun _ => rfl⟩⟩
      intro w hw
      rw [eval_algHom]
      exact (Ideal.pow_le_self (mul_pos one_pos hm).ne' hw)
    | succ i ih =>
      obtain ⟨c,hc,h⟩ := ih
      refine ⟨c + N i.castSucc * b i,by omega,fun m hm ι _ v hl => ?_⟩
      obtain ⟨d,hd,hg⟩ := h m hm v hl
      have he := Link.descent (x := z i.castSucc) (y := z i.succ) (v := v) (m := b i*m)
        A.val (by rw [hz,hz]; exact hl i)
      obtain ⟨e,he,he'⟩ := hN i.castSucc v _ _ he
      refine ⟨e.comp d,?_,fun j => by rw [LinearMap.comp_apply,hg,he']⟩
      rw [add_mul,mul_assoc]
      exact he.comp hd
  obtain ⟨C,hC,h⟩ := ht (Fin.last n)
  refine ⟨C^s*a,fun m hm ι _ v hi hl => ?_⟩
  obtain ⟨d,hd,he⟩ := h m hm v hl
  have h' : Independent (z 0) (z (Fin.last n)) v := by
    intro e hev
    apply hi e
    have hh := congrArg A.val hev
    simpa only [map_sum,map_mul,map_zero,← AlgHom.comp_apply,hz] using hh
  refine (ha _ (mul_pos hC hm) v (h'.linear d hd he)).trans ?_
  rw [mul_comm C m,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hm hs')

end BCHM.NV.FieldJet
end

