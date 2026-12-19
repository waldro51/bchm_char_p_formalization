module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Filtration

/-!
# Uniform jet bounds on an affine smooth chart

At a rational point x, lift a prescribed jet to a family of jets over the
whole chart by formal smoothness. Applying a linear functional gives a
linear operator detecting any chosen nonzero section at x. Noetherianity
on the module of rows of operator values gives a common finite bound.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct Classical
open Algebra.TensorProduct
namespace BCHM.Dilution

variable {k A B C : Type*} [Field k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]

private theorem liftTwo [Algebra.FormallySmooth k A]
    (q : A →ₐ[k] B) (σ : C →ₐ[k] A) (τ : C →ₐ[k] B)
    (hσ : IsNilpotent (RingHom.ker σ))
    (h : ∀ a, ∃ c, σ c = a ∧ τ c = q a) :
    ∃ f : A →ₐ[k] C, (∀ a, σ (f a) = a) ∧ ∀ a, τ (f a) = q a := by
  choose t ht hq using h
  let I := RingHom.ker σ ⊓ RingHom.ker τ
  have hi : IsNilpotent I := by
    obtain ⟨n, hn⟩ := hσ
    exact ⟨n, le_bot_iff.mp ((Ideal.pow_right_mono inf_le_left n).trans hn.le)⟩
  have he (u v : C) (hs : σ u = σ v) (ht : τ u = τ v) :
      Ideal.Quotient.mk I u = Ideal.Quotient.mk I v :=
    Ideal.Quotient.eq.mpr ⟨RingHom.mem_ker.mpr (by rw [map_sub, hs, sub_self]),
      RingHom.mem_ker.mpr (by rw [map_sub, ht, sub_self])⟩
  let g : A →ₐ[k] C ⧸ I := {
    toFun := fun a => Ideal.Quotient.mk I (t a)
    map_zero' := by rw [← map_zero (Ideal.Quotient.mk I)]; exact he _ _ (by simp [ht]) (by simp [hq])
    map_one' := by rw [← map_one (Ideal.Quotient.mk I)]; exact he _ _ (by simp [ht]) (by simp [hq])
    map_add' := by
      intro a b
      rw [← map_add]
      exact he _ _ (by simp [ht]) (by simp [hq])
    map_mul' := by
      intro a b
      rw [← map_mul]
      exact he _ _ (by simp [ht]) (by simp [hq])
    commutes' := by
      intro r
      exact he _ (algebraMap k C r) (by simp [ht]) (by simp [hq]) }
  let f := Algebra.FormallySmooth.lift I hi g
  have hf (a : A) : f a - t a ∈ I :=
    Ideal.Quotient.eq.mp (Algebra.FormallySmooth.mk_lift I hi g a)
  refine ⟨f, fun a => ?_, fun a => ?_⟩
  · simpa [ht, sub_eq_zero] using RingHom.mem_ker.mp (hf a).1
  · simpa [hq, sub_eq_zero] using RingHom.mem_ker.mp (hf a).2

private def evaluation (y : A →ₐ[k] k) (B : Type*) [CommRing B] [Algebra k B] :
    A ⊗[k] B →ₐ[k] B :=
  lift ((Algebra.ofId k B).comp y) (AlgHom.id k B) (fun _ _ => Commute.all _ _)

private theorem jetLift [Algebra.FormallySmooth k A] (x : A →ₐ[k] k)
    (q : A →ₐ[k] B) (ε : B →ₐ[k] k) (hq : ∀ a, ε (q a) = x a)
    (hε : IsNilpotent (RingHom.ker ε)) :
    ∃ f : A →ₐ[k] A ⊗[k] B, (∀ a, evaluation x B (f a) = q a) ∧
      ∀ y : A →ₐ[k] k, ∀ a, ε (evaluation y B (f a)) = y a := by
  let σ : A ⊗[k] B →ₐ[k] A :=
    (Algebra.TensorProduct.rid k k A).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k A) ε)
  have hσ : IsNilpotent (RingHom.ker σ) := by
    have hs : Function.Surjective ε := fun r => ⟨algebraMap k B r, ε.commutes r⟩
    have he : RingHom.ker σ = (RingHom.ker ε).map
        (includeRight : B →ₐ[k] A ⊗[k] B) := by
      rw [← lTensor_ker ε hs]
      ext z
      simp only [σ, RingHom.mem_ker, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_eq_zero_iff _ (Algebra.TensorProduct.rid k k A).injective]
    obtain ⟨n, hn⟩ := hε
    exact ⟨n, by rw [he, ← Ideal.map_pow, hn]; simp⟩
  have hσ' (a : A) (b : B) : σ (a ⊗ₜ[k] b) = ε b • a := by
    simp [σ]
  have heval (y : A →ₐ[k] k) (a : A) (b : B) :
      evaluation y B (a ⊗ₜ[k] b) = y a • b := by
    simp [evaluation, Algebra.smul_def]
  have h (a : A) : ∃ z, σ z = a ∧ evaluation x B z = q a := by
    refine ⟨a ⊗ₜ[k] (1 : B) + (1 : A) ⊗ₜ[k] q a - algebraMap k (A ⊗[k] B) (x a),
      ?_, ?_⟩
    · rw [map_sub, map_add, hσ', hσ', hq, σ.commutes]
      simp [Algebra.smul_def]
    · rw [map_sub, map_add, heval, heval, (evaluation x B).commutes]
      simp [Algebra.smul_def]
  obtain ⟨f, hf, hf'⟩ := liftTwo q σ (evaluation x B) hσ h
  refine ⟨f, hf', fun y a => ?_⟩
  have he (z : A ⊗[k] B) : ε (evaluation y B z) = y (σ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [heval, hσ', map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    | add a b ha hb => simp [ha, hb]
  rw [he, hf]

private theorem jetSeparates [Algebra.FormallySmooth k A]
    (x : A →ₐ[k] k) (s : A) (hs : ∃ n : ℕ, s ∉ RingHom.ker x ^ n) :
    ∃ (n : ℕ) (D : A →ₗ[k] A), x (D s) ≠ 0 ∧
      ∀ y : A →ₐ[k] k, ∀ t ∈ RingHom.ker y ^ n, y (D t) = 0 := by
  obtain ⟨n, hn⟩ := hs
  let J := RingHom.ker x ^ n
  let B := A ⧸ J
  let q := Ideal.Quotient.mkₐ k J
  have hn' : n ≠ 0 := by intro h; simp [h] at hn
  let ε : B →ₐ[k] k := Ideal.Quotient.liftₐ J x
    (fun _ ha => RingHom.mem_ker.mp (Ideal.pow_le_self hn' ha))
  have hq (a : A) : ε (q a) = x a := rfl
  have hε : RingHom.ker ε ^ n = 0 := by
    have hker : RingHom.ker ε ≤ (RingHom.ker x).map q := by
      intro b hb
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.mem_map_of_mem q (show a ∈ RingHom.ker x from hb)
    apply le_bot_iff.mp
    apply (Ideal.pow_right_mono hker n).trans
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    exact fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
  obtain ⟨f, hf, he⟩ := jetLift x q ε hq ⟨n, hε⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k
    (show q s ≠ 0 from mt Ideal.Quotient.eq_zero_iff_mem.mp hn)
  let L := (TensorProduct.rid k A).toLinearMap.comp (φ.lTensor A)
  have hL (y : A →ₐ[k] k) (z : A ⊗[k] B) : y (L z) = φ (evaluation y B z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have hev : evaluation y B (a ⊗ₜ[k] b) = y a • b := by simp [evaluation, Algebra.smul_def]
      rw [hev, map_smul]
      simp [L, mul_comm]
    | add u v hu hv => simp [hu, hv]
  refine ⟨n, L.comp f.toLinearMap, ?_, ?_⟩
  · change x (L (f s)) ≠ 0
    rwa [hL, hf]
  · intro y t ht
    let F := (evaluation y B).comp f
    have hle : (RingHom.ker y).map F ≤ RingHom.ker ε := by
      rw [Ideal.map_le_iff_le_comap]
      exact fun a ha => RingHom.mem_ker.mpr ((he y a).trans (RingHom.mem_ker.mp ha))
    have hzero : F t = 0 := by
      have hmem := Ideal.mem_map_of_mem F ht
      rw [Ideal.map_pow] at hmem
      exact (Ideal.pow_right_mono hle n |>.trans hε.le) hmem
    change y (L (f t)) = 0
    rw [hL, show evaluation y B (f t) = 0 from hzero, map_zero]

/-- Uniform separation of all combinations that survive in the completed local
ring, also for a smooth affine scheme with several components. -/
theorem uniformJets [Algebra.FormallySmooth k A] [IsNoetherianRing A]
    {ι : Type*} [Fintype ι] (u : ι → A) :
    ∃ n : ℕ, ∀ c : ι → k, ∀ x : A →ₐ[k] k,
      (∃ m : ℕ, (∑ i, c i • u i) ∉ RingHom.ker x ^ m) →
        (∑ i, c i • u i) ∉ RingHom.ker x ^ n := by
  let rows : Set (ι → A) := {v | ∃ (n : ℕ) (D : A →ₗ[k] A), (∀ i, D (u i) = v i) ∧
    ∀ y : A →ₐ[k] k, ∀ t ∈ RingHom.ker y ^ n, y (D t) = 0}
  obtain ⟨F, hF, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) rows).mp
    (IsNoetherian.noetherian _)
  choose n D hD hvan using fun v : F => hF v.property
  refine ⟨Finset.univ.sup n, fun c x hs hbad => ?_⟩
  let P : Submodule A (ι → A) := {
    carrier := {v | ∑ i, c i * x (v i) = 0}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at *
      exact (congrArg₂ (· + ·) ha hb).trans (add_zero _)
    smul_mem' := by
      intro r v hv
      change ∑ i, c i * x (r * v i) = 0
      simp_rw [map_mul, mul_left_comm (c _) (x r)]
      rw [← Finset.mul_sum, show ∑ i, c i * x (v i) = 0 from hv, mul_zero] }
  have heval (d : A →ₗ[k] A) : x (d (∑ i, c i • u i)) = ∑ i, c i * x (d (u i)) := by
    simp [map_sum]
  have hle : Submodule.span A rows ≤ P := by
    rw [hspan, Submodule.span_le]
    intro v hv
    let j : F := ⟨v, hv⟩
    have h := hvan j x _ (Ideal.pow_le_pow_right (Finset.le_sup (f := n) (Finset.mem_univ j)) hbad)
    rw [heval] at h
    change ∑ i, c i * x (v i) = 0
    simpa only [hD j] using h
  obtain ⟨m, d, hne, hd⟩ := jetSeparates x _ hs
  rw [heval] at hne
  exact hne (hle (Submodule.subset_span (show (fun i => d (u i)) ∈ rows from
    ⟨m, d, fun _ => rfl, hd⟩)))

/-- All nonzero combinations from a finite list have uniformly bounded order
at every rational point of a smooth affine domain. -/
theorem affineOrderBound [Algebra.FormallySmooth k A] [IsDomain A] [IsNoetherianRing A]
    {ι : Type*} [Fintype ι] (u : ι → A) :
    ∃ n : ℕ, ∀ c : ι → k, (∑ i, c i • u i) ≠ 0 →
      ∀ x : A →ₐ[k] k, (∑ i, c i • u i) ∉ RingHom.ker x ^ n := by
  obtain ⟨n,hn⟩ := uniformJets (k := k) u
  refine ⟨n,fun c hs x => hn c x ?_⟩
  by_contra! hh
  apply hs
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top x)]
  simpa using hh

end BCHM.Dilution
end
end
