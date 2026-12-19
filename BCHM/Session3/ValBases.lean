module

public import BCHM.Types.Valuations
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import BCHM.Session3.Frames
import StacksFrontier.FieldTheory.FrobeniusDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Comparing coordinate presentations over p-th powers with transcendence degree. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry TopologicalSpace

universe u
namespace BCHM.Graphs

variable {k K : Type u} [Field k] [Field K] {p : ℕ}

private lemma power_degree (k K : Type u) [Field k] [Field K]
    [PerfectField k] [CharP k p] [CharP K p] [Algebra k K] [Algebra.EssFiniteType k K]
    [Fact p.Prime] :
    Module.finrank (frobenius K p).fieldRange K = p ^ Cardinal.toNat (Algebra.trdeg k K) := by
  have : Algebra.FormallySmooth k K := Algebra.formallySmooth_of_perfectField _ _
  rw [← compositumFrobenius_eq_fieldRange_frobenius k K p,
    finrank_compositumFrobenius_eq_pow_trdeg]

lemma variety_projections [PerfectField k] [CharP k p] (hp : p.Prime)
    (X : Variety k) (n : ℕ) (hdim : topologicalKrullDim X.S = n) :
    Nonempty (Projections X p n) := by
  classical
  let := X.scalars
  have : Fact p.Prime := ⟨hp⟩
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  obtain ⟨hft, hdim'⟩ := X.genericDimension
  have hdeg : Cardinal.toNat (Algebra.trdeg k X.F) = n := by
    exact_mod_cast hdim'.symm.trans hdim
  let L := (frobenius X.F p).fieldRange
  have hd : Module.finrank L X.F = p ^ n := (power_degree (p := p) k X.F).trans (by rw [hdeg])
  have := Module.finite_of_finrank_pos (hd.symm ▸ pow_pos hp.pos n : 0 < Module.finrank L X.F)
  let b := Module.finBasisOfFinrankEq L X.F hd
  let F := fun z : X.F => (⟨z^p,RingHom.mem_fieldRange.mpr ⟨z,rfl⟩⟩ : L)
  have inj : Function.Injective F := fun x y h => frobenius_inj X.F p (congrArg Subtype.val h)
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp y.property
    exact ⟨x,Subtype.ext hx⟩
  choose root hroot using surj
  have hx (z : Fin (p^n) → X.F) :
      b.equivFun.symm (fun i => F (z i)) = ∑ i, b i * z i ^ p := by
    rw [b.equivFun_symm_apply]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  refine ⟨⟨b, fun i f => root (b.equivFun f i), ?_, ?_⟩⟩
  · intro f
    rw [← hx]
    simp only [hroot, LinearEquiv.symm_apply_apply]
  · intro f z hz i
    rw [← hx] at hz
    apply inj
    rw [hroot,hz, LinearEquiv.apply_symm_apply]

/-- A list independent over p-th powers stays independent in the subfield
it generates. Only that finitely generated field enters the degree formula. -/
lemma independent_residues [PerfectField k] [CharP k p] [Algebra k K]
    (hp : p.Prime) (r : ℕ) (b : Fin (p^r) → K)
    (h : ∀ f : K, ∃! c : Fin (p^r) → K, f = ∑ i, b i * (c i)^p) :
    ∃ t : Fin r → K, AlgebraicIndependent k t := by
  classical
  let E := IntermediateField.adjoin k (Set.range b)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP E p := CharP.of_ringHom_of_ne_zero (algebraMap k E) p hp.ne_zero
  have : Finite (Set.range b) := Set.finite_range b
  have : Algebra.EssFiniteType k E := by unfold E; infer_instance
  let L := (frobenius E p).fieldRange
  let u : Fin (p^r) → E := fun i => ⟨b i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hi : LinearIndependent L u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    choose c hc using fun j => RingHom.mem_fieldRange.mp (a j).property
    have he : (0 : K) = ∑ j, b j * (c j : K)^p := by
      have h' := congrArg E.val ha
      rw [map_sum, map_zero] at h'
      rw [← h']
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Subfield.smul_def, smul_eq_mul, ← hc, frobenius_def, map_mul, map_pow]
      exact mul_comm _ _
    have hz : (fun j => (c j : K)) = fun _ => 0 := (h 0).unique he (by simp [zero_pow hp.ne_zero])
    have hci : c i = 0 := Subtype.ext (congrFun hz i)
    exact Subtype.ext ((hc i).symm.trans (by rw [hci,map_zero]; rfl))
  have hd : Module.finrank L E = p ^ Cardinal.toNat (Algebra.trdeg k E) := power_degree k E
  have := Module.finite_of_finrank_pos (hd.symm ▸ pow_pos hp.pos _ : 0 < Module.finrank L E)
  have hle := hi.fintype_card_le_finrank
  rw [Fintype.card_fin,hd] at hle
  have hr := (pow_le_pow_iff_right₀ hp.one_lt).mp hle
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k E
  rw [← hs.cardinalMk_eq_trdeg] at hr
  have hfin : s.Finite := Cardinal.lt_aleph0_iff_finite.mp
    (hs.cardinalMk_eq_trdeg.trans_lt (trdeg_lt_aleph0 k E))
  let := hfin.fintype
  rw [Cardinal.mk_fintype, Cardinal.toNat_natCast] at hr
  let f := (Fintype.equivFin s).symm ∘ Fin.castLE hr
  have hinj : Function.Injective f :=
    (Fintype.equivFin s).symm.injective.comp (Fin.castLE_injective hr)
  exact ⟨_, (hs.1.comp f hinj).map' E.val.injective⟩

end BCHM.Graphs
end
end
