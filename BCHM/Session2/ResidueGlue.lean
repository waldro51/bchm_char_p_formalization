module

public import BCHM.Session2.LatticeDivisor
import BCHM.Divisors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Lift locally on a prime divisor and glue the differences by
vanishing for the divisorial kernel. Charts missing the prime use zero
as their initial lift. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.ResidueGlue
open Lattice Frobenius
variable {k : Type u} [Field k] {X Y : Variety k} {L : Prime X} {ν : Normalization L Y}
    {D H : Divisor X} {x : X.S} {s : Y.F} {f g : X.F}

theorem zeroResidue (hx : IsNormal X.S) (ν : Normalization L Y) (hd : D L = 0)
    (hf : Local (D-L.divisor) L.val f) : RestrictsFunction ν.ι f 0 := by
  by_cases h0 : f = 0
  · exact ⟨0,by simp [h0],map_zero (ν.ι.stalkMap _).hom⟩
  apply (restrictZeroIff hx ν h0).mpr
  have h := hf.resolve_left h0 L (specializes_refl _)
  simp only [Finsupp.sub_apply,hd,Prime.divisor,Finsupp.single_eq_same] at h
  exact_mod_cast (show (1 : ℝ) ≤ ord L f by linarith)

theorem difference (hx : IsNormal X.S) (hd : D L = 0) (hf : Local D x f) (hg : Local D x g)
    (hr : L.val ⤳ x → RestrictsFunction ν.ι f s ∧ RestrictsFunction ν.ι g s) :
    Local (D-L.divisor) x (f-g) := by
  by_cases h0 : f-g = 0
  · exact .inl h0
  refine .inr fun Q hQ => ?_
  by_cases he : L = Q
  · subst Q
    obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := hr hQ
    have hz : RestrictsFunction ν.ι (f-g) 0 :=
      ⟨a-b,by rw [map_sub,ha,hb],by rw [map_sub,ha',hb',sub_self]⟩
    have h := (restrictZeroIff hx ν h0).mp hz
    simp only [Finsupp.sub_apply,hd,Prime.divisor,Finsupp.single_eq_same]
    linarith [show (1 : ℝ) ≤ ord L (f-g) by exact_mod_cast h]
  simpa [Prime.divisor,he] using (localSub hx hf hg).resolve_left h0 Q hQ

theorem glue (hx : IsNormal X.S) (ν : Normalization L Y) (hd : (D+H) L = 0)
    (hc : Cartier H) (hz : H1Zero (divisorial hx (D-L.divisor)) H)
    (hs : ∀ y : Y.S, s ∈ LocalImage ν (D+H) (ν.ι y)) : s ∈ Image ν (D+H) := by
  have he : Set.range ν.ι = L.locus := by
    have := ν.finite
    apply Set.Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      rw [Prime.locus,← ν.generic,← specializes_iff_mem_closure]
      exact ν.ι.base.hom.map_specializes (genericPoint_specializes y)
    · rw [Prime.locus]
      apply closure_minimal (Set.singleton_subset_iff.mpr (show L.val ∈ Set.range ν.ι from ⟨_,ν.generic⟩))
      exact ν.ι.isClosedMap.isClosed_range
  have h (x : X.S) : ∃ (V : X.S.affineOpens) (f : X.F), x ∈ V.val ∧
      On (D+H) V.val f ∧ (L.val ∈ V.val → RestrictsFunction ν.ι f s) := by
    by_cases h : x ∈ L.locus
    · rw [← he] at h
      obtain ⟨y,rfl⟩ := h
      obtain ⟨f,hf,hr⟩ := hs y
      obtain ⟨W,hw,hW⟩ := onNear hf
      obtain ⟨U,hu,hx',hsub⟩ := exists_isAffineOpen_mem_and_subset hw
      exact ⟨⟨U,hu⟩,f,hx',fun z hz => hW z (hsub hz),fun _ => hr⟩
    let V : X.S.Opens := ⟨L.locusᶜ,isClosed_closure.isOpen_compl⟩
    obtain ⟨U,hu,hx',hsub⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ V from h)
    exact ⟨⟨U,hu⟩,0,hx',fun _ _ => .inl rfl,fun h => (hsub h (subset_closure rfl)).elim⟩
  choose U a hu ha hr using h
  have := X.compact
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover
    (fun y => ((U y).val : Set X.S)) (fun y => (U y).val.isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hu y⟩)
  let e := (Fintype.equivFin J).symm
  let V (i) := U (e i).val
  let b (i) := a (e i).val
  have hcov (x : X.S) : ∃ i, x ∈ (V i).val := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
    exact ⟨e.symm ⟨y,hy⟩,by simpa [V]⟩
  have hker (x : X.S) (v : Fin 1 → X.F) :
      Twist (divisorial hx (D-L.divisor)) H x v ↔ Local (D+H-L.divisor) x (v 0) := by
    rw [divisorial_twist hx hc,sub_add_eq_add_sub]
  have hdiff (i j) (x : X.S) (hi : x ∈ (V i).val) (hj : x ∈ (V j).val) :
      Local (D+H-L.divisor) x (b j-b i) :=
    difference hx hd (ha _ _ hj) (ha _ _ hi) (ν := ν) (s := s) fun h =>
      ⟨hr _ (h.mem_open (V j).val.isOpen hj),hr _ (h.mem_open (V i).val.isOpen hi)⟩
  obtain ⟨c,hc',heq⟩ := hz _ V (fun _ => ⟨⟨_,hu _⟩⟩) hcov
    (fun i j _ => b j - b i) (fun i j x hi hj => (hker x _).mpr (hdiff i j x hi hj))
    (fun _ _ _ => by funext l; simp only [Pi.add_apply]; abel)
  obtain ⟨i,hi⟩ := hcov L.val
  refine ⟨b i - c i 0,fun x => ?_,?_⟩
  · obtain ⟨j,hj⟩ := hcov x
    have he' : b j - b i = c j 0 - c i 0 := congrFun (heq i j) 0
    rw [show b i - c i 0 = b j - c j 0 by
      calc
        _ = b j - c j 0 - (b j - b i) + (c j 0 - c i 0) := by abel
        _ = _ := by rw [he']; abel]
    exact localSub hx (ha _ _ hj) (localMono (sub_le_self _ (primeEffective _))
      ((hker x _).mp (hc' j x hj)))
  · obtain ⟨v,hv,hv'⟩ := hr _ hi
    obtain ⟨w,hw,hw'⟩ := zeroResidue hx ν hd ((hker _ _).mp (hc' i _ hi))
    exact ⟨v-w,by rw [map_sub,hv,hw],by rw [map_sub,hv',hw',sub_zero]⟩

end BCHM.Comparison.ResidueGlue
end
