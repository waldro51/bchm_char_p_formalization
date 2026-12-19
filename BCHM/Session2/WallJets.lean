module

public import BCHM.ComparisonStages
import BCHM.Session2.Sections
import BCHM.Session2.Residues
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Local criteria for jets on an affine wall chart. Only the points of
codimension at most two on the distinguished prime require lifts. We
shrink simultaneously for all generators and use a finite subcover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {Y : Variety k} {m s L : ℕ}

theorem localOpen (P : Divisor Y) (f : Y.F) : IsOpen {x : Y.S | Local P x f} := by
  by_cases hz : f = 0
  · simp [Local,hz]
  let V := {Q : Prime Y | (ord Q f : ℝ) + P Q < 0}
  have hfin : V.Finite := ((finiteOrderSupport f).union P.support.finite_toSet).subset (by
    intro Q hQ
    by_contra hh
    have hp : P Q = 0 := Finsupp.notMem_support_iff.mp (not_or.mp hh).2
    have ho : ord Q f = 0 := not_ne_iff.mp (not_or.mp hh).1
    exact (show (ord Q f : ℝ) + P Q < 0 from hQ).ne (by rw [hp,ho];simp))
  have he : {x : Y.S | Local P x f} = (⋃ Q ∈ V, Q.locus)ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq,Local,hz,false_or,Set.mem_compl_iff,Set.mem_iUnion,not_exists,
      V,Prime.locus,← specializes_iff_mem_closure,not_lt]
    exact ⟨fun h Q hq hsp => hq.not_ge (h Q hsp), fun h Q hq => not_lt.mp fun he => h Q he hq⟩
  rw [he]
  exact (hfin.isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl

variable (A : WallBase Y)

theorem jets (hm : 0 < m) (hc : Cartier (m • A.H))
    (g : Fin s → A.T.F) (hg : ∀ y : A.T.S, ∃ j, GeneratesAt A.H m (g j) y)
    (admissible : Fin s → Y.F → Prop)
    (he : ∀ j t, admissible j t → RestrictsFunction A.π t (g j))
    (hd : ∀ j t u, admissible j t → admissible j u →
      Local (m • A.P - L • A.E.divisor) A.E.val (t-u))
    (hl : ∀ (x : Y.S), Order.coheight x < 3 → A.E.val ⤳ x →
      ∀ j, ∃ t, Local (m • A.P) x t ∧ admissible j t) :
    A.Jets m L := by
  let S := {x : Y.S | Order.coheight x < 3}
  have h (x : S) : ∃ (V : Y.S.affineOpens) (t : Fin s → Y.F), x.val ∈ V.1 ∧
      ∀ j, IsSection A.P V.1 m (t j) ∧ (A.E.val ∈ V.1 → admissible j (t j)) := by
    by_cases hx : A.E.val ⤳ x.val
    · choose t ht hd using hl x.val x.property hx
      let O (j) : Y.S.Opens := ⟨_,localOpen (m • A.P) (t j)⟩
      let V : Y.S.Opens := ⟨_,isOpen_iInter_of_finite fun j => (O j).isOpen⟩
      have hV : x.val ∈ V := Set.mem_iInter.mpr ht
      obtain ⟨U,hu,hx',hU⟩ := exists_isAffineOpen_mem_and_subset hV
      exact ⟨⟨_,hu⟩,t,hx',fun j =>
        ⟨sectionOn.mpr fun _ h => Set.mem_iInter.mp (hU h) j,fun _ => hd j⟩⟩
    let O : Y.S.Opens := ⟨(A.E.locus)ᶜ,isClosed_closure.isOpen_compl⟩
    have ho : x.val ∈ O := fun h => hx (specializes_iff_mem_closure.mpr h)
    obtain ⟨U,hu,hx',hU⟩ := exists_isAffineOpen_mem_and_subset ho
    exact ⟨⟨_,hu⟩,fun _ => 0,hx',fun _ =>
      ⟨.inl rfl,fun he => (hU he (subset_closure rfl)).elim⟩⟩
  choose V t hV ht using h
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian Y.S := {}
  obtain ⟨I,hI⟩ := (NoetherianSpace.isCompact S).elim_finite_subcover
    (fun x => ((V x).1 : Set Y.S)) (fun x => (V x).1.isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hV _⟩)
  let e := (Fintype.equivFin I).symm
  let U : BigOpen Y (Fintype.card I) :=
    ⟨fun l => V (e l).val,fun l => ⟨⟨_,hV _⟩⟩,fun x hx => by
      obtain ⟨z,hz,hm⟩ := Set.mem_iUnion₂.mp (hI hx)
      exact ⟨e.symm ⟨z,hz⟩,by rw [e.apply_symm_apply]; exact hm⟩⟩
  refine ⟨hm,hc,_,_,U,fun j l => t (e l).val j,g,fun j =>
    transferToJet A.normal U A.P A.E m L _ (fun l => (ht _ j).1)
      (fun l l' h h' => hd j _ _ ((ht _ j).2 h) ((ht _ j).2 h')),
    fun j l h => he j _ ((ht _ j).2 h),hg⟩

theorem jetsOne (hm : 0 < m) (hc : Cartier (m • A.H))
    (g : Fin s → A.T.F) (hg : ∀ y : A.T.S, ∃ j, GeneratesAt A.H m (g j) y)
    (hl : ∀ (x : Y.S), Order.coheight x < 3 → A.E.val ⤳ x →
      ∀ j, ∃ t, Local (m • A.P) x t ∧ RestrictsFunction A.π t (g j)) :
    A.Jets m 1 := by
  apply jets A hm hc g hg (fun j t => RestrictsFunction A.π t (g j)) (fun _ _ h => h) _ hl
  intro j t u ht hu
  by_cases h : t-u = 0
  · exact .inl h
  have hr : RestrictsFunction A.π (t-u) 0 := by
    obtain ⟨a,ha,he⟩ := ht
    obtain ⟨b,hb,hf⟩ := hu
    exact ⟨a-b,by rw [map_sub,ha,hb],by rw [map_sub,he,hf,sub_self]⟩
  have ho := (restrictZeroAt A.normal A.π A.generic h).mp hr
  refine .inr fun P hp => ?_
  have hle := Scheme.le_iff_specializes.mpr hp
  have he : A.E = P := by
    by_contra hne
    have hlt := lt_of_le_not_ge hle (fun h => hne (Subtype.ext
      ((Scheme.le_iff_specializes.mp h).antisymm hp).eq))
    have := Order.coheight_add_one_le hlt
    rw [P.property,A.E.property] at this
    norm_num at this
  rw [← he]
  simpa [Prime.divisor,A.avoids,← sub_eq_add_neg] using
    (sub_nonneg.mpr (show (1:ℝ) ≤ ord A.E (t-u) by exact_mod_cast ho))

end BCHM.Comparison.WallChart
end
