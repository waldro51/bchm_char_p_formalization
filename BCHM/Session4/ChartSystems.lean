module

public import BCHM.Session4.SurfaceCharts
import Mathlib.Topology.NoetherianSpace

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 BB
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X}

/-- All selected sections have the same degree, and their nonvanishing
loci cover precisely the prescribed open. In particular the closed
complement may be the union of a curve and an isolated point. -/
theorem prescribedBase (hx : IsNormal X.S) (ha : AffineSystem H) (O : X.S.Opens) :
    ∃ (m r : ℕ) (s : Fin r → X.F) (V : Fin r → X.S.Opens), 0 < m ∧
      (∀ i, Chart (m • H) (s i) (V i)) ∧ (∀ i, V i ≤ O) ∧
      ∀ x ∈ O, ∃ i, x ∈ V i := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  choose n f U hn hu hle hc using (fun x : O => chartBasis hx ha O x x.property)
  obtain ⟨S,hS⟩ := (NoetherianSpace.isCompact (O : Set X.S)).elim_finite_subcover
    (fun x => (U x : Set X.S)) (fun x => (U x).isOpen)
    (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,hu ⟨x,h⟩⟩)
  let d := ∏ x ∈ S, n x
  have hd : 0 < d := Finset.prod_pos fun x _ => hn x
  have he (x : S) : ∃ t : X.F, Chart (d • H) t (U x.val) := by
    obtain ⟨a,he⟩ := Finset.dvd_prod_of_mem n x.property
    have hpos : 0 < a := Nat.pos_of_ne_zero fun h => hd.ne' (by rw [show d = n x.val * a from he,h,mul_zero])
    rw [show d = n x.val * a from he,mul_comm,mul_smul]
    exact ⟨_,(hc x.val).power hpos⟩
  choose t ht using he
  let e := (Fintype.equivFin S).symm
  refine ⟨d,_,fun i => t (e i),fun i => U (e i).val,hd,fun i => ht (e i),
    fun i => hle (e i).val,fun x hx => ?_⟩
  obtain ⟨u,hu,hxu⟩ := Set.mem_iUnion₂.mp (hS hx)
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  exact ⟨i,by change x ∈ U (e i).val; rw [hi]; exact hxu⟩

/-- The complement of the divisor of a nonzero rational section is
exactly its generation locus, including at nonclosed points. -/
theorem generationLocus {D A : Divisor X} {s : X.F} (h : Principal (A - D) s)
    (x : X.S) : x ∉ support A ↔ GeneratesAt D 1 s x := by
  have eq (P : Prime X) : (ord P s : ℝ) + (↑(1:ℕ) : ℝ) * D P = A P := by
    rw [← h.2 P,Finsupp.sub_apply,Nat.cast_one,one_mul,sub_add_cancel]
  constructor
  · intro hx
    have hc : IsClosed (support A) := isClosed_biUnion_finset (fun _ _ => isClosed_closure)
    refine ⟨h.1,⟨_,hc.isOpen_compl⟩,hx,fun P hp => ?_⟩
    rw [eq]
    by_contra hne
    exact hp (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hne,
      subset_closure (Set.mem_singleton _)⟩)
  rintro ⟨_,V,hx,hV⟩ hm
  obtain ⟨P,hP,hpx⟩ := Set.mem_iUnion₂.mp hm
  have hp := (specializes_iff_mem_closure.mpr hpx).mem_open V.isOpen hx
  exact Finsupp.mem_support_iff.mp hP ((eq P).symm.trans (hV P hp))

end BCHM.Session4
end
end
