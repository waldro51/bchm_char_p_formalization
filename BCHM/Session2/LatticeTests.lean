module

public import BCHM.Session2.LatticeFamily
import BCHM.Session5.AmpleSums
import BCHM.Session1.SystemsTwists
import Mathlib.Tactic.Abel

/-! Extract finitely many tests from a family that covers the stalks of
a divisorial lattice on an arbitrary set of points. No closedness of the
set of tested points is required. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X : Variety k}

theorem finiteTests (M : Lattice X 1) (S : Set X.S)
    (P : Lattice X 1 → Prop)
    (h : ∀ x ∈ S, ∀ v ∈ M.stalk x, ∃ N : Lattice X 1, P N ∧ v ∈ N.stalk x) :
    ∃ (l : ℕ) (N : Fin l → Lattice X 1), (∀ i, P (N i)) ∧
      ∀ x ∈ S, M.stalk x ⊆ totalMap X l '' (family N).stalk x := by
  have aux (x : S) : ∃ (W : X.S.Opens) (J : Finset (Lattice X 1)), x.val ∈ W ∧
      (∀ N ∈ J, P N) ∧ ∀ y ∈ W, ∀ Q : Lattice X 1, (∀ N ∈ J, N.stalk y ⊆ Q.stalk y) →
        M.stalk y ⊆ Q.stalk y := by
    obtain ⟨U,m,b,hu,hb⟩ := M.finite x.val
    have hx (i : Fin m) : b i ∈ M.stalk x.val := by
      exact (hb _ hu _).mpr ⟨fun j => if j = i then 1 else 0,
        fun j => by dsimp only; split; exact (ringAt x.val).one_mem; exact (ringAt x.val).zero_mem,by simp⟩
    choose N hN hv using fun i => h _ x.property (b i) (hx i)
    choose V hV hv' using fun i => (N i).near (hv i)
    let W : X.S.Opens := ⟨⋂ i, (V i : Set X.S),isOpen_iInter_of_finite (fun i => (V i).isOpen)⟩
    refine ⟨U ⊓ W,Finset.univ.image N,⟨hu,Set.mem_iInter.mpr hV⟩,?_,
      fun y hy Q hQ v hv => ?_⟩
    · intro T hT
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
      exact hN i
    obtain ⟨c,hc,rfl⟩ := (hb y hy.1 v).mp hv
    exact Q.sum _ (fun i => Q.mul (hc i)
      (hQ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hv' i _ (Set.mem_iInter.mp hy.2 i))))
  choose W J hw hP hJ using aux
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact S).elim_finite_subcover
    (fun x => (W x : Set X.S)) (fun x => (W x).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hw _⟩)
  let F := s.biUnion J
  let e := (Fintype.equivFin F).symm
  let N := fun i => (e i).val
  refine ⟨_,N,fun i => ?_,fun x hx => ?_⟩
  · obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp (e i).property
    exact hP _ _ hy
  · obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
    obtain ⟨Q,hQ⟩ := mapFamily (family N) (totalMap X _)
    rw [← hQ]
    apply hJ y x hxy
    intro T hT
    let z : F := ⟨T,Finset.mem_biUnion.mpr ⟨y,hy,hT⟩⟩
    have he : N (e.symm z) = T := by simp only [N,Equiv.apply_symm_apply,z]
    rw [hQ,← he]
    exact contains N _

theorem restrictionSum {Y : Variety k} (hx : IsNormal X.S) {L : Prime X} (ν : Normalization L Y)
    {D : Divisor X} {ι : Type*} (J : Finset ι) (v : ι → Y.F)
    (hv : ∀ i, v i ∈ Image ν D) : (∑ i ∈ J, v i) ∈ Image ν D := by
  choose a ha hr using hv
  refine ⟨∑ i ∈ J, a i,fun x => localSum hx _ _ fun i => ha i x,?_⟩
  induction J using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact restrictAdd (hr i) ih

theorem restrictedSum {n : ℕ} {A : Setup k n} (T : Target A) {D : Divisor A.X}
    {r : ℤ} {l : ℕ} (z : Fin l → T.T.F) (hz : ∀ i, z i ∈ Restricted T D r) :
    (∑ i, z i) ∈ Restricted T D r := by
  choose a ha he using hz
  exact ⟨_,restrictionSum A.normalX A.ν Finset.univ a ha,by rw [map_sum]; simp only [he]⟩

theorem amplePeriod {Z : Variety k} {π : X.S ⟶ Z.S} {H : Divisor X}
    (h : Ample π H) {d : ℕ} (hd : 0 < d) (hc : Cartier (d • H)) :
    AmpleCartier π (d • H) := by
  obtain ⟨n,hn,ha⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier ⟨d,hd,hc⟩) h
  have hb := Session5.natAmpleCartier ha hd
  rw [smul_comm] at hb
  refine ⟨hc,fun U x hx => ?_⟩
  obtain ⟨m,f,V,hm,hf,hx',hv,hg⟩ := hb.2 U x hx
  refine ⟨m*n,f,V,Nat.mul_pos hm hn,?_,hx',hv,?_⟩
  · simpa only [IsSection,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul,mul_assoc] using hf
  · simpa only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul,mul_assoc] using hg

end BCHM.Comparison.Lattice
end
