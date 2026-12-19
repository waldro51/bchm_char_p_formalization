module

public import BCHM.Session4.OrbitEdge
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! A finite orbit over an algebraically closed field, spread out over
a single affine integral scheme. All projections are integral. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BPF.Orbit.Graph
variable {k A B K : Type u} [Field k] [CommRing A] [CommRing B] [Field K]
variable {G : Graph A B}

structure Tuple (G : Graph A B) (x : A →+* K) where
  C : Type u
  [ring : CommRing C]
  [domain : IsDomain C]
  [noeth : IsNoetherianRing C]
  ι : Type u
  [finite : Fintype ι]
  base : ι
  v : ι → A →+* C
  integral : ∀ i, (v i).IsIntegral
  j : C →+* K
  inj : Function.Injective j
  first : j.comp (v base) = x
  distinct : Function.Injective (fun i => j.comp (v i))
  orbit : ∀ y, G.Path x y ↔ ∃ i, j.comp (v i) = y

attribute [instance] Tuple.ring Tuple.domain Tuple.noeth Tuple.finite

theorem spread [IsAlgClosed K] [Algebra k A] [Algebra.FiniteType k A]
    (hk : G.fst.comp (algebraMap k A) = G.snd.comp (algebraMap k A))
    (hf : G.FiniteOrbits) (x : A →+* K) : Nonempty (Tuple G x) := by
  let ι := {y : A →+* K // G.Path x y}
  let i₀ : ι := ⟨x,.refl⟩
  let : Fintype ι := (hf x).fintype
  let := (x.comp (algebraMap k A)).toAlgebra
  have he (i : ι) : i.val.comp (algebraMap k A) = algebraMap k K :=
    (pathBase i.property _ hk).symm
  obtain ⟨s,hs,hs'⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := k) (A := A))
  let t : Set K := ⋃ i : ι, i.val '' s
  let D := Algebra.adjoin k t
  have ht : t.Finite := Set.finite_iUnion fun i => hs.image i.val
  have : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).mp
    (Subalgebra.fg_def.mpr ⟨t,ht,rfl⟩)
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  have mem (i : ι) (a : A) : i.val a ∈ D := by
    have ha : a ∈ Algebra.adjoin k s := by rw [hs']; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i,a,ha,rfl⟩)
    | algebraMap b =>
      rw [show i.val _ = algebraMap k K b from DFunLike.congr_fun (he i) b]
      exact D.algebraMap_mem _
    | add a b _ _ ia ib => rw [map_add]; exact D.add_mem ia ib
    | mul a b _ _ ia ib => rw [map_mul]; exact D.mul_mem ia ib
  let v (i : ι) := i.val.codRestrict D (mem i)
  have hint (i : ι) : (v i).IsIntegral := by
    intro a
    apply RingHom.IsIntegralElem.of_map (g := D.val.toRingHom) Subtype.val_injective
    change i.val.IsIntegralElem a.val
    have ha := a.property
    change a.val ∈ Algebra.adjoin k t at ha
    generalize a.val = z at *
    induction ha using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
      obtain ⟨c,_,rfl⟩ := hj
      exact pathIntegral ((reverse i.property).trans j.property) j.val.isIntegralElem_map
    | algebraMap b =>
      rw [← show i.val (algebraMap k A b) = _ from DFunLike.congr_fun (he i) b]
      exact i.val.isIntegralElem_map
    | add _ _ _ _ ia ib => exact ia.add _ ib
    | mul _ _ _ _ ia ib => exact ia.mul _ ib
  refine ⟨⟨D,ι,i₀,v,hint,D.val.toRingHom,Subtype.val_injective,rfl,?_,?_⟩⟩
  · exact fun _ _ heq => Subtype.ext heq
  · intro y
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨i,hi⟩ => hi ▸ i.property⟩

namespace Tuple
variable {x : A →+* K} (T : Tuple G x)

theorem related [IsAlgClosed K] {L : Type u} [Field L] [IsAlgClosed L]
    (h : T.C →+* L) (i j : T.ι) : G.Path (h.comp (T.v i)) (h.comp (T.v j)) :=
  specialize T.inj ((reverse ((T.orbit _).mpr ⟨i,rfl⟩)).trans
    ((T.orbit _).mpr ⟨j,rfl⟩)) h

theorem contains [IsAlgClosed K] {I : Ideal A} (hI : G.Stable I) (hx : I ≤ RingHom.ker x)
    (i : T.ι) : I ≤ RingHom.ker (T.v i) := by
  rw [← kernelInj _ T.j T.inj]
  exact hI.path hx ((T.orbit _).mpr ⟨i,rfl⟩)

end Tuple
end BCHM.BPF.Orbit.Graph
end
