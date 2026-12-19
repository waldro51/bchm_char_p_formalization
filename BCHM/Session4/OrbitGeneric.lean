module

public import BCHM.Session4.OrbitOpen

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BPF.Orbit
variable {A B K : Type u} [CommRing A] [CommRing B] [Field K]

theorem unionClosed {ι : Type u} [Finite ι] (F : ι → Ideal A) (x : A →+* K) :
    (⨅ i, F i) ≤ RingHom.ker x ↔ ∃ i, F i ≤ RingHom.ker x := by
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : s.inf F ≤ RingHom.ker x ↔ ∃ i ∈ s, F i ≤ RingHom.ker x := by
    induction s using Finset.induction_on with
    | empty => simp [(RingHom.ker_isPrime x).ne_top]
    | insert i s _ ih =>
      rw [Finset.inf_insert,(RingHom.ker_isPrime x).inf_le,ih]
      simp
  simpa only [Finset.inf_univ_eq_iInf,Finset.mem_univ,true_and] using aux Finset.univ

theorem fieldPoint (P : Ideal A) (hp : P.IsPrime) :
    ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (x : A →+* L), RingHom.ker x = P := by
  let F := FractionRing (A ⧸ P)
  let L := AlgebraicClosure F
  refine ⟨L,inferInstance,inferInstance,
    (algebraMap F L).comp ((algebraMap (A ⧸ P) F).comp (Ideal.Quotient.mk P)),?_⟩
  rw [kernelInj _ _ (algebraMap F L).injective,
    kernelInj _ _ (IsFractionRing.injective _ _),Ideal.mk_ker]

namespace Graph
variable {G : Graph A B} {I : Ideal A}

/-- Choose a component of maximal dimension. Since both projections
are integral, each translate is again generic in a component. -/
theorem generic [IsNoetherianRing A] [FiniteRingKrullDim A] (hI : G.Stable I)
    (z : A →+* K) (hz : I ≤ RingHom.ker z) :
    ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (x : A →+* L),
      ∀ y, G.Path x y → RingHom.ker y ∈ I.minimalPrimes := by
  let S := I.minimalPrimes
  let p (i : S) : PrimeSpectrum A := ⟨i.val,i.property.1.1⟩
  have : Finite S := (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).to_subtype
  have : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  obtain ⟨P,hP,_⟩ := Ideal.exists_minimalPrimes_le hz
  obtain ⟨i,_,hi⟩ := Set.exists_max_image (Set.univ : Set S)
    (fun i => Order.coheight (p i)) (Set.finite_univ) ⟨⟨P,hP⟩,trivial⟩
  obtain ⟨L,f,hL,x,hx⟩ := fieldPoint _ i.property.1.1
  refine ⟨L,f,hL,x,?_⟩
  intro y hy
  have hk : I ≤ RingHom.ker y := hI.path (i.property.1.2.trans hx.ge) hy
  let q : PrimeSpectrum A := ⟨RingHom.ker y,RingHom.ker_isPrime y⟩
  have he : Order.coheight (p i) = Order.coheight q :=
    (congrArg Order.coheight (PrimeSpectrum.ext hx.symm)).trans (pathHeight hy)
  have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨Q,hQ,hQ'⟩ := Ideal.exists_minimalPrimes_le hk
  rcases (show p ⟨Q,hQ⟩ ≤ q from hQ').eq_or_lt with h|h
  · have heq : Q = RingHom.ker y := congrArg PrimeSpectrum.asIdeal h
    rwa [← heq]
  · exact ((hi ⟨Q,hQ⟩ trivial).not_gt (he.trans_lt
      (Order.coheight_strictAnti h (Order.coheight_lt_top q)))).elim

namespace Tuple

variable {x : A →+* K} (T : Tuple G x)

/-- An integral projection between domains has no other point above
the generic point. This also applies to a generic point labelled by
a different vertex of the same orbit. -/
theorem injectiveAt (hg : ∀ y, G.Path x y → RingHom.ker y ∈ I.minimalPrimes)
    (s : T.C →+* K) (i l : T.ι) (h : s.comp (T.v i) = T.j.comp (T.v l)) :
    Function.Injective s := by
  have hm (j : T.ι) : RingHom.ker (T.v j) ∈ I.minimalPrimes := by
    rw [← kernelInj _ T.j T.inj]
    exact hg _ ((T.orbit _).mpr ⟨j,rfl⟩)
  have hle : RingHom.ker (T.v i) ≤ RingHom.ker (s.comp (T.v i)) :=
    fun a ha => RingHom.mem_ker.mpr (by rw [RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero])
  have hmin : RingHom.ker (s.comp (T.v i)) ∈ I.minimalPrimes := by
    rw [h,kernelInj _ T.j T.inj]
    exact hm l
  have heq := le_antisymm (hmin.2 (hm i).1 hle) hle
  let := (T.v i).toAlgebra
  have : Algebra.IsIntegral A T.C := ⟨T.integral i⟩
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  by_contra hn
  exact (Ideal.IsIntegral.under_lt_under (R := A) (bot_lt_iff_ne_bot.mpr hn)).ne heq.symm

end Tuple
end Graph
end BCHM.BPF.Orbit
end
