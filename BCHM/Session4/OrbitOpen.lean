module

public import BCHM.Session4.OrbitTuple
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Spectrum.Prime.TensorProduct

/-! Off a proper closed set no two vertices coalesce and no new
outgoing edges appear. The latter assertion follows by considering
the minimal primes of the finite base change of the correspondence. -/

@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.BPF.Orbit

variable {A B C D K L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Field K] [Field L]

theorem simultaneous [IsDomain C] {ι : Type u} [Finite ι] (s : ι → C) (hs : ∀ i, s i ≠ 0) :
    ∃ c : C, c ≠ 0 ∧ ∀ {L : Type u} [Field L] (h : C →+* L), h c ≠ 0 → ∀ i, h (s i) ≠ 0 := by
  let := Fintype.ofFinite ι
  refine ⟨∏ i, s i,Finset.prod_ne_zero_iff.mpr fun i _ => hs i,?_⟩
  intro L _ h he i
  rw [map_prod] at he
  exact Finset.prod_ne_zero_iff.mp he i (Finset.mem_univ _)

/-- After restriction to a principal open, every point specializes from
a generic point lying above the generic point of the base. -/
theorem dominantOpen [IsDomain C] [IsNoetherianRing D] [IsAlgClosed K]
    (f : C →+* D) (hf : f.IsIntegral) (j : C →+* K) (hj : Function.Injective j) :
    ∃ c : C, c ≠ 0 ∧ ∀ {L : Type u} [Field L] (h : D →+* L), h (f c) ≠ 0 →
      ∃ w : D →+* K, w.comp f = j ∧ RingHom.ker w ≤ RingHom.ker h := by
  let S := (⊥ : Ideal D).minimalPrimes
  have : Finite S := (Ideal.finite_minimalPrimes_of_isNoetherianRing D ⊥).to_subtype
  have aux (Q : S) : ∃ a : C, a ≠ 0 ∧ (f a ∉ Q.val → Q.val.comap f = ⊥) := by
    by_cases he : Q.val.comap f = ⊥
    · exact ⟨1,one_ne_zero,fun _ => he⟩
    obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr he)
    exact ⟨a,hn,fun hh => (hh ha).elim⟩
  choose s hs hp using aux
  obtain ⟨c,hc,hc'⟩ := simultaneous s hs
  refine ⟨c,hc,?_⟩
  intro L _ h hh
  have : (RingHom.ker h).IsPrime := RingHom.ker_isPrime h
  obtain ⟨Q,hQ,hQ'⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal D) ≤ RingHom.ker h)
  have : Q.IsPrime := hQ.1.1
  have he : Q.comap f = ⊥ :=
    hp ⟨Q,hQ⟩ fun hm => hc' (h.comp f) hh ⟨Q,hQ⟩ (hQ' hm)
  obtain ⟨w,hw,hw'⟩ := liftWithKernel f hf j Q (he.trans
    ((RingHom.injective_iff_ker_eq_bot _).mp hj).symm)
  exact ⟨w,hw,hw'.le.trans hQ'⟩

namespace Graph.Tuple
variable [IsAlgClosed K] {G : Graph A B} {x : A →+* K} (T : Tuple G x)

private theorem outgoingAt (i : T.ι) :
    ∃ c : T.C, c ≠ 0 ∧ ∀ {L : Type u} [Field L] (r : T.C →+* L), r c ≠ 0 →
      ∀ y, G.Edge (r.comp (T.v i)) y → ∃ l, r.comp (T.v l) = y := by
  let := G.fst.toAlgebra
  let := (T.v i).toAlgebra
  let D := T.C ⊗[A] B
  let f := algebraMap T.C D
  let b := (Algebra.TensorProduct.includeRight : B →ₐ[A] D).toRingHom
  have hb : b.comp G.fst = f.comp (T.v i) := by
    ext a
    change (1 : T.C) ⊗ₜ[A] (algebraMap A B a) =
      (algebraMap A T.C a) ⊗ₜ[A] (1 : B)
    rw [← Algebra.TensorProduct.algebraMap_apply',Algebra.TensorProduct.algebraMap_apply]
  have : Module.Finite A B := G.left
  have : Module.Finite T.C D := Module.Finite.base_change A T.C B
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing T.C D
  obtain ⟨c,hc,hgood⟩ := dominantOpen f (fun t =>
    Algebra.IsIntegral.isIntegral (R := T.C) t) T.j T.inj
  refine ⟨c,hc,?_⟩
  intro L _ r hr y hy
  obtain ⟨d,hd,rfl⟩ := hy
  let := (r.comp (T.v i)).toAlgebra
  let r' : T.C →ₐ[A] L := { r with commutes' := fun _ => rfl }
  let d' : B →ₐ[A] L := { d with commutes' := fun a => DFunLike.congr_fun hd a }
  let h := (Algebra.TensorProduct.lift r' d' (fun _ _ => Commute.all _ _)).toRingHom
  have h₁ : h.comp f = r := by
    ext a
    change Algebra.TensorProduct.lift r' d' (fun _ _ => Commute.all _ _) (a ⊗ₜ[A] 1) = _
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    rfl
  have h₂ : h.comp b = d := by
    ext a
    change Algebra.TensorProduct.lift r' d' (fun _ _ => Commute.all _ _) (1 ⊗ₜ[A] a) = _
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  obtain ⟨w,hw,hle⟩ := hgood h (by change (h.comp f) c ≠ 0; rwa [h₁])
  have he : G.Edge (T.j.comp (T.v i)) ((w.comp b).comp G.snd) :=
    ⟨w.comp b, by rw [RingHom.comp_assoc,hb,← RingHom.comp_assoc,hw],rfl⟩
  obtain ⟨l,hl⟩ := (T.orbit _).mp (((T.orbit _).mpr ⟨i,rfl⟩).tail he)
  refine ⟨l,?_⟩
  rw [← h₁,← h₂]
  ext a
  change h (f (T.v l a)) = h (b (G.snd a))
  rw [← sub_eq_zero,← map_sub]
  apply hle
  rw [RingHom.mem_ker,map_sub,sub_eq_zero]
  rw [← hw] at hl
  exact DFunLike.congr_fun hl a


/-- On this open the whole orbit, with no repetitions, is the list
of specialized vertices. -/
def Complete (r : T.C →+* L) : Prop :=
  Function.Injective (fun i => r.comp (T.v i)) ∧
    ∀ i y, G.Path (r.comp (T.v i)) y ↔ ∃ l, r.comp (T.v l) = y

omit [IsAlgClosed K] in
private theorem different (i j : T.ι) :
    ∃ c : T.C, c ≠ 0 ∧ ∀ {L : Type u} [Field L] (r : T.C →+* L), r c ≠ 0 →
      r.comp (T.v i) = r.comp (T.v j) → i = j := by
  by_cases e : i = j
  · exact ⟨1,one_ne_zero,fun _ _ _ => e⟩
  have hn : T.v i ≠ T.v j := fun he => e (T.distinct (congrArg T.j.comp he))
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (show ⇑(T.v i) ≠ ⇑(T.v j) from
    fun he => hn (DFunLike.coe_injective he))
  refine ⟨T.v i a - T.v j a,sub_ne_zero.mpr ha,?_⟩
  intro L _ r hc he
  rw [map_sub] at hc
  exact (hc (sub_eq_zero.mpr (DFunLike.congr_fun he a))).elim

theorem completeOpen :
    ∃ c : T.C, c ≠ 0 ∧ ∀ {L : Type u} [Field L] [IsAlgClosed L] (r : T.C →+* L),
      r c ≠ 0 → T.Complete r := by
  choose a ha hout using T.outgoingAt
  obtain ⟨d,hd,hd'⟩ := simultaneous a ha
  choose b hb hdist using fun ij : T.ι × T.ι => T.different ij.1 ij.2
  obtain ⟨e,he,he'⟩ := simultaneous b hb
  refine ⟨d * e,mul_ne_zero hd he,?_⟩
  intro L _ _ h hc
  rw [map_mul,mul_ne_zero_iff] at hc
  refine ⟨fun i j => hdist (i,j) h (he' h hc.2 (i,j)),fun i y => ⟨?_,?_⟩⟩
  · intro hy
    induction hy with
    | refl => exact ⟨i,rfl⟩
    | tail _ edge ih =>
      obtain ⟨j,rfl⟩ := ih
      exact hout j h (hd' h hc.1 j) _ edge
  · rintro ⟨l,rfl⟩
    exact T.related _ _ _

end Graph.Tuple
end BCHM.BPF.Orbit
end
