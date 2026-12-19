module

public import BCHM.Session4.OrbitLift
public import BCHM.Session2.FoundationsPowers
public import Mathlib.RingTheory.RingHom.Finite

/-! Descent of an individual function on an integral cover. The original
ring map can have a kernel. We take the scheme theoretic image first. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BPF.Orbit

variable {A B K : Type u} [CommRing A] [CommRing B] [Field K]

theorem extend [IsAlgClosed K] (i : A →+* B) (hi : i.IsIntegral)
    (hj : Function.Injective i) (x : A →+* K) : ∃ y : B →+* K, y.comp i = x := by
  obtain ⟨y,h,_⟩ := liftClosed i hi x ⊥
    (show RingHom.ker i ≤ RingHom.ker x from
      ((RingHom.injective_iff_ker_eq_bot _).mp hj).le.trans bot_le)
  exact ⟨y,h⟩

private theorem ontoImage [IsNoetherianRing A] {p : ℕ} (hp : p.Prime) (hchar : (p : A) = 0)
    (f : A →+* B) (hf : f.Finite)
    (he : ∀ {K : Type u} [Field K] [IsAlgClosed K] (g h : B →+* K),
      g.comp f = h.comp f → g = h) (b : B) :
    ∃ e : ℕ, ∃ a : A, f a = b ^ (p^e) := by
  cases subsingleton_or_nontrivial B with
  | inl h => exact ⟨0,0,Subsingleton.elim _ _⟩
  | inr h =>
    let q := Ideal.Quotient.mk (RingHom.ker f)
    let i := f.kerLift
    have hc : i.comp q = f := rfl
    have hi : i.Finite := RingHom.Finite.of_comp_finite (f := q) (by rwa [hc])
    have : Nontrivial (A ⧸ RingHom.ker f) := ⟨⟨0,1,fun he =>
      zero_ne_one ((map_zero i).symm.trans ((congrArg i he).trans (map_one i)))⟩⟩
    have : CharP (A ⧸ RingHom.ker f) p :=
      (CharP.charP_iff_prime_eq_zero hp).mpr (by rw [← map_natCast q,hchar,map_zero])
    have : CharP B p :=
      (CharP.charP_iff_prime_eq_zero hp).mpr (by rw [← map_natCast f,hchar,map_zero])
    have hb (K : Type u) [Field K] [IsAlgClosed K] :
        Function.Bijective (fun g : B →+* K => g.comp i) := by
      refine ⟨fun g h hh => he g h ?_,extend i hi.to_isIntegral f.kerLift_injective⟩
      exact congrArg (fun r : (A ⧸ RingHom.ker f) →+* K => r.comp q) hh
    obtain ⟨e,r,_,hr⟩ := Foundations.frobeniusFactor hp i hi hb
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (r b)
    exact ⟨e,a,(congrArg i ha).trans (hr b)⟩

theorem powerOnImage [IsNoetherianRing A] {p : ℕ} (hp : p.Prime) (hchar : (p : A) = 0)
    (f : A →+* B) (hf : f.IsIntegral) (b : B)
    (hb : ∀ {K : Type u} [Field K] [IsAlgClosed K] (g h : B →+* K),
      g.comp f = h.comp f → g b = h b) :
    ∃ e : ℕ, ∃ a : A, f a = b ^ (p^e) := by
  let := f.toAlgebra
  let S := Algebra.adjoin A ({b} : Set B)
  let i := algebraMap A S
  let j := S.val.toRingHom
  have hj : j.IsIntegral := RingHom.IsIntegral.tower_top i j hf
  have hi : i.Finite := (RingHom.finite_algebraMap.mpr
    (Algebra.finite_adjoin_simple_of_isIntegral (show IsIntegral A b from hf b)))
  let t : S := ⟨b,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  suffices he : ∀ {K : Type u} [Field K] [IsAlgClosed K] (g h : S →+* K),
      g.comp i = h.comp i → g = h by
    obtain ⟨e,a,ha⟩ := ontoImage hp hchar i hi he t
    exact ⟨e,a,(congrArg j ha).trans (map_pow j _ _)⟩
  intro K _ _ g h hh
  obtain ⟨g',hg⟩ := extend j hj Subtype.val_injective g
  obtain ⟨h',hh'⟩ := extend j hj Subtype.val_injective h
  have ht : g t = h t := by
    rw [← hg,← hh']
    rw [← hg,← hh'] at hh
    exact hb g' h' hh
  apply RingHom.ext
  rintro ⟨z,hz⟩
  change z ∈ Algebra.adjoin A ({b} : Set B) at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz => obtain rfl := Set.mem_singleton_iff.mp hz; exact ht
  | algebraMap a => exact DFunLike.congr_fun hh a
  | add z w hz hw iz iw =>
    change g (⟨z,hz⟩ + ⟨w,hw⟩) = h (⟨z,hz⟩ + ⟨w,hw⟩)
    rw [map_add,map_add,iz,iw]
  | mul z w hz hw iz iw =>
    change g (⟨z,hz⟩ * ⟨w,hw⟩) = h (⟨z,hz⟩ * ⟨w,hw⟩)
    rw [map_mul,map_mul,iz,iw]

end BCHM.BPF.Orbit
end
