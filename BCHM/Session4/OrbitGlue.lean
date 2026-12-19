module

public import BCHM.Session4.OrbitPower
public import BCHM.Session4.OrbitGeneric
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public noncomputable section
open scoped Classical
open Polynomial
universe u
namespace BCHM.BPF.Orbit
variable {A K : Type u} [CommRing A] [Field K]
variable {ι : Type u} {C : ι → Type u} [∀ i, CommRing (C i)]

/-- A finite family of integral maps gives an integral map to the product.
For each element we can multiply the monic equations of its coordinates. -/
theorem integralPi [Finite ι] (f : ∀ i, A →+* C i) (hf : ∀ i, (f i).IsIntegral) :
    (RingHom.pi f).IsIntegral := by
  let := Fintype.ofFinite ι
  intro b
  choose q hq hq' using fun i => hf i (b i)
  refine ⟨∏ i, q i,monic_prod_of_monic _ _ (fun i _ => hq i),?_⟩
  ext i
  change (Pi.evalRingHom C i) (eval₂ _ _ _) = 0
  rw [hom_eval₂]
  change (eval₂RingHom (f i) (b i)) (∏ j, q j) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hq' i)

theorem pointPi [Finite ι] (x : (∀ i, C i) →+* K) :
    ∃ (i : ι) (z : C i →+* K), z.comp (Pi.evalRingHom C i) = x := by
  have hz : (⨅ i, RingHom.ker (Pi.evalRingHom C i)) ≤ RingHom.ker x := by
    intro a ha
    have : a = 0 := funext fun i =>
      RingHom.mem_ker.mp ((iInf_le (fun j => RingHom.ker (Pi.evalRingHom C j)) i) ha)
    rw [this]
    exact Ideal.zero_mem _
  obtain ⟨i,hi⟩ := (unionClosed _ x).mp hz
  have hs : Function.Surjective (Pi.evalRingHom C i) := by
    intro a
    exact ⟨Function.update 0 i a,Function.update_self _ _ _⟩
  exact ⟨i,RingHom.liftOfSurjective _ hs ⟨x,hi⟩,RingHom.liftOfSurjective_comp _ hs ⟨x,hi⟩⟩

/-- Functions on integral pieces glue after a common power of Frobenius
if their values agree at all pairs of geometric points over the same point. -/
theorem glue [IsNoetherianRing A] [Finite ι] {p : ℕ} (hp : p.Prime) (hchar : (p : A) = 0)
    (f : ∀ i, A →+* C i) (hf : ∀ i, (f i).IsIntegral) (b : ∀ i, C i)
    (he : ∀ {K : Type u} [Field K] [IsAlgClosed K] (i j : ι)
      (x : C i →+* K) (y : C j →+* K),
      x.comp (f i) = y.comp (f j) → x (b i) = y (b j)) :
    ∃ e : ℕ, ∃ a : A, ∀ i, f i a = b i ^ (p^e) := by
  have h (K : Type u) [Field K] [IsAlgClosed K] (x y : (∀ i, C i) →+* K)
      (hx : x.comp (RingHom.pi f) = y.comp (RingHom.pi f)) : x b = y b := by
    obtain ⟨i,r,rfl⟩ := pointPi x
    obtain ⟨j,s,rfl⟩ := pointPi y
    exact he i j r s hx
  obtain ⟨e,a,ha⟩ := powerOnImage hp hchar _ (integralPi f hf) b (fun {_} => h _)
  exact ⟨e,a,fun i => congrFun ha i⟩

variable {D E : Type u} [CommRing D] [CommRing E]

private def Pieces (D E : Type u) (i : Option ι) : Type u :=
  match i with
  | none => D
  | some _ => E

private instance (i : Option ι) : CommRing (Pieces D E i) := by
  cases i
  · exact ‹CommRing D›
  · exact ‹CommRing E›

theorem glueWith [IsNoetherianRing A] [Finite ι] {p : ℕ} (hp : p.Prime) (hchar : (p : A) = 0)
    (u : A →+* D) (hu : u.IsIntegral) (v : ι → A →+* E) (hv : ∀ i, (v i).IsIntegral)
    (d : D) (s : E)
    (h₁ : ∀ {K : Type u} [Field K] [IsAlgClosed K] (x y : D →+* K),
      x.comp u = y.comp u → x d = y d)
    (h₂ : ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : D →+* K) (i : ι) (y : E →+* K),
      x.comp u = y.comp (v i) → x d = y s)
    (h₃ : ∀ {K : Type u} [Field K] [IsAlgClosed K] (i j : ι) (x y : E →+* K),
      x.comp (v i) = y.comp (v j) → x s = y s) :
    ∃ e : ℕ, ∃ a : A, u a = d ^ (p^e) ∧ ∀ i, v i a = s ^ (p^e) := by
  let f : ∀ i : Option ι, A →+* Pieces D E i
    | none => u
    | some i => v i
  let b : ∀ i : Option ι, Pieces D E i
    | none => d
    | some _ => s
  have hf (i : Option ι) : (f i).IsIntegral := by cases i with
    | none => exact hu
    | some i => exact hv i
  have he (K : Type u) [Field K] [IsAlgClosed K] (i j : Option ι)
      (x : Pieces D E i →+* K) (y : Pieces D E j →+* K)
      (h : x.comp (f i) = y.comp (f j)) : x (b i) = y (b j) := by
    cases i <;> cases j
    · exact h₁ x y h
    · exact h₂ x _ y h
    · exact (h₂ y _ x h.symm).symm
    · exact h₃ _ _ x y h
  obtain ⟨e,a,ha⟩ := glue hp hchar f hf b (fun {_} => he _)
  exact ⟨e,a,ha none,fun i => ha (some i)⟩

end BCHM.BPF.Orbit
end
