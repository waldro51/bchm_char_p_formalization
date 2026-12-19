module

public import BCHM.Session4.OrbitLift
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RingHom.Integral
public import Mathlib.Logic.Relation

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BPF.Orbit

variable {A B C K L : Type u} [CommRing A] [CommRing B] [CommRing C] [Field K] [Field L]

/-- A finite correspondence. Symmetry is only needed on geometric points. -/
structure Graph (A B : Type u) [CommRing A] [CommRing B] where
  fst : A →+* B
  snd : A →+* B
  left : fst.Finite
  right : snd.Finite
  flip : ∀ {K : Type u} [Field K] [IsAlgClosed K] (d : B →+* K),
    ∃ e : B →+* K, e.comp fst = d.comp snd ∧ e.comp snd = d.comp fst

namespace Graph

variable (G : Graph A B)

def Edge (x y : A →+* K) : Prop := ∃ d : B →+* K, d.comp G.fst = x ∧ d.comp G.snd = y

abbrev Path (x y : A →+* K) : Prop := Relation.ReflTransGen G.Edge x y

def FiniteOrbits : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : A →+* K), (Set.ofPred (G.Path x)).Finite

/-- A closed subset preserved by the correspondence. -/
def Stable (I : Ideal A) : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {x y : A →+* K},
    G.Edge x y → I ≤ RingHom.ker x → I ≤ RingHom.ker y

variable {G} {x y z : A →+* K}

theorem Edge.rev [IsAlgClosed K] (h : G.Edge x y) : G.Edge y x := by
  obtain ⟨d,rfl,rfl⟩ := h
  exact G.flip d

theorem reverse [IsAlgClosed K] (h : G.Path x y) : G.Path y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head e.rev ih

theorem Stable.path [IsAlgClosed K] {I : Ideal A} (h : G.Stable I) (hx : I ≤ RingHom.ker x)
    (hp : G.Path x y) : I ≤ RingHom.ker y := by
  induction hp with
  | refl => exact hx
  | tail _ e ih => exact h e ih

theorem pathBase (h : G.Path x y) (i : C →+* A) (hi : G.fst.comp i = G.snd.comp i) :
    x.comp i = y.comp i := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨d,rfl,rfl⟩ := e
    exact ih.trans (congrArg d.comp hi)

theorem pathHeight (h : G.Path x y) :
    Order.coheight (⟨RingHom.ker x,RingHom.ker_isPrime x⟩ : PrimeSpectrum A) =
      Order.coheight (⟨RingHom.ker y,RingHom.ker_isPrime y⟩ : PrimeSpectrum A) := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨d,rfl,rfl⟩ := e
    let Q : PrimeSpectrum B := ⟨RingHom.ker d,RingHom.ker_isPrime d⟩
    exact ih.trans ((coheight G.fst G.left.to_isIntegral Q).symm.trans
      (coheight G.snd G.right.to_isIntegral Q))

private theorem throughIntegral (f : A →+* B) (hf : f.IsIntegral) (d : B →+* K)
    {t : K} (h : d.IsIntegralElem t) : (d.comp f).IsIntegralElem t := by
  let := f.toAlgebra
  let := d.toAlgebra
  let := (d.comp f).toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A B := ⟨hf⟩
  exact isIntegral_trans (R := A) t (show IsIntegral B t from h)

theorem pathIntegral (h : G.Path x y) {t : K} (ht : y.IsIntegralElem t) :
    x.IsIntegralElem t := by
  induction h with
  | refl => exact ht
  | tail _ e ih =>
    obtain ⟨d,rfl,rfl⟩ := e
    exact ih (throughIntegral G.fst G.left.to_isIntegral d ht.of_comp)

/-- Specialization along a ring containing all the endpoint coordinates.
All intermediate vertices and edge coordinates lie in its integral closure. -/
theorem specialize [IsAlgClosed L] {i : C →+* K} (hi : Function.Injective i)
    {a b : A →+* C} (h : G.Path (i.comp a) (i.comp b)) (r : C →+* L) :
    G.Path (r.comp a) (r.comp b) := by
  let := i.toAlgebra
  let D := integralClosure C K
  let j := algebraMap C D
  let v := D.val.toRingHom
  have hj : j.IsIntegral := fun t => integralClosure.isIntegral t
  have hinj : Function.Injective j := fun _ _ he => hi (congrArg v he)
  obtain ⟨w,hw,_⟩ := liftClosed j hj r ⊥ (show RingHom.ker j ≤ RingHom.ker r from
    ((RingHom.injective_iff_ker_eq_bot j).mp hinj).le.trans bot_le)
  suffices hs : ∀ {y : A →+* K}, G.Path (i.comp a) y →
      ∀ c : A →+* D, v.comp c = y → G.Path (r.comp a) (w.comp c) by
    have he := hs h (j.comp b) rfl
    rwa [← RingHom.comp_assoc, hw] at he
  intro y hy
  induction hy with
  | refl =>
    intro c hc
    have he : c = j.comp a := RingHom.ext fun t => Subtype.ext (DFunLike.congr_fun hc t)
    rw [he,← RingHom.comp_assoc,hw]
  | tail path edge ih =>
    obtain ⟨d,rfl,rfl⟩ := edge
    have hall (t : B) : d t ∈ D :=
      (pathIntegral path (throughIntegral G.fst G.left.to_isIntegral d
        (d.isIntegralElem_map (x := t)))).of_comp
    let e := d.codRestrict D hall
    intro c hc
    have he : c = e.comp G.snd := RingHom.ext fun t => Subtype.ext (DFunLike.congr_fun hc t)
    rw [he]
    exact (ih (e.comp G.fst) rfl).tail ⟨w.comp e,rfl,rfl⟩

end Graph
end BCHM.BPF.Orbit
end
