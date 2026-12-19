module

public import BCHM.Types.Directed
import BCHM.Session4.ExGraph
import BCHM.Session4.ExComposeComparison
import BCHM.Session4.ExPullback
import BCHM.Session5.DesRestriction
import BCHM.Session1.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Loss of primes and relative numerical rank

A step on the normalized cut need not have relative rank one. It is
enough to have no extractions. A prime lost under a marked contraction
has a nonzero numerical class in the kernel of strict transform.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem strict_lift (hx : IsNormal X.S) (φ : BirationalContraction π) (G : Divisor φ.Y)
    (hg : RCartier G) : ∃ D, TransformsTo φ D G := by
  obtain ⟨H,_,_,hh⟩ := pullbackExists φ.normal φ.normalW φ.b G hg
  obtain ⟨D,hd,_⟩ := pushforwardUnique φ.a hx φ.normalW H
  exact ⟨D,fun E P Q hP hQ => (hh Q E hQ).symm.trans (hd P E hP)⟩

private theorem sum_basis (c : CartierCoordinates π) (z : Fin c.rank → ℝ) :
    c.coord (∑ i, z i • c.basis i) = z := by
  funext j
  simp [map_sum,Finset.sum_apply,c.independent]

private theorem killed (hx : IsNormal X.S) (φ : BirationalContraction π)
    (hy : QFactorial φ.Y) {D : Divisor X} (hd : RCartier D)
    (ht : TransformsTo φ D 0) (h : NumEq π 0 D) : D = 0 := by
  have h₀ : GraphDifference φ 0 0 :=
    ⟨0,0,0,fun _ _ _ _ _ => rfl,NV.pullsZero _,NV.pullsZero _,(sub_self _).symm⟩
  obtain ⟨L,M,N,hL,hM,hN,he⟩ := Session4.graphNumerical hx φ hy 0 D hd h 0 h₀
  obtain rfl := (transformUnique hx φ D).unique hL ht
  have hz : N = 0 := samePullback φ.b φ.normal φ.normalW realZero hN (NV.pullsZero _)
  rw [hz,sub_zero] at he
  subst M
  exact (pushforwardUnique φ.a hx φ.normalW 0).unique
    (pullPush _ hx φ.normalW hd hM) (fun _ _ _ => rfl)

/-- The rank inequality is strict when a divisor disappears. -/
theorem rank (hx : IsNormal X.S) (hf : QFactorial X) (φ : BirationalContraction π)
    (hy : QFactorial φ.Y) (c : CartierCoordinates π) (d : CartierCoordinates φ.ρ) :
    d.rank ≤ c.rank ∧ (d.rank = c.rank → SmallMap φ) := by
  choose D hD using fun i => strict_lift hx φ (d.basis i) (realCartier (d.cartier i))
  let F := c.coord.comp (Fintype.linearCombination ℝ D)
  have ht (z : Fin d.rank → ℝ) :
      TransformsTo φ (∑ i, z i • D i) (∑ i, z i • d.basis i) := by
    intro E P Q hp hq
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hD i E P Q hp hq]
  have hu (z : Fin d.rank → ℝ) (A : Divisor X) (ha : TransformsTo φ A 0)
      (hz : F z = c.coord A) : z = 0 := by
    have hn := (c.detects (∑ i, z i • D i) A (realCartierOfFactorial hf _)
      (realCartierOfFactorial hf _)).mpr hz
    have hm := numericalStrictTransform φ hx hy (realCartierOfFactorial hf _)
      (realCartierOfFactorial hf _) (ht z) ha hn
    simpa only [sum_basis,map_zero] using
      (d.detects _ _ (realCartierOfFactorial hy _) realZero).mp hm
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    exact hu z 0 (fun _ _ _ _ _ => rfl) (hz.trans (map_zero _).symm)
  refine ⟨by simpa using LinearMap.finrank_le_finrank_of_injective hinj,?_⟩
  intro he E hE
  have hsur : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [he])).mp hinj
  by_contra hq
  let P : Prime X := ⟨_,hE⟩
  have hP : TransformsTo φ P.divisor 0 := by
    intro F R Q hR hQ
    have hn : P ≠ R := by
      intro eq
      subst R
      have hF : F = E := (φ.a.primeOver hx P).unique hR rfl
      subst F
      exact hq (by rw [hQ,Q.property])
    simp [Prime.divisor,hn]
  obtain ⟨z,hz⟩ := hsur (c.coord P.divisor)
  rw [hu z _ hP hz,map_zero] at hz
  have hnum := (c.detects 0 P.divisor realZero (realCartierOfFactorial hf _)).mpr
    ((map_zero _).trans hz)
  have hp := killed hx φ hy (realCartierOfFactorial hf _) hP hnum
  have h := congrArg (fun A : Divisor X => A P) hp
  simp [Prime.divisor] at h

theorem eventual_small (r : ℕ → ℕ) (changes : ℕ → Prop)
    (h : ∀ᶠ i in atTop, r (i+1) ≤ r i ∧ (r (i+1) = r i → changes i)) :
    ∀ᶠ i in atTop, changes i := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  let S := r '' Set.Ici n
  have hs : S.Nonempty := ⟨r n,n,Set.mem_Ici.mpr le_rfl,rfl⟩
  obtain ⟨j,hj,he⟩ := Nat.sInf_mem hs
  refine eventually_atTop.mpr ⟨j,fun i hi => ?_⟩
  have hle : r i ≤ r j := by
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (hn i (le_trans hj hi)).1.trans ih
  apply (hn i (le_trans hj hi)).2
  refine le_antisymm (hn i (le_trans hj hi)).1 (hle.trans ?_)
  rw [he]
  exact Nat.sInf_le (s := S) ⟨i+1,(le_trans hj hi).trans (Nat.le_succ _),rfl⟩

end BCHM.Graphs.Cuts
end
