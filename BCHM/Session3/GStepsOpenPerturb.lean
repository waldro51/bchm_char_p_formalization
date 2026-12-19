module

public import BCHM.Session3.GStepsOpenMovable
public import BCHM.Session3.GStepsOpenModel
import BCHM.Session4.DirMovable
import Mathlib.Order.Filter.Finite

/-!
# Finiteness for a sequence of small models on varying opens

A single open neighbourhood of the limiting numerical class suffices.
For every class lying there, perturb inside that neighbourhood on the
model where the class is nef. The extension theorem makes this
perturbation movable on the fixed spread.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.SmallModels
open Session3.Open
variable {k : Type u} [Field k] {X W U : Variety k}
    {π : X.S ⟶ W.S} {f : W.S ⟶ U.S} {z : U.S}

/-- A small model on an open containing the primes specializing over z. The
base immersion can be taken affine by using an affine open of U. -/
structure OnOpen (π : X.S ⟶ W.S) (f : W.S ⟶ U.S) (z : U.S) where
  Y : Variety k
  V : Variety k
  ρ : Y.S ⟶ V.S
  proj : ProjectiveOver ρ
  normal : IsNormal Y.S
  i : Y.S ⟶ X.S
  j : V.S ⟶ W.S
  op : IsOpenImmersion i
  aff : IsAffineHom j
  «over» : i ≫ π = ρ ≫ j
  keeps : ∀ P : Prime X, (π ≫ f) P.val ⤳ z → P.val ∈ Set.range i
  φ : BirationalContraction ρ
  small : SmallFactorial φ

attribute [local instance] OnOpen.op OnOpen.aff

def OnOpen.ample (M : OnOpen π f z) (D : Divisor X) : Prop :=
  ∃ A, TransformsTo M.φ (divisor M.i D) A ∧ Ample M.φ.ρ A

variable [IsAlgClosed k]

theorem OnOpen.perturb (M : OnOpen π f z) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hf : QFactorial X) (rem : Removing π f z)
    (hz : ∀ P : Prime X, ¬ (π ≫ f) P.val ⤳ z → NumEq π P.divisor 0)
    (D : Divisor X) (hn : NefOn M.φ (divisor M.i D))
    (c : CartierCoordinates π) (V : Set (Fin c.rank → ℝ)) (ho : IsOpen V) (hv : c.coord D ∈ V) :
    ∃ E, c.coord E ∈ V ∧ Movable π E ∧ M.ample E := by
  obtain ⟨A,hA,ha⟩ := hn
  obtain ⟨_,n,b,L,hL,-⟩ := Directed.ample_exists M.φ.projective M.φ.normal
  obtain ⟨H,_,hH⟩ := extend_integral M.i M.proj M.normal M.φ M.small.1 _ (hL 0).2.1
  have hcont : Continuous (fun t : ℝ => c.coord D + t • c.coord H) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, c.coord D + t • c.coord H ∈ V :=
    (hcont.continuousAt.eventually (ho.mem_nhds (by simpa using hv))).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hpos.and hmem).exists
  have tr : TransformsTo M.φ (divisor M.i (D+t • H)) (A+t • L 0) := by
    intro E P Q hp hq
    simp only [coeff,Finsupp.add_apply,Finsupp.smul_apply,hA E P Q hp hq,hH E P Q hp hq]
  have ham := ha.2 _ (Session1.ampleOfCartier (hL 0).2) t ht
  exact ⟨_,by rwa [map_add,map_smul],movable_open hπ hx hf M.i M.j M.over M.proj M.normal
    M.φ M.small.1 f rem hz M.keeps ham tr,_,tr,ham⟩

/-- A change detected on every common restriction with a later index
must eventually stop. The two ample divisors need not be chosen before
the common open. -/
theorem stops_varying {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hf : QFactorial X)
    (c : CartierCoordinates π) (K B : Divisor X) (cover : Cover π K)
    (hk : KltPair K B) (hb : Big π B) (rem : Removing π f z)
    (hz : ∀ P : Prime X, ¬ (π ≫ f) P.val ⤳ z → NumEq π P.divisor 0)
    (M : ℕ → OnOpen π f z) (D : ℕ → Divisor X)
    (hn : ∀ i, NefOn (M i).φ (divisor (M i).i (D i)))
    (hlim : Tendsto (fun i => c.coord (D i)) atTop (𝓝 (c.coord (K+B))))
    (changes : ℕ → Prop)
    (step : ∀ i, changes i → ∀ j > i, ∀ A B, (M i).ample A → (M j).ample B →
      DifferOnOpen π A B) :
    ∀ᶠ i in atTop, ¬ changes i := by
  obtain ⟨V,S,ho,hv,hs,hS⟩ := locallyNef hp hπ hf c K B cover hk hb
  by_contra h
  have hh : ∃ᶠ i in atTop, changes i :=
    (not_eventually.mp h).mono fun _ h => not_not.mp h
  have h' : ∃ᶠ i in atTop, ∃ ψ ∈ S, changes i ∧ ∃ E, NefOn ψ E ∧ (M i).ample E := by
    refine (hh.and_eventually (hlim.eventually (ho.mem_nhds hv))).mono ?_
    rintro i ⟨hi,hdi⟩
    obtain ⟨E,hE,hm,ha⟩ := (M i).perturb hπ hk.1.1 hf rem hz (D i) (hn i) c V ho hdi
    obtain ⟨ψ,hψ,hN⟩ := hS E hE hm
    exact ⟨ψ,hψ,hi,E,hN,ha⟩
  obtain ⟨ψ,hψ,hfreq⟩ := S.frequently_exists.mp h'
  obtain ⟨i,hi,A,hA,ha⟩ := hfreq.exists
  obtain ⟨j,⟨_,E,hE,he⟩,hij⟩ := (hfreq.and_eventually (eventually_gt_atTop i)).exists
  exact common_nef hk.1.1 ψ (hs ψ hψ) hA hE (step i hi j hij A E ha he)

end BCHM.Graphs.SmallModels
end
