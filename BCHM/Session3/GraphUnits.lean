module
public import BCHM.Session3.GraphRelations
import BCHM.Session4.StageRestrict
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

/-! Units on a shrunk chart. For every discarded prime choose one
equation and intersect the corresponding open neighbourhoods. Each
equation also vanishes at every prime outside its neighbourhood. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4 Session3.Zero Session3.Descent
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {a : Modification X W} {D : Prime W} {S : Prime X} {K B : Divisor X}

/-- A principal divisor supported on the unique negative prime of
a small contraction of rank one must vanish. -/
theorem Chart.unit_of_ordinary (Z : Chart X) (f : X.F) (hf : f ≠ 0)
    (h : ∀ Q : Prime Z.W, Q ≠ Z.D → ord Q (Z.a.pull.symm (Z.ι f)) = 0) :
    f ∈ Z.A ∧ f⁻¹ ∈ Z.A := by
  let g := Z.a.pull.symm (Z.ι f)
  have hg : g ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr hf)
  obtain ⟨hq,hplt,_,_,_,hs,hc,hr,hneg,_⟩ := Z.data
  have hy := hplt.1.2.1.1
  have hw := hc.2.1
  let c := (ord Z.D g : ℝ)
  have hp : Principal (c • Z.S.divisor) (Z.a.pull g) := by
    refine ⟨(map_ne_zero _).mpr hg,fun P => ?_⟩
    let Q : Prime Z.W := ⟨_,hs P⟩
    rw [Z.a.ord_pull hw hy P Q rfl]
    by_cases he : Q = Z.D
    · have he' : P = Z.S := (Z.a.primeOver hw Z.D).unique (congrArg Subtype.val he) Z.image
      rw [he]
      simp [Prime.divisor,he',c]
    · have he' : Z.S ≠ P := fun e => he (Subtype.ext
        ((congrArg (fun R : Prime Z.Y => Z.a.f R.val) e.symm).trans Z.image))
      have hh : ord Q g = 0 := h Q he
      simp [Prime.divisor,he',hh]
  obtain ⟨C,_,hC,_⟩ := negative_test Z.a hy hq hr
  have hz := BPF.degreePrincipal hy C hp
  rw [degree_smul hy C (realCartierOfFactorial hq _)] at hz
  have h0 : c = 0 := (mul_eq_zero.mp hz).resolve_right (hC _ hneg).ne
  have hall (P : Prime Z.W) : ord P g = 0 := by
    by_cases e : P = Z.D
    · subst P
      unfold c at h0
      exact_mod_cast h0
    exact h P e
  constructor
  · exact .inr fun P _ => by simp [hall P,show Z.a.pull.symm (Z.ι f) = g from rfl]
  · right
    intro P _
    rw [map_inv₀,map_inv₀,ord,Scheme.ord_inv]
    simp [show Z.W.S.ord g P.val = 0 from hall P,show Z.a.pull.symm (Z.ι f) = g from rfl]

def lostPrimes (a : Modification X W) (D : Prime W) (Z : Chart X) : Set (Prime W) :=
  {P | P ≠ D ∧ ∃ t ∈ Z.C, ord P (a.pull.symm t) < 0}

/-- The old primes that are retained in the new chart are precisely
the ordinary orders, before further restriction. -/
def OrdinaryOrders (a : Modification X W) (D : Prime W) (Z : Chart X) : Prop :=
  ∀ Q : Prime Z.W, Q ≠ Z.D → ∃ P : Prime W, P ≠ D ∧
    ∀ t, ord Q (Z.a.pull.symm (Z.ι t)) = ord P (a.pull.symm t)

theorem OrdinaryOrders.complement {Z : Chart X} (h : OrdinaryOrders a D Z) :
    Complement a D ⊆ Z.C := by
  intro t ht
  rcases ht with he | ht
  · exact .inl (by rw [he,map_zero])
  right
  intro Q hQ
  obtain ⟨P,hP,he⟩ := h Q hQ
  rw [he]
  exact ht P hP

/-- Select the open before shrinking. Outside it and at the original
missing primes there is a function of positive order whose divisor is
zero at every remaining ordinary prime. -/
theorem equations_for_shrink (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    (Z : Chart X) (w : W.S) :
    ∃ O : W.S.Opens, w ∈ O ∧ ∀ P : Prime W, P ≠ D →
      (P ∈ lostPrimes a D Z ∨ P.val ∉ O) →
      ∃ t ∈ Complement a D, t ≠ 0 ∧ 0 < ord P (a.pull.symm t) ∧
        ∀ Q : Prime W, Q ≠ D → Q ∉ lostPrimes a D Z → Q.val ∈ O →
          ord Q (a.pull.symm t) = 0 := by
  have hfin : (lostPrimes a D Z).Finite := finite_old_poles a ha.2.2.2.2.2.2.1.2.1 D Z
  let A := hfin.toFinset
  have hall (P : Prime W) (hP : P ∈ A) := lost_prime_equation hw ha he hdesc P
    (hfin.mem_toFinset.mp hP).1 w
  choose b t hb ht hc hpos hu using hall
  let V : {P // P ∈ A} → W.S.Opens := fun i => W.S.basicOpen (b i.val i.property)
  let O : W.S.Opens := ⟨⋂ i ∈ A.attach, (V i : Set W.S),
    isOpen_biInter_finset (fun i _ => (V i).isOpen)⟩
  refine ⟨O,Set.mem_iInter₂.mpr (fun i _ => hb i.val i.property),fun P hP h => ?_⟩
  have choose_eq : ∃ i ∈ A.attach, 0 < ord P (a.pull.symm (t i.val i.property)) := by
    rcases h with hp|hp
    · have hA : P ∈ A := hfin.mem_toFinset.mpr hp
      exact ⟨⟨P,hA⟩,Finset.mem_attach _ _,hpos P hA⟩
    · change P.val ∉ ⋂ i ∈ A.attach, (V i : Set W.S) at hp
      simp only [Set.mem_iInter] at hp
      push Not at hp
      obtain ⟨i,hi,hout⟩ := hp
      exact ⟨i,hi,(hu i.val i.property).2 P hout⟩
  obtain ⟨i,hi,hpos'⟩ := choose_eq
  refine ⟨t i.val i.property,hc i.val i.property,ht i.val i.property,hpos',fun Q hQ hn hv => ?_⟩
  exact (hu i.val i.property).1 Q hQ (fun e => hn (e.symm ▸ hfin.mem_toFinset.mp i.property))
    (Set.mem_iInter₂.mp hv i hi)

end BCHM.Graphs
end
