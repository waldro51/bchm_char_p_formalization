module

public import BCHM.Session4.OrbitProduct

/-! Separation by invariant functions for a finite symmetric correspondence
with finite geometric orbits. We induct on invariant closed subsets. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BPF.Orbit.Graph
variable {k A B K L : Type u} [Field k] [CommRing A] [CommRing B] [Field K] [Field L]
    {G : Graph A B} {I J Z : Ideal A}

def Vanishes (Z : Ideal A) (f : A) : Prop :=
  ∀ {L : Type u} [Field L] [IsAlgClosed L] (y : A →+* L),
    Z ≤ RingHom.ker y → y f = 0

variable {z : A →+* K} [IsAlgClosed K]

private theorem avoid (hf : G.FiniteOrbits) (hJ : G.Stable J) (hZ : G.Stable Z)
    (hj : ¬ J ≤ RingHom.ker z) (hz : ¬ Z ≤ RingHom.ker z) :
    ∃ f : A, G.Invariant J f ∧ Vanishes Z f ∧ ∀ y, G.Path z y → y f ≠ 0 := by
  let s := (hf z).toFinset
  have hn : ¬ (↑(J ⊓ Z) : Set A) ⊆ ⋃ x ∈ (s : Set (A →+* K)), (RingHom.ker x : Set A) := by
    intro h
    obtain ⟨y,hy,hm⟩ := (Ideal.subset_union_prime (s := s) (f := RingHom.ker)
      z z (fun i _ _ _ => RingHom.ker_isPrime i)).mp h
    have hp : G.Path z y := (hf z).mem_toFinset.mp hy
    exact ((RingHom.ker_isPrime y).inf_le.mp hm).elim
      (fun hy => hj (hJ.path hy (reverse hp))) (fun hy => hz (hZ.path hy (reverse hp)))
  obtain ⟨f,hf',hne⟩ := Set.not_subset.mp hn
  refine ⟨f,?_,?_,?_⟩
  · intro L _ _ x y hx hp
    exact (RingHom.mem_ker.mp (hx (show f ∈ J from hf'.1))).trans
      (RingHom.mem_ker.mp ((hJ.path hx hp) hf'.1)).symm
  · exact fun _ hi => RingHom.mem_ker.mp (hi hf'.2)
  · intro y hy he
    exact hne (Set.mem_iUnion₂.mpr ⟨y,(hf z).mem_toFinset.mpr hy,RingHom.mem_ker.mpr he⟩)

namespace Tuple
variable {x : A →+* L} [IsAlgClosed L] (T : Tuple G x)

private theorem step [IsNoetherianRing A] {p : ℕ} (hp : p.Prime) (hc : (p : A) = 0)
    (hJ : G.Stable J) (hZ : G.Stable Z)
    (hlift : ∀ {F : Type u} [Field F] [IsAlgClosed F] (y : A →+* F),
        I ≤ RingHom.ker y → ¬ J ≤ RingHom.ker y →
        ∃ (r : T.C →+* F) (i : T.ι), r.comp (T.v i) = y)
    (hopen : ∀ {F : Type u} [Field F] [IsAlgClosed F] (r : T.C →+* F) (i : T.ι),
        ¬ J ≤ RingHom.ker (r.comp (T.v i)) → T.Complete r)
    (hz : I ≤ RingHom.ker z) {f : A} (hf : G.Invariant J f) (hv : Vanishes Z f)
    (hn : ∀ y, G.Path z y → y f ≠ 0) :
    ∃ a : A, G.Invariant I a ∧ Vanishes Z a ∧ z a ≠ 0 := by
  have hd : G.Invariant (J ⊓ Z) f := by
    intro F _ _ y w hy path
    rcases (RingHom.ker_isPrime y).inf_le.mp hy with hj|hz'
    · exact hf hj path
    · exact (hv y hz').trans (hv w (hZ.path hz' path)).symm
  obtain ⟨e,a,ha,ht⟩ := T.descendProduct hp hc (J := J ⊓ Z)
    (fun r i hr => hopen r i fun h => hr (inf_le_left.trans h)) hd
  have he : p^e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hcard : Fintype.card T.ι ≠ 0 := ne_of_gt (Fintype.card_pos_iff.mpr ⟨T.base⟩)
  refine ⟨a,?_,?_,?_⟩
  · intro F _ _ y w hy path
    by_cases hj : J ≤ RingHom.ker y
    · rw [ha y (inf_le_left.trans hj),ha w (inf_le_left.trans (hJ.path hj path)),hf hj path]
    obtain ⟨r,i,rfl⟩ := hlift y hy hj
    obtain ⟨l,rfl⟩ := ((hopen r i hj).2 i _).mp path
    rw [RingHom.comp_apply,RingHom.comp_apply,ht,ht]
  · intro F _ _ y hzy
    rw [ha y (inf_le_right.trans hzy),hv y hzy,zero_pow hcard,zero_pow he]
  · by_cases hj : J ≤ RingHom.ker z
    · rw [ha z (inf_le_left.trans hj)]
      exact pow_ne_zero _ (pow_ne_zero _ (hn z .refl))
    obtain ⟨r,i,hi⟩ := hlift z hz hj
    rw [← hi,RingHom.comp_apply,ht,map_pow,product,map_prod]
    apply pow_ne_zero
    refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
    have h := T.related r i l
    rw [hi] at h
    exact hn _ h

end Tuple

/-- Every geometric point outside a closed invariant set can be separated
from that set by one invariant function. Only the individual geometric
orbits are required to be finite. -/
theorem separate [Algebra k A] [Algebra.FiniteType k A] [IsNoetherianRing A]
    [FiniteRingKrullDim A] {p : ℕ} (hp : p.Prime) (hc : (p : A) = 0)
    (hk : G.fst.comp (algebraMap k A) = G.snd.comp (algebraMap k A))
    (hf : G.FiniteOrbits) (hZ : G.Stable Z) (hz : ¬ Z ≤ RingHom.ker z) :
    ∃ a : A, (∀ {L : Type u} [Field L] [IsAlgClosed L] (d : B →+* L),
      d (G.fst a) = d (G.snd a)) ∧ Vanishes Z a ∧ z a ≠ 0 := by
  suffices aux : ∀ I : Ideal A, G.Stable I → I ≤ RingHom.ker z →
      ∃ a : A, G.Invariant I a ∧ Vanishes Z a ∧ z a ≠ 0 by
    obtain ⟨a,hi,ha⟩ := aux ⊥ (fun _ _ => bot_le) bot_le
    exact ⟨a,fun d => hi (y := d.comp G.fst) (z := d.comp G.snd) bot_le (.single ⟨d,rfl,rfl⟩),ha⟩
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro hI hi
    obtain ⟨L,_,_,x,hg⟩ := generic hI z hi
    obtain ⟨T⟩ := spread hk hf x
    obtain ⟨J,hlt,hJ,hl,ho⟩ := T.boundary hI hg
    have step : ∃ f : A, G.Invariant J f ∧ Vanishes Z f ∧ ∀ y, G.Path z y → y f ≠ 0 := by
      by_cases hj : J ≤ RingHom.ker z
      · obtain ⟨f,hf',hv,hn⟩ := ih J hlt hJ hj
        exact ⟨f,hf',hv,fun y hy => (hf' hj hy).symm ▸ hn⟩
      · exact avoid hf hJ hZ hj hz
    obtain ⟨f,hin,hv,hn⟩ := step
    exact T.step hp hc hJ hZ hl ho hi hin hv hn

end BCHM.BPF.Orbit.Graph
end
