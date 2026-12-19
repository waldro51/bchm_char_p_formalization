module

public import BCHM.Session1.Volume
import BCHM.Session5.AmpleSums
public import BCHM.Session1.KleimanTwist
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Twisting by large multiples of an ample Cartier divisor. Cutting the
affine chart down to a basic open makes the generation locus affine, too.
This argument does not require a numerical criterion of ampleness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {D H : Divisor X}

lemma ample_twists (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hh : IntegralAmple π H) (hc : Cartier D) :
    ∀ᶠ m : ℕ in atTop, IntegralAmple π (D + m • H) := by
  obtain ⟨r,hr,ha⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using hh.1⟩) hh.2
  obtain ⟨a,ha',h⟩ := BB.affinePower hu ha
  choose V hv _ hg using fun x => eventual_chart hx hc h x (Z := ⊤) trivial
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  obtain ⟨m,hm,hg⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (s.eventually_all.mpr (fun x _ => hg x))).exists
  let b := m*a*r
  have hb : 0 < b := by unfold b; positivity
  have hc' := cartier_add hc (hh.multiple hb).1
  have ham : AmpleCartier π (D + b • H) := by
    have : Subsingleton U.S := U.toSpec.homeomorph.injective.subsingleton
    refine ⟨hc',fun W x hx => ?_⟩
    obtain ⟨y,hy,hx'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    obtain ⟨t,ht,hsec,hv,he⟩ := hg y hy
    have hw (z : X.S) : π z ∈ W.val := by rwa [Subsingleton.elim (π z) (π x)]
    unfold b
    rw [mul_smul,mul_smul]
    exact ⟨1,t,V y,one_pos,hsec.imp_right (fun hh P _ => hh P trivial),
      hx',hv,fun z => (he z).trans ⟨fun h => ⟨hw z,h⟩,fun h => h.2⟩⟩
  filter_upwards [eventually_gt_atTop b] with l hl
  have h₁ : IntegralAmple π (D+b • H) := ⟨hc',ampleOfCartier ham⟩
  have h₂ := h₁.add (hh.multiple (show 0 < l-b by omega))
  rwa [add_assoc,← add_smul,Nat.add_sub_of_le hl.le] at h₂

end BCHM.Session1
end
