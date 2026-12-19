module

public import BCHM.Session2.ResolutionFanJoint
public import BCHM.Session2.LocalOrders
import BCHM.Session2.Lattice
import BCHM.Session3.FlipPositivity
import BCHM.Session3.AmpleModels
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExRationalLC
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Polarization of a normalized graph over its original base.
Use the universal property for the Stein factor of the pole divisor.
The two generating sections ensure that the rational function or its
inverse is regular at every point of that factor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session3
variable {k : Type u} [Field k] {X Y W Z : Variety k}

def Pole (f : X.F) (H : Divisor X) : Prop :=
  ∀ P : Prime X, H P = max (-(ord P f : ℝ)) 0

variable {f : X.F} {H : Divisor X}

theorem poleExists (hf : f ≠ 0) : ∃ H, Pole f H := by
  obtain ⟨D,hD,_⟩ := principalExists f hf
  exact ⟨D.mapRange (fun x => max (-x) 0) (by simp),fun P => by simp [hD.2]⟩

theorem Pole.nonneg (h : Pole f H) : 0 ≤ H :=
  fun P => (le_max_right _ _).trans_eq (h P).symm

theorem Pole.rational (h : Pole f H) : RationalDiv H := by
  intro P
  exact ⟨max (-(ord P f : ℚ)) 0,by simp [h P]⟩

theorem Pole.inverse (h : Pole f H) {D : Divisor X} (hf : Principal D f) :
    Pole f⁻¹ (H+D) := by
  intro P
  rw [Finsupp.add_apply,h P,hf.2,ord,ord,Scheme.ord_inv,Int.cast_neg,neg_neg]
  grind

theorem Pole.away (h : Pole f H) (hx : IsNormal X.S) (hf : f ≠ 0) (x : X.S) :
    Reg x f ↔ x ∉ support H := by
  constructor
  · intro hr hm
    obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hm
    have hn := (Lattice.localOfReg hr).resolve_left hf P (specializes_iff_mem_closure.mpr hx')
    simp only [Finsupp.zero_apply,add_zero] at hn
    exact (Finsupp.mem_support_iff.mp hP) ((h P).trans (max_eq_right (neg_nonpos.mpr hn)))
  intro hout
  apply regOfLocal hx
  refine .inr fun P hp => ?_
  have hz : H P = 0 := by_contra fun hn =>
    hout (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,hp.mem_closure⟩)
  rw [h P] at hz
  simpa using neg_nonpos.mp ((le_max_left _ _).trans_eq hz)

theorem Pole.generated (h : Pole f H) (hx : IsNormal X.S) (hf : f ≠ 0)
    (hr : ∀ x : X.S, Reg x f ∨ Reg x f⁻¹) (π : X.S ⟶ W.S) : Generated π H := by
  obtain ⟨D,hD,_⟩ := principalExists f hf
  have hs (x : X.S) : ∃ s : X.F, s ≠ 0 ∧
      (∀ P : Prime X, 0 ≤ (ord P s : ℝ) + H P) ∧
      ∃ U : X.S.Opens, x ∈ U ∧ ∀ P : Prime X, P.val ∈ U → (ord P s : ℝ) + H P = 0 := by
    rcases hr x with hr|hr
    · refine ⟨1,one_ne_zero,fun P => by simpa [ord] using h.nonneg P,
        ⟨(support H)ᶜ,(Graphs.support_closed _).isOpen_compl⟩,(h.away hx hf x).mp hr,
        fun P hp => ?_⟩
      have hz : H P = 0 := by_contra fun hn => hp (Graphs.support_of_coeff hn)
      simp [ord,hz]
    · refine ⟨f,hf,fun P => ?_,
        ⟨(support (H+D))ᶜ,(Graphs.support_closed _).isOpen_compl⟩,
        ((h.inverse hD).away hx (inv_ne_zero hf) x).mp hr,fun P hp => ?_⟩
      · simpa [hD.2,add_comm] using (h.inverse hD).nonneg P
      have hz : (H+D) P = 0 := by_contra fun hn => hp (Graphs.support_of_coeff hn)
      simpa [hD.2,add_comm] using hz
  refine ⟨fun x => ?_,fun V x _ => ?_⟩
  · obtain ⟨s,hs',_,U,hu,he⟩ := hs x
    refine ⟨U,s⁻¹,hu,inv_ne_zero hs',fun P hP => ?_⟩
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he P hP)
  · obtain ⟨s,hs',hle,U,hu,he⟩ := hs x
    exact ⟨s,(unroundedSectionTest _ _ _ _ hs').mpr (fun P _ => by simpa using hle P),
      hs',U,hu,fun P hP => by simpa using he P hP⟩

theorem Pole.push {M : Divisor Y} (g : Modification X Y) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {z : Y.F} (h : Pole (g.pull z) H) (hp : PullsTo g M H) :
    Pole z M := by
  intro Q
  obtain ⟨P,hP⟩ := (g.primeOver hy Q).exists
  rw [← hp.pushesTo hy hx Q P hP,h P,g.ord_pull hy hx P Q hP]

theorem Pole.descend {M : Divisor Y} (g : Modification X Y) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {z : Y.F} (hz : z ≠ 0)
    (h : Pole (g.pull z) H) (hp : PullsTo g M H) (hm : RCartier M)
    (hr : ∀ x : X.S, Reg x (g.pull z) ∨ Reg x (g.pull z)⁻¹) (y : Y.S) :
    Reg y z ∨ Reg y z⁻¹ := by
  obtain ⟨x,rfl⟩ := Resolution.surjective g y
  have hM := h.push g hx hy hp
  have hz' := (map_ne_zero_iff _ g.pull.injective).mpr hz
  rcases hr x with hreg|hreg
  · apply Or.inl
    have hq := Session4.rationalCartierOfReal hm hM.rational
    rw [hM.away hy hz]
    intro he
    apply (h.away hx hz' x).mp hreg
    rw [Graphs.pull_support_eq hy hx hq hM.nonneg hp]
    exact he
  obtain ⟨D,hD,_⟩ := principalExists z hz
  obtain ⟨E,hE,_⟩ := principalExists (g.pull z) hz'
  have hPull : PullsTo g D E := by
    intro P
    rw [hE.2]
    exact EquationOn.pullCoeff (V := ⊤) ⟨hz,fun Q _ => hD.2 Q⟩ g P trivial
  have hM' := hM.inverse hD
  have hq := Session4.rationalCartierOfReal (Session1.realAdd hm
    (Session1.realCartier (D := D) (fun _ => ⟨⊤,z,trivial,hz,fun Q _ => hD.2 Q⟩))) hM'.rational
  have hPull' : PullsTo g (M+D) (H+E) := by
    simpa only [one_smul] using pullbackLinear g _ _ _ _ hp hPull 1
  apply Or.inr
  rw [hM'.away hy (inv_ne_zero hz)]
  intro he
  apply ((h.inverse hE).away hx (inv_ne_zero hz') x).mp hreg
  rw [Graphs.pull_support_eq hy hx hq hM'.nonneg hPull']
  exact he

theorem graphAmple [IsAlgClosed k] (a : Modification X W) {z : W.F}
    (hz : z ≠ 0) (ha : GraphOf z a) (h : Pole (a.pull z) H) : Ample a.f H := by
  have hgen := h.generated ha.1 ((map_ne_zero _).mpr hz) ha.2.1 a.f
  obtain ⟨Y,g,q,hy,he,hj⟩ := FanBase.joint a ha.1 (fun _ : Fin 1 => H)
    (fun _ => ⟨1,one_pos,by simpa using hgen⟩)
  obtain ⟨M,hM,hp⟩ := hj (fun _ => 1) (fun _ => one_pos)
  simp only [one_smul,Fin.sum_univ_one] at hp
  have hr := ha.2.1
  rw [← Modification.pull_comp q g a he z] at h hr
  obtain ⟨j,hj',_⟩ := ha.2.2 Y hy q
    (h.descend g ha.1 hy ((map_ne_zero _).mpr hz) hp (Session1.ampleReal hM) hr)
  have hgj : g.f ≫ j = 𝟙 _ := (ha.2.2 X ha.1 a ha.2.1).unique
    (by rw [Category.assoc,hj',he]) (Category.id_comp _)
  have := Session3.Models.epi_modification g
  have : IsIso g.f := ⟨j,hgj,by rw [← cancel_epi g.f,← Category.assoc,hgj,
    Category.id_comp,Category.comp_id]⟩
  have he' : g.f ≫ q.f = a.f ≫ 𝟙 W.S := by rwa [Category.comp_id]
  have hr' : Set.range g.f = q.f ⁻¹' Set.range (𝟙 W.S) := by
    ext y
    exact iff_of_true (Resolution.surjective g y) ⟨_,rfl⟩
  have hEq : H = Open.divisor g.f M := by
    ext P
    exact hp.pushesTo hy ha.1 (Open.prime g.f P) P rfl
  rw [hEq]
  exact Open.ample g.f _ he' hr' hM

end BCHM.Comparison.PencilReturn
end
end
