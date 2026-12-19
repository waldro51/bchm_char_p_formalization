module

public import BCHM.Session4.DirJet
public import BCHM.Session4.JetPull
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Pulling a jet system to a finite normal modification of its blowup. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Jets
variable {k : Type u} [Field k] {X Z W U : Variety k}
    {I : X.S.IdealSheafData} {D : Divisor X} {q : Modification Z X} {c : ℕ}
    {H E : Divisor W} {r : Modification W X}

/-- A jet frame at a point extends, with the very same rational function,
over the intersection of the Cartier chart and the affine ideal chart. -/
private theorem extendFrame {x : Z.S} {s : Z.F} (hs : JetFrame q I D c x s) :
    ∃ V : Z.S.Opens, x ∈ V ∧ ∀ y ∈ V, JetFrame q I D c y s := by
  obtain ⟨a,A,hx,t,⟨V,hv,ha⟩,ht,hi,rfl⟩ := hs
  have : Nonempty A.val := ⟨⟨x,hx⟩⟩
  refine ⟨A.val ⊓ q.f ⁻¹ᵁ V, ⟨hx,hv⟩,fun y hy => ?_⟩
  refine ⟨a,A,hy.1,t,⟨V,hy.2,ha⟩,ht,hi,?_⟩
  rw [Z.S.algebraMap_germ_eq_germToFunctionField hx,
    Z.S.algebraMap_germ_eq_germToFunctionField hy.1]

private theorem pullLocalFrame (hx : IsNormal X.S) (b : Modification W Z)
    (hr : b.f ≫ q.f = r.f) (hh : PullsTo r D H) (he : IdealDivisor (I.comap r.f) E)
    (x : W.S) {s : Z.F} (hs : JetFrame q I D c (b.f x) s) :
    LocalEquation (H-c • E) x (b.pull s) := by
  obtain ⟨V,hV,hf⟩ := extendFrame hs
  have : Nonempty V := ⟨⟨b.f x,hV⟩⟩
  exact ⟨b.f ⁻¹ᵁ V,hV,equationPull hx b hr hh he hf⟩

private theorem frameOrder {x : W.S} {s a : W.F} (hs : s ≠ 0)
    (ha : LocalEquation H x a) (n : ℕ) :
    ∃ V : W.S.Opens, x ∈ V ∧ ∀ P : Prime W, P.val ∈ V →
      (ord P s : ℝ) + (n : ℝ)*H P = (ord P (s*a^n) : ℝ) := by
  obtain ⟨V,hx,h0,h⟩ := ha
  refine ⟨V,hx,fun P hP => ?_⟩
  rw [h P hP,ord,ord,ord,Scheme.ord_mul hs (pow_ne_zero _ h0),
    Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]

/-- Stalkwise coefficients of a rational section determine both its
regularity and the open where the section generates. -/
private theorem affineWitness (hw : IsNormal W.S) (n : ℕ) (s : W.F)
    (O : W.S.Opens) (y : W.S) (hy : y ∈ O)
    (h : ∀ x : W.S, ∃ (a : W.F) (t : W.S.presheaf.stalk x),
      LocalEquation H x a ∧ algebraMap _ W.F t = s*a^n ∧ (x ∈ O ↔ IsUnit t)) :
    IsSection H ⊤ n s ∧ ∀ x : W.S, x ∈ O ↔ GeneratesAt H n s x := by
  have hs : s ≠ 0 := by
    obtain ⟨a,t,_,he,hu⟩ := h y
    intro h0
    exact Scheme.algebraMap_functionField_ne_zero ((hu.mp hy).ne_zero)
      (he.trans (by rw [h0,zero_mul]))
  constructor
  · refine (Resolution.section_iff _ _ _ _ hs).mpr fun P _ => ?_
    obtain ⟨a,t,ha,he,_⟩ := h P.val
    obtain ⟨V,hV,hord⟩ := frameOrder hs ha n
    obtain ⟨_,_,ha0,_⟩ := ha
    have ht : t ≠ 0 := fun h0 => mul_ne_zero hs (pow_ne_zero n ha0)
      (he.symm.trans (by rw [h0,map_zero]))
    rw [hord P hV,← he,ord]
    exact_mod_cast Scheme.ord_algebraMap_nonneg ht
  intro x
  obtain ⟨a,t,ha,he,hu⟩ := h x
  obtain ⟨V,hV,hord⟩ := frameOrder hs ha n
  rw [hu]
  constructor
  · intro ht
    obtain ⟨B,hB,z,hz⟩ := W.S.presheaf.exists_germ_eq t
    have : Nonempty B := ⟨⟨x,hB⟩⟩
    have hval : W.S.germToFunctionField B z = s*a^n :=
      (W.S.algebraMap_germ_eq_germToFunctionField hB z).symm.trans (by rw [hz,he])
    refine ⟨hs,V ⊓ W.S.basicOpen z,⟨hV,(W.S.mem_basicOpen z x hB).mpr (hz ▸ ht)⟩,
      fun P hP => ?_⟩
    rw [hord P hP.1,← hval,ord]
    exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen
      (⟨P.val,W.S.basicOpen_le z hP.2⟩ : B) hP.2
  · rintro ⟨_,B,hB,hg⟩
    obtain ⟨_,_,ha0,_⟩ := ha
    obtain ⟨u,hu',he'⟩ := Session1.germ_unit_of_order_zero hw (V := V ⊓ B) ⟨hV,hB⟩ _
      (mul_ne_zero hs (pow_ne_zero n ha0)) (fun P hP => by
        have h0 := hg P hP.2
        rw [hord P hP.1] at h0
        exact_mod_cast h0)
    rwa [FaithfulSMul.algebraMap_injective _ _ (he.trans he'.symm)]

/-- The prescribed affine witnesses for jet ampleness pull to affine
opens along a finite modification. On the normal source they give the
Cartier section criterion after subtracting the entire ideal divisor. -/
theorem onNormalization (hx : IsNormal X.S) (hu : IsAffine U.S) (π : X.S ⟶ U.S)
    (hj : JetAmple q I D c) (b : Modification W Z)
    (hw : IsNormal W.S) (hb : IsFinite b.f)
    (hr : b.f ≫ q.f = r.f) (he : IdealDivisor (I.comap r.f) E) :
    ∃ m : ℕ, 0 < m ∧ Cartier (m • D) ∧ ∀ H, PullsTo r (m • D) H →
      AmpleCartier (r.f ≫ π) (H-(m*c) • E) := by
  obtain ⟨m,hm,hd,h⟩ := hj
  refine ⟨m,hm,hd,fun H hh => Session4.Jet.ampleOfCover _ hw _ ?_ ?_⟩
  · apply Session1.cartier_of_frames
    intro x
    obtain ⟨_,_,_,_,_,_,hf⟩ := h (b.f x)
    obtain ⟨s,_,hs,_⟩ := hf (b.f x)
    exact ⟨_,pullLocalFrame hx b hr hh he x hs⟩
  intro y
  obtain ⟨n,s,O,hn,hy,hO,hf⟩ := h (b.f y)
  have hh' : ∀ x : W.S, ∃ (a : W.F) (t : W.S.presheaf.stalk x),
      LocalEquation (H-(m*c) • E) x a ∧ algebraMap _ W.F t = b.pull s*a^n ∧
      (x ∈ b.f ⁻¹ᵁ O ↔ IsUnit t) := by
    intro x
    obtain ⟨f,t,hf',ht,ht'⟩ := hf (b.f x)
    refine ⟨b.pull f,b.f.stalkMap x t,pullLocalFrame hx b hr hh he x hf',?_,?_⟩
    · rw [b.pull_stalk,ht,map_mul,map_pow]
    · exact ht'.trans (isUnit_map_iff (b.f.stalkMap x).hom t).symm
  obtain ⟨hs,hg⟩ := affineWitness hw n (b.pull s) (b.f ⁻¹ᵁ O) y hy hh'
  refine ⟨⟨⊤,isAffineOpen_top _⟩,n,b.pull s,b.f ⁻¹ᵁ O,hn,?_,hy,hO.preimage b.f,?_⟩
  · exact (Resolution.section_iff _ _ _ _ ((hg y).mp hy).1).mpr fun P _ =>
      (Resolution.section_iff _ _ _ _ ((hg y).mp hy).1).mp hs P trivial
  · exact fun x => ⟨fun hx => ⟨trivial,(hg x).mp hx⟩,fun hx => (hg x).mpr hx.2⟩

end BCHM.BPF.Jets
end
