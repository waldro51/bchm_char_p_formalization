module

public import BCHM.Session1.LayerBlocks
import BCHM.Session1.JetLength
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restricting a framed linear system to a parametrized curve. This
works also when the image is contained in the support of the divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Stacks.HProjective
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Loss
open Degree
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {H : Divisor X} {C : Curve X} {D : Divisor C.T} {s t : X.F} {w r : C.T.F}

private lemma inv_frame {x : X.S} (h : GeneratesAt H 1 s x) : LocalEquation H x s⁻¹ := by
  obtain ⟨hs,V,hv,he⟩ := h
  refine ⟨V,hv,inv_ne_zero hs,fun P hp => ?_⟩
  rw [ord,Scheme.ord_inv,Int.cast_neg]
  have hh := he P hp
  rw [ord,Nat.cast_one,one_mul] at hh
  linarith

private def FrameRestriction (C : Curve X) (H : Divisor X) (D : Divisor C.T)
    (t : X.F) (r : C.T.F) : Prop :=
  LocalEquation H (imagePoint C) t ∧ r ≠ 0 ∧ ∀ Q : Prime C.T,
    ∃ (a : X.F) (b : C.T.F), LocalEquation H (C.f Q.val) a ∧
      RestrictsFunction C.f (a/t) b ∧ b ≠ 0 ∧ D Q = (ord Q (r*b) : ℝ)

private lemma restrict_section (hx : IsNormal X.S) (h : FrameRestriction C H D t r)
    (hr : RestrictsFunction C.f (s*t) w) (hs : IsSection H ⊤ 1 s) :
    IsSection D ⊤ 1 (w/r) := by
  by_cases hw : w = 0
  · exact Or.inl (by simp [hw])
  have hs' : s ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hr
    exact hw (restrict_unique hr ⟨0,map_zero _,map_zero (C.f.stalkMap _).hom⟩)
  apply (unroundedSectionTest D ⊤ 1 _ (div_ne_zero hw h.2.1)).mpr
  intro Q _
  obtain ⟨a,b,⟨V,hv,ha,he⟩,hb,hb0,hD⟩ := h.2.2 Q
  obtain ⟨z,hz⟩ := germ_of_order_nonneg hx hv (s*a) (fun P hp => by
    rw [ord,Scheme.ord_mul hs' ha]
    have hh := (unroundedSectionTest H ⊤ 1 s hs').mp hs P trivial
    rw [he P hp,Nat.cast_one,one_mul,ord,ord] at hh
    exact_mod_cast hh)
  have hf := restrict_germ C.f Q.val z
  rw [hz] at hf
  have hg := restrict_mul hr hb
  rw [mul_assoc,mul_div_cancel₀ _ h.1.choose_spec.2.1] at hg
  have hev := restrict_unique hf hg
  have hn : C.f.stalkMap Q.val z ≠ 0 := fun hz => mul_ne_zero hw hb0
    (hev.symm.trans (by rw [hz,map_zero]))
  have hm := Scheme.ord_algebraMap_nonneg hn
  rw [hev,Scheme.ord_mul hw hb0] at hm
  rw [hD,ord,ord,Scheme.ord_div _ hw h.2.1,Scheme.ord_mul h.2.1 hb0,
    Int.cast_sub,Int.cast_add,Nat.cast_one,one_mul]
  have hm' : (0:ℝ) ≤ (Scheme.ord w Q.val:ℝ) + Scheme.ord b Q.val := by exact_mod_cast hm
  linarith

private lemma restrict_generator (hx : IsNormal X.S) (h : FrameRestriction C H D t r)
    (hr : RestrictsFunction C.f (s*t) w) (y : C.T.S) (hg : GeneratesAt H 1 s (C.f y)) :
    GeneratesAt D 1 (w/r) y := by
  obtain ⟨V,hv,ha⟩ := inv_frame hg
  have hη : imagePoint C ∈ V :=
    ((genericPoint_spec C.T.S).specializes (Set.mem_univ y)).mem_open (C.f ⁻¹ᵁ V).isOpen hv
  obtain ⟨u,hu,hu0⟩ := restrict_ratio hx h.1 (show LocalEquation H (imagePoint C) s⁻¹ from
    ⟨V,hη,ha⟩)
  rw [div_inv_eq_mul,mul_comm] at hu
  have hw : w ≠ 0 := (restrict_unique hr hu).trans_ne hu0
  refine ⟨div_ne_zero hw h.2.1,C.f ⁻¹ᵁ V,hv,fun Q hQ => ?_⟩
  obtain ⟨a,b,hA,hb,hb0,hD⟩ := h.2.2 Q
  have hf := restrict_inv hr hw
  rw [mul_inv,← div_eq_mul_inv] at hf
  have he := order_agreement hx Q hA ⟨V,hQ,ha⟩ ha.1 hb hf (inv_ne_zero hw)
  unfold ord at he
  rw [Scheme.ord_inv] at he
  rw [hD,ord,ord,Scheme.ord_div _ hw h.2.1,Scheme.ord_mul h.2.1 hb0,
    Int.cast_sub,Int.cast_add,Nat.cast_one,one_mul,he,Int.cast_neg]
  ring

theorem Framed.restrict {A : Submodule k (X.S.presheaf.stalk (imagePoint C))}
    (ha : Framed π (imagePoint C) H A) (hx : IsNormal X.S) (hD : RestrictsCartier C.f H D) :
    letI := (residual C).toAlgebra
    letI := residual_tower C
    ∃ c : C.T.F, c ≠ 0 ∧ Free D (liftSpace c (A.map (reduce X (imagePoint C)).toLinearMap)) := by
  letI := (residual C).toAlgebra
  letI := residual_tower C
  obtain ⟨s,hs,hA⟩ := ha.frame
  obtain ⟨_,hd,t,r,ht,hr,hp⟩ := hD
  have h : FrameRestriction C H D t r := ⟨ht,hr,hp⟩
  obtain ⟨u,hu,hu0⟩ := restrict_ratio hx ht (inv_frame hs)
  rw [div_inv_eq_mul,mul_comm] at hu
  let x := imagePoint C
  let z := fun a => s * incl X x a
  let v := fun a => algebraMap (X.S.residueField x) C.T.F (reduce X x a)
  have hz (a) : RestrictsFunction C.f (z a*t) (u*v a) := by
    have hf : RestrictsFunction C.f (incl X x a) (v a) :=
      ⟨a,rfl,(IsLocalRing.ResidueField.lift_residue_apply (C.f.stalkMap (genericPoint C.T.S)).hom a).symm⟩
    unfold z
    rw [mul_right_comm]
    exact restrict_mul hu hf
  refine ⟨u/r,div_ne_zero hu0 hr,hd,liftSpace_fg _ (ha.fg.map _),?_,?_⟩
  · intro g hg
    obtain ⟨_,⟨a,ha',rfl⟩,rfl⟩ := mem_liftSpace.mp hg
    have hsec : IsSection H ⊤ 1 (z a) :=
      section_span_mem hx H _ (hA.sub (mem_liftSpace.mpr ⟨_,⟨a,ha',rfl⟩,rfl⟩))
    change u/r * v a ∈ sections D 1
    rw [div_mul_eq_mul_div]
    exact Submodule.subset_span (restrict_section hx h (hz a) hsec)
  intro y
  obtain ⟨g,hg,he⟩ := hA.generates (C.f y)
  obtain ⟨_,⟨a,ha',rfl⟩,rfl⟩ := mem_liftSpace.mp hg
  refine ⟨_,mem_liftSpace.mpr ⟨_,⟨a,ha',rfl⟩,rfl⟩,?_⟩
  change GeneratesAt D 1 (u/r * v a) y
  rw [div_mul_eq_mul_div]
  exact restrict_generator hx h (hz a) y he

end BCHM.Session1.Loss
end
