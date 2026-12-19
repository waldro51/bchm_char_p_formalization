module
public import BCHM.Session4.JetCharts
import BCHM.Session2.ResolutionIdeal
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Jets
open Resolution
variable {k : Type u} [Field k] {X Z W : Variety k}
  {I : X.S.IdealSheafData} {D : Divisor X} {q : Modification Z X} {c : ℕ}
  {H E : Divisor W} {r : Modification W X}

/-- Any stalk generator of the extended ideal has the prescribed
coefficient. No choice of affine chart enters this equality. -/
theorem idealValue {J : W.S.IdealSheafData} (h : IdealDivisor J E)
    (P : Prime W) (b : W.S.presheaf.stalk P.val) (hb : b ≠ 0)
    (he : IdealSheafData.stalk J P.val = Ideal.span {b}) :
    E P = (ord P (algebraMap _ W.F b) : ℝ) := by
  obtain ⟨A,hP,t,ht,ht',hc⟩ := h P.val
  rw [hc P hP]
  exact congrArg (fun z : ℤ => (z : ℝ)) (ExceptionalDivisor.ord_eq (J := J) P _ _
    ht' (Scheme.algebraMap_functionField_ne_zero hb)
    ⟨_,rfl,IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := A) hP ht⟩ ⟨b,rfl,he⟩)

/-- Pulling the chosen frame to a normal model really subtracts the
whole exceptional ideal with its specified multiplicities. -/
theorem pullFrame (hx : IsNormal X.S) (b : Modification W Z)
    (hr : b.f ≫ q.f = r.f) (hh : PullsTo r D H) (he : IdealDivisor (I.comap r.f) E)
    (P : Prime W) {s : Z.F} (hs : JetFrame q I D c (b.f P.val) s) :
    (H-c • E) P = (ord P (b.pull s) : ℝ) := by
  obtain ⟨a,A,hA,t,⟨V,hV,ha⟩,ht,hi,rfl⟩ := hs
  let u := Z.S.presheaf.germ A.1 (b.f P.val) hA t
  have hu : u ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral _ _ _)).mpr ht
  have hu' := Scheme.algebraMap_functionField_ne_zero hu
  have hV' : r.f P.val ∈ V := by rw [← hr]; exact hV
  have hH := (hh P).unique (ha.pullCoeff r P hV') hx
  have hb : algebraMap _ W.F (b.f.stalkMap P.val u) = b.pull (algebraMap _ Z.F u) :=
    b.pull_stalk P.val u
  have hb' : b.pull (algebraMap _ Z.F u) ≠ 0 := (map_ne_zero _).mpr hu'
  have hb0 : b.f.stalkMap P.val u ≠ 0 := fun h0 => hb' (by rw [← hb,h0,map_zero])
  have hid : IdealSheafData.stalk (I.comap r.f) P.val = Ideal.span {b.f.stalkMap P.val u} := by
    rw [← hr,Scheme.IdealSheafData.comap_comp,AlgebraicGeometry.stalk_comap,
      IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := A) hA hi,
      Ideal.map_span,Set.image_singleton]
  have hE := idealValue he P _ hb0 hid
  rw [hb] at hE
  change (H-c • E) P = (ord P (b.pull (q.pull a / (algebraMap _ Z.F u)^c)) : ℝ)
  have ha' : r.pull a ≠ 0 := (map_ne_zero _).mpr ha.1
  rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,hH,hE,map_div₀,map_pow,
    Resolution.pull_comp q b r hr]
  simp only [ord,Scheme.ord_div _ ha' (pow_ne_zero c hb'),Scheme.ord_pow,Int.cast_sub,
    Int.cast_mul,Int.cast_natCast]

theorem equationPull (hx : IsNormal X.S) (b : Modification W Z)
    (hr : b.f ≫ q.f = r.f) (hh : PullsTo r D H) (he : IdealDivisor (I.comap r.f) E)
    {V : Z.S.Opens} [Nonempty V] {s : Z.F} (hs : ∀ y ∈ V, JetFrame q I D c y s) :
    EquationOn (H-c • E) (b.f ⁻¹ᵁ V) (b.pull s) := by
  obtain ⟨x,hx'⟩ := Classical.choice (inferInstance : Nonempty V)
  exact ⟨(map_ne_zero _).mpr (frame_ne_zero (hs x hx')),
    fun P hp => pullFrame hx b hr hh he P (hs _ hp)⟩

end BCHM.BPF.Jets
end
