module

public import BCHM.Session4.AdjointPush
public import BCHM.Session4.ExPullback
public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageRestrict
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Session1
variable {k : Type u} [Field k] {X Z : Variety k}

/-- Local equations regular along the curve and invertible at its generic point
compute its degree by a finite sum of nonnegative orders. -/
theorem effectiveAlongCurve [IsAlgClosed k] (hx : IsNormal X.S)
    (C : Curve X) {D : Divisor X} (hd : Cartier D)
    (w : ∀ Q : Prime C.T, X.S.presheaf.stalk (C.f Q.val))
    (hw : ∀ Q : Prime C.T, LocalEquation D (C.f Q.val)
      (algebraMap (X.S.presheaf.stalk (C.f Q.val)) X.F (w Q)))
    (r : X.S.presheaf.stalk (C.f (genericPoint C.T.S))) (hr : IsUnit r)
    (hr' : LocalEquation D (C.f (genericPoint C.T.S))
      (algebraMap (X.S.presheaf.stalk (C.f (genericPoint C.T.S))) X.F r)) :
    ∃ G : Divisor C.T, 0 ≤ G ∧ degree C D = G.sum (fun _ a => a) ∧
      ∀ Q : Prime C.T, C.f.stalkMap Q.val (w Q) ≠ 0 ∧
        G Q = (ord Q (algebraMap (C.T.S.presheaf.stalk Q.val) C.T.F
          (C.f.stalkMap Q.val (w Q))) : ℝ) := by
  let a (Q : Prime C.T) := algebraMap (X.S.presheaf.stalk (C.f Q.val)) X.F (w Q)
  let b (Q : Prime C.T) := algebraMap (C.T.S.presheaf.stalk Q.val) C.T.F
    (C.f.stalkMap Q.val (w Q))
  have hb (Q : Prime C.T) : b Q ≠ 0 := by
    obtain ⟨V,hV,hV'⟩ := hw Q
    have hη : C.f (genericPoint C.T.S) ∈ V :=
      ((genericPoint_specializes Q.val).map C.f.continuous).mem_open V.isOpen hV
    obtain ⟨u,hu,hu'⟩ := restrict_ratio (f := C.f) hx (a := a Q) ⟨V,hη,hV'⟩ hr'
    have ht : RestrictsFunction C.f
        (algebraMap (X.S.presheaf.stalk (C.f (genericPoint C.T.S))) X.F r)
        (C.f.stalkMap (genericPoint C.T.S) r) := ⟨r,rfl,rfl⟩
    have hres := restrict_mul hu ht
    rw [div_mul_cancel₀ _ hr'.choose_spec.2.1] at hres
    have he := restrict_unique hres (restrict_germ C.f Q.val (w Q))
    intro hzero
    exact mul_ne_zero hu' (hr.map (C.f.stalkMap _).hom).ne_zero (he.trans hzero)
  obtain ⟨G,hG,hG'⟩ := framedRestriction (g := C.f) hx hd a b
    (fun Q => ⟨hw Q, restrict_germ C.f Q.val (w Q), hb Q⟩)
  have hn (Q : Prime C.T) : C.f.stalkMap Q.val (w Q) ≠ 0 :=
    fun he => hb Q (by simp only [b,he,map_zero])
  refine ⟨G,?_,(degreeRestriction C D (realCartier hd) hx).2 G
    ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => hG,by simp,by simp⟩,
    fun Q => ⟨hn Q,hG' Q⟩⟩
  intro Q
  rw [Finsupp.zero_apply,hG']
  exact_mod_cast Scheme.ord_algebraMap_nonneg (hn Q)

theorem idealFrame {I : Z.S.IdealSheafData} {E : Divisor Z}
    (he : IdealDivisor I E) (z : Z.S) :
    ∃ d : Z.S.presheaf.stalk z, IdealSheafData.stalk I z = Ideal.span {d} ∧
      LocalEquation E z (algebraMap (Z.S.presheaf.stalk z) Z.F d) := by
  obtain ⟨A,hz,t,ht,ht'⟩ := he z
  exact ⟨_, IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := A) hz ht, A,hz,ht'⟩

private theorem generatorOfMap {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [IsLocalRing B] (f : A →+* B) (I : Ideal A) {d : B} (hd : d ≠ 0)
    (h : I.map f = Ideal.span {d}) : ∃ t ∈ I, ∃ b : B, IsUnit b ∧ f t = d * b := by
  by_contra hn
  have hle : I.map f ≤ Ideal.span {d} * IsLocalRing.maximalIdeal B := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (h ▸ (Ideal.mem_map_of_mem f ht) :
      f t ∈ Ideal.span {d})
    exact Ideal.mem_span_singleton_mul.mpr ⟨b,fun hu => hn ⟨t,ht,b,hu,hb⟩,hb.symm⟩
  rw [h] at hle
  obtain ⟨v,hv,he⟩ := Ideal.mem_span_singleton_mul.mp
    ((Ideal.span_singleton_le_iff_mem _).mp hle)
  exact hv ((mul_left_cancel₀ hd (he.trans (mul_one _).symm)).symm ▸ isUnit_one)

/-- On a contracted curve one of the pulled generators spans the exceptional
ideal at the generic point. Its quotient by a local frame is regular all along
the curve, so the negative exceptional divisor has nonnegative degree. -/
theorem exceptionalNonpositive [IsAlgClosed k] (g : Modification Z X) (hz : IsNormal Z.S)
    {I : X.S.IdealSheafData} {E : Divisor Z} (he : IdealDivisor (I.comap g.f) E)
    (C : Curve Z) (hv : C.Vertical g.f) : degree C E ≤ 0 := by
  let y := C.f (genericPoint C.T.S)
  have hc : Cartier E := by
    intro z
    obtain ⟨A,hz,t,_,he⟩ := he z
    exact ⟨A.val,_,hz,he⟩
  obtain ⟨d,hd,hd'⟩ := idealFrame he y
  have hd0 := hd'.choose_spec.2.1
  have hdne : d ≠ 0 := fun h => hd0 (by rw [h,map_zero])
  rw [stalk_comap] at hd
  obtain ⟨t,ht,b,hb,heq⟩ := generatorOfMap (g.f.stalkMap y).hom _ hdne hd
  let s := g.pull (algebraMap (X.S.presheaf.stalk (g.f y)) X.F t)
  have hs : s = algebraMap (Z.S.presheaf.stalk y) Z.F d *
      algebraMap (Z.S.presheaf.stalk y) Z.F b := by
    change g.f.stalkMap y t = d * b at heq
    rw [show s = _ from (g.pull_stalk y t).symm,heq,map_mul]
  have hs0 : s ≠ 0 := hs.symm ▸ mul_ne_zero hd0 (hb.map (algebraMap _ Z.F)).ne_zero
  obtain ⟨F,hF,_⟩ := principalExists s hs0
  have hD : Cartier (F-E) := cartier_add (cartierPrincipal hF) (cartier_neg hc)
  have hframe (z : Z.S) {v w : Z.S.presheaf.stalk z}
      (hh : LocalEquation E z (algebraMap (Z.S.presheaf.stalk z) Z.F v))
      (hh' : s = algebraMap (Z.S.presheaf.stalk z) Z.F v *
        algebraMap (Z.S.presheaf.stalk z) Z.F w) :
      LocalEquation (F-E) z (algebraMap (Z.S.presheaf.stalk z) Z.F w) := by
    have h1 : LocalEquation F z s := ⟨⊤,trivial,hF.1,fun P _ => hF.2 P⟩
    have h2 := frame_mul h1 (frame_inv hh)
    rw [hh',mul_comm,← mul_assoc,inv_mul_cancel₀ hh.choose_spec.2.1,one_mul] at h2
    exact h2
  have hevery (Q : Prime C.T) : ∃ u : Z.S.presheaf.stalk (C.f Q.val),
      LocalEquation (F-E) (C.f Q.val) (algebraMap _ Z.F u) := by
    let z := C.f Q.val
    have ht' : ∃ t' ∈ IdealSheafData.stalk I (g.f z),
        algebraMap (X.S.presheaf.stalk (g.f z)) X.F t' =
        algebraMap (X.S.presheaf.stalk (g.f y)) X.F t := by
      rw [show g.f z = g.f y from hv _ _]
      exact ⟨t,ht,rfl⟩
    obtain ⟨t',h1,h2⟩ := ht'
    obtain ⟨v,hv',hv''⟩ := idealFrame he z
    rw [stalk_comap] at hv'
    have hm : g.f.stalkMap z t' ∈ Ideal.span {v} := by
      rw [← hv']
      exact Ideal.mem_map_of_mem _ h1
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hm
    refine ⟨u,hframe z hv'' ?_⟩
    rw [← map_mul,← hu,g.pull_stalk,h2]
  choose w hw using hevery
  obtain ⟨G,hG,hG',_⟩ := effectiveAlongCurve hz C hD w hw b hb (hframe y hd' hs)
  have hpos : 0 ≤ degree C (F-E) := by
    rw [hG']
    exact Finset.sum_nonneg fun Q _ => hG Q
  rw [degreeSub hz C (realCartier (cartierPrincipal hF)) (realCartier hc),
    degreePrincipal hz C hF] at hpos
  exact sub_nonneg.mp hpos

end BCHM.Session4
end
end
