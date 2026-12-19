module

public import BCHM.Session1.BBSystem

/-! A marked point determines a constant projective value all along the
parameter curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded Session1 MvPolynomial
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P : Variety k} {N h : ℕ}
    {A : Divisor T} {v : Fin h → T.F} {w : Fin N × Fin h → P.F}

def row (w : Fin N × Fin h → P.F) (d : Fin h → k) (l : Fin N) : P.F :=
  ∑ a, algebraMap k P.F (d a) * w (l,a)

def centered (v : Fin h → T.F) (z : Fin N × Fin h → k) (l : Fin N) : T.F :=
  ∑ a, z (l,a) • v a

def Agrees (Q : Prime T) (A : Divisor T) (v : Fin h → T.F) (z y : Fin N × Fin h → k) : Prop :=
  ∀ i j, let a := centered v y i * centered v z j - centered v y j * centered v z i
    a = 0 ∨ 0 < (ord Q a : ℝ) + 2 * A Q

theorem coefficients (Q : Prime T) (hn : IsNormal T.S)
    (hp : IsNormal P.S) (hd : topologicalKrullDim P.S = 1) (Q' : Prime P)
    (z : Fin N × Fin h → k)
    (hs : ∀ j, w j = algebraMap k P.F (z j) ∨
      0 < ord Q' (w j - algebraMap k P.F (z j)))
    (I : Ideal (MvPolynomial (Fin N × Fin h) k)) (he : ∀ p ∈ I, aeval w p = 0)
    (g : MvPolynomial (Fin N × Fin h) k) (hg : eval z g ≠ 0)
    (hcond : ∀ y, I ≤ RingHom.ker (MvPolynomial.eval y) → MvPolynomial.eval y g ≠ 0 → Agrees Q A v z y)
    (i : Fin N) (hi : GeneratesAt A 1 (centered v z i) Q.val)
    (hv : ∀ l, IsSection A ⊤ 1 (v l))
    (α : k →+* T.S.presheaf.stalk Q.val) (β : T.S.presheaf.stalk Q.val →+* k)
    (hα : ∀ c, algebraMap _ T.S.functionField (α c) = algebraMap k T.F c)
    (hβ : ∀ c, β (α c) = c) (hker : ∀ u, β u = 0 ↔ u ∈ maximalIdeal _) :
    ∃ (b : Fin h → T.S.presheaf.stalk Q.val) (c : Fin N → k),
      (∀ j, algebraMap _ T.S.functionField (b j) = (centered v z i)⁻¹ * v j) ∧
      ∀ l, row w (β ∘ b) l = algebraMap k P.F (c l) * row w (β ∘ b) i := by
  let t := centered v z i
  have ht : t ≠ 0 := hi.1
  have ht' : (ord Q t : ℝ) + A Q = 0 := by
    obtain ⟨_,U,hU,h⟩ := hi
    simpa [t] using h Q hU
  have := primeStalkDVR hn Q
  choose b hb using fun l => Pairing.section_germ hn (genInv hi) (hv l)
  let u := fun (y : Fin N × Fin h → k) l => ∑ j, α (y (l,j))*b j
  let r := algebraMap (T.S.presheaf.stalk Q.val) T.S.functionField
  have hu (y l) : r (u y l) = t⁻¹ * centered v y l := by
    unfold u centered
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,show r (α _) = _ from hα _,show r (b j) = _ from hb j,Algebra.smul_def]
    unfold t
    ring
  have hui : u z i = 1 := IsFractionRing.injective _ T.S.functionField
    (by rw [map_one];exact (hu _ _).trans (inv_mul_cancel₀ ht))
  let W (l : Fin N) : MvPolynomial (Fin N × Fin h) k :=
    ∑ j, MvPolynomial.C (β (b j)) * MvPolynomial.X (l,j)
  have hW (y l) : MvPolynomial.eval y (W l) = β (u y l) := by simp [W,u,hβ,mul_comm]
  have hW' (l) : aeval w (W l) = row w (β ∘ b) l := by simp [W,row]
  refine ⟨b,fun l => β (u z l),hb,fun l => ?_⟩
  let p := W l - MvPolynomial.C (β (u z l)) * W i
  suffices aeval w p = 0 by simpa only [p,map_sub,map_mul,aeval_C,hW',sub_eq_zero] using this
  apply valid hp hd Q' w z hs I he g hg
  intro y hy hy'
  let a := centered v y l * centered v z i - centered v y i * centered v z l
  let d := u y l * u z i - u y i * u z l
  have hd' : r d = (t⁻¹)^2 * a := by
    unfold d a
    rw [map_sub,map_mul,map_mul,hu,hu,hu,hu]
    ring
  have hd'' : β d = 0 := by
    by_cases hz : d = 0
    · rw [hz,map_zero]
    have ha : a ≠ 0 := by
      intro ha
      rw [ha,mul_zero] at hd'
      exact hz (IsFractionRing.injective _ T.S.functionField (hd'.trans (map_zero _).symm))
    have hv' := (hcond y hy hy' l i).resolve_left ha
    apply (hker d).mpr
    apply (Scheme.mem_maximalIdeal_iff_one_le_ord hz).mpr
    change 0 < ord Q (r d)
    rw [hd',ord,Scheme.ord_mul (pow_ne_zero _ (inv_ne_zero ht)) ha,Scheme.ord_pow,
        Scheme.ord_inv]
    change 0 < (ord Q a : ℝ) + 2 * A Q at hv'
    unfold ord at ht' hv'
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith only [ht',hv']
  simpa only [d,p,map_sub,map_mul,hui,map_one,mul_one,one_mul,hW,eval_C,mul_comm] using hd''
end BCHM.BB.Products
end

/-! Identifying a point of the embedded variety by residual homogeneous coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded Session1 MvPolynomial
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {V X : Variety k} {N : ℕ}
    {H : Divisor X} {s : Fin N → X.F} {i : Fin N}

def coeff (V : Variety k) (y : V.S) : k →+* V.S.presheaf.stalk y :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ V.toSpec.appTop ≫ V.S.presheaf.germ ⊤ y trivial).hom

theorem coeff_eq (V : Variety k) (y : V.S) (a : k) :
    algebraMap _ V.S.functionField (coeff V y a) = algebraMap k V.F a :=
  V.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _

theorem scalar_comp {g : V.S ⟶ X.S} (hg : g ≫ X.toSpec = V.toSpec)
    (U : X.S.affineOpens) (y : V.S) (hy : g y ∈ U.val) (a : k) :
    g.stalkMap y (X.S.presheaf.germ _ _ hy (scalarMap X U a)) = coeff V y a := by
  have h : X.S.presheaf.germ _ _ hy (scalarMap X U a) = coeff X (g y) a := by
    apply IsFractionRing.injective _ X.S.functionField
    have : Nonempty U.val := ⟨⟨g y,hy⟩⟩
    rw [coeff_eq,X.S.algebraMap_germ_eq_germToFunctionField hy]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  rw [h]
  let t := (Scheme.ΓSpecIso (.of k)).inv a
  refine (g.germ_stalkMap_apply ⊤ y (Opens.mem_top _) (X.toSpec.appTop t)).trans ?_
  unfold coeff
  rw [← hg]
  rfl

theorem patchValue {g : V.S ⟶ X.S} (hg : g ≫ X.toSpec = V.toSpec)
    (C : Patch H s i) (c : Fin N → k) (y : V.S) (hy : g y ∈ C.U.val)
    (z : Fin N → V.S.presheaf.stalk y) (hzi : IsUnit (z i))
    (hr : ∀ l, residue _ (z l) = residue _ (coeff V y (c l)) * residue _ (z i))
    (hv : ∀ l, RestrictsFunction g (s l/s i)
      (algebraMap _ V.S.functionField (z l) / algebraMap _ V.S.functionField (z i))) :
    ∀ p, eval₂ (scalarMap X C.U) C.w p ∈
      (C.U.property.primeIdealOf ⟨_,hy⟩).asIdeal ↔ eval c p = 0 := by
  let R := V.S.presheaf.stalk y
  let e := X.S.presheaf.germ _ _ hy
  let a := (residue R).comp (coeff V y)
  let b := (residue R).comp ((g.stalkMap y).hom.comp e.hom)
  have hc : b.comp (scalarMap X C.U) = a :=
    RingHom.ext fun t => congrArg (residue R) (scalar_comp hg C.U y hy t)
  have he (l) : b (C.w l) = a (c l) := by
    let r := g.stalkMap y (e (C.w l))
    have h' : RestrictsFunction g (s l/s i) (algebraMap _ V.S.functionField r) := by
      have h := restrict_germ g y (e (C.w l))
      rw [show algebraMap _ X.S.functionField (e (C.w l)) = _ from C.germ hy l] at h
      exact h
    have h : r * z i = z l := by
      apply IsFractionRing.injective _ V.S.functionField
      rw [map_mul,restrict_unique h' (hv l),div_mul_cancel₀ _
        (Scheme.algebraMap_functionField_ne_zero hzi.ne_zero)]
    apply mul_right_cancel₀ ((residue_ne_zero_iff_isUnit _).mpr hzi)
    exact (map_mul (residue R) r (z i)).symm.trans ((congrArg (residue R) h).trans (hr l))
  intro p
  rw [C.U.property.primeIdealOf_eq_map_closedPoint]
  change e _ ∈ maximalIdeal _ ↔ _
  rw [← maximalIdeal_comap (g.stalkMap y).hom,Ideal.mem_comap,← residue_eq_zero_iff]
  change b (eval₂ _ _ p) = 0 ↔ _
  rw [eval₂_comp_left,hc,show b ∘ C.w = a ∘ c from funext he]
  have h' : a (eval c p) = eval₂ a (a ∘ c) p := by
    change a (eval₂ (RingHom.id k) c p) = _
    rw [eval₂_comp_left,RingHom.comp_id]
  rw [← h',map_eq_zero_iff _ a.injective]

end BCHM.BB.Products
end

/-! Constancy on the marked sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S X : Variety k} {N h : ℕ}
    {A : Divisor T} {B : Divisor P} {H : Divisor X} {s : Fin N → X.F}
    {u : Fin h → T.F} {w : Fin N × Fin h → P.F} {C : Product T P S}

namespace Moving
variable (D : Moving C A B s H u w) (Q : Prime T) (t : T.F)
    (α : k →+* T.S.presheaf.stalk Q.val) (β : T.S.presheaf.stalk Q.val →+* k)
    (b : Fin h → T.S.presheaf.stalk Q.val) (c : Fin N → k) (i : Fin N)
    (hw : ∀ a, IsSection B ⊤ 1 (w a))
    (ht : LocalEquation A Q.val t)
    (hα : ∀ d, algebraMap _ T.S.functionField (α d) = algebraMap k T.F d)
    (hβ : ∀ d, β (α d) = d) (hker : ∀ v, β v = 0 ↔ v ∈ maximalIdeal _)
    (hb : ∀ j, algebraMap _ T.S.functionField (b j) = t * u j)
    (hrow : ∀ l, row w (β ∘ b) l = algebraMap k P.F (c l) * row w (β ∘ b) i)
include hw ht hα hβ hker hb hrow

set_option maxHeartbeats 1100000 in
theorem residues (y : D.V.S) (hy : C.a (D.j y) = Q.val) :
    ∃ z : Fin N → D.V.S.presheaf.stalk y, IsUnit (z i) ∧
      (∀ l, residue _ (z l) = residue _ (coeff D.V y (c l)) * residue _ (z i)) ∧
      GeneratesAt H 1 (s i) (D.g y) ∧
      ∀ l, RestrictsFunction D.g (s l/s i)
        (algebraMap _ D.V.S.functionField (z l) / algebraMap _ D.V.S.functionField (z i)) := by
  let R := D.V.S.presheaf.stalk y
  let r := algebraMap R D.V.S.functionField
  obtain ⟨f,hf,hf'⟩ := stalkLift (D.j ≫ C.a) D.i.toRingHom D.hi.comp y _ hy
  let g := ((D.j ≫ C.b).stalkMap y).hom
  have ha (d) : f (α d) = coeff D.V y d := by
    apply IsFractionRing.injective _ D.V.S.functionField
    rw [hf',hα,coeff_eq]
    exact D.i.commutes d
  obtain ⟨a,ha'⟩ := frames_of_cartier D.hr.source ((D.j ≫ C.b) y)
  choose v hv using fun l => Pairing.section_germ D.hr.normal ha' (hw l)
  have hg (l) : r (g (v l)) = D.r (a * w l) :=
    (D.hr.comp.germ y (v l)).symm.trans (congrArg _ (hv l))
  let z := fun l => ∑ j, g (v (l,j)) * f (b j)
  let z' := fun l => ∑ j, g (v (l,j)) * coeff D.V y (β (b j))
  have hz (l) : r (z l) = (D.i t * D.r a) * family D.i D.r u w l := by
    rw [show z l = _ from rfl,family,tensor,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,hg,show r (f (b j)) = D.i _ from hf' _,hb,map_mul,map_mul]
    ring
  have hz' (l) : r (z' l) = D.r (a * row w (β ∘ b) l) := by
    unfold z' row
    rw [map_sum,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,hg,show r (coeff D.V y _) = _ from coeff_eq _ _ _,map_mul,map_mul,map_mul,
      Function.comp_apply,AlgHom.commutes]
    ring
  have he (l) : z' l = coeff D.V y (c l) * z' i := by
    apply IsFractionRing.injective _ D.V.S.functionField
    change r _ = r _
    rw [map_mul,hz',hz',hrow,show r (coeff D.V y _) = _ from coeff_eq _ _ _,map_mul,
      map_mul,map_mul,AlgHom.commutes]
    ring
  have he' (l) : residue R (z l) = residue R (z' l) := by
    unfold z z'
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,map_mul,← ha]
    congr 1
    rw [← sub_eq_zero,← map_sub,← map_sub,residue_eq_zero_iff]
    apply map_nonunit
    rw [← hker,map_sub,hβ,sub_self]
  have hr (l) : residue R (z l) = residue R (coeff D.V y (c l)) * residue R (z i) := by
    rw [he' l,he l,map_mul,he' i]
  have ht' : LocalEquation A ((D.j ≫ C.a) y) t := by rw [Scheme.Hom.comp_apply,hy];exact ht
  have hgen (l) := unitIff D.normal (addFrame (D.hi.frame ht') (D.hr.frame ha')) (z l) (hz l)
  have hzi : IsUnit (z i) := by
    obtain ⟨l,hl⟩ := D.gen y
    have hn := (residue_ne_zero_iff_isUnit _).mpr ((hgen l).mp hl)
    rw [hr] at hn
    exact (residue_ne_zero_iff_isUnit _).mp (right_ne_zero_of_mul hn)
  have hi := (hgen i).mpr hzi
  refine ⟨z,hzi,hr,D.image _ _ hi,fun l => ?_⟩
  have hn : D.i t * D.r a ≠ 0 :=
    (addFrame (D.hi.frame ht') (D.hr.frame ha')).choose_spec.2.1
  change RestrictsFunction D.g _ (r (z l) / r (z i))
  rw [hz,hz,mul_div_mul_left _ _ hn]
  exact D.ratio i hi.1 l


omit hw ht hα hβ hker hb hrow in
theorem fixed (D : Moving C A B s H u w) (he : Embedding H s)
    (hu : ∀ a, IsSection A ⊤ 1 (u a))
    (hw : ∀ a, IsSection B ⊤ 1 (w a))
    (Q : Prime T)
    (Q' : Prime P) (z : Fin N × Fin h → k)
    (hs : ∀ j, w j = algebraMap k P.F (z j) ∨
      0 < ord Q' (w j - algebraMap k P.F (z j)))
    (I : Ideal (MvPolynomial (Fin N × Fin h) k)) (he' : ∀ p ∈ I, MvPolynomial.aeval w p = 0)
    (g : MvPolynomial (Fin N × Fin h) k) (hg : MvPolynomial.eval z g ≠ 0)
    (h : ∀ y, I ≤ RingHom.ker (MvPolynomial.eval y) → MvPolynomial.eval y g ≠ 0 →
      Agrees Q A u z y) (hgen : ∃ i, GeneratesAt A 1 (centered u z i) Q.val) :
    ∃ x : X.S, ∀ y, C.a (D.j y) = Q.val → D.g y = x := by
  have := T.locallyFiniteType
  obtain ⟨α,β,hα,hβ,hker⟩ := evaluationAtClosed (X := T) _ (Dimension.CurveTheory.closedPrime C.dT Q)
  obtain ⟨i,hi⟩ := hgen
  obtain ⟨b,c,hb,hr⟩ := Products.coefficients Q C.nT C.nP C.dP Q' z hs I he' g hg h i hi hu
    α β hα hβ hker
  obtain ⟨U⟩ := patch he i
  have hv (y) (hy : C.a (D.j y) = Q.val) :
      ∃ h : D.g y ∈ U.U.val, ∀ p, MvPolynomial.eval₂ (scalarMap X U.U) U.w p ∈
        (U.U.property.primeIdealOf ⟨_,h⟩).asIdeal ↔ MvPolynomial.eval c p = 0 := by
    obtain ⟨v,hi',hr',hgen',hv⟩ := D.residues Q _ α β b c i hw (genInv hi) hα hβ hker hb hr y hy
    exact ⟨(U.gen _).mpr hgen',patchValue D.kg U c y _ v hi' hr' hv⟩
  by_cases hy : ∃ y, C.a (D.j y) = Q.val
  · obtain ⟨y,hy⟩ := hy
    obtain ⟨hY,hY'⟩ := hv y hy
    refine ⟨D.g y,fun y' hy' => ?_⟩
    obtain ⟨hZ,hZ'⟩ := hv y' hy'
    have heq : U.U.property.primeIdealOf ⟨_,hZ⟩ = U.U.property.primeIdealOf ⟨_,hY⟩ := by
      apply PrimeSpectrum.ext
      ext a
      obtain ⟨p,rfl⟩ := U.surj a
      exact (hZ' p).trans (hY' p).symm
    exact (U.U.property.fromSpec_primeIdealOf ⟨_,hZ⟩).symm.trans
      ((congrArg U.U.property.fromSpec heq).trans (U.U.property.fromSpec_primeIdealOf ⟨_,hY⟩))
  exact ⟨genericPoint X.S,fun y h => (hy ⟨y,h⟩).elim⟩

end Moving
end BCHM.BB.Products
end
