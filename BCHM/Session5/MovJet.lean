module

public import BCHM.Session1.BBApproximate
public import BCHM.Session1.BBRegularFrame
public import BCHM.Session1.BBRestriction
public import BCHM.Session1.BBSlope
public import BCHM.Session1.BBVeryAmple
public import BCHM.Session1.FrameRelations
public import BCHM.Session1.JetLength
public import BCHM.Session5.MovCovers
public import BCHM.Session5.MovLifts
public import BCHM.Session5.MovMulti
public import BCHM.Session5.MovStrict
public import BCHM.Session5.MovVolume
import BCHM.Session1.RealDegree
import BCHM.Session1.Restriction
import BCHM.Session2.ResolutionGraph
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocusDVR
import StacksFrontier.RingTheory.HilbertSamuel.DimensionTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Diagonal

/-! A common bound for local jet lengths and a growing lower bound for
the top intersection in a nontrivial nef direction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

private theorem jetBound (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h : ringKrullDim R ≤ n) (r : ℕ) (hr : 0 < r) :
    ∃ v : ℝ, ∀ᶠ m : ℕ in atTop, (Module.length R (R ⧸ maximalIdeal R ^ (m*r))).toNat *
        (n.factorial : ℝ) ≤ v * (m : ℝ)^n := by
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp
    (Ideal.height_ne_top (I := maximalIdeal R) (maximalIdeal.isMaximal R).ne_top)
  have hd' : ringKrullDim R = d := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← hd]
    norm_cast
  rw [hd'] at h
  have hdn : d ≤ n := by exact_mod_cast h
  obtain ⟨a,_,ha⟩ := ((ringKrullDim_eq_tfae (R := R) d).out 1 2).mp hd'
  obtain ⟨b,hb⟩ := eventually_atTop.mp ha
  let s := Finset.range (d+1)
  let A := ∑ i ∈ s, (a i).natAbs
  refine ⟨(A : ℝ) * r^n * n.factorial,?_⟩
  filter_upwards [eventually_gt_atTop b] with m hm
  let z := m*r-1
  have hmr : b < m*r := hm.trans_le (Nat.le_mul_of_pos_right _ hr)
  have h₁ : z+1 = m*r := Nat.sub_add_cancel (by omega)
  obtain ⟨p,hp,he⟩ := hb z (by omega)
  rw [h₁] at hp
  have hle : (p : ℤ) ≤ (m*r : ℕ)^n * (A : ℤ) := by
    rw [he,show (A : ℤ) = ∑ i ∈ s, ((a i).natAbs : ℤ) from Nat.cast_sum _ _,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h' : z.choose i ≤ (m*r)^n :=
      (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hdn)))
    exact (mul_le_mul_of_nonneg_left (Int.le_natAbs (a := a i)) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h') (Nat.cast_nonneg _))
  rw [hp,ENat.toNat_natCast]
  have H : (p : ℝ) ≤ ((m : ℝ)*r)^n * A := by exact_mod_cast hle
  exact (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg n.factorial)).trans_eq (by ring)

variable {Y W : Variety k}

def jetLength (R : Type u) [CommRing R] [IsLocalRing R] (l : ℕ) :=
  (Module.length R (R ⧸ maximalIdeal R ^ l)).toNat

theorem jetLength_bijective {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (hf : Function.Bijective f) (l : ℕ) :
    jetLength S l = jetLength R l := by
  unfold jetLength
  rw [Module.length_quotient,Module.length_quotient]
  have he := Order.coheight_orderIso (Ideal.relIsoOfBijective f hf).symm (maximalIdeal R ^ l)
  change Order.coheight (Ideal.map f (maximalIdeal R ^ l)) = _ at he
  rw [Ideal.map_pow,map_maximalIdeal_of_surjective f hf.2] at he
  exact congrArg ENat.toNat he

def JetBound (X : Variety k) (x : X.S) (n r : ℕ) (v : ℝ) :=
  ∀ᶠ m : ℕ in atTop, (jetLength (X.S.presheaf.stalk x) (m*r) : ℝ) *
    (n.factorial : ℝ) ≤ v * (m : ℝ)^n

theorem existsBound (hd : topologicalKrullDim X.S = n) (x : X.S) {r : ℕ} (hr : 0 < r) :
    ∃ v, JetBound X x n r v := by
  refine jetBound _ ?_ r hr
  rw [ringKrullDim_stalk_eq_coheight,← hd,topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
  exact Order.coheight_le_krullDim _

theorem transportBound (a : Modification Y X) (x : Y.S)
    (ha : IsIso (a.f.stalkMap x)) {r : ℕ} {v : ℝ}
    (h : JetBound X (a.f x) n r v) : JetBound Y x n r v := by
  filter_upwards [h] with m hm
  rw [jetLength_bijective (a.f.stalkMap x).hom (ConcreteCategory.bijective_of_isIso _) _]
  exact hm

abbrev postCurve (a : Modification Y X) (C : Curve Y)
    (hn : ∃ x y, (C.f ≫ a.f) x ≠ (C.f ≫ a.f) y) : Curve X where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := C.f ≫ a.f
  overK := by rw [Category.assoc,a.projective.2,C.overK]
  nonconstant := hn

theorem branchThrough (a : Modification Y X) (x : Y.S)
    (ha : IsIso (a.f.stalkMap x)) (hu : ∀ y, a.f y = a.f x → y = x)
    (C : Curve Y) (e : ℕ) (hn)
    (w : Prime C.T →₀ ℕ) (hw : BB.BranchOrder (postCurve a C hn) (a.f x) e w) :
    BB.BranchOrder C x e w := by
  intro P hP
  have hh := hw P hP
  have hp : C.f P.val = x := hu _ hh.1
  refine ⟨hp,?_⟩
  have hi : IsIso (a.f.stalkMap (C.f P.val)) := by rw [hp];exact ha
  have hsurj : Function.Surjective (a.f.stalkMap (C.f P.val)).hom :=
    (ConcreteCategory.bijective_of_isIso _).2
  rw [← map_maximalIdeal_of_surjective _ hsurj,← Ideal.map_pow,Ideal.map_map]
  have h' : Ideal.map ((C.f ≫ a.f).stalkMap P.val).hom (maximalIdeal _ ^ e) ≤
      maximalIdeal _ ^ w P := hh.2
  rw [Scheme.Hom.stalkMap_comp] at h'
  exact h'

end BCHM.NV.MovingJet
end

/-! A volume estimate and a jet bound cut out an exceptional closed
set for a nonnegative real combination of nef integral systems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter IsLocalRing Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

def System (D : Divisor X) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (A : Fin m → Divisor X),
    (∀ i, 0 < c i ∧ Cartier (A i) ∧ AbsNef (A i)) ∧ D = ∑ i, c i • A i

theorem System.scale {D : Divisor X} (h : System D) {t : ℝ} (ht : 0 < t) :
    System (t • D) := by
  obtain ⟨m,c,A,ha,rfl⟩ := h
  exact ⟨m,fun i => t*c i,A,fun i => ⟨mul_pos ht (ha i).1,(ha i).2⟩,
    by simp only [Finset.smul_sum,smul_smul]⟩

theorem rationalBelow [IsAlgClosed k] (hx : IsNormal X.S)
    {v : Divisor X → ℝ} (hv : IsVolume X n v) {D : Divisor X} (h : System D)
    {b : ℝ} (hb : b < v D) :
    ∃ (E : Divisor X) (l : ℕ), RCartier E ∧ 0 < l ∧ Cartier (l • E) ∧
      b < v E ∧ ∀ C : Curve X, degree C E ≤ degree C D := by
  obtain ⟨m,c,A,ha,rfl⟩ := h
  let F := fun z : Fin m → ℝ => ∑ i, z i • A i
  have hA (i) := (ha i).2.1
  have he : ∀ᶠ z in 𝓝 c, b < v (F z) :=
    (hv.2.2 _ A hA).continuousAt.eventually (lt_mem_nhds hb)
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp he
  choose q hq hq' using fun i => exists_rat_btwn (show c i - ε < c i by linarith)
  let z := fun i => (q i : ℝ)
  have hz : z ∈ Metric.ball c ε := by
    rw [Metric.mem_ball,dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq,abs_lt]
    unfold z
    constructor <;> linarith [hq i,hq' i]
  obtain ⟨N,l,hN,hl⟩ := rationalRealMultiple z (fun i => ⟨q i,rfl⟩)
  refine ⟨F z,N,⟨m,z,A,hA,rfl⟩,hN,?_,hh hz,fun C => ?_⟩
  · have e : N • F z = ∑ i, l i • A i := by
      unfold F
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hl,Int.cast_smul_eq_zsmul]
    rw [e]
    exact Comparison.cartierSum _ _ fun i => Comparison.cartierInt (hA i) _
  have h (i) := (ha i).2.2
  unfold F
  rw [degree_sum hx C _ _ (fun i => realSmul (h i).1 _),
    degree_sum hx C _ _ (fun i => realSmul (h i).1 _)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [degree_smul hx C (h i).1,degree_smul hx C (h i).1]
  exact mul_le_mul_of_nonneg_right (hq' i).le ((h i).2 C)

theorem jetWitness [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {v : Divisor X → ℝ} (hv : IsVolume X n v) {D : Divisor X}
    (hD : RCartier D) {l : ℕ} (hl : 0 < l) (hc : Cartier (l • D))
    (x : X.S) (hcl : IsClosed ({x} : Set X.S)) {r : ℕ} {b : ℝ}
    (hlength : JetBound X x n r b) (hb : b < v D) :
    ∃ (j : ℕ) (t : X.F), 0 < j ∧ Cartier (j • D) ∧ t ≠ 0 ∧ IsSection (j • D) ⊤ 1 t ∧
      ∃ f : X.F, LocalEquation (j • D) x f ∧ ∃ a : X.S.presheaf.stalk x,
        a ∈ maximalIdeal _ ^ (j*r) ∧ algebraMap _ X.S.functionField a = t*f := by
  have hs : (l : ℝ)^n * b < v (l • D) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,hv.2.1 _ hD _ (Nat.cast_nonneg _)]
    exact mul_lt_mul_of_pos_left hb (by positivity)
  have ht : Tendsto (fun m => m*l) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hl) tendsto_id
  obtain ⟨m,hL,hm,hm0⟩ := ((ht.eventually hlength).and
    (((hv.1 _ hc).eventually (lt_mem_nhds hs)).and (eventually_gt_atTop 0))).exists
  have hm' := (lt_div_iff₀ (show 0 < (m : ℝ)^n by positivity)).mp hm
  have hj : (jetLength (X.S.presheaf.stalk x) ((m*l)*r) : ℝ) <
      (hZero ((m*l) • D) : ℝ) := by
    rw [mul_smul]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (n.factorial : ℝ) by positivity)
    rw [Nat.cast_mul] at hL
    exact hL.trans_lt (lt_of_eq_of_lt (by ring) (hm'.trans_eq (mul_comm _ _)))
  obtain ⟨_,hG⟩ := restrictCartier_exists hx (𝟙 X.S) hc
  have hcar : Cartier ((m*l) • D) := by rw [mul_smul];exact (restrict_nat hG m).1
  obtain ⟨t,ht,hs,hf⟩ := section_jet hx hp x hcl hcar ((m*l)*r)
    (Nat.cast_lt.mp hj)
  exact ⟨m*l,t,Nat.mul_pos hm0 hl,hcar,ht,hs,hf⟩

theorem jetSlope [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {v : Divisor X → ℝ} (hv : IsVolume X n v) {D : Divisor X} (hD : System D)
    (x : X.S) (hcl : IsClosed ({x} : Set X.S)) {e r : ℕ} {b : ℝ}
    (hlength : JetBound X x n (e*r) b) (hb : b < v D) :
    ∃ U : X.S.Opens, genericPoint X.S ∈ U ∧ ∀ C : Curve X,
      C.f (genericPoint C.T.S) ∈ U → ∀ w, BB.BranchOrder C x e w →
        (r : ℝ)*(w.sum (fun _ i => i) : ℕ) ≤ degree C D := by
  obtain ⟨E,l,hE,hl,hc,hb,hdeg⟩ := rationalBelow hx hv hD hb
  obtain ⟨j,t,hj,hjE,ht,hs,f,hf,a,ha,hι⟩ := jetWitness hx hp hv hE hl hc x hcl hlength hb
  obtain ⟨U,hU,_,heq⟩ := BB.equationOfOrder (j • E) (genericPoint X.S) t⁻¹
    (inv_ne_zero ht) (fun P hP => by
      have he : P.val = genericPoint X.S := (hP.antisymm (genericPoint_specializes _)).eq
      have h := P.property
      rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at h
      exact (zero_ne_one h).elim)
  refine ⟨U,hU,fun C hg w hw => ?_⟩
  have hg' : GeneratesAt (j • E) 1 t (C.f (genericPoint C.T.S)) :=
    ⟨ht,U,hg,fun P hP => by simp [heq P hP,ord,Scheme.ord_inv]⟩
  rw [mul_left_comm j e] at ha
  have h := BB.restrictJet hx hjE ht hs x f hf e (j*r) a ha hι C hg' w hw
  rw [Nat.cast_mul,mul_assoc,← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C hE] at h
  exact ((mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hj : (0:ℝ) < j)).mp h).trans (hdeg C)

end BCHM.NV.MovingJet
end

/-! Normalized strict transform of an integral test variety through an
open on which the chosen graph is an isomorphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
variable {k : Type u} [Field k] {X Y Z W U : Variety k}

theorem stalkAndFibre {X Y : Scheme.{u}} (f : X ⟶ Y) (O : Y.Opens) [IsIso (f ∣_ O)]
    (x : X) (hx : f x ∈ O) :
    IsIso (f.stalkMap x) ∧ ∀ y, f y = f x → y = x := by
  let j := (f ⁻¹ᵁ O).ι
  let v : (f ⁻¹ᵁ O).toScheme := ⟨x,hx⟩
  have hq : IsOpenImmersion (j ≫ f) := by
    rw [show j ≫ f = (f ∣_ O) ≫ O.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hjq : IsIso ((j ≫ f).stalkMap v) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hjq
  refine ⟨@IsIso.of_isIso_comp_right _ _ _ _ _ (f.stalkMap (j v)) (j.stalkMap v)
    inferInstance hjq,fun y he => ?_⟩
  let u : f ⁻¹ᵁ O := ⟨y,show f y ∈ O from he.symm ▸ hx⟩
  apply congrArg Subtype.val (show u = v from ?_)
  apply (f ∣_ O).homeomorph.injective
  exact Subtype.ext ((morphismRestrict_base_coe f O u).trans
    (he.trans (morphismRestrict_base_coe f O v).symm))

theorem strictModel (hx : IsNormal X.S) (π : X.S ⟶ Z.S) (hπ : π ≫ Z.toSpec = X.toSpec)
    (a₀ : Modification Y Z) (V : Z.S.Opens) (hV : π (genericPoint X.S) ∈ V)
    [IsIso (a₀.f ∣_ V)] :
    ∃ (W : Variety k) (a : Modification W X) (g : W.S ⟶ Y.S),
      IsNormal W.S ∧ g ≫ Y.toSpec = W.toSpec ∧ g ≫ a₀.f = a.f ≫ π ∧
      ∀ x : W.S, π (a.f x) ∈ V → IsIso (a.f.stalkMap x) ∧ ∀ y, a.f y = a.f x → y = x := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  let ρ := a₀.f
  have : IsSeparated ρ := a₀.projective.1.isSeparated
  let O := π ⁻¹ᵁ V
  have ho : genericPoint X.S ∈ O := hV
  let f := π ∣_ V ≫ inv (ρ ∣_ V) ≫ (ρ ⁻¹ᵁ V).ι
  have he : f ≫ ρ = O.ι ≫ π := by
    unfold f
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι,
      IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  have hd : Dense (O : Set X.S) := O.isOpen.dense ⟨_,ho⟩
  have : NoetherianSpace O.toScheme := NoetherianSpace.set (O : Set X.S)
  let p := OpenGraphClosure.projection π ρ O f he
  let q := OpenGraphClosure.secondProjection π ρ O f he
  have := OpenGraphClosure.isIntegral_closure π ρ O f he hd
  have hi := OpenGraphClosure.isIso_projection_restrict π ρ O f he
  have hip : IsIso (p ∣_ O) := by unfold p morphismRestrict; infer_instance
  have hb : IsBirational p := by
    apply isBirational_of_isIso_morphismRestrict p O hip
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      obtain ⟨t,-⟩ := (p ∣_ O).homeomorph.surjective ⟨_,ho⟩
      exact (genericPoint_specializes t.val).mem_open (p ⁻¹ᵁ O).isOpen t.property
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      exact ho
  have hqp : q ≫ ρ = p ≫ π := by
    unfold q p OpenGraphClosure.secondProjection OpenGraphClosure.projection
    rw [Category.assoc, Category.assoc,pullback.condition]
  have hfst : IsProjectiveMorphism (pullback.fst π ρ) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry ρ π) (Iso.refl X.S) (by simp [ρ])
      (IsProjectiveMorphism.baseChange a₀.projective.1 π)
  have hp : IsProjectiveMorphism p := IsHProjective.comp_isClosedImmersion
    (OpenGraphClosure.closureι π ρ O f he) hfst
  have := isProper_of_isProjectiveMorphism p hp
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let T : Variety k := ⟨OpenGraphClosure.closure π ρ O f he,p ≫ X.toSpec,
    Resolution.quasiProjective_comp (X := X) p hp⟩
  obtain ⟨c,hc⟩ := Resolution.modification_of_birational (T := T) (X := X) p ⟨hp,rfl⟩ hb
  obtain ⟨W,ν,hw,hν⟩ := Resolution.normalization T
  let a := Resolution.compose c ν
  let g := ν.f ≫ q
  have hgp : g ≫ ρ = a.f ≫ π := by
    change (_ ≫ q) ≫ ρ = (ν.f ≫ c.f) ≫ π
    rw [Category.assoc ν.f q,hqp,hc,Category.assoc ν.f p]
  refine ⟨W,a,g,hw,?_,hgp,fun x h => ?_⟩
  · rw [← a₀.projective.2,← Category.assoc,hgp,Category.assoc,hπ,a.projective.2]
  have hp' : (p ⁻¹' {a.f x}).Finite := by
    apply Set.Subsingleton.finite
    intro y hy z hz
    have hz' : p z = a.f x := hz
    have hm : p z ∈ O := hz'.symm ▸ (show a.f x ∈ O from h)
    exact (stalkAndFibre p O z hm).2 y
      ((show p y = a.f x from hy).trans (show p z = a.f x from hz).symm)
  have ha' : (a.f ⁻¹' {a.f x}).Finite := by
    refine (ν.f.finite_preimage hp').subset fun y hy => ?_
    change p (ν.f y) = a.f x
    rw [← hc]
    exact hy
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := IsNormal.stalk_normal (a.f x)
  obtain ⟨L,hl,hi⟩ := exists_isIso_restrict_of_finite_fiber_of_normal a.f a.birational (a.f x) ha'
  exact stalkAndFibre a.f L x hl

end BCHM.NV.MovingJet
end

/-! Projective normalization of a vertical set, including control
of curves through its nonnormal points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open BB Session1
variable {k : Type u} [Field k] {X Y T U : Variety k}

open Scheme.IdealSheafData in
private theorem throughClosed (j : T.S ⟶ X.S) [IsClosedImmersion j]
    (C : Curve X) (hC : Set.range C.f ⊆ Set.range j) :
    ∃ h : C.T.S ⟶ T.S, h ≫ j = C.f := by
  have he : j.ker ≤ C.f.ker := by
    rw [← map_bot C.f,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact hC.trans j.range_subset_ker_support
  exact ⟨_,IsClosedImmersion.lift_fac j C.f he⟩

private theorem liftedCurve (j : T.S ⟶ X.S) [IsClosedImmersion j] (hj : ProjectiveOver j)
    (q : Y.S ⟶ T.S) [AlgebraicGeometry.IsFinite q]
    (O : T.S.Opens) [IsIso (q ∣_ O)] (C : Curve X) (hC : Set.range C.f ⊆ Set.range j)
    (hu : C.f (genericPoint C.T.S) ∉ j '' (O : Set T.S)ᶜ) :
    ∃ h : C.T.S ⟶ Y.S, h ≫ q ≫ j = C.f := by
  obtain ⟨g,hg⟩ := throughClosed j C hC
  let D : Curve T := ⟨C.T,C.normal,C.dim,C.proper,g,
    by rw [← hj.2,← Category.assoc,hg,C.overK],by
      obtain ⟨a,b,hab⟩ := C.nonconstant
      exact ⟨a,b,fun e => hab (by rw [← hg,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,e])⟩⟩
  have hmem : D.f (genericPoint D.T.S) ∈ O := by
    by_contra h
    exact hu ⟨_,h,(congrArg (fun f : C.T.S ⟶ X.S => f (genericPoint C.T.S)) hg)⟩
  obtain ⟨f,hf⟩ := NV.liftCurveOverOpen D q O hmem
  exact ⟨f,by rw [← Category.assoc,hf]; exact hg⟩

private theorem existsDimension (Y : Variety k) (h : 0 < topologicalKrullDim Y.S) :
    ∃ n : ℕ, topologicalKrullDim Y.S = ↑(n+1 : ℕ) := by
  have : LocallyOfFiniteType Y.toSpec := by
    obtain ⟨_,i,_,_,hi⟩ := Y.quasiProjective
    rw [← hi]; infer_instance
  have := Y.compact
  have he : topologicalKrullDim Y.S = (((topologicalKrullDim Y.S).unbotD 0).toNat : WithBot ℕ∞) :=
    eq_natCast_unbotD_toNat (fun h =>
      ((topologicalKrullDim_eq_bot_iff_isEmpty Y.S).mp h).false (genericPoint Y.S))
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType k Y.toSpec)
  generalize (((topologicalKrullDim Y.S).unbotD 0).toNat) = m at he
  cases m with
  | zero => simp [he] at h
  | succ m => exact ⟨m,he⟩

theorem finiteModel {ζ : X.S ⟶ U.S} (hp : ProjectiveOver ζ) (V : Set X.S)
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) (hc : V ⊆ ζ ⁻¹' {ζ x}) (hv : IsClosed V)
    (hi : IsIrreducible V) (hd : 0 < topologicalKrullDim V) :
    ∃ (Y : Variety k) (f : Y.S ⟶ X.S) (hfin : AlgebraicGeometry.IsFinite f)
      (hf : f ≫ X.toSpec = Y.toSpec) (n : ℕ), IsNormal Y.S ∧ IsHProjective Y.toSpec ∧
      topologicalKrullDim Y.S = ↑(n+1 : ℕ) ∧ Set.range f = V ∧
      ∀ U : Y.S.Opens, genericPoint Y.S ∈ U →
        ∃ Z : Set X.S, IsClosed Z ∧ Z ⊂ V ∧
          ∀ C : Curve X, Set.range C.f ⊆ V → ¬ Set.range C.f ⊆ Z →
            ∃ E : Curve Y, forwardCurve f hf E = C ∧ E.f (genericPoint E.T.S) ∈ U := by
  obtain ⟨η,hη⟩ := QuasiSober.sober hi hv
  obtain ⟨T,j,hj,hi',hV⟩ := NV.pointClosure η
  have hv' : Set.range j = V := hV.trans hη.def
  obtain ⟨Y,a,hy,hfin⟩ := Resolution.normalization T
  let f := a.f ≫ j
  have hf : f ≫ X.toSpec = Y.toSpec := by rw [show f = a.f ≫ j from rfl,Category.assoc,hj.2,a.projective.2]
  have hf' : Set.range f = V := by
    rw [show f = a.f ≫ j from rfl,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      Set.range_eq_univ.mpr (Resolution.surjective a),Set.image_univ,hv']
  have hdim : topologicalKrullDim Y.S = topologicalKrullDim V := by
    rw [a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap]
    exact (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hv')).isHomeomorph.topologicalKrullDim_eq
  obtain ⟨n,hn⟩ := existsDimension Y (hd.trans_eq hdim.symm)
  have hpY : IsHProjective Y.toSpec := by
    exact projectiveOverPoint (f ≫ ζ)
      ⟨IsProjectiveMorphism.comp (Resolution.finiteProjective f) hp.1,
        by rw [Category.assoc,hp.2,hf]⟩ (ζ x) (NR.closedImage ζ hp.2 x hx)
      (fun y => hc (hf'.le (Set.mem_range_self y)))
  refine ⟨Y,f,inferInstance,hf,n,hy,hpY,hn,hf',?_⟩
  intro U hU
  obtain ⟨O,hO,ho⟩ := NV.isoOpenOfBirational a.f a.birational
  let Z := j '' (O : Set T.S)ᶜ ∪ f '' (U : Set Y.S)ᶜ
  have hz : IsClosed Z := (j.isClosedMap _ O.isOpen.isClosed_compl).union
    (f.isClosedMap _ U.isOpen.isClosed_compl)
  refine ⟨Z,hz,⟨Set.union_subset ((Set.image_subset_range _ _).trans hv'.le)
    ((Set.image_subset_range _ _).trans hf'.le),?_⟩,?_⟩
  · intro hz'
    have hm : f (genericPoint Y.S) ∈ V := hf'.le (Set.mem_range_self _)
    rcases hz' hm with ⟨x,hx,hx'⟩ | ⟨y,hy,hy'⟩
    · have he : x = a.f (genericPoint Y.S) := j.isClosedEmbedding.injective hx'
      obtain ⟨v,hv⟩ := Resolution.surjective a (genericPoint T.S)
      have hη : a.f (genericPoint Y.S) = genericPoint T.S :=
        (((genericPoint_specializes v).map a.f.continuous).antisymm
          (hv.symm ▸ genericPoint_specializes _)).eq.trans hv
      rw [hη] at he
      obtain ⟨t,ht⟩ := hO
      exact hx (he.symm ▸ (genericPoint_specializes t).mem_open O.isOpen ht)
    · have he : genericPoint Y.S = y :=
        (f.isDiscrete_preimage_singleton (f (genericPoint Y.S))).eq_of_specializes
          (genericPoint_specializes _) rfl hy'
      exact hy (he ▸ hU)
  intro C hC hZ
  have hn : C.f (genericPoint C.T.S) ∉ Z := by
    intro h
    exact hZ (Set.range_subset_iff.mpr fun y =>
      ((genericPoint_specializes y).map C.f.continuous).mem_closed hz h)
  obtain ⟨g,hg⟩ := liftedCurve j hj a.f O C (hC.trans hv'.ge)
    (fun h => hn (Or.inl h))
  change g ≫ f = C.f at hg
  have hg' : g ≫ Y.toSpec = C.T.toSpec := by rw [← hf,← Category.assoc,hg,C.overK]
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  let E : Curve Y := ⟨C.T,C.normal,C.dim,C.proper,g,hg',x,y,fun e => hxy
    (by rw [← hg]; simp only [Scheme.Hom.comp_apply,e])⟩
  refine ⟨E,?_,?_⟩
  · cases C
    simpa only [forwardCurve,E,Curve.mk.injEq,heq_eq_eq,true_and] using hg
  by_contra h
  exact hn (Or.inr ⟨_,h,congrArg (fun l : C.T.S ⟶ X.S => l (genericPoint C.T.S)) hg⟩)

private def point (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private theorem ampleCartier {H : Divisor X} (hv : VeryAmple H) :
    AmpleCartier (U := point k) (X := X) X.toSpec H := by
  have : Subsingleton (point k).S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let π : X.S ⟶ (point k).S := X.toSpec
  obtain ⟨hc,n,s,hs,hX,hiopen⟩ := hv
  refine ⟨hc,?_⟩
  intro V x hx
  obtain ⟨i,hi⟩ := hX x
  obtain ⟨A,_,ha,hgen,_⟩ := hiopen i
  have hv (y : X.S) : π y ∈ V.val := by rwa [Subsingleton.elim (π y) (π x)]
  refine ⟨1,s i,A,one_pos,?_,(hgen x).mpr hi,ha,fun y => ?_⟩
  · exact ((hs i).2 : IsSection H ⊤ 1 _).imp_right fun h P _ => h P trivial
  · exact (hgen y).trans ⟨fun h => ⟨hv y,h⟩,fun h => h.2⟩


theorem amplePull (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hp : IsHProjective Y.toSpec) (f : Y.S ⟶ X.S) [AlgebraicGeometry.IsFinite f]
    (hk : f ≫ X.toSpec = Y.toSpec) {A : Divisor X} (ha : VeryAmple A) :
    ∃ (H : Divisor Y) (l : ℕ), 0 < l ∧ RestrictsCartier f A H ∧
      VeryAmple (l • H) ∧ AbsAmple H := by
  obtain ⟨H,hH⟩ := restrictCartier_exists hx f ha.1
  have hf := BB.affineAmple hx hy (ampleCartier ha) hH
  have hi : IsIso (point k).toSpec := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  obtain ⟨l,hl,hL⟩ := BB.veryAmplePower hy hp (BB.affinePower hi hf)
  refine ⟨H,l,hl,hH,hL,point k,Y.toSpec,hi,⟨hp,Category.comp_id _⟩,?_⟩
  rw [← hk]
  exact ampleOfCartier hf

end BCHM.NV.MovingJet
end

/-! Combine the jet inequalities at all branches of a fixed normalization.
Only the jet lengths on that normalization enter the volume threshold. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open BB Session1
variable {k : Type u} [Field k] {X Y W : Variety k}
variable (f : Y.S ⟶ X.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ X.toSpec = Y.toSpec)

theorem closedAbove (x : X.S) (hc : IsClosed ({x} : Set X.S)) (y : Y.S) (hy : f y = x) :
    IsClosed ({y} : Set Y.S) := by
  apply isClosed_of_closure_subset
  intro z hz
  have h : y ⤳ z := specializes_iff_mem_closure.mpr hz
  have hz' := (h.map f.continuous).mem_closed hc (show f y ∈ ({x} : Set X.S) from hy)
  exact ((f.isDiscrete_preimage_singleton x).eq_of_specializes h hy hz').symm

theorem lowerOpen (a : Modification W Y) (U : W.S.Opens) (hu : genericPoint W.S ∈ U) :
    ∃ V : Y.S.Opens, genericPoint Y.S ∈ V ∧
      ∀ w, a.f w ∈ V → w ∈ U := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨O,⟨p,hp⟩,ho⟩ := isoOpenOfBirational a.f a.birational
  obtain ⟨q,hq⟩ := Resolution.surjective a p
  have hg : a.f (genericPoint W.S) ∈ O := (genericPoint_specializes q).mem_open
    (a.f ⁻¹ᵁ O).isOpen (show a.f q ∈ O from hq.symm ▸ hp)
  let Z := a.f '' (U : Set W.S)ᶜ
  have hz : IsClosed Z := a.f.isClosedMap _ U.isOpen.isClosed_compl
  let V : Y.S.Opens := O ⊓ ⟨_,hz.isOpen_compl⟩
  have hv : a.f (genericPoint W.S) ∈ V := by
    refine ⟨hg,?_⟩
    rintro ⟨w,hw,h⟩
    exact hw (((stalkAndFibre a.f O _ hg).2 w h).symm ▸ hu)
  refine ⟨V,(genericPoint_specializes _).mem_open V.isOpen hv,fun w hw => ?_⟩
  exact Classical.byContradiction fun hn => hw.2 ⟨w,hn,rfl⟩

def UnchangedAbove (x : X.S) (a : Modification W Y) : Prop :=
  ∀ w, f (a.f w) = x → IsIso (a.f.stalkMap w) ∧ ∀ w', a.f w' = a.f w → w' = w

theorem branchThreshold [IsAlgClosed k]
    {n : ℕ} (hd : topologicalKrullDim Y.S = n)
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (hm : x ∈ Set.range f) (R : ℝ) :
    ∃ b : ℝ, ∀ (W : Variety k) (a : Modification W Y),
      UnchangedAbove f x a → IsNormal W.S → IsHProjective W.toSpec →
      ∀ v, IsVolume W n v → ∀ D, System D → b < v D →
      ∃ U : Y.S.Opens, genericPoint Y.S ∈ U ∧ ∀ C : Curve Y,
        C.f (genericPoint C.T.S) ∈ U → ∃ g : C.T.S ⟶ W.S, g ≫ a.f = C.f ∧
          ∀ m, pointOrder (forwardCurve f hf C) x m → 0 < m → R*m < mapDeg C g D := by
  let S := (f.finite_preimage_singleton x).toFinset
  have hs (y : Y.S) : y ∈ S ↔ f y = x := Set.Finite.mem_toFinset _
  have hne : S.Nonempty := by obtain ⟨y,hy⟩ := hm; exact ⟨y,(hs y).mpr hy⟩
  obtain ⟨r,hr⟩ := exists_nat_gt (max ((S.card:ℝ)*R) 0)
  have hr' : 0 < r := Nat.cast_pos.mp ((le_max_right _ _).trans_lt hr)
  choose e he hbranch using branchExponent f
  choose B hB using fun y => existsBound hd y (Nat.mul_pos (he y) hr')
  obtain ⟨b,hb⟩ := (S.finite_toSet.image B).bddAbove
  refine ⟨b,fun W a ha hw hp v hv D hD hbd => ?_⟩
  let wsum (C : Curve Y) (w : Prime C.T →₀ ℕ) (y : Y.S) :=
    (w.filter fun P => C.f P.val = y).sum (fun _ i => i)
  have main (T : Finset Y.S) (ht : T ⊆ S) :
      ∃ U : W.S.Opens, genericPoint W.S ∈ U ∧ ∀ C : Curve W,
        C.f (genericPoint C.T.S) ∈ U → ∀ hn, ∀ w : Prime C.T →₀ ℕ,
        (∀ P : Prime C.T, ∀ t ∈ IsLocalRing.maximalIdeal
            (X.S.presheaf.stalk (f ((postCurve a C hn).f P.val))),
          ((C.f ≫ a.f) ≫ f).stalkMap P.val t ∈ IsLocalRing.maximalIdeal (C.T.S.presheaf.stalk P.val) ^ w P) →
        (r:ℝ)*((∑ y ∈ T, wsum (postCurve a C hn) w y : ℕ) : ℝ) ≤ T.card*degree C D := by
    induction T using Finset.induction_on with
    | empty => exact ⟨⊤,trivial,fun _ _ _ _ _ => by simp⟩
    | @insert y T hyT ih =>
      obtain ⟨V,hV,hv'⟩ := ih (Finset.subset_insert _ _ |>.trans ht)
      have hy : y ∈ S := ht (Finset.mem_insert_self _ _)
      obtain ⟨z,rfl⟩ := Resolution.surjective a y
      have hzy := (hs _).mp hy
      obtain ⟨hiso,huniq⟩ := ha z hzy
      have hcl : IsClosed ({z} : Set W.S) := by
        have heq : ({z} : Set W.S) = a.f ⁻¹' {a.f z} :=
          Set.ext fun w => ⟨by rintro (rfl : w = z); exact rfl, fun h => huniq w h⟩
        rw [heq]
        exact (closedAbove f x hc _ hzy).preimage a.f.continuous
      obtain ⟨U,hU,hu⟩ := jetSlope hw hp hv hD z hcl (transportBound a z hiso (hB _))
        ((hb (Set.mem_image_of_mem _ hy)).trans_lt hbd)
      refine ⟨U ⊓ V,⟨hU,hV⟩,fun C hC hn w h => ?_⟩
      have h₁ := hv' C hC.2 hn w h
      have h₂ : (r:ℝ)*wsum (postCurve a C hn) w (a.f z) ≤ degree C D :=
        hu C hC.1 _ (branchThrough a z hiso huniq C _ hn _ (hbranch (a.f z) (postCurve a C hn) w h))
      rw [Finset.sum_insert hyT,Finset.card_insert_of_notMem hyT,Nat.cast_add,
        Nat.cast_add,Nat.cast_one,mul_add,add_mul,one_mul]
      conv_rhs => rw [add_comm]
      exact add_le_add h₂ h₁
  obtain ⟨O,hO,h⟩ := main S le_rfl
  obtain ⟨U,hU,hu⟩ := lowerOpen a O hO
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨V,⟨p,hp'⟩,hi⟩ := isoOpenOfBirational a.f a.birational
  refine ⟨U ⊓ V,⟨hU,(genericPoint_specializes _).mem_open V.isOpen hp'⟩,fun C hC => ?_⟩
  obtain ⟨g,hg⟩ := liftCurveOverOpen C a.f V hC.2
  have hn : ∃ u v, (g ≫ a.f) u ≠ (g ≫ a.f) v := hg.symm ▸ C.nonconstant
  let E : Curve W := ⟨C.T,C.normal,C.dim,C.proper,g,
    by rw [← a.projective.2,← Category.assoc,hg,C.overK],by
      obtain ⟨u,v,hne⟩ := hn
      exact ⟨u,v,fun eq => hne (congrArg a.f eq)⟩⟩
  have heq : postCurve a E hn = C := by
    cases C
    simpa only [postCurve,E,Curve.mk.injEq,heq_eq_eq,true_and] using hg
  have hE : E.f (genericPoint E.T.S) ∈ O := hu _ (by
    change (g ≫ a.f) (genericPoint C.T.S) ∈ U
    rw [hg]; exact hC.1)
  refine ⟨g,hg,fun m hm hm' => ?_⟩
  rw [← heq] at hm
  obtain ⟨w,rfl,hw⟩ := hm
  let C' := postCurve a E hn
  have h' := h E hE hn w (fun P t ht => by
    by_cases he : f (C'.f P.val) = x
    · exact ((hw P).2 he).1 t ht
    rw [(hw P).1 he]
    simp)
  unfold wsum at h'
  rw [sumBranches f x S hs C' w (fun P => (hw P).1)] at h'
  apply (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne) : (0:ℝ) < S.card)).mp
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right ((le_max_left _ _).trans_lt hr)
    (Nat.cast_pos.mpr hm')).trans_le h'

end BCHM.NV.MovingJet
end
