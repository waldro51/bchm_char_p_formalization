module

public import BCHM.Session1.BBSections
public import BCHM.Session1.BBValuation
public import BCHM.Session1.ChartClearing
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session1.Restriction
public import BCHM.Session2.FoundationsAtlas
public import BCHM.Session2.FoundationsCech
public import BCHM.Session2.FoundationsFormula
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Preorder.Finite
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechCohomologyIso
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedAlternatingComparison

universe u

/-!
# A projective parameter system over any field

As in Session 3's proof over an infinite field, we cut the remaining
components by one section at a time. At finitely many prescribed points we
can replace two sections by one section of a power, preserving generation
where either generates. The form X² + Y² − XY, applied to high powers,
works over arbitrary residue fields, including characteristic two.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Projection
open Session1

private def blend {R : Type*} [CommRing R] (m : ℕ) (a b : R) : R :=
  (a^m)^2 + (b^m)^2 - a^m * b^m

private theorem blend_nonzero {L : Type*} [Field L] {a b : L} {m : ℕ}
    (hm : 0 < m) (h : 0 < orderOf (a/b) → orderOf (a/b) ∣ m)
    (hg : a ≠ 0 ∨ b ≠ 0) : blend m a b ≠ 0 := by
  by_cases hb : b = 0
  · simp [blend,hb,hm.ne',hg.resolve_right (not_not.mpr hb)]
  intro he
  let t := (a / b)^m
  have eq : t^2 + 1 - t = 0 := by
    unfold t
    rw [div_pow]
    field_simp
    unfold blend at he
    linear_combination he
  have h6 : (a/b)^(m*6) = 1 := by
    rw [pow_mul]
    change t^6 = 1
    linear_combination (t^4+t^3-t-1)*eq
  have ho : 0 < orderOf (a/b) :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr h6) (by omega)
  have ht : t = 1 := orderOf_dvd_iff_pow_eq_one.mp (h ho)
  simp [ht] at eq

private theorem blend_exponent {ι : Type*} [Finite ι] {R : ι → Type u}
    [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)] (a b : ∀ i, R i) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, IsUnit (a i) ∨ IsUnit (b i) → IsUnit (blend m (a i) (b i)) := by
  let := Fintype.ofFinite ι
  let o := fun i => orderOf (IsLocalRing.residue (R i) (a i) / IsLocalRing.residue (R i) (b i))
  let n := fun i => if o i = 0 then 1 else o i
  have hn (i) : 0 < n i := by unfold n; split <;> omega
  have hm := Finset.prod_pos (s := Finset.univ) (fun i _ => hn i)
  refine ⟨_,hm,fun i hi => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  unfold blend
  simp only [map_sub,map_add,map_mul,map_pow]
  apply blend_nonzero hm
  · intro h
    change 0 < o i at h
    have hd := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    simpa only [show n i = o i by simp [n,h.ne']] using hd
  · simpa only [IsLocalRing.residue_ne_zero_iff_isUnit] using hi

variable {k : Type u} [Field k] {X : Variety k} {M : Divisor X}
attribute [local instance] Variety.scalars

theorem section_power {f : X.F} (h : IsSection M ⊤ 1 f) (m : ℕ) :
    IsSection (m • M) ⊤ 1 (f^m) := by
  induction m with
  | zero => right; simp [ord]
  | succ m ih =>
    rw [succ_nsmul,pow_succ]
    exact Rational.section_mul _ _ ih h

private theorem section_blend (hx : IsNormal X.S) {f g : X.F}
    (h : IsSection M ⊤ 1 f) (h' : IsSection M ⊤ 1 g) (m : ℕ) :
    IsSection ((m+m) • M) ⊤ 1 (blend m f g) := by
  unfold blend
  rw [add_smul,sq,sq]
  have hf := section_power h m
  have hg := section_power h' m
  let W := BB.sectionSpace hx (m • M + m • M)
  exact W.sub_mem (W.add_mem (Rational.section_mul _ _ hf hf)
    (Rational.section_mul _ _ hg hg)) (Rational.section_mul _ _ hf hg)

/-- The local frame computation from Session 1's BBDegree, also at zero. -/
theorem frame {D : Divisor X} (hx : IsNormal X.S) {U : X.S.Opens} {x : X.S} (hxU : x ∈ U)
    {s a : X.F} (hs' : IsSection D U 1 s) (ha : LocalEquation D x a) :
    ∃ v : X.S.presheaf.stalk x, algebraMap _ X.S.functionField v = s*a ∧
      (IsUnit v ↔ GeneratesAt D 1 s x) := by
  by_cases hs : s = 0
  · subst s
    exact ⟨0,by simp,iff_of_false not_isUnit_zero (fun h => h.1 rfl)⟩
  obtain ⟨V, hv, ha, he⟩ := ha
  let W := U ⊓ V
  have hW : x ∈ W := ⟨hxU,hv⟩
  have : Nonempty W := ⟨⟨x,hW⟩⟩
  have eqn (P : Prime X) (hP : P.val ∈ W) :
      (ord P s : ℝ) + (↑(1:ℕ) : ℝ)*D P = (ord P (s*a) : ℝ) := by
    rw [Nat.cast_one, one_mul, he P hP.2, ord, ord, ord, Scheme.ord_mul hs ha, Int.cast_add]
  obtain ⟨z, hz, _⟩ := regularInCodimensionOne hx W (s*a) (fun P hP => by
    have hh := (unroundedSectionTest D U _ _ hs).mp hs' P hP.1
    rw [eqn P hP] at hh
    exact_mod_cast hh)
  have hh := (X.S.algebraMap_germ_eq_germToFunctionField hW z).trans hz
  refine ⟨_, hh, ?_, ?_⟩
  · intro hu
    refine ⟨hs, X.S.basicOpen z, (X.S.mem_basicOpen z x hW).mpr hu, fun P hP => ?_⟩
    have hw := X.S.basicOpen_le z hP
    rw [eqn P hw, ← hz, ord]
    exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen (⟨P.val,hw⟩ : W) hP
  · rintro ⟨_, B, hb, hg⟩
    obtain ⟨v, hu, h'⟩ := germ_unit_of_order_zero hx (V := W ⊓ B) ⟨hW,hb⟩ _
      (mul_ne_zero hs ha) (fun P hP => by
        have h := hg P hP.2
        rw [eqn P hP.1] at h
        exact_mod_cast h)
    rwa [FaithfulSMul.algebraMap_injective _ _ (hh.trans h'.symm)]

theorem frame_power {x : X.S} {a : X.F} (ha : LocalEquation M x a) (m : ℕ) :
    LocalEquation (m • M) x (a^m) := by
  obtain ⟨V,hV,ha,he⟩ := ha
  refine ⟨V,hV,pow_ne_zero _ ha,fun P hP => ?_⟩
  simp [he P hP,ord,nsmul_eq_mul]

theorem avoidance (hx : IsNormal X.S) (hM : BB.AffineSystem M)
    {ι : Type*} [Finite ι] (x : ι → X.S) :
    ∃ r : ℕ, 0 < r ∧ ∃ f : X.F, IsSection (r • M) ⊤ 1 f ∧
      ∀ i, GeneratesAt (r • M) 1 f (x i) := by
  let := Fintype.ofFinite ι
  suffices h : ∀ S : Finset ι, ∃ r : ℕ, 0 < r ∧ ∃ f : X.F, IsSection (r • M) ⊤ 1 f ∧
      ∀ i ∈ S, GeneratesAt (r • M) 1 f (x i) by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,0,Or.inl rfl,by simp⟩
  | insert i s _ ih =>
    obtain ⟨r,hr,f,hf,hg⟩ := ih
    have hs := hM.power hr
    obtain ⟨g,U,hi,hu⟩ := hs.2 (x i)
    have heq (j : ι) : ∃ t, LocalEquation (r • M) (x j) t := by
      obtain ⟨V,t,hv,ht,h⟩ := hs.1 (x j)
      exact ⟨t,V,hv,ht,h⟩
    choose t ht using heq
    choose a ha h₁ using fun j => frame hx (Opens.mem_top _) hf (ht j)
    choose b hb h₂ using fun j => frame hx (Opens.mem_top _) hu.2.1 (ht j)
    obtain ⟨m,hm,h⟩ := blend_exponent a b
    let n := m + m
    have hf' := section_blend hx hf hu.2.1 m
    refine ⟨n*r,Nat.mul_pos (by unfold n; omega) hr,blend m f g,?_⟩
    rw [mul_smul]
    refine ⟨hf',fun j hj => ?_⟩
    obtain ⟨v,hv,he⟩ := frame hx (Opens.mem_top _) hf' (frame_power (ht j) n)
    have e : v = blend m (a j) (b j) := by
      apply FaithfulSMul.algebraMap_injective (X.S.presheaf.stalk (x j)) X.S.functionField
      simp only [hv,blend,map_sub,map_add,map_pow,map_mul,ha,hb,n,pow_add,mul_pow]
      ring
    rw [← he,e]
    apply h
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inr ((h₂ _).mpr ((hu.2.2.2 _).mp hi))
    · exact Or.inl ((h₁ _).mpr (hg j hj))

/-- Exactly d+1 nonempty affine generating loci suffice over any field.
The construction follows the coheight step of Session 3's GStepsProjection,
raising all earlier sections to a common power at each cut. -/
theorem parameters (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (s : ℕ) (hd : topologicalKrullDim X.S = s) (hM : BB.AffineSystem M) :
    ∃ H : Divisor X, Cartier H ∧ ∃ (V : Rational.Atlas X (s+1)) (a : Fin (s+1) → X.F),
      ∀ i, BB.Chart H (a i) (V.U i) := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have step (n : ℕ) : ∃ (H : Divisor X) (f : Fin n → X.F) (U : Fin n → X.S.Opens),
      BB.AffineSystem H ∧ (∀ i, BB.Chart H (f i) (U i) ∧ Nonempty (U i)) ∧
      ∀ x : X.S, (∀ i, x ∉ U i) → n ≤ Order.coheight x := by
    induction n with
    | zero => exact ⟨M,Fin.elim0,Fin.elim0,hM,fun i => i.elim0,fun _ _ => by simp⟩
    | succ n ih =>
      obtain ⟨H,f,U,hH,hf,hl⟩ := ih
      let V := ⨆ i, U i
      obtain ⟨S,hs,hcl,hir,hcov⟩ :=
        NoetherianSpace.exists_finite_set_isClosed_irreducible V.isOpen.isClosed_compl
      have : Finite S := hs.to_subtype
      let a : Option S → X.S
        | none => genericPoint X.S
        | some t => (hir t t.property).genericPoint
      obtain ⟨r,hr,u,hu,hg⟩ := avoidance hn hH a
      let W := genOpen (r • H) u
      have hw : Nonempty W := ⟨⟨a none,hg none⟩⟩
      have hc : BB.Chart (r • H) u W :=
        ⟨(hg none).1,hu,affine_of_system hn hp (hH.power hr) (hg none).1 hu
          (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
      refine ⟨r • H,Fin.cons u (fun i => f i ^ r),Fin.cons W U,hH.power hr,?_,fun x h => ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨hc,hw⟩
        | succ i => exact ⟨(hf i).1.power hr,(hf i).2⟩
      have hx' : x ∈ (V : Set X.S)ᶜ := by
        intro h'
        obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h'
        exact h i.succ hi
      rw [hcov] at hx'
      obtain ⟨t,ht,hxt⟩ := hx'
      let y := a (some ⟨t,ht⟩)
      have hgen : IsGenericPoint y t := (hir t ht).isGenericPoint_genericPoint (hcl t ht)
      have hy : y ∈ (V : Set X.S)ᶜ := by
        rw [hcov]
        exact Set.mem_sUnion.mpr ⟨t,ht,hgen.mem⟩
      have hy' := hl y (fun i h => hy (Opens.mem_iSup.mpr ⟨i,h⟩))
      have hne : x ≠ y := by
        intro he
        apply h 0
        rw [he]
        exact hg (some ⟨t,ht⟩)
      have hlt : x < y := lt_of_le_not_ge
        (Scheme.le_iff_specializes.mpr (hgen.specializes hxt)) fun hge =>
          hne (((Scheme.le_iff_specializes.mp hge).antisymm (hgen.specializes hxt)).eq)
      rw [Nat.cast_succ]
      exact (add_le_add_left hy' 1).trans (Order.coheight_add_one_le hlt)
  obtain ⟨H,f,U,hH,hf,h⟩ := step (s+1)
  refine ⟨H,hH.1,⟨U,fun i => (hf i).1.2.2.1,fun i => (hf i).2,?_⟩,f,fun i => (hf i).1⟩
  intro x
  by_contra! hn
  have hl := h x hn
  have hu : (Order.coheight x : WithBot ℕ∞) ≤ s := by
    rw [← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  have hu' : Order.coheight x ≤ s := by exact_mod_cast hu
  exact (Nat.not_succ_le_self s) (by exact_mod_cast hl.trans hu')

private def basePoint (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

theorem projective_parameters (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (s : ℕ) (hd : topologicalKrullDim X.S = s) :
    ∃ H : Divisor X, Cartier H ∧ ∃ (V : Rational.Atlas X (s+1)) (a : Fin (s+1) → X.F),
      ∀ i, BB.Chart H (a i) (V.U i) := by
  have hpi : ProjectiveOver (X := X) (U := basePoint k) X.toSpec := ⟨hp,Category.comp_id _⟩
  obtain ⟨A,ha,_⟩ := Session1.effectiveAmple hn hpi
  have hu : IsIso (basePoint k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨_,_,h⟩ := BB.affinePower hu ha
  exact parameters hn hp s hd h

end BCHM.Foundations.Projection
end

/-!
# Top cohomology on a cover by d+1 opens

The ordered Čech complex has a single top chamber and no higher term.
We record dual coordinates on the quotient by the images of its faces.
A functional may be extended to the function field as a vector space
over the ground field. Only its values on the chamber are intrinsic.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.HProjective Stacks.Cohomology.CechSheaf
open scoped Classical

namespace BCHM.Foundations.Rational.Ordered

variable {k : Type u} [Field k] {X : Variety k} {r s : ℕ}
attribute [local instance] Variety.scalars

private theorem dual_coordinates {M : Type u} [AddCommGroup M] [Module k M]
    (S : ShortComplex (ModuleCat.{u} k)) (hg : ∀ x, S.g.hom x = 0)
    (e : S.X₂ →ₗ[k] M) (he : Function.Injective e)
    (Z : M → Prop) (B : (M →ₗ[k] k) → Prop)
    (hz : ∀ z, Z z ↔ ∃ x, e x = z)
    (hb : ∀ l, B l ↔ ∀ y, l (e (S.f.hom y)) = 0)
    (T : ModuleCat.{u} k) [Module.Finite k T] (iso : S.homology ≅ T) :
    ∃ w : Fin (Module.finrank k T) → M, (∀ i, Z (w i)) ∧
      (∀ l, B l → (∀ i, l (w i) = 0) → ∀ z, Z z → l z = 0) ∧
      ∀ v : Fin (Module.finrank k T) → k, ∃ l, B l ∧ ∀ i, l (w i) = v i := by
  let L := S.moduleCatToCycles.range
  let Q := S.g.hom.ker ⧸ L
  let E : Q ≃ₗ[k] T := (S.moduleCatHomologyIso.symm ≪≫ iso).toLinearEquiv
  let p : S.g.hom.ker →ₗ[k] T := E.toLinearMap.comp L.mkQ
  have surj : Function.Surjective p := E.surjective.comp L.mkQ_surjective
  have zero (x : S.g.hom.ker) : p x = 0 ↔ ∃ y, S.f.hom y = x.val := by
    have hh : p x = 0 ↔ L.mkQ x = 0 := by
      change E (L.mkQ x) = 0 ↔ _
      rw [← E.map_zero,E.injective.eq_iff]
    rw [hh,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y,hy⟩ => ⟨y,congrArg Subtype.val hy⟩,
      fun ⟨y,hy⟩ => ⟨y,Subtype.ext hy⟩⟩
  let b := Module.finBasis k T
  choose a ha using fun i => surj (b i)
  let A := e.comp S.g.hom.ker.subtype
  have im (z : M) : Z z ↔ ∃ x, A x = z := by
    rw [hz]
    exact ⟨fun ⟨y,hy⟩ => ⟨⟨y,hg _⟩,hy⟩,fun ⟨y,hy⟩ => ⟨y.val,hy⟩⟩
  refine ⟨fun i => A (a i),fun i => (im _).mpr ⟨_,rfl⟩,?_,?_⟩
  · intro l h hl z hZ
    obtain ⟨x,rfl⟩ := (im z).mp hZ
    let c := b.repr (p x)
    have hx : p (x - ∑ i, c i • a i) = 0 := by
      rw [map_sub,map_sum]
      simp only [map_smul,ha]
      exact sub_eq_zero.mpr (b.sum_repr (p x)).symm
    obtain ⟨y,hy⟩ := (zero _).mp hx
    have h' : l (A (x - ∑ i, c i • a i)) = 0 := by
      have hh := (hb l).mp h y
      rw [hy] at hh
      exact hh
    simpa only [map_sub,map_sum,map_smul,hl,smul_zero,Finset.sum_const_zero,sub_zero] using h'
  · intro v
    obtain ⟨q,hq⟩ := A.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (he.comp Subtype.val_injective))
    have hl (x) : q (A x) = x := DFunLike.congr_fun hq x
    refine ⟨(b.constr k v).comp (p.comp q),(hb _).mpr (fun y => ?_),fun i => ?_⟩
    · let x : S.g.hom.ker := ⟨S.f.hom y,hg _⟩
      change b.constr k v (p (q (A x))) = 0
      rw [hl,(zero _).mpr ⟨y,rfl⟩,map_zero]
    · change b.constr k v (p (q (A (a i)))) = v i
      rw [hl,ha,b.constr_basis]

variable (hx : IsNormal X.S) (D : Divisor X) (V : Atlas X r)

private def ground (X : Variety k) : k →+* Γ(X.S,⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom

private theorem scalar_restrict (U : X.S.Opens) [Nonempty U] (c : k) :
    X.S.germToFunctionField U
      (X.S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (ground X c)) =
        algebraMap k X.F c := by
  exact X.S.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) (genericPoint X.S)
    (generic (X := X) inferInstance) (ground X c)

private abbrev opens (i : ULift.{u} (Fin r)) := V.U i.down

private theorem covered : (⊤ : X.S.Opens) = ⨆ i, opens V i := by
  symm
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := V.cover x
  exact Opens.mem_iSup.mpr ⟨⟨i⟩,hi⟩

private theorem live {n : ℕ} (i : Fin (n+1) → Fin r) :
    Nonempty (⨅ j, V.U (i j) : X.S.Opens) := by
  refine ⟨⟨genericPoint X.S,?_⟩⟩
  rw [← SetLike.mem_coe,Opens.coe_iInf,Set.mem_iInter]
  exact fun j => generic (V.live (i j))

private abbrev complex := orderedModuleComplex ⊤ (opens V) (covered V) (sheaf hx D)

private abbrev term (n : ℕ) :=
  (ModuleCat.restrictScalars (ground X)).obj ((complex hx D V).X n)

private abbrev triangle (n : ℕ) :=
  ((complex hx D V).sc' n (n+1) (n+2)).map (ModuleCat.restrictScalars (ground X))

private def comparison (hp : IsHProjective X.toSpec)
    (hqc : (sheaf hx D).IsQuasicoherent) (n : ℕ) :
    (triangle hx D V n).homology ≅ cohomologyOverField k X.toSpec (sheaf hx D) (n+1) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have : IsSeparated (terminal.from X.S) := by
    rw [← terminal.comp_from X.toSpec]
    infer_instance
  have ha (p : ℕ) (s : Fin (p+1) → ULift.{u} (Fin r)) :
      IsAffineOpen (⨅ j, opens V (s j)) :=
    IsAffineOpen.iInf (fun j => V.aff (s j).down)
  refine Iso.trans ?_ (eqToIso (cohomologyOverField_eq_restrictScalars_appTop k X.toSpec
    (sheaf hx D) (n+1)).symm)
  let F := ModuleCat.restrictScalars.{u} (ground X)
  have : F.PreservesHomology :=
    Stacks.Cohomology.CechAcyclic.preservesHomology_restrictScalars _
  let e := Stacks.Cohomology.CechIso.cechHomologyIsoRightDerived
    X.S ⊤ (opens V) (covered V) ha (sheaf hx D) (n+1)
  let e' := orderedCechHomologyModuleIso ⊤ (opens V) (covered V) (sheaf hx D) (n+1)
  let e'' := (complex hx D V).homologyIsoSc' n (n+1) (n+2) (by simp) (by simp)
  exact ((complex hx D V).sc' n (n+1) (n+2)).mapHomologyIso F ≪≫
    F.mapIso (e ≪≫ e'.symm ≪≫ e'').symm

private abbrev Idx (r n : ℕ) := CechCochains.OrdIndex (I := ULift.{u} (Fin r)) n

private def chamber (n : ℕ) : Idx.{u} (n+1) n := ⟨ULift.up,fun _ _ h => h⟩

private theorem unique_chamber (i : Idx.{u} (s+1) s) : i = chamber s := by
  have hm : StrictMono (ULift.down ∘ i.val) := fun _ _ h => i.property h
  exact Subtype.ext (funext fun j => congrArg ULift.up (congrFun hm.eq_id j))

private def face (i : Fin (s+2)) : Idx.{u} (s+2) s :=
  ⟨ULift.up ∘ i.succAbove,CechCochains.strictMono_omit (chamber (s+1)).property i⟩

private theorem face_injective : Function.Injective (@face.{u} s) := by
  intro i j h
  exact Fin.succAbove_left_injective (funext fun t =>
    congrArg ULift.down (congrFun (congrArg Subtype.val h) t))

variable (W : Atlas X (s+2))

private abbrev component {n : ℕ} (z : term hx D W n) (i : Idx.{u} (s+2) n) :
    space hx D (⨅ j, opens W (i.val j)) :=
  (show ∀ i : Idx.{u} (s+2) n, space hx D (⨅ j, opens W (i.val j)) from z) i

private theorem top_live : Nonempty (⨅ j, W.U j : X.S.Opens) :=
  live W (n := s+1) id

private def read : term hx D W (s+1) →ₗ[k] X.F where
  toFun z := (component hx D W z (chamber (s+1))).val ⟨top_live W⟩
  map_add' _ _ := rfl
  map_smul' c z := by
    have := top_live W
    exact (congrArg (fun a : X.F => a * (component hx D W z (chamber (s+1))).val ⟨this⟩)
      (scalar_restrict (⨅ j, W.U j) c)).trans (Algebra.smul_def _ _).symm

private theorem injective : Function.Injective (read hx D W) := by
  intro y z h
  funext i
  rw [unique_chamber i]
  exact Subtype.ext (funext fun _ => h)

private theorem image (z : X.F) :
    IsSection D (⨅ j, W.U j) 1 z ↔ ∃ y, read hx D W y = z := by
  constructor
  · intro h
    let y (i : Idx.{u} (s+2) (s+1)) : space hx D (⨅ j, opens W (i.val j)) :=
      ⟨fun _ => z,fun _ => by
        change IsSection D (⨅ j, opens W (i.val j)) 1 z
        rw [unique_chamber i]; exact h⟩
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact (component hx D W y (chamber (s+1))).property _

private theorem zero_next (z : term hx D W (s+2)) : z = 0 := by
  funext i
  have h := Fintype.card_le_of_injective _ i.property.injective
  simp only [Fintype.card_fin,Fintype.card_ulift] at h
  omega

private def val {U : X.S.Opens} (hu : Nonempty U) : space hx D U →+ X.F where
  toFun z := z.val ⟨hu⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def value (z : term hx D W s) (i : Fin (s+2)) : X.F :=
  (component hx D W z (face i)).val ⟨live W i.succAbove⟩

private theorem read_diff (z : term hx D W s) :
    read hx D W ((triangle hx D W s).f.hom z) =
      ∑ j : Fin (s+2), ((-1:ℤ)^j.val) • value hx D W z j := by
  change read hx D W (((ModuleCat.restrictScalars (ground X)).map
    ((complex hx D W).d s (s+1))).hom z) = _
  unfold complex
  rw [orderedModuleComplex_d]
  let U := ⨅ j, W.U j
  let h (j : Fin (s+2)) : U ≤ ⨅ l, W.U (j.succAbove l) :=
    le_iInf fun l => iInf_le (fun j => W.U j) (j.succAbove l)
  change val hx D (top_live W)
    (∑ j : Fin (s+2), (-1:ℤ)^j.val • restrict hx D (h j) (component hx D W z (face j))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  rfl

def Vanish (l : X.F →ₗ[k] k) : Prop :=
  ∀ i : Fin (s+2), ∀ f, IsSection D (⨅ j, W.U (i.succAbove j)) 1 f → l f = 0

private theorem vanishing (l : X.F →ₗ[k] k) :
    Vanish D W l ↔ ∀ y, l (read hx D W ((triangle hx D W s).f.hom y)) = 0 := by
  constructor
  · intro h y
    rw [read_diff,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_zsmul,h j (value hx D W y j) ((component hx D W y (face j)).property _),smul_zero]
  · intro h i f hf
    let w (j : Idx.{u} (s+2) s) := if j = face i then f else 0
    let y (j : Idx.{u} (s+2) s) : space hx D (⨅ t, opens W (j.val t)) :=
      ⟨fun _ => w j,fun _ => by
        unfold w
        split
        · subst j; exact hf
        · exact Or.inl rfl⟩
    have h' := h y
    rw [read_diff hx D W y,Finset.sum_eq_single i] at h'
    · change l (((-1:ℤ)^i.val) • w (face i)) = 0 at h'
      rw [map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at h'
      simpa only [w,ite_true] using (mul_eq_zero.mp h').resolve_left (by simp)
    · intro j _ hji
      change ((-1:ℤ)^j.val) • w (face j) = 0
      rw [show w (face j) = 0 from ite_eq_right (face_injective.ne hji),smul_zero]
    · simp

/-- Coordinates for the dual of the last quotient in the ordered Čech complex. -/
theorem dual (hp : IsHProjective X.toSpec) (hc : Cartier D) :
    ∃ w : Fin (dimension hx D (s+1)) → X.F, (∀ i, IsSection D (⨅ j, W.U j) 1 (w i)) ∧
      (∀ l, Vanish D W l → (∀ i, l (w i) = 0) →
        ∀ f, IsSection D (⨅ j, W.U j) 1 f → l f = 0) ∧
      ∀ v : Fin (dimension hx D (s+1)) → k, ∃ l, Vanish D W l ∧ ∀ i, l (w i) = v i := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := invertible hx D hc
  have := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X.S (sheaf hx D)
  have hqc := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (sheaf hx D)).1
  have := finiteDimensional_cohomologyOverField_of_isProper k X.toSpec (sheaf hx D) (s+1)
  exact dual_coordinates (triangle hx D W s) (fun _ => zero_next hx D W _)
    (read hx D W) (injective hx D W) _ (Vanish D W) (image hx D W) (vanishing hx D W)
    _ (comparison hx D W hp hqc s)

end BCHM.Foundations.Rational.Ordered
end

/-!
# Affine coordinate rings of a projective parameter system

On each affine chart the ratios of the other parameters generate a
polynomial algebra. The chart ring is finite over it. This is the affine
form of the finite projection used to construct a dualizing divisor.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical

namespace BCHM.Foundations.Projection
open Session1
variable {k : Type u} [Field k] {X : Variety k} {M : Divisor X} {d : ℕ}
attribute [local instance] Variety.scalars

/-- The d dehomogenized coordinates on chart i. -/
def coordinate {F : Type u} [Field F] (a : Fin (d+1) → F) (i : Fin (d+1)) (j : Fin d) : F :=
  a (i.succAbove j) / a i

def polynomial (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F]
    (a : Fin (d+1) → F) (i : Fin (d+1)) : Subalgebra k F :=
  Algebra.adjoin k (Set.range (coordinate a i))

theorem ratio_mem_polynomial {F : Type u} [Field F] [Algebra k F]
    (a : Fin (d+1) → F) (i j : Fin (d+1)) (hi : a i ≠ 0) :
    a j / a i ∈ polynomial k a i := by
  by_cases h : j = i
  · rw [h,div_self hi]; exact one_mem _
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  exact Algebra.subset_adjoin (Set.mem_range_self l)

variable (V : Rational.Atlas X (d+1)) {a : Fin (d+1) → X.F}
  (h : ∀ i, BB.Chart M (a i) (V.U i))

include h in
theorem clear_chart (i : Fin (d+1)) (D : Divisor X) {f : X.F}
    (hf : IsSection D (V.U i) 1 f) :
    ∃ m : ℕ, IsSection (D + m • M) ⊤ 1 (f * a i^m) := by
  by_cases h0 : f = 0
  · exact ⟨0,Or.inl (by simp [h0])⟩
  obtain ⟨ha,hs,_,he⟩ := h i
  obtain ⟨m,hm⟩ := Session1.clear_poles (V := V.U i) (W := ⊤) D M f (a i) h0 ha
    (fun P hP => by simpa using (unroundedSectionTest D _ 1 _ h0).mp hf P hP)
    (fun P hP => by
      obtain ⟨_,_,hy,hh⟩ := (he _).mp hP
      simpa using hh P hy)
    (fun P hP hP' => by
      simpa using Session1.generator_boundary ha hs P hP (mt (he _).mpr hP'))
  refine ⟨m,(unroundedSectionTest _ _ _ _ (mul_ne_zero h0 (pow_ne_zero _ ha))).mpr ?_⟩
  exact fun P hP => by simpa using hm P hP

include h in
theorem chart_integral (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (i : Fin (d+1)) {f : X.F} (hf : IsSection 0 (V.U i) 1 f) :
    _root_.IsIntegral (polynomial k a i) f := by
  by_cases h0 : f = 0
  · rw [h0]; exact isIntegral_zero
  obtain ⟨m,hm⟩ := clear_chart V h i _ hf
  rw [zero_add] at hm
  let B := polynomial k a i
  have hr := iInf_valuationSubring_superset (s := (B.toSubring : Set X.F))
  rw [Subring.closure_eq] at hr
  change f ∈ (integralClosure B.toSubring X.F).toSubring
  rw [← hr,Subring.mem_iInf]
  rintro ⟨W,hW⟩
  change f ∈ W
  obtain ⟨x,hx'⟩ := BB.valuationCenter hp W (fun c => hW (B.algebraMap_mem c))
  obtain ⟨j,hj⟩ := V.cover x
  have hi := (h i).1
  have hj' := (h j).1
  have he (P : Prime X) (hP : P.val ∈ V.U j) :
      (ord P (a j^m) : ℝ) + (↑(1:ℕ) : ℝ) * (m • M) P = 0 := by
    obtain ⟨_,_,hy,hh⟩ := ((h j).2.2.2 _).mp hP
    simp [ord,Scheme.ord_pow,Finsupp.smul_apply,nsmul_eq_mul]
    have h' : (ord P (a j) : ℝ) + M P = 0 := by simpa using hh P hy
    simpa [ord,mul_add] using congrArg ((m:ℝ) * ·) h'
  obtain ⟨v,hv⟩ := germ_of_order_nonneg hx hj (f * a i^m / a j^m)
    (fun P hP => BB.ratioOrder (pow_ne_zero _ hj') (mul_ne_zero h0 (pow_ne_zero _ hi))
      hm P (he P hP))
  have ht := W.toSubring.mul_mem (hx' v) (W.toSubring.pow_mem (hW (ratio_mem_polynomial (k := k) a i j hi)) m)
  rw [hv,show f * a i^m / a j^m * (a j/a i)^m = f by rw [div_pow]; field_simp] at ht
  exact ht

include h in
theorem regular_integral (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (i : Fin (d+1)) [Nonempty (V.U i)] (f : Γ(X.S,V.U i)) :
    _root_.IsIntegral (polynomial k a i) (algebraMap Γ(X.S,V.U i) X.S.functionField f) := by
  apply chart_integral V h hx hp
  by_cases h0 : f = 0
  · exact Or.inl (by simp [h0])
  exact Or.inr fun P hP => by
    simpa [ord] using Scheme.ord_algebraMap_section_nonneg (U := V.U i) ⟨P.val,hP⟩ h0

include h in
theorem parameters_independent (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = d) (i : Fin (d+1)) :
    AlgebraicIndependent k (coordinate a i) := by
  have := V.live i
  have := functionField_isFractionRing_of_isAffineOpen X.S (V.U i) (V.aff i)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (coordinate a i))) X.F := by
    constructor
    intro z
    obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective Γ(X.S,V.U i) z
    rw [div_eq_mul_inv]
    exact (regular_integral V h hx hp i x).isAlgebraic.mul
      (regular_integral V h hx hp i y).isAlgebraic.inv
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
    k (coordinate a i) ?_).1
  rw [Cardinal.mk_fintype,Fintype.card_fin,Cardinal.lift_natCast,Cardinal.lift_id'.{0,u}]
  obtain ⟨hft,h⟩ := X.genericDimension
  have he : Cardinal.toNat (Algebra.trdeg k X.F) = d := by exact_mod_cast h.symm.trans hd
  rw [← he,Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F)]

include h in
theorem chart_finite (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (i : Fin (d+1)) [Nonempty (V.U i)] :
    ∃ e : polynomial k a i →+* Γ(X.S,V.U i), e.Finite ∧
      ∀ b, algebraMap Γ(X.S,V.U i) X.S.functionField (e b) = b.val := by
  let B := polynomial k a i
  let g := (X.S.germToFunctionField (V.U i)).hom
  have hg : Function.Injective g := X.S.germToFunctionField_injective (V.U i)
  let e := RingEquiv.ofLeftInverse (f := g) (Function.leftInverse_invFun hg)
  let r := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let q := X.toSpec.appLE ⊤ (V.U i) (by simp)
  let b := q.hom.comp r.hom
  have hb (c : k) : g (b c) = algebraMap k X.F c := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have incl (t : B) : t.val ∈ g.range := by
    rcases t with ⟨t,ht⟩
    change t ∈ Algebra.adjoin k (Set.range (coordinate a i)) at ht
    change t ∈ g.range
    induction ht using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      obtain ⟨u,hu,_⟩ := regularInCodimensionOne hx (V.U i) (coordinate a i j) (by
        intro P hP
        obtain ⟨hn,_,hP',he⟩ := ((h i).2.2.2 _).mp hP
        exact BB.ratioOrder hn (h _).1 (h _).2.1 P (he P hP'))
      exact ⟨u,hu⟩
    | algebraMap c => exact ⟨b c,hb c⟩
    | add _ _ _ _ ha hb => exact g.range.add_mem ha hb
    | mul _ _ _ _ ha hb => exact g.range.mul_mem ha hb
  let f := e.symm.toRingHom.comp (B.val.toRingHom.codRestrict g.range incl)
  have hf (t : B) : g (f t) = t.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨t.val,incl t⟩)
  refine ⟨f,RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨?_,?_⟩,hf⟩
  · intro x
    apply RingHom.IsIntegralElem.of_map hg
    rw [show g.comp f = algebraMap B X.F from RingHom.ext hf]
    exact regular_integral V h hx hp i x
  · have := isProper_of_isProjectiveMorphism X.toSpec hp
    have hr : r.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso r).2
    have hq : b.FiniteType := (X.toSpec.finiteType_appLE (isAffineOpen_top _) (V.aff i) _).comp hr
    have he : f.comp (algebraMap k B) = b :=
      RingHom.ext fun c => hg ((hf (algebraMap k B c)).trans (hb c).symm)
    exact RingHom.FiniteType.of_comp_finiteType (f := algebraMap k B) (g := f) (he.symm ▸ hq)

end BCHM.Foundations.Projection
end
