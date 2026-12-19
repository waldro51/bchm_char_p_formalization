module

public import BCHM.Session1.StatementIssues
import BCHM.Session1.BBPlaces
import BCHM.Session5.DimCurve
import Mathlib.AlgebraicGeometry.ResidueField

import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.ZMod

/-! Negations of the initial embedding and trace claims, and the obstruction
to both proposed dualizing-divisor statements on a singular projective variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

theorem startEmbedding_fails (k : Type u) [Field k] :
    ¬ ∀ (X : Variety k) (V : ℕ → Set X.F) (r : ℕ), 0 < r →
      Multiplicative V → BirationalSeries X (V r) →
      (∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i) →
      ∀ H : Divisor X, CanEmbed (complete H 1) H →
        ∃ (B : ℕ) (J : Divisor X), 0 < B ∧ LinEq J H ∧ CanEmbed (V (B*r)) J := by
  intro h
  obtain ⟨X,V,_,hm,hb,hv,he,hn⟩ := zeroPositiveSeries k
  exact hn (h X V 1 one_pos hm hb hv 0 he)

theorem absoluteTrace_fails (k : Type u) [Field k] :
    ¬ ∀ (X : Variety k) (K : Divisor X) (q : ℕ), 0 < q → IsNormal X.S →
      ∀ (T : X.F →+ X.F), PerfectTrace K q T → ∀ j : ℕ,
        T '' complete (-K) (q*(j+1)-1) ⊆ complete (-K) j := by
  intro h
  obtain ⟨X,_,hx,_,hd,_⟩ := BB.Line.rationalModel k
  obtain ⟨P⟩ := BB.Line.hasPrime hd
  obtain ⟨K,T,hT,hn⟩ := traceWithPole hx P
  exact hn (h X K 1 one_pos hx T hT 0)

open Dimension.CurveTheory

private theorem identity_normalization (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) :
    ∃ T : Variety (point k).F,
      Nonempty (Generic.Normalized (X := X) (U := point k) X.toSpec T) := by
  let U := point k
  let f : X.S ⟶ U.S := X.toSpec
  let i := RingHom.id U.F
  let γ := Generic.point U i
  have : IsIso γ := by
    unfold γ Generic.point i
    rw [show CommRingCat.ofHom (RingHom.id U.F) = 𝟙 _ by rfl,Spec.map_id,Category.id_comp]
    exact pointIso k
  let g := f ≫ inv γ
  have hg : IsHProjective g :=
    IsProjectiveMorphism.of_comp g γ (by rw [show g ≫ γ = f by simp [g]]; exact hp)
  let T : Variety U.F := ⟨X.S,g,hg.isHQuasiProjective⟩
  let a := pullback.fst f γ
  have : IsIso a := by unfold a; infer_instance
  let j := inv a
  have hj : IsIso j := by unfold j; infer_instance
  have hov : j ≫ pullback.snd f γ = g := by
    apply (cancel_mono γ).mp
    rw [Category.assoc,pullback.condition.symm,← Category.assoc]
    simp [g,j,a]
  refine ⟨T,⟨⟨i,?_,hx,hg,j,inferInstance,?_,?_,hov,RingHom.id X.F,?_⟩⟩⟩
  · exact inferInstanceAs (Algebra.IsAlgebraic U.F U.F)
  · intro x
    refine ⟨inv j x,?_⟩
    rw [← Scheme.Hom.comp_apply,IsIso.inv_hom_id]
    rfl
  · exact inferInstanceAs (IsIso (j.residueFieldMap (genericPoint X.S)))
  · change X.S.fromSpecStalk (genericPoint X.S) ≫ inv a ≫ a = _
    rw [IsIso.inv_hom_id,Category.comp_id,show CommRingCat.ofHom (RingHom.id X.F) = 𝟙 _ by rfl,
      Spec.map_id,Category.id_comp]

theorem singularDualObstruction [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hs : ¬ Smooth X.toSpec) {K : Divisor X}
    (hk : IsCanonical K) :
    ¬ (Generic.DualCanonical K ↔ IsCanonical K) ∧
      ∃ (U : Variety k) (π : X.S ⟶ U.S) (T : Variety U.F) (F : Generic.Normalized π T)
        (S : Generic.GenericStage F),
        Contraction π ∧ ¬ ∃ J G : Divisor S.Y, Generic.DualCanonical J ∧
          S.a.Weil K J ∧ 0 ≤ G ∧ RationalDiv G ∧ S.a.Weil 0 G := by
  refine ⟨fun e => hs ((e.mpr hk).smooth hx hp),?_⟩
  obtain ⟨T,⟨F⟩⟩ := identity_normalization hx hp
  have hπ := pointContraction hp
  obtain ⟨S⟩ := Generic.factorGeneric hx hπ F
  have : IsIso (point k).toSpec := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  refine ⟨point k,X.toSpec,T,F,S,hπ,?_⟩
  rintro ⟨J,G,hJ,_⟩
  exact hs (pointLocalizationSmooth hπ S hJ)

end BCHM.Bounded
end


/-! Failure of product generation and the degree step. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars
variable {n : ℕ}

private theorem additiveInterpolation (k : Type u) [Field k] [Infinite k] [CharP k 2]
    {X : Variety k} (s : Fin n → X.F) :
    ∃ f : k →+ X.F, Set.range s ⊆ Set.range f := by
  let := ZMod.algebra k 2
  let : Algebra (ZMod 2) X.F :=
    ((algebraMap k X.F).comp (algebraMap (ZMod 2) k)).toAlgebra
  let ι := Module.Free.ChooseBasisIndex (ZMod 2) k
  let b : Module.Basis ι (ZMod 2) k := Module.Free.chooseBasis (ZMod 2) k
  have : Infinite ι := by
    by_contra h
    have : Finite ι := not_infinite_iff_finite.mp h
    let := Fintype.ofFinite ι
    have hfin : Finite k := Finite.of_injective b.equivFun b.equivFun.injective
    exact (not_infinite_iff_finite.mpr hfin) inferInstance
  let e : Fin n ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  let f := b.constr (ZMod 2) (Function.extend e s (fun _ => 0))
  refine ⟨f.toAddMonoidHom,?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨b (e i),?_⟩
  change f (b (e i)) = s i
  unfold f
  rw [Module.Basis.constr_basis,e.injective.extend_apply]

private theorem missingTrace [Infinite k] [CharP k 2] (V : Submodule k X.F) (H : Divisor X)
    (u : ℕ) (s : Fin n → X.F) (hz : ¬ complete H u ⊆ V) :
    ∃ T : X.F →+ X.F, (∀ v ∈ V, T v = 0) ∧
      Set.range s ⊆ T '' complete (u • H) 1 := by
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hz
  have hz₀ : z ≠ 0 := fun h => hz' (by rw [h]; exact V.zero_mem)
  have hq : V.mkQ z ≠ 0 := fun h => hz' ((Submodule.Quotient.mk_eq_zero V).mp h)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k hq
  obtain ⟨g,hg⟩ := additiveInterpolation k s
  let T := g.comp (φ.comp V.mkQ).toAddMonoidHom
  refine ⟨T,fun v hv => ?_,fun y hy => ?_⟩
  · change g (φ (V.mkQ v)) = 0
    rw [show V.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hv,map_zero,map_zero]
  obtain ⟨a,ha⟩ := hg hy
  refine ⟨a • z,?_,?_⟩
  · by_cases h : a = 0
    · exact Or.inl (by rw [h,zero_smul])
    right
    intro P hP
    have ho : ord P (a • z) = ord P z := by
      rw [Algebra.smul_def,ord,Scheme.ord_mul ((map_ne_zero _).mpr h) hz₀,
        show Scheme.ord (algebraMap k X.F a) P.val = 0 from BB.Line.constantOrder P a,zero_add]
      rfl
    rw [ho,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]
    exact hz.resolve_left hz₀ P hP
  · change g (φ (V.mkQ (a • z))) = y
    rw [map_smul,map_smul,hφ,smul_eq_mul,mul_one,ha]

private def third (V : ℕ → Submodule k X.F) (i : ℕ) : Submodule k X.F :=
  if 3 ∣ i then V (i/3) else ⊥

private theorem third_mul (V : ℕ → Submodule k X.F)
    (h : Multiplicative fun i => (V i : Set X.F)) :
    Multiplicative fun i => (third V i : Set X.F) := by
  refine ⟨by simpa [third] using h.1,?_⟩
  intro i j x hx y hy
  change x ∈ third V i at hx
  change y ∈ third V j at hy
  change x*y ∈ third V (i+j)
  by_cases hi : 3 ∣ i
  · by_cases hj : 3 ∣ j
    · rw [third,ite_eq_left (dvd_add hi hj),show (i+j)/3 = i/3+j/3 by omega]
      rw [third,ite_eq_left hi] at hx
      rw [third,ite_eq_left hj] at hy
      exact h.2 _ _ _ hx _ hy
    simp [third,hj] at hy
    simp [hy]
  simp [third,hi] at hx
  simp [hx]

/-- The relevant powers are unbounded via the recursion u ↦ 4u+1. -/
theorem gapExponents (N : ℕ) : ∃ u ≥ N, ∃ e : ℕ, 2^e*2 = u*3+1 := by
  induction N with
  | zero => exact ⟨1,Nat.zero_le _,1,rfl⟩
  | succ N ih =>
    obtain ⟨u,hu,e,he⟩ := ih
    refine ⟨4*u+1,by omega,e+2,?_⟩
    rw [pow_add]
    omega

/-- If a multiplicative graded series giving an embedding misses sections
in all sufficiently large degrees, regrading gives
all the prescribed cut and trace data for descent from 3 to 1. Its first
graded piece is zero. The construction uses only additivity of the trace. -/
theorem degreeGap [Infinite k] [CharP k 2] (V : ℕ → Submodule k X.F) (H : Divisor X)
    (hg : Multiplicative fun i => (V i : Set X.F)) (he : CanEmbed (V 1) H)
    (hm : ∃ N : ℕ, ∀ u ≥ N, ¬ complete H u ⊆ V u) :
    ∃ W : ℕ → Set X.F, Multiplicative W ∧
      (∀ i, ∀ x ∈ W i, ∀ y ∈ W i, x+y ∈ W i ∧ ∀ a : k, a • x ∈ W i) ∧
      (∀ u, W (u*3) = (V u : Set X.F)) ∧ CanEmbed (W 3) (embeddingDiv 0 (-H) 3) ∧
      (∀ N : ℕ, ∃ u ≥ N, StepData 0 (-H) (-H - 2 • (0 : Divisor X)) W 2 3 (3-2) 1 u) ∧
      ¬ CanEmbed (W (3-2)) (embeddingDiv 0 (-H - 2 • (0 : Divisor X)) (3-2)) := by
  let W : ℕ → Set X.F := fun i => ↑(third V i)
  have hw : Multiplicative W := third_mul V hg
  have h1 : W 1 = {0} := by ext x; simp [W,third]
  have h3 (i : ℕ) : W (i*3) = (V i : Set X.F) := by simp [W,third]
  have he' : CanEmbed (W 3) (embeddingDiv 0 (-H) 3) := by
    rw [show W 3 = V 1 from h3 1]
    simpa [embeddingDiv] using he
  refine ⟨W,hw,fun i x hx y hy =>
    ⟨(third V i).add_mem hx hy,fun a => (third V i).smul_mem a hx⟩,h3,he',?_,?_⟩
  · intro N
    obtain ⟨N₀,hm⟩ := hm
    obtain ⟨u,hu,e,hq⟩ := gapExponents (N+N₀)
    have hmiss := hm u (by omega)
    obtain ⟨n,s,hs,_⟩ := he
    obtain ⟨T,ht,ht'⟩ := missingTrace (V u) H u s hmiss
    let Z := (2^e) • H - u • H
    have hj : embeddingDiv (0 : Divisor X) (-H - 2 • (0 : Divisor X)) (3-2) = H := by
      simp [embeddingDiv]
    refine ⟨u,by omega,e,0,0,0,1,1,T,0,Z,0,?_⟩
    dsimp only
    refine ⟨by simpa using hq,one_ne_zero,hw.1,one_ne_zero,hw.1,?_,?_,?_,?_⟩
    · intro v hv
      rw [zero_add,h3] at hv
      change T (1*v) ∈ W 1
      rw [one_mul,ht v hv,h1]
      exact rfl
    · exact ⟨by simp,by simp [ord]⟩
    · simp [Z,sub_eq_add_neg,add_comm]
    · rw [hj,show cutTrace 0 H 0 Z (2^e) 0 = u • H by simp [cutTrace,Z]]
      exact ⟨n,s,hs,ht'⟩
  · rintro ⟨n,s,hs,hs'⟩
    obtain ⟨i,_⟩ := hs.2.2.1 (genericPoint X.S)
    have h : s i ∈ W 1 := hs' (Set.mem_range_self i)
    rw [h1] at h
    exact (hs.2.1 i).1 h

end BCHM.Bounded
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

private theorem chartPowers {H : Divisor X} (hh : 0 ≤ H) {z : X.F}
    (hz : ∀ P, H P = 0 → 0 ≤ ord P z) :
    ∃ N : ℕ, ∀ u ≥ N, z ∈ complete H u := by
  have aux (P : Prime X) : ∃ N : ℕ, ∀ u ≥ N, 0 ≤ ord P z + ⌊(u : ℝ) * H P⌋ := by
    by_cases he : H P = 0
    · exact ⟨0,fun _ _ => by simpa [he] using hz P he⟩
    have hpos : 0 < H P := (hh P).lt_of_ne (Ne.symm he)
    obtain ⟨r,hr⟩ := exists_nat_gt ((-(ord P z) : ℤ) / (H P : ℝ))
    refine ⟨r,fun u hu => ?_⟩
    have h : (↑(-(ord P z)) : ℝ) ≤ (u : ℝ) * H P :=
      (div_le_iff₀ hpos).mp (hr.le.trans (by exact_mod_cast hu))
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp (Int.le_floor.mpr h)
  choose r hr using aux
  refine ⟨H.support.sup r,fun u hu => Or.inr fun P _ => ?_⟩
  by_cases h : P ∈ H.support
  · exact hr P u ((Finset.le_sup h).trans hu)
  have hP := Finsupp.notMem_support_iff.mp h
  simpa [hP] using hz P hP

/-- On an affine chart containing the constant coordinate, a rational
function regular at all codimension-one points lies in some power of
the complete Weil system, whether or not it is regular on the chart. -/
theorem missingOnChart {H : Divisor X} {n : ℕ} {s : Fin n → X.F} (he : Embedding H s)
    (i : Fin n) (hi : s i = 1) {U : X.S.Opens} [Nonempty U]
    (hu : ∀ x : X.S, x ∈ U ↔ GeneratesAt H 1 (s i) x) {z : X.F}
    (hz : ∀ P : Prime X, P.val ∈ U → 0 ≤ ord P z)
    (hne : z ∉ Set.range (fun y : Γ(X.S,U) => X.S.germToFunctionField U y)) :
    z ∉ Algebra.adjoin k (Set.range s) ∧ ∃ N : ℕ, ∀ u ≥ N, z ∈ complete H u := by
  obtain ⟨V,hV,_,hv,hr⟩ := he.2.2.2 i
  have heq : V = U := by ext x; exact (hv x).trans (hu x).symm
  subst V
  constructor
  · simpa [hi,hr] using hne
  have hh : 0 ≤ H := by
    intro P
    have h := ((he.2.1 i).2.resolve_left (he.2.1 i).1 P trivial)
    simp [hi,ord] at h
    simpa using (Int.le_floor.mp h)
  refine chartPowers hh (fun P hp => hz P ((hu _).mpr ?_))
  rw [hi]
  have hclosed : IsClosed (support H) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  let O : X.S.Opens := ⟨_,hclosed.isOpen_compl⟩
  refine ⟨one_ne_zero,O,?_,?_⟩
  · rintro (h : P.val ∈ support H)
    obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp h
    have he : P = Q := by
      have hs := specializes_iff_mem_closure.mpr h
      by_contra hn
      have hlt : P.val < Q.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs)
        (fun h' => hn (Subtype.ext ((Scheme.le_iff_specializes.mp h').antisymm hs).eq))
      have := Order.coheight_add_one_le hlt
      rw [P.property,Q.property] at this
      norm_num at this
    exact Finsupp.mem_support_iff.mp hQ (he ▸ hp)
  · intro Q hQ
    have hq : H Q = 0 := Finsupp.notMem_support_iff.mp fun hm =>
      hQ (Set.mem_iUnion₂.mpr ⟨Q,hm,subset_closure rfl⟩)
    simp [hq,ord]

/-- A rational function on the chart regular in codimension one but
missing from the coordinate algebra suffices to contradict both
assertions on X. The same graded series witnesses both failures. -/
theorem chartGap [Infinite k] [CharP k 2] (hx : IsHProjective X.toSpec)
    {H : Divisor X} {n : ℕ} {s : Fin n → X.F} (he : Embedding H s)
    (i : Fin n) (hi : s i = 1) {U : X.S.Opens} [Nonempty U]
    (hu : ∀ x : X.S, x ∈ U ↔ GeneratesAt H 1 (s i) x) {z : X.F}
    (hz : ∀ P : Prime X, P.val ∈ U → 0 ≤ ord P z)
    (hne : z ∉ Set.range (fun y : Γ(X.S,U) => X.S.germToFunctionField U y)) :
    ∃ W : ℕ → Set X.F, IsHProjective X.toSpec ∧ Multiplicative W ∧
      (∀ i, ∀ x ∈ W i, ∀ y ∈ W i, x+y ∈ W i ∧ ∀ a : k, a • x ∈ W i) ∧
      CanEmbed (W 3) H ∧
      (¬ ∀ᶠ u : ℕ in atTop, complete H u ⊆ W (u*3)) ∧
      (∀ N : ℕ, ∃ u ≥ N, StepData 0 (-H) (-H - 2 • (0 : Divisor X)) W 2 3 (3-2) 1 u) ∧
      ¬ CanEmbed (W (3-2)) (embeddingDiv 0 (-H - 2 • (0 : Divisor X)) (3-2)) := by
  let A := Algebra.adjoin k (Set.range s)
  let V : ℕ → Submodule k X.F := fun _ => A.toSubmodule
  have hv : Multiplicative fun i => (V i : Set X.F) :=
    ⟨A.one_mem,fun _ _ _ h₁ _ h₂ => A.mul_mem h₁ h₂⟩
  have hs : CanEmbed (V 1) H := ⟨n,s,he,Algebra.subset_adjoin⟩
  obtain ⟨hmiss,N,hN⟩ := missingOnChart he i hi hu hz hne
  have hm (u : ℕ) (h : N ≤ u) : ¬ complete H u ⊆ V u := fun H' => hmiss (H' (hN u h))
  obtain ⟨W,hg,hs',h3,he',hstep,hno⟩ := degreeGap V H hv hs ⟨N,hm⟩
  refine ⟨W,hx,hg,hs',by simpa [embeddingDiv] using he',?_,hstep,hno⟩
  intro h
  obtain ⟨u,hu,hu'⟩ := (h.and (eventually_ge_atTop N)).exists
  rw [h3] at hu
  exact hm u hu' hu

end BCHM.Bounded
end
