module

public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session5.BigEffective
public import BCHM.Session5.MovAtlas
public import BCHM.Session5.MovVolume
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Descent of a section on the normalized fibre, after raising to a
positive power. Only vertical primes can contribute remaining poles. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.Specialize
open Session1 NR.Projection
variable {k : Type u} [Field k] {X Y W : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars
variable {π : X.S ⟶ Y.S} {f : W.S ⟶ X.S}

theorem clearAbove (hx : IsNormal X.S) (hη : π (genericPoint X.S) = genericPoint Y.S)
    {D : Divisor X} (h : ∀ P : Prime X, π P.val = genericPoint Y.S → 0 ≤ D P) :
    ∃ E, 0 ≤ E ∧ RelLinEq π D E := by
  let T := D.support.filter fun P => π P.val ≠ genericPoint Y.S
  let Z := ⋃ P ∈ T, closure ({π P.val} : Set Y.S)
  have hc : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine Session5.clearVertical hx ⟨_,hc.isOpen_compl⟩ (fun hz => ?_) (fun P hp => ?_)
  · obtain ⟨P,hP,hP'⟩ := Set.mem_iUnion₂.mp hz
    rw [hη] at hP'
    exact (Finset.mem_filter.mp hP).2
      (((specializes_iff_mem_closure.mpr hP').antisymm (genericPoint_specializes _)).eq)
  by_cases he : D P = 0
  · exact he.ge
  refine h P (Classical.byContradiction fun h' => hp ?_)
  exact Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr he,h'⟩,
    subset_closure (Set.mem_singleton _)⟩

theorem effectiveAbove (hx : IsNormal X.S) (hη : π (genericPoint X.S) = genericPoint Y.S)
    {D : Divisor X} {s : X.F} (hs : s ≠ 0) {m : ℕ} (hm : 0 < m)
    (h : ∀ P : Prime X, π P.val = genericPoint Y.S →
      0 ≤ (ord P s : ℝ) + m * D P) :
    ∃ E, 0 ≤ E ∧ RelLinEq π D E := by
  obtain ⟨L,hL,_⟩ := principalExists s hs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp (P : Prime X) (hP : π P.val = genericPoint Y.S) :
      0 ≤ (D + (m:ℝ)⁻¹ • L) P := by
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hL.2,
      ← mul_nonneg_iff_of_pos_left hm',mul_add,mul_inv_cancel_left₀ hm'.ne',add_comm]
    exact h P hP
  obtain ⟨E,he,hE⟩ := clearAbove hx hη hp
  refine ⟨E,he,RelLinEq.trans ?_ hE⟩
  simpa using (RelLinEq.refl π D).add ((RelLinEq.ofTwist
    (Session5.principalTwist hL π)).symm.smul (m:ℝ)⁻¹)

variable {D : Fin n → Divisor X} {A : Atlas D}
namespace Data
variable (M : Data A π f)

theorem expand (hf : f ≫ X.toSpec = W.toSpec) (i : A.I) [Nonempty (f ⁻¹ᵁ A.U i)]
    (u : M.E) (hu : u ≠ 0) {m : ℕ} {s : W.F}
    (h : ∃ b, onModel hf (A.U i) b = s * M.φ u ^ m) :
    ∃ (J : Type u) (_ : Fintype J) (r : J → M.E) (c : J → k),
      compute c (M.φ ∘ r) = s ∧ ∀ j (P : Prime X), P.val ∈ A.U i →
        ((r j : X.F) * (u : X.F)^m) ∈ (algebraMap (X.S.presheaf.stalk P.val) X.F).range := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨J,_,r,c,hr,rfl⟩ := A.generate i b
  let t (j : J) : M.E := ⟨intoField X (A.U i) (r j),M.marked _
    (Set.mem_iUnion.mpr ⟨i,.inr (Set.mem_image_of_mem _ (hr j))⟩)⟩
  refine ⟨J,inferInstance,fun j => t j / u^m,c,?_,fun j P hP => ?_⟩
  · have hh (j) : M.φ (t j) = onModel hf (A.U i) (r j) :=
      restrict_unique (M.restrict (t j)) (onModel_restrict hf (M.general i) (r j))
    let := (Row.scalar X (A.U i)).toAlgebra
    have hs' (d : k) : onModel hf (A.U i) (Row.scalar X (A.U i) d) = algebraMap k W.F d :=
      (onModel hf (A.U i)).commutes d
    simp only [map_sum,map_mul,hs'] at hb
    simp only [compute,Function.comp_apply,map_div₀,map_pow,hh,← mul_div_assoc,← Finset.sum_div]
    exact (div_eq_iff (pow_ne_zero _ ((map_ne_zero_iff _ M.φ.injective).mpr hu))).mpr hb
  refine ⟨X.S.presheaf.germ _ _ hP (r j),?_⟩
  rw [X.S.algebraMap_germ_eq_germToFunctionField]
  change (t j : X.F) = M.E.subtype (t j / u ^ m * u ^ m)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hu)]
  rfl

theorem liftSection [IsAlgClosed k] (hf : f ≫ X.toSpec = W.toSpec) (hx : IsNormal X.S)
    (hη : π (genericPoint X.S) = genericPoint Y.S)
    (u : A.I → M.E) (hu : ∀ i, u i ≠ 0) {m : ℕ} (hm : 0 < m)
    {s : W.F} (hs : s ≠ 0) [∀ i, Nonempty (f ⁻¹ᵁ A.U i)]
    (h : ∀ i, ∃ b, onModel hf (A.U i) b = s * M.φ (u i) ^ m)
    {H : Divisor X} (hH : ∀ i (P : Prime X), P.val ∈ A.U i → H P = (ord P (u i) : ℝ)) :
    ∃ E, 0 ≤ E ∧ RelLinEq π H E := by
  choose J hJ r c hc hr using fun i => M.expand hf i (u i) (hu i) (h i)
  obtain ⟨d,b,t,hd,ht,he⟩ := descendFamily M.invariant r c s hs hc M.B M.base
  have ht' : (t : X.F) ≠ 0 := (map_ne_zero_iff _ M.E.subtype.injective).mpr ht
  refine effectiveAbove hx hη ht' (Nat.mul_pos hm hd) (fun P hP => ?_)
  obtain ⟨i,hi⟩ := A.cover P.val
  let R := (algebraMap (X.S.presheaf.stalk P.val) X.F).range
  have hreg : (t : X.F) * (u i : X.F)^(m*d) ∈ R := by
    rw [← he i]
    change M.E.subtype (∑ j, (b i j : M.E) * (r i j)^d) * _ ∈ R
    rw [map_sum,Finset.sum_mul,pow_mul]
    apply Subring.sum_mem
    intro j _
    rw [map_mul,map_pow,mul_assoc,← mul_pow]
    exact R.mul_mem (M.regular P hP _ (b i j).property) (R.pow_mem (hr i j P hi) _)
  obtain ⟨z,hz⟩ := hreg
  have hu' : (u i : X.F) ≠ 0 := (map_ne_zero_iff _ M.E.subtype.injective).mpr (hu i)
  have hz' : z ≠ 0 := fun h => mul_ne_zero ht' (pow_ne_zero _ hu')
    (hz.symm.trans (by rw [h,map_zero]))
  have hpos := Scheme.ord_algebraMap_nonneg (X := X.S) (x := P.val) hz'
  rw [hz,Scheme.ord_mul ht' (pow_ne_zero _ hu'),Scheme.ord_pow] at hpos
  rw [hH i P hi]
  exact_mod_cast hpos

end Data
end BCHM.NV.Specialize
end

/-! Positive volume on the normalized very general fibre implies
relative bigness, by simultaneous rational approximation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.Specialize
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {n l : ℕ}
variable {π : X.S ⟶ Y.S} {f : W.S ⟶ X.S} {D : Fin n → Divisor X} {A : Atlas D}
variable [IsAlgClosed k]

theorem bigTwist (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {D F H : Divisor X} (he : RelLinEq π D F) (hf : 0 ≤ F) (ha : AmpleCartier π H)
    {ε : ℝ} (hε : 0 < ε) : Big π (D + ε • H) := by
  have ha' : Ample π (ε • H) := ⟨0,fun _ => ε,fun _ => H,fun _ => ⟨hε,ha⟩,by simp⟩
  exact bigOfNumerical π hπ hx _ _ (numericalOfLinear π hπ hx _ _
    (he.symm.add (RelLinEq.refl π (ε • H)))) ⟨_,ha',le_add_of_nonneg_left hf⟩

omit [IsAlgClosed k] in
theorem integralOrder (B : Fin n → Divisor X) (a : Fin n → X.F)
    (m : Fin n → ℤ) (P : Prime X) (ha : ∀ j, a j ≠ 0)
    (he : ∀ j, B j P = (ord P (a j) : ℝ)) :
    (∑ j, m j • B j) P = (ord P (∏ j, (a j) ^ m j) : ℝ) := by
  rw [Finsupp.finsetSum_apply,ord,Scheme.ord_prod _ _ _ (fun j _ => zpow_ne_zero _ (ha j)),
    Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finsupp.smul_apply,zsmul_eq_mul,he,ord,Scheme.ord_zpow,Int.cast_mul]

theorem Data.atIntegral (M : Data A π f) (h : FiniteModel f) (hf : f ≫ X.toSpec = W.toSpec)
    (hx : IsNormal X.S) (hη : π (genericPoint X.S) = genericPoint Y.S)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hd : topologicalKrullDim W.S = l) {v : Divisor W → ℝ} (hv : IsVolume W l v)
    {G : Fin n → Divisor W} (hG : ∀ j, RestrictsCartier f (D j) (G j))
    (hG' : ∀ j i (P : Prime W), f P.val ∈ A.U i → G j P = (ord P (M.φ (M.t i j)) : ℝ))
    (m : Fin n → ℤ) (hpos : 0 < v (∑ j, m j • G j)) :
    ∃ E, 0 ≤ E ∧ RelLinEq π (∑ j, m j • D j) E := by
  have : ∀ i, Nonempty (f ⁻¹ᵁ A.U i) := fun i => ⟨⟨_,M.general i⟩⟩
  let u (i : A.I) := ∏ j, M.t i j ^ m j
  have hu (i) : u i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (M.t_ne i j)
  have hc : Cartier (∑ j, m j • G j) :=
    Comparison.cartierSum _ _ fun j => Comparison.cartierInt (hG j).2.1 _
  have he (i : A.I) (P : Prime W) (hP : f P.val ∈ A.U i) :
      (∑ j, m j • G j) P = (ord P (M.φ (u i)) : ℝ) := by
    simp only [u,map_prod,map_zpow₀]
    exact integralOrder G _ m P (M.image_ne i) (fun j => hG' j i P hP)
  obtain ⟨r,s,hr,hs,h'⟩ := chartSection h hf hw hp hd hv hc hpos A.U A.affine
    (fun i => M.φ (u i)) (fun i => (map_ne_zero_iff _ M.φ.injective).mpr (hu i)) he
  refine M.liftSection hf hx hη u hu hr hs h' (fun i P hP => ?_)
  change _ = (ord P (M.E.subtype (u i)) : ℝ)
  simp only [u,map_prod,map_zpow₀]
  exact integralOrder D (A.frame i) m P (fun j => (A.eqn i j).1) (fun j => (A.eqn i j).2 P hP)

omit [IsAlgClosed k] in
theorem integralScale (G : Fin n → Divisor X) (z : Fin n → ℝ) (N : ℕ) (m : Fin n → ℤ)
    (h : ∀ j, (N:ℝ)*z j = m j) :
    (N:ℝ) • (∑ j, z j • G j) = ∑ j, m j • G j := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul,h,Int.cast_smul_eq_zsmul]

theorem Data.atRational (M : Data A π f) (h : FiniteModel f) (hf : f ≫ X.toSpec = W.toSpec)
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hη : π (genericPoint X.S) = genericPoint Y.S)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hd : topologicalKrullDim W.S = l) {v : Divisor W → ℝ} (hv : IsVolume W l v)
    {G : Fin n → Divisor W} (hG : ∀ j, RestrictsCartier f (D j) (G j))
    (hG' : ∀ j i (P : Prime W), f P.val ∈ A.U i → G j P = (ord P (M.φ (M.t i j)) : ℝ))
    {H : Divisor X} (ha : AmpleCartier π H) {ε : ℝ} (hε : 0 < ε)
    (z : Fin n → ℝ) (hpos : 0 < v (∑ j, z j • G j)) :
    Big π ((∑ j, z j • D j) + ε • H) := by
  let L (x : Fin n → ℝ) := ∑ j, x j • D j
  let P : Set (Fin n → ℝ) := {x | Big π (L x + ε • H)}
  have hc : Convex ℝ P := by
    intro x hx y hy a b ha hb h
    have e : L (a • x + b • y) = a • L x + b • L y := by
      simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib,
        Finset.smul_sum,smul_smul]
    change Big π (L _ + _)
    rw [e,show a • L x + b • L y + ε • H = a • (L x + ε • H) + b • (L y + ε • H) by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,h,one_smul]]
    exact bigCombine hx hy ha hb h
  apply rationalNeighbourhood P hc z
  have hh := (hv.2.2 n G (fun j => (hG j).2.1)).continuousAt.eventually (lt_mem_nhds hpos)
  filter_upwards [hh] with x hx'
  intro hr
  obtain ⟨N,m,hN,hm⟩ := rationalRealMultiple x hr
  have hp' : 0 < v (∑ j, m j • G j) := by
    rw [← integralScale G x N m hm,hv.2.1 _ ⟨n,x,G,fun j => (hG j).2.1,rfl⟩ _ (Nat.cast_nonneg _)]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hN) _) hx'
  obtain ⟨E,he,hE⟩ := M.atIntegral h hf hx hη hw hp hd hv hG hG' m hp'
  rw [← integralScale D x N m hm] at hE
  have h' := hE.smul (N:ℝ)⁻¹
  rw [inv_smul_smul₀ (by positivity)] at h'
  exact bigTwist hπ hx h' (smul_nonneg (by positivity) he) ha hε

theorem Data.big {D : Fin (n+1) → Divisor X} {A : Atlas D} (M : Data A π f)
    (h : FiniteModel f) (hf : f ≫ X.toSpec = W.toSpec)
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hη : π (genericPoint X.S) = genericPoint Y.S)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hd : topologicalKrullDim W.S = l) (hc : ∀ j, Cartier (D j))
    (ha : AmpleCartier π (D 0)) (c : Fin (n+1) → ℝ)
    (hpos : ∀ L, Restricts f (∑ j, c j • D j) L → ∃ v, IsVolume W l v ∧ 0 < v L) :
    Big π (∑ j, c j • D j) := by
  choose G hG hG' using M.equations hx hc
  obtain ⟨v,hv,hv'⟩ := hpos (∑ j, c j • G j) ⟨_,c,D,G,hG,rfl,rfl⟩
  let a : Fin (n+1) → ℝ := Pi.single 0 1
  have hu : Continuous fun s : ℝ => v (∑ j, (c + s • a) j • G j) :=
    (hv.2.2 _ G (fun j => (hG j).2.1)).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < v (∑ j, (c + s • a) j • G j) :=
    hu.continuousAt.eventually (lt_mem_nhds (by simpa using hv'))
  obtain ⟨s,hs,hs'⟩ := (hn.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0) (a := 0))).and
    self_mem_nhdsWithin |>.exists
  have h' := M.atRational h hf hπ hx hη hw hp hd hv hG hG' ha (neg_pos.mpr hs') (c+s • a) hs
  have he : (∑ j, (c+s • a) j • D j) = (∑ j, c j • D j) + s • D 0 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (0 : Fin (n+1))]
    · simp [a]
    · intro j _ hj
      simp [a,hj]
    simp
  rwa [he,neg_smul,add_neg_cancel_right] at h'

end BCHM.NV.Specialize
end
