module

public import BCHM.Session1.SystemsIndexOrders
public import BCHM.Session1.SystemsIndexEstimates
public import BCHM.Types.Bounded
import BCHM.Session1.PrincipalDegree
import BCHM.Session1.SystemsPrimitive
import BCHM.Divisors
import BCHM.Session1.AmpleTwist
import BCHM.Session1.Volume
import BCHM.Session1.DegreeDiagonal
import BCHM.Session1.BrunnIndex
import BCHM.Session1.BoundedMixed
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.FrameRelations
import BCHM.Session1.IntersectionOrder
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Hodge nonpositivity and estimates over arbitrary fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Index.Orders
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {n : ℕ}
private lemma at_point (hd : topologicalKrullDim X.S = n)
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (hr : IsRegularLocalRing (X.S.presheaf.stalk x)) :
    Brunn.ProductBound k X.F n := by
  have := X.locallyFiniteType
  let R := X.S.presheaf.stalk x
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
  let : Algebra k R := (g ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have : IsScalarTower k R X.F := IsScalarTower.of_algebraMap_eq fun c =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) (g c)).symm
  have : Module.Finite k (ResidueField R) := residueFinite X x hc
  have he : Algebra.trdeg k (ResidueField R) = 0 := trdeg_eq_zero
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x] at hd
  change (Cardinal.toENat (Algebra.trdeg k (ResidueField R)) : WithBot ℕ∞) +
    ringKrullDim R = n at hd
  rw [he] at hd
  simp only [map_zero,WithBot.coe_zero,zero_add] at hd
  obtain ⟨C⟩ := chart hd
  exact (local_product (k := k) C).fractionRing


theorem product_bound (hw : Graphs.Regular X) (hd : topologicalKrullDim X.S = n) :
    Brunn.ProductBound k X.F n := by
  have := X.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨x,_,hc⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set X.S))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  exact at_point hd x hc (hw x)
private lemma counts_sections (H : Divisor X) (m : ℕ) :
    hZero (m • H) = Module.finrank k (Session1.sections H m) := by
  rw [← section_scale]
  rfl

private lemma volume_normalized {n : ℕ} (I : IntersectionForm X n)
    (hx : IsNormal X.S) (hu : IsIso U.toSpec) {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) :
    Session1.Degree.Normalized π I.value := by
  refine ⟨I.linear,I.symmetric,fun D hd => ?_⟩
  have ht := I.normalized D hd.1 ⟨U,π,hu,hπ,hd.2⟩
  simp_rw [counts_sections] at ht
  exact tendsto_nhds_unique ht (by simpa only [mul_div_assoc] using
    ((volume_spec hx hu hπ I.dimension hd).2.const_mul (n.factorial : ℝ)))


/-- The non-strict index inequality follows from growth of products of
spaces of sections at a regular closed point. -/
theorem indexNonpositive (hw : Graphs.Regular X) (hp : IsHProjective X.toSpec) (I : IntersectionForm X (n+2)) (H D : Divisor X)
    (hh : AbsAmple H) (hc : Cartier H) (hd : RCartier D) (ho : I.pair H H D = 0) :
    I.pair H D D ≤ 0 := by
  obtain ⟨T,π,hu,hπ,ha⟩ := hh
  have h := product_bound hw I.dimension
  rw [I.pair_comm] at ho
  have hl : Brunn.diag (Brunn.fix I.value D) H = 0 := by
    rw [← Brunn.diag_fix (Brunn.fix I.value D) H]
    exact ho
  exact h.nonpositive hw.normal hp hu hπ I.dimension (volume_normalized I hw.normal hu hπ) ⟨hc,ha⟩ hd hl



variable {W Z : Variety k} {π : W.S ⟶ Z.S} {H A B D L R : Divisor W} {c : ℕ} {C : ℝ}

theorem nef_of_ample (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π)
    (h : IntegralAmple π H) : NefByPerturbation H := by
  refine ⟨realCartier h.1,fun A ha t ht => ?_⟩
  exact ⟨Z,π,hz,hπ,add_ample h.2 (pos_ample (ample_at_point π hz ha) ht)⟩

theorem positive_row (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hn : NefByPerturbation H)
    (ha : NefByPerturbation A) {E : Divisor W} (he : 0 ≤ E) (hl : LinEq D E) :
    0 ≤ row hw I H A D := by
  have h := Comparison.mixed_nonnegative hw.normal hp I
    (Fin.cons H (Fin.cons A (fun _ => H))) (by
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      exact ⟨hn,ha,fun _ => hn⟩) 0 D E (hw.realCartier D) he hl
  rw [Fin.update_cons_zero] at h
  exact mul_nonneg (Nat.cast_nonneg _) h

theorem section_row (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hn : NefByPerturbation H)
    (ha : NefByPerturbation A) (h : ∃ z ∈ complete D 1, z ≠ 0) :
    0 ≤ row hw I H A D := by
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨G,hG,_⟩ := principalExists z hz'
  apply positive_row hw hp I hn ha (E := D+G)
  · intro P
    have h := (unroundedSectionTest _ _ _ _ hz').mp hz P trivial
    simpa [hG.2,add_comm] using h
  exact ⟨z⁻¹,inv_ne_zero hz',fun P => by simp [hG.2,ord,Scheme.ord_inv]⟩

theorem row_principal (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (ha : Cartier A) {z : W.F} (hg : Principal D z) : row hw I H A D = 0 := by
  obtain ⟨Z,π,hz,hπ,h⟩ := hh
  have hh : IntegralAmple π H := ⟨hc,h⟩
  have hn := nef_of_ample hz hπ hh
  have aux (B) (hb : IntegralAmple π B) : row hw I H B D = 0 := by
    have hn' := nef_of_ample hz hπ hb
    have hle := positive_row (D := -D) hw hp I hn hn' (E := 0) le_rfl
      ⟨z⁻¹,inv_ne_zero hg.1,fun P => by simp [hg.2,ord,Scheme.ord_inv]⟩
    rw [map_neg,neg_nonneg] at hle
    exact le_antisymm hle (positive_row hw hp I hn hn' (E := 0) le_rfl ⟨z,by simpa⟩)
  obtain ⟨m,hm,ha⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    (ample_twists hw.normal hz hh ha)).exists
  have h := aux _ ha
  rw [row_comm,map_add,row_comm _ _ _ _ A,row_comm _ _ _ _ (m • H),aux _ (hh.multiple hm),
    add_zero] at h
  exact h

theorem adjoint_prime (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (hd : Cartier D) (Q : Prime W) (h : ∃ z ∈ complete D 1, GeneratesAt D 1 z Q.val) :
    0 ≤ row hw I H Q.divisor D := by
  obtain ⟨z,hz,hz',V,hV,he⟩ := h
  obtain ⟨G,hG,_⟩ := principalExists z hz'
  have hq : 0 ≤ Q.divisor := by
    intro P
    simp [Prime.divisor,Finsupp.single_apply];split <;> simp
  have hpos : 0 ≤ D+G := by
    intro P
    have h := (unroundedSectionTest _ _ _ _ hz').mp hz P trivial
    simpa [hG.2,add_comm] using h
  have hn (P : Prime W) : (D+G) P = 0 ∨ Q.divisor P = 0 := by
    by_cases e : P = Q
    · subst P
      exact Or.inl (by simpa [hG.2,add_comm] using he Q hV)
    exact Or.inr (by simp [Prime.divisor,e,Ne.symm e])
  have hQ := hw.integralCartier _ (integralPrime Q)
  have hG' : Cartier G := fun _ => ⟨⊤,z,trivial,hz',fun P _ => hG.2 P⟩
  have hbound : 0 ≤ row hw I H Q.divisor (D+G) :=
    mul_nonneg (Nat.cast_nonneg _) (disjoint_positive hw I hh hc hpos hq hn
      (cartier_add hd hG') hQ)
  rwa [map_add,row_principal hw hp I hh hc hQ hG,add_zero] at hbound

theorem hodge_upper (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (hv : 1 ≤ row hw I H H H) (D : Divisor W) :
    row hw I H D D ≤ (row hw I H H D)^2 := by
  let p := row hw I H
  have hv' : 1 ≤ p H H := hv
  have hv0 := zero_lt_one.trans_le hv'
  let t := p H D / p H H
  have he : p H (D-t • H) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv0.ne',sub_self]
  have ho : I.pair H H (D-t • H) = 0 := by
    rw [I.pair_comm]
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hn : p (D-t • H) (D-t • H) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (indexNonpositive hw hp I H _ hh hc (hw.realCartier _) ho)
  have hcomm (A B) : p A B = p B A := row_comm hw I H A B
  rw [map_sub,map_smul,smul_eq_mul,hcomm _ H,he,mul_zero,sub_zero,hcomm,
    map_sub,map_smul,smul_eq_mul,hcomm D H] at hn
  have hle : p H D / p H H * p H D ≤ (p H D)^2 := by
    rw [div_mul_eq_mul_div,← pow_two]
    exact div_le_self (sq_nonneg _) hv'
  exact (sub_nonpos.mp hn).trans hle



set_option maxHeartbeats 800000 in
theorem row_bounds (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H) (hn : NefByPerturbation H)
    (hv : 1 ≤ I.value (fun _ => H)) (hv' : I.value (fun _ => H) ≤ C)
    (hR : R = L + c • H) (hr : NefByPerturbation R) (hRsec : ∃ z ∈ complete R 1, z ≠ 0)
    (hr' : slice hw I H R ≤ C)
    (E : Finset (Prime W))
    (hE : ∀ Q ∈ E, |slice hw I H Q.divisor| ≤ C ∧
      0 ≤ row hw I H Q.divisor (R + Q.divisor))
    (A B : Divisor W) (ha : A ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W)))
    (hb : B ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W))) :
    |row hw I H A B| ≤ (1+c:ℝ)^2 * (6 * (((n+2).factorial:ℝ)*C)^2) := by
  let p := row hw I H
  let S := fun D : Divisor W => D = H ∨ D = R ∨ ∃ Q ∈ E, D = Q.divisor
  have hH : S H := .inl rfl
  have hR' : S R := .inr (.inl rfl)
  have h (D : Divisor W)
      (hd : D ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W))) : S D ∨ D = L := by
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image] at hd
    rcases hd with (rfl|rfl)|⟨Q,hQ,rfl⟩
    · exact .inl hH
    · exact .inr rfl
    exact .inl (.inr (.inr ⟨Q,hQ,rfl⟩))
  have h1 : 1 ≤ p H H := by
    rw [show p H H = _ from square_row hw I H]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n+2)) hv
  have h₂ : |p H R| ≤ ((n+2).factorial:ℝ)*C := by
    rw [abs_of_nonneg (section_row hw hp I hn hn hRsec),show p H R = _ from row_slice hw I H R]
    exact mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
  have hrr : 0 ≤ p R R := section_row hw hp I hn hr hRsec
  have he (D) (hd : S D) : 0 ≤ p D (R+D) ∧ |p H D| ≤ ((n+2).factorial:ℝ)*C := by
    rcases hd with rfl|rfl|⟨Q,hQ,rfl⟩
    · refine ⟨?_,?_⟩
      · rw [map_add]
        exact add_nonneg (section_row hw hp I hn hn hRsec) (zero_le_one.trans h1)
      rw [abs_of_nonneg (zero_le_one.trans h1),show p D D = _ from square_row hw I D]
      exact mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)
    · exact ⟨by rw [map_add]; exact add_nonneg hrr hrr,h₂⟩
    refine ⟨(hE Q hQ).2,?_⟩
    rw [show p H Q.divisor = _ from row_slice hw I H Q.divisor,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hE Q hQ).1 (Nat.cast_nonneg _)
  refine translate_estimates p H R (row_comm hw I H) hH hR' (fun X Y hx hy => ?_)
    hR A B (h A ha) (h B hb)
  exact pair_estimate p H R (row_comm hw I H) (hodge_upper hw hp I hh hc h1) hrr h₂ X Y
    (he X hx).1 (he X hx).2 (he Y hy).1 (he Y hy).2


end BCHM.Bounded.Index.Orders
end
