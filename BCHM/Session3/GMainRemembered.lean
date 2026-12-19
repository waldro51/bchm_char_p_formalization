module
public import BCHM.Session3.GMainTerminal
import BCHM.Session3.GStepsBalanced
import BCHM.Session3.GStepsCenter
import BCHM.Session2.Lower
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.OpenDiscrepancy
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! The orders saved during the pencil steps determine the residual
divisors on the new chart. The restriction of its closed point and the
prescribed values follow by passing to stalks at the old character. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {T X : Variety k}
    {Y Z : Chart T} {M : Marks Z} {I : Finset T.F} {t : ℚ} {n : ℕ} {f : Fin n → T.F}
    {B : Divisor Y.Y}

private theorem residual_of_orders (Y : Chart T) (g : T.F) (hg : g ≠ 0)
    (ho : ∀ P, 0 ≤ ord P (Y.ι g)) :
    ∃ L : Divisor Y.Y, Residual Y g L ∧ L Y.S = 0 ∧
      ∀ P, P ≠ Y.S → L P = (ord P (Y.ι g) : ℝ) := by
  obtain ⟨A,hA,_⟩ := principalExists _ ((map_ne_zero Y.ι).mpr hg)
  let L := A-Y.v g • Y.S.divisor
  have hL : L Y.S = 0 := by simp [L,hA.2,Chart.v,Prime.divisor]
  have h₁ (P) (hp : P ≠ Y.S) : L P = (ord P (Y.ι g) : ℝ) := by
    simp [L,hA.2,Prime.divisor,Ne.symm hp]
  refine ⟨L,⟨fun P => ?_,by rw [show L + Y.v g • Y.S.divisor = A from sub_add_cancel _ _]; exact hA⟩,
    hL,h₁⟩
  by_cases hp : P = Y.S
  · rw [hp,hL]; exact le_rfl
  · rw [h₁ P hp];exact Int.cast_nonneg (ho P)

set_option maxHeartbeats 1500000 in
theorem MarkOrders.pair
    (h : MarkOrders M I t f Y.ι B)
    (hd : Dlt Y.K B) (hS : B Y.S = 1) (hu : ∀ P, B P = 1 → P = Y.S)
    (hi : I.Nonempty) (hq : Y.Q Y.v Y.q) :
    MarkedPair Y M I t := by
  choose H hh hzero he using fun i =>
    residual_of_orders Y _ (M.regular i).2 (h.marks i)
  choose G hg hg0 hge using fun i =>
    residual_of_orders Y _ (h.general i).2.1 (h.general i).2.2
  have val (i) : Y.v (f i) = idealOrder I Y.v := by
    apply le_antisymm _ (Y.span_order hq (h.general i).1 (h.general i).2.1)
    obtain ⟨g,hg⟩ := hi
    refine le_csInf ⟨_,g,hg,(h.generators g hg).1,rfl⟩ ?_
    rintro _ ⟨r,hr,_,rfl⟩
    exact Int.cast_le.mpr (h.minimum _ hS i r hr)
  let V := Y.S.divisor + (∑ i, (M.e i : ℝ) • H i) + ((t:ℝ)/n) • ∑ i, G i
  have h₀ : V Y.S = 1 := by
    simp [V,Finsupp.finsetSum_apply,hzero,hg0,Prime.divisor]
  have h₁ (P) (hp : P ≠ Y.S) :
      V P = (∑ i, (M.e i : ℝ) * (ord P (Y.ι (M.f i)) : ℝ)) +
        ((t:ℝ)/n) * ∑ i, (ord P (Y.ι (f i)) : ℝ) := by
    simp [V,Finsupp.finsetSum_apply,Prime.divisor,Ne.symm hp,fun i => he i P hp,
      fun i => hge i P hp]
  have hle : V ≤ B := by
    intro P
    by_cases hs : P = Y.S
    · rw [hs,h₀,hS]
    · rw [h₁ P hs]
      exact h.bound _ (mt (hu P) hs)
  refine ⟨H,n,f,G,hh,h.length,fun i => ⟨(h.general i).1,val i,hg i⟩,
    Comparison.Floors.plt Y.data.1 hd V (fun P => ?_) hle Y.S
      (fun P hP => (hle P).trans_lt (lt_of_le_of_ne (hd.1.2.bound P) (mt (hu P) hP)))⟩
  by_cases hs : P = Y.S
  · rw [hs,h₀]; exact zero_le_one
  rw [h₁ P hs]
  refine add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg ?_ (Int.cast_nonneg (h.marks i P))))
    (mul_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ =>
      Int.cast_nonneg ((h.general i).2.2 P)))
  · exact_mod_cast M.effective i
  · exact_mod_cast h.positive.le

private theorem positive_at_image {U V : Variety k} (d : Modification U V)
    (hu : IsNormal U.S) (P : Prime U) {z : V.S} (hz : d.f P.val = z)
    (x : V.S.presheaf.stalk z) (hx : ¬ IsUnit x)
    {g : V.F} (hg : g ≠ 0) (he : germ V z x = g) :
    0 < (ord P (d.pull g) : ℝ) := by
  subst z
  have hmap : germ U P.val (d.f.stalkMap P.val x) = d.pull g :=
    (d.pull_stalk P.val x).trans (congrArg d.pull he)
  have hn : d.f.stalkMap P.val x ≠ 0 := by
    intro h
    exact (map_ne_zero d.pull).mpr hg (by rw [← hmap,h]; simp [germ])
  have hc : Center U (fun f => (ord P f:ℝ)) P.val :=
    center_of_prime_order hu P one_pos (fun u => (one_mul _).symm)
  rw [← hmap]
  exact (hc _ hn).2.mpr (fun h => hx ((isUnit_map_iff (d.f.stalkMap P.val).hom x).mp h))

namespace CoordinateGraph.MarkedOpen
variable {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {χ : T.F → k} {D : G.MarkedOpen χ}
    (R : Saved D M I t f Y.K Y.S Y.ι)

include R in
theorem Saved.old_orders (P : Prime Y.Y) (g : T.F) :
    ord P (Y.ι g) = ord (Open.prime R.i P)
      ((Resolution.compose G.b R.d).pull (Z.a.pull.symm (Z.ι g))) := by
  have := Open.dominant R.i
  rw [R.field]
  exact ord_dominantFunctionFieldMap_of_isOpenImmersion R.i _ _

include R in
theorem Saved.old_ring : Z.A ⊆ Y.A := by
  intro g hg
  have ht := Y.data.2.2.2.2.2.2.1.2.1
  have hy := Y.data.2.1.1.2.1.1
  right
  intro P _
  obtain ⟨Q,hQ⟩ := (Y.a.primeOver ht P).exists
  simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero]
  rw [← Y.a.ord_pull ht hy Q P hQ,Y.a.pull.apply_symm_apply,R.old_orders]
  obtain ⟨x,hx⟩ := pullRegularGerm (Resolution.compose G.b R.d)
    Z.data.2.2.2.2.2.2.1.2.1 ⊤ (R.i Q.val) trivial (Z.a.pull.symm (Z.ι g)) (by
      intro J hJ
      rcases hg with h|h
      · simp [h,ord]
      · simpa using h J hJ)
  rw [← hx,ord]
  by_cases hn : x = 0
  · simp [hn]
  exact Scheme.ord_algebraMap_nonneg hn

include R in
theorem Saved.positive (hc : BadCharacter Z χ) (g : T.F)
    (hg : g ∈ Z.m) (hne : g ≠ 0) : 0 < Y.v g := by
  obtain ⟨_,x,hx,he⟩ := hg
  rw [Chart.v,R.old_orders]
  exact positive_at_image (Resolution.compose G.b R.d) R.normal (Open.prime R.i Y.S)
    ((congrArg G.b.f R.centre).trans (D.image hc)) x hx
    ((map_ne_zero Z.a.pull.symm).mpr ((map_ne_zero Z.ι).mpr hne)) he

include R in
theorem Saved.prescribed (g : T.F) (hg : g ∈ Z.C) (hF : Z.ι g ∈ G.G)
    (hne : g - scalar T (χ g) ≠ 0) : 0 < Y.v (g - scalar T (χ g)) := by
  have hreg := D.regular g hF
  have : Nonempty D.V := ⟨⟨D.z,D.mem⟩⟩
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne G.normal D.V (G.fieldMap g)
    (fun P hP => by
      rcases hreg with h|h
      · simp [h,ord]
      · simpa using h P hP)
  have hconst : G.fieldMap (scalar T (χ g)) = scalar G.Z (χ g) := by
    change G.b.pull (Z.a.pull.symm (Z.ι _)) = _
    rw [Z.const,show Z.a.pull.symm (scalar Z.Y (χ g)) = scalar Z.W (χ g)
      from Z.a.pull.symm_apply_eq.mpr (Z.a.pull_constants _).symm]
    exact G.b.pull_constants _
  let c := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ G.Z.toSpec.appTop) (χ g)
  let x := G.Z.S.presheaf.germ D.V D.z D.mem s - G.Z.S.presheaf.germ ⊤ D.z trivial c
  have he : germ G.Z D.z x = G.fieldMap (g - scalar T (χ g)) := by
    unfold x
    rw [germ,map_sub,map_sub,hconst,G.Z.S.algebraMap_germ_eq_germToFunctionField D.mem,
      G.Z.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _),hs]
    rfl
  have := Open.dominant R.i
  rw [Chart.v,R.field]
  change 0 < (ord Y.S (dominantFunctionFieldMap R.i _) : ℝ)
  rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  exact positive_at_image R.d R.normal (Open.prime R.i Y.S) R.centre x
    (D.values g hg x he) ((map_ne_zero G.fieldMap).mpr hne) he

def reindex (Z : Chart T) (A : Chart Z.Y) : Chart T :=
  ⟨A.Y,A.W,A.a,A.affine,A.K,A.S,A.data,A.q,A.slope,A.D,A.image,
    Z.ι.trans A.ι,fun c => (congrArg A.ι (Z.const c)).trans (A.const c),A.w,A.closed,A.onFloor⟩

theorem inverse_on_reindex (A : Chart Z.Y)
    (h : ∃ s ∈ Complement Z.a Z.D, s ≠ 0 ∧ s ∈ A.A ∧ s⁻¹ ∈ A.A ∧
        A.C = Invert (Complement Z.a Z.D) s) :
    ∃ s ∈ Z.C, s ≠ 0 ∧ s ∈ (reindex Z A).A ∧ s⁻¹ ∈ (reindex Z A).A ∧
      (reindex Z A).C = Invert Z.C s := by
  obtain ⟨s,hs,hne,ha,hi,he⟩ := h
  obtain ⟨u,rfl⟩ := Z.ι.surjective s
  refine ⟨u,hs,(map_ne_zero _).mp hne,ha,?_,?_⟩
  · change Z.ι u⁻¹ ∈ A.A
    rwa [map_inv₀]
  · ext x
    change Z.ι x ∈ A.C ↔ ∃ m : ℕ, Z.ι (u^m*x) ∈ Complement Z.a Z.D
    rw [he]
    simp [Invert]

attribute [local instance] Variety.scalars

private theorem chart_sub_constant (Y : Chart T) {g : T.F}
    (h : g ∈ Y.A) (c : k) : g - scalar T c ∈ Y.A := by
  obtain ⟨J,hJ⟩ := (chartBase Y).1
  rw [hJ] at h ⊢
  exact Subring.sub_mem _ h (Subring.subset_closure (.inl ⟨c,rfl⟩))

private theorem to_point (hu : ∀ {f}, f ∈ Y.A → f ∉ Y.m → Y.v f = 0)
    {g : T.F} (hg : g ∈ Y.A) (hp : g ≠ 0 → 0 < Y.v g) : g ∈ Y.m := by
  by_cases h : g = 0
  · exact ⟨hg,0,not_isUnit_zero,by simp [germ,h]⟩
  exact by_contra fun hf => (hp h).ne' (hu hg hf)

include R in
theorem Saved.point (hc : BadCharacter Z χ)
    (hu : ∀ {f}, f ∈ Y.A → f ∉ Y.m → Y.v f = 0)
    (hr : ∀ f ∈ Z.A, ∃ c : k, f - scalar T c ∈ Z.m)
    (hid : (1:T.F) ∉ Y.m ∧ (∀ x ∈ Y.m, ∀ y ∈ Y.m, x - y ∈ Y.m) ∧
      ∀ x ∈ Y.A, ∀ y ∈ Y.m, x*y ∈ Y.m) :
    Z.m = Z.A ∩ Y.m := by
  have hin : Z.m ⊆ Y.m := fun g hg =>
    to_point hu (R.old_ring hg.1) (R.positive hc g hg)
  refine Set.Subset.antisymm (fun _ hg => ⟨hg.1,hin hg⟩) ?_
  rintro g ⟨ha,hm⟩
  obtain ⟨c,hc⟩ := hr g ha
  by_cases h : c = 0
  · simpa [h,scalar] using hc
  have hY : scalar T c ∈ Y.m := sub_sub_cancel g (scalar T c) ▸ hid.2.1 g hm _ (hin hc)
  have hi : scalar T c⁻¹ ∈ Y.A := by
    obtain ⟨E,hE⟩ := (chartBase Y).1
    rw [hE]
    exact Subring.subset_closure (.inl ⟨c⁻¹,rfl⟩)
  exact (hid.1 (by simpa [scalar,h] using hid.2.2 _ hi _ hY)).elim

include R in
theorem Saved.marked (hu : ∀ {f}, f ∈ Y.A → f ∉ Y.m → Y.v f = 0)
    {g : T.F} (hg : g ∈ Z.C) (hF : Z.ι g ∈ G.G) (hy : g ∈ Y.A) :
    g - scalar T (χ g) ∈ Y.m :=
  to_point hu (chart_sub_constant Y hy _) (R.prescribed g hg hF)

end CoordinateGraph.MarkedOpen
end BCHM.Graphs
end
