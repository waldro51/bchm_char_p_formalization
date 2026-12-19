module

public import BCHM.Session1.BBAffine
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Twisting by large multiples of an ample Cartier divisor. Cutting the
affine chart down to a basic open makes the generation locus affine, too.
This argument does not require a numerical criterion of ampleness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {D H : Divisor X}

private lemma strict_clear {V W : X.S.Opens} (D H : Divisor X) (f g : X.F)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hc : ∀ P : Prime X, P.val ∈ V → 0 ≤ (ord P f : ℝ) + D P)
    (hz : ∀ P : Prime X, P.val ∈ V → (ord P g : ℝ) + H P = 0)
    (hp : ∀ P : Prime X, P.val ∈ W → P.val ∉ V → 0 < (ord P g : ℝ) + H P) :
    ∀ᶠ j : ℕ in atTop, ∀ P : Prime X, P.val ∈ W →
      0 ≤ (ord P (f*g^j) : ℝ) + (D+j • H) P ∧
      ((ord P (f*g^j) : ℝ) + (D+j • H) P = 0 ↔ P.val ∈ V ∧ (ord P f : ℝ) + D P = 0) := by
  obtain ⟨n,hn⟩ := clear_poles D H f g hf hg hc hz hp
  have he (j : ℕ) (P : Prime X) :
      (ord P (f*g^j) : ℝ) + (D+j • H) P =
        (ord P f : ℝ) + D P + j * ((ord P g : ℝ) + H P) := by
    simp only [ord,Scheme.ord_mul hf (pow_ne_zero _ hg),Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    ring
  filter_upwards [eventually_gt_atTop n] with j hj
  intro P hw
  rw [he]
  by_cases h : P.val ∈ V
  · simpa [hz P h,h] using hc P h
  · have hn' := hn P hw
    rw [he] at hn'
    have ht := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) (hp P hw h)
    have hg : 0 < (ord P f : ℝ) + D P + j * ((ord P g : ℝ) + H P) := by linarith
    exact ⟨hg.le,fun e => (hg.ne' e).elim,fun p => (h p.1).elim⟩

private lemma basic_dense_at (hx : IsNormal X.S) {A L : X.S.Opens} (q : Γ(X.S,A))
    {x y : X.S} (hqx : x ∈ X.S.basicOpen q) (hy : y ∈ L) (ha : y ∈ A)
    (h : ∀ P : Prime X, P.val ∈ L → P.val ∈ X.S.basicOpen q) :
    y ∈ X.S.basicOpen q := by
  have : Nonempty A := ⟨⟨y,ha⟩⟩
  let t := X.S.germToFunctionField A q
  have ht : t ≠ 0 := by
    have hxA := X.S.basicOpen_le q hqx
    unfold t
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hxA]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen q x hxA).mp hqx).ne_zero
  have he (P : Prime X) (hp : P.val ∈ L) : ord P t = 0 := by
    have h' := X.S.basicOpen_le q (h P hp)
    unfold t
    rw [ord,← X.S.algebraMap_germ_eq_germToFunctionField h']
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen q P.val h').mp (h P hp))
  obtain ⟨u,hu,hut⟩ := germ_unit_of_order_zero hx hy t ht he
  have eq : X.S.presheaf.germ A y ha q = u :=
    FaithfulSMul.algebraMap_injective _ X.S.functionField
      ((X.S.algebraMap_germ_eq_germToFunctionField ha q).trans hut.symm)
  exact (X.S.mem_basicOpen q y ha).mpr (eq.symm ▸ hu)

lemma eventual_chart (hx : IsNormal X.S) (hc : Cartier D)
    (h : BB.AffineSystem H) (x : X.S) {Z : X.S.Opens} (hzx : x ∈ Z) :
    ∃ V : X.S.Opens, x ∈ V ∧ V ≤ Z ∧ ∀ᶠ m : ℕ in atTop, ∃ t : X.F, BB.Chart (D + m • H) t V := by
  obtain ⟨s,A,hxA,hs,hsec,ha,hA⟩ := h.2 x
  obtain ⟨u,hu,hu',W,hw,hw'⟩ := chart_section hx hc ha hxA
  obtain ⟨q,hq,hxq⟩ := ha.exists_basicOpen_le (V := W ⊓ Z) ⟨x,hw,hzx⟩ hxA
  obtain ⟨g,hg,hz,hp⟩ := basic_boundary hx q x hxq
  obtain ⟨b,hb⟩ := (strict_clear (V := X.S.basicOpen q) (W := A) D 0 u g hu' hg
    (fun P hp => hu P (X.S.basicOpen_le q hp)) (fun P hp => by simp [hz P hp])
    (fun P hP hq => by simp [hp P hP hq])).exists
  simp only [smul_zero,add_zero] at hb
  let w := u*g^b
  have hn := mul_ne_zero hu' (pow_ne_zero b hg)
  have he (P : Prime X) (hP : P.val ∈ A) : (ord P s : ℝ) + H P = 0 := by
    obtain ⟨_,L,hl,hl'⟩ := (hA _).mp hP
    simpa using hl' P hl
  have ht := strict_clear (V := A) (W := ⊤) D H w s hn hs
    (fun P hp => (hb P hp).1) he (fun P hp hP => by
      simpa using generator_boundary hs hsec P hp (fun g => hP ((hA _).mpr g)))
  refine ⟨X.S.basicOpen q,hxq,fun _ h => (hq h).2,?_⟩
  filter_upwards [ht] with m hm
  have h0 := mul_ne_zero hn (pow_ne_zero m hs)
  have heq (P : Prime X) :
      (ord P (w*s^m) : ℝ) + (D+m • H) P = 0 ↔ P.val ∈ X.S.basicOpen q := by
    rw [(hm P trivial).2]
    refine ⟨fun h => ((hb P h.1).2.mp h.2).1,fun h => ?_⟩
    have hp := X.S.basicOpen_le q h
    exact ⟨hp,(hb P hp).2.mpr ⟨h,by simpa using hw' P (hq h).1⟩⟩
  refine ⟨_,h0,(unroundedSectionTest _ _ _ _ h0).mpr (fun P hp => ?_),ha.basicOpen q,?_⟩
  · simpa using (hm P hp).1
  intro y
  refine ⟨fun hy => ⟨h0,_,hy,fun P hp => by simpa using (heq P).mpr hp⟩,?_⟩
  rintro ⟨_,L,hl,hl'⟩
  have hL (P : Prime X) (hp : P.val ∈ L) := (heq P).mp (by simpa using hl' P hp)
  have hy : y ∈ A := (hA _).mpr ⟨hs,L,hl,fun P hp => by
    simpa using he P (X.S.basicOpen_le q (hL P hp))⟩
  exact basic_dense_at hx q hxq hl hy hL

namespace Kleiman

/-- A single exponent suffices for an affine covering because the
neighbourhood in eventual_chart is independent of the exponent. -/
theorem start_system (hx : IsNormal X.S) (hc : Cartier D) (h : BB.AffineSystem H) :
    ∃ b : ℕ, BB.AffineSystem (D + b • H) := by
  choose V hv _ hg using fun x => eventual_chart hx hc h x (Z := ⊤) trivial
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  obtain ⟨m,hm,hg⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (s.eventually_all.mpr (fun x _ => hg x))).exists
  refine ⟨m,cartier_add hc (h.power hm).1,fun x => ?_⟩
  obtain ⟨y,hy,hx'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  obtain ⟨t,ht⟩ := hg y hy
  exact ⟨t,V y,hx',ht⟩

end Kleiman
end BCHM.Session1
end
