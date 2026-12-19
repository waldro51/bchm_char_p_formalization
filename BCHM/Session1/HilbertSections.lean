module

public import BCHM.Session1.HilbertSeries
public import BCHM.Session1.BBAffine
public import BCHM.Session5.Generation
import BCHM.Session5.AmpleSums
import BCHM.Session1.ChartClearing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Multiplication and generation of the absolute section spaces. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Pointwise
universe u
namespace BCHM.Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {H : Divisor X} {π : X.S ⟶ U.S}

def sections (H : Divisor X) (n : ℕ) : Submodule k X.F :=
  Submodule.span k {z : X.F | IsSection H ⊤ n z}

lemma sections_mul (H : Divisor X) (i j : ℕ) :
    sections H i * sections H j ≤ sections H (i+j) := by
  rw [sections, sections, Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact sectionMul H ⊤ i j x y hx hy

private lemma grows {a b : ℕ} {s t : X.F} {x : X.S}
    (hs : GeneratesAt H a s x) (ht : GeneratesAt H b t x) :
    GeneratesAt H (a+b) (s*t) x := by
  obtain ⟨hs,W,hw,h⟩ := hs
  obtain ⟨ht,V,hv,g⟩ := ht
  refine ⟨mul_ne_zero hs ht, W ⊓ V, ⟨hw,hv⟩, fun P hp => ?_⟩
  rw [ord,Scheme.ord_mul hs ht, Int.cast_add,Nat.cast_add,add_mul]
  change (ord P s : ℝ) + (ord P t : ℝ) + _ = _
  linarith [h P hp.1,g P hp.2]

private lemma advance {a b r : ℕ} (hr : Residues.Frame H ⊤ r)
    (hab : a ≤ b) (j : ℕ) (x : X.S) {s : X.F} (hs : IsSection H ⊤ (a*r+j) s)
    (hg : GeneratesAt H (a*r+j) s x) :
    ∃ t, IsSection H ⊤ (b*r+j) t ∧ GeneratesAt H (b*r+j) t x := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨s,hs,hg⟩
  | succ b _ ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨w,hw,hw'⟩ := hr x trivial
    rw [show (b+1)*r+j = b*r+j+r by ring]
    exact ⟨u*w,sectionMul H _ _ _ _ _ hu hw,grows hu' hw'⟩

private lemma multiples {r : ℕ} (hr : Residues.Frame H ⊤ r)
    (n : ℕ) : Residues.Frame H ⊤ (n*r) := by
  intro x _
  have ⟨s,hs,hg⟩ := Residues.frameZero H ⊤ x trivial
  simpa using advance hr (Nat.zero_le n) 0 x (by simpa using hs : IsSection H ⊤ (0*r+0) s)
    (by simpa using hg)

private lemma consecutive_frames (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hc : Cartier H) (ha : Ample π H) :
    ∃ d > 0, Residues.Frame H ⊤ d ∧ Residues.Frame H ⊤ (d+1) := by
  obtain ⟨m,hm,ha⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using hc⟩) ha
  obtain ⟨a,ha',h⟩ := BB.affinePower hu ha
  let r := a*m
  have hr : 0 < r := mul_pos ha' hm
  have hr' : Residues.Frame H ⊤ r := by
    intro x _
    obtain ⟨s,V,hx,_,hs,_,he⟩ := h.2 x
    refine ⟨s, ?_, ?_⟩
    · simpa [IsSection, ← mul_smul, Finsupp.smul_apply, nsmul_eq_mul, r, mul_assoc] using hs
    · simpa [GeneratesAt, ← mul_smul, Finsupp.smul_apply, nsmul_eq_mul, r, mul_assoc] using
        (he x).mp hx
  have har : AmpleCartier π (r • H) := by
    rw [show r = a*m from rfl,mul_smul]
    exact Session5.natAmpleCartier ha ha'
  have := IsAffine.of_isIso U.toSpec
  let V : U.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  choose b w B hb _ hs hg using fun x => local_section hx hc har V x trivial
  have := X.compact
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (B x : Set X.S)) (fun x => (B x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hb x⟩)
  let l := T.sup b + 1
  refine ⟨l*r,mul_pos (Nat.succ_pos _) hr,multiples hr' l,fun x _ => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  have hby : b y ≤ l := (Finset.le_sup (f := b) hy).trans (Nat.le_succ _)
  have e : H + b y • r • H = (b y*r+1) • H := by rw [add_smul, one_smul, ← mul_smul, add_comm]
  have hsy : IsSection (H+b y • r • H) ⊤ 1 (w y) := hs y
  have hgy := hg y x hxy
  rw [e] at hsy hgy
  exact advance hr' hby 1 x (s := w y)
    (by simpa [IsSection,Finsupp.smul_apply,nsmul_eq_mul] using hsy)
    (by simpa [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul] using hgy)

private lemma all_frames {d : ℕ} (hd : 0 < d) (h : Residues.Frame H ⊤ d)
    (g : Residues.Frame H ⊤ (d+1)) : ∀ᶠ n : ℕ in atTop, Residues.Frame H ⊤ n := by
  filter_upwards [eventually_ge_atTop (d*d)] with n hn
  have he : d ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr hn
  have e : n = (n/d-n%d)*d+(n%d)*(d+1) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
    have hle := Nat.mul_le_mul_right d ((Nat.mod_lt n hd).le.trans he)
    have := Nat.div_add_mod' n d
    omega
  rw [e]
  intro x hx
  obtain ⟨s,hs,hg⟩ := multiples h (n/d-n%d) x hx
  obtain ⟨t,ht,hg'⟩ := multiples g (n%d) x hx
  exact ⟨s*t,sectionMul H _ _ _ _ _ hs ht,grows hg hg'⟩

theorem eventual_frames (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hc : Cartier H) (ha : Ample π H) : ∀ᶠ n : ℕ in atTop, Residues.Frame H ⊤ n := by
  obtain ⟨d,hd,h,g⟩ := consecutive_frames hx hu hc ha
  exact all_frames hd h g

lemma sections_finite (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (H : Divisor X) (j : ℕ) : (sections H j).FG := by
  have := IsAffine.of_isIso U.toSpec
  let V : U.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have : Nonempty (π ⁻¹ᵁ V.1) := ⟨⟨genericPoint X.S,trivial⟩⟩
  obtain ⟨n,G,hg,h⟩ := (Residues.generation hπ hx V
    (Residues.frameZero H _) j).1
  refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n,G,le_antisymm ?_ ?_⟩
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact hg i
  · refine Submodule.span_le.mpr fun t ht => ?_
    obtain ⟨a,rfl⟩ := h t ht
    apply Submodule.sum_mem
    intro i _
    let f := (Scheme.ΓSpecIso (.of k)).inv ≫ U.toSpec.appTop
    have : IsIso U.toSpec.appTop := inferInstanceAs (IsIso (U.toSpec.app ⊤))
    have : IsIso f := by unfold f; infer_instance
    obtain ⟨c,hc⟩ := (ConcreteCategory.bijective_of_isIso f).surjective (a i)
    have he : Residues.scalar π V.1 (a i) = algebraMap k X.F c := by
      rw [← hc]
      change X.S.germToFunctionField ⊤ (π.appTop (U.toSpec.appTop
        ((Scheme.ΓSpecIso (.of k)).inv c))) =
          X.S.germToFunctionField ⊤ (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
      rw [← hπ.2,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
    rw [he,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private lemma frame_period (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) {d : ℕ} (h : Residues.Frame H ⊤ d) :
    Series.Period (sections H) d := by
  have := IsAffine.of_isIso U.toSpec
  let V : U.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have : Nonempty (π ⁻¹ᵁ V.1) := ⟨⟨genericPoint X.S,trivial⟩⟩
  obtain ⟨M,hM⟩ := (Residues.generation hπ hx V h 0).2
  refine ⟨M, fun m hm => Submodule.span_le.mpr fun t ht => ?_⟩
  obtain ⟨l,f,g,hfg,rfl⟩ := hM m hm t ht
  exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul
    (Submodule.subset_span (hfg i).1) (Submodule.subset_span (hfg i).2)

theorem sections_polynomial (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (hc : Cartier H) (ha : Ample π H) :
    (∃ r > 0, Series.Powers (sections H) r) ∧
    ∃ P : Polynomial ℚ, ∀ᶠ m : ℕ in atTop,
      P.eval (m : ℚ) = Module.finrank k (sections H m) := by
  obtain ⟨d,hd,h,g⟩ := consecutive_frames hx hu hc ha
  obtain ⟨r,hr,hh,hh'⟩ := Series.consecutive_powers (sections_mul H) hd
    (frame_period hx hu hπ h) (frame_period hx hu hπ g)
  refine ⟨⟨r,hr,hh⟩,Series.polynomial_of_powers (sections_mul H)
    (sections_finite hx hu hπ H) ?_ hr hh hh'⟩
  filter_upwards [all_frames hd h g] with n hn
  obtain ⟨s,hs,hg⟩ := hn (genericPoint X.S) trivial
  exact ⟨s,Submodule.subset_span hs,hg.1⟩

end BCHM.Session1
