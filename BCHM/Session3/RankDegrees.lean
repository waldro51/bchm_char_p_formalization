module
public import BCHM.Session3.RankSpecial
import BCHM.Session1.FrameRelations
import BCHM.Session1.CurveBounds
public import BCHM.Session2.FoundationsFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a line bundle on a family parametrized by an irreducible base,
the sign of its degree on a fixed curve cannot change from strictly
positive to strictly negative. Taking complements of tensor powers
against fixed divisors then proves equality of the degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeAmple Stacks.RelativeVeryAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open Stacks.RelativeAmpleBaseChange (pullbackModuleCompIso pullbackModuleCongr)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
    {V T : Scheme.{u}} {p : V ⟶ X.S} {t : V ⟶ T} {d : T ⟶ Spec (.of k)}

def split_iso {S : Scheme.{u}} (a : X.S ⟶ S) {L M N : S.Modules}
    [IsInvertibleModule S L] {D H : Divisor X} (hx : IsNormal X.S)
    (hd : Cartier D) (hh : Cartier H) (e : tensorModules S L N ≅ M)
    (i : pullbackModule a L ≅ sheaf hx D) (j : pullbackModule a M ≅ sheaf hx H) :
    pullbackModule a N ≅ sheaf hx (H + -D) :=
  cancel_tensor (M := pullbackModule a L)
    (complement_baseChange a e (Iso.refl _) j ≪≫ (sum_iso hx hh hd).symm ≪≫
      tensorModulesMapIso X.S i.symm (Iso.refl _))

def on_section (a : X.S ⟶ V) (ha : a ≫ p = 𝟙 _) (L : X.S.Modules) :
    pullbackModule a (pullbackModule p L) ≅ L :=
  (pullbackModuleCompIso a p L).symm ≪≫ pullbackModuleCongr ha L ≪≫
    (Scheme.Modules.pullbackId X.S).app L

theorem minus_degree (hx : IsNormal X.S) (C : Curve X) {D H : Divisor X}
    (hd : Cartier D) (hh : Cartier H) : degree C (H + -D) = degree C H - degree C D := by
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using
    linearDegree hx C H D (-1) (realCartier hh) (realCartier hd)

variable [LocallyOfFiniteType d] (sq : IsPullback p t X.toSpec d)
    [IrreducibleSpace T] [AlgebraicGeometry.IsNoetherian T]

set_option maxHeartbeats 800000 in
theorem compatible_signs (hopen : FibreOpen.{u}) (hx : IsNormal X.S)
    (L : V.Modules) [IsInvertibleModule V L] (C : Curve X)
    (x y : closedPoints T) {D E : Divisor X} (hd : Cartier D) (he : Cartier E)
    (i : pullbackModule (sectionAt sq x) L ≅ sheaf hx D)
    (j : pullbackModule (sectionAt sq y) L ≅ sheaf hx E)
    (hpos : 0 < degree C D) : 0 ≤ degree C E := by
  by_contra! hneg
  have h₀ := Foundations.Rational.zero_cartier X
  have := inv_sheaf hx h₀
  have : IsInvertibleModule V (pullbackModule p (sheaf hx 0)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback p (sheaf hx 0)
  obtain ⟨N,hN,⟨e⟩⟩ := complement_exists L (pullbackModule p (sheaf hx 0))
  have inv (z : closedPoints T) {G : Divisor X} (hg : Cartier G)
      (u : pullbackModule (sectionAt sq z) L ≅ sheaf hx G) :
      Nonempty (pullbackModule (sectionAt sq z) N ≅ sheaf hx (0 + -G)) :=
    ⟨split_iso _ hx hg h₀ e u (on_section _ (sectionAt_fst sq z) _)⟩
  obtain ⟨A,ha,hA⟩ := curve_sign_locus sq hopen hx L C
  obtain ⟨B,hb,hB⟩ := curve_sign_locus sq hopen hx N C
  have h₁ : x.val ∈ A := (hA x D hd i).mpr hpos
  have h₂ : y.val ∈ B := by
    obtain ⟨u⟩ := inv y he j
    rw [hB y _ (cartier_add h₀ (cartier_neg he)) u,minus_degree hx C he h₀,degree_zero hx]
    exact sub_pos.mpr hneg
  have := LocallyOfFiniteType.jacobsonSpace d
  obtain ⟨w,hw,hcl⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter ha hb ⟨_,h₁⟩ ⟨_,h₂⟩) (ha.inter hb).isLocallyClosed
  let z : closedPoints T := ⟨w,hcl⟩
  let M := pullbackModule (sectionAt sq z) L
  have : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M :=
    stacksIsInvertible X.S M
  obtain ⟨G,hg,⟨u⟩⟩ := divisor_of_invertible hx M
  obtain ⟨v⟩ := inv z hg u
  have hp := (hA z G hg u).mp hw.1
  have hn := (hB z _ (cartier_add h₀ (cartier_neg hg)) v).mp hw.2
  rw [minus_degree hx C hg h₀,degree_zero hx] at hn
  exact hp.not_ge (sub_pos.mp hn).le

def specialize_power (hx : IsNormal X.S) {L : V.Modules} [IsInvertibleModule V L]
    (a : X.S ⟶ V) {D : Divisor X} (hd : Cartier D)
    (i : pullbackModule a L ≅ sheaf hx D) (n : ℕ) (hn : 0 < n) :
    pullbackModule a (tensorPowModule V L (n : ℤ)) ≅ sheaf hx (n • D) := by
  have := inv_sheaf hx hd
  exact pullbackTensorPowModuleIso a L n ≪≫ tensorPowModuleIsoOfIso X.S _ _ i n ≪≫
    powerIso hx _ hd n hn

theorem scaled_degree (hx : IsNormal X.S) (C : Curve X) {D H : Divisor X}
    (hd : Cartier D) (hh : Cartier H) (n : ℕ) :
    degree C (H + n • D) = degree C H + (n : ℝ) * degree C D := by
  simpa only [Nat.cast_smul_eq_nsmul] using
    linearDegree hx C H D (n : ℝ) (realCartier hh) (realCartier hd)

theorem degree_multiple (hx : IsNormal X.S) (C : Curve X) {D : Divisor X}
    (hd : Cartier D) (n : ℕ) : degree C (n • D) = (n : ℝ) * degree C D := by
  simpa only [Nat.cast_smul_eq_nsmul] using degree_smul hx C (realCartier hd) (n : ℝ)

set_option maxHeartbeats 800000 in
theorem compare_sections (hopen : FibreOpen.{u}) (hx : IsNormal X.S)
    (L : V.Modules) [IsInvertibleModule V L] (C : Curve X)
    {H : Divisor X} (hh : Cartier H) (hc : 0 < degree C H)
    (x y : closedPoints T) {D E : Divisor X} (hd : Cartier D) (he : Cartier E)
    (i : pullbackModule (sectionAt sq x) L ≅ sheaf hx D)
    (j : pullbackModule (sectionAt sq y) L ≅ sheaf hx E) :
    degree C E ≤ degree C D := by
  by_contra! h
  have hδ := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (degree C H / (degree C E - degree C D))
  have hn' : 0 < n := Nat.cast_pos.mp ((div_pos hc hδ).trans hn)
  let G := H + n • D
  have hg : Cartier G := cartier_add hh (multiple_cartier _ hd n)
  have := inv_sheaf hx hg
  let M := tensorPowModule V L (n : ℤ)
  have : IsInvertibleModule V M := isInvertibleModule_tensorPowModule _ _ _
  have : IsInvertibleModule V (pullbackModule p (sheaf hx G)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback p (sheaf hx G)
  obtain ⟨N,hN,⟨e⟩⟩ := complement_exists M (pullbackModule p (sheaf hx G))
  have hd' := multiple_cartier _ hd n
  have he' := multiple_cartier _ he n
  let i' := split_iso _ hx hd' hg e (specialize_power hx _ hd i n hn')
    (on_section _ (sectionAt_fst sq x) _)
  let j' := split_iso _ hx he' hg e (specialize_power hx _ he j n hn')
    (on_section _ (sectionAt_fst sq y) _)
  have hp : 0 < degree C (G + -(n • D)) := by
    simpa [G,add_assoc] using hc
  have hq := compatible_signs sq hopen hx N C x y
    (cartier_add hg (cartier_neg hd')) (cartier_add hg (cartier_neg he')) i' j' hp
  rw [minus_degree hx C he' hg,degree_multiple hx C he,show G = H + n • D from rfl,
    scaled_degree hx C hd hh] at hq
  linarith [(div_lt_iff₀ hδ).mp hn]

end BCHM.Session3.Rank
end
