module

public import BCHM.Session4.StageBranchComparison
public import BCHM.Session4.ClearLine
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF

variable {X T S R Y : Scheme.{u}}

/-- Sections on a test scheme with specified structure morphism. -/
structure PatchSection (P : Line X) (f : T ⟶ X) (n : ℕ) where
  coeff : ∀ i, Γ(T,P.window f i)
  matching : P.Matches f n coeff

namespace PatchSection
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {P : Line X} {f : T ⟶ X} {g : S ⟶ X} {k : R ⟶ X} {n : ℕ}
def value (s : PatchSection P f n) (j : P.I) (x : T) (h : f x ∈ P.V j) : T.presheaf.stalk x :=
  T.presheaf.germ (P.window f j) x ⟨trivial,h⟩ (s.coeff j)

def NonzeroAt (s : PatchSection P f n) (x : T) : Prop :=
  ∃ (j : P.I) (h : f x ∈ P.V j), IsUnit (s.value j x h)

theorem value_match (s : PatchSection P f n) (i j : P.I) (x : T)
    (hi : f x ∈ P.V i) (hj : f x ∈ P.V j) :
    s.value i x hi = f.stalkMap x
      (X.presheaf.germ (P.V i ⊓ P.V j) (f x) ⟨hi,hj⟩ (P.u i j).val)^n *
      s.value j x hj :=
  s.matching i j x hi hj

@[ext]
theorem ext {s t : PatchSection P f n} (h : ∀ i x hi, s.value i x hi = t.value i x hi) :
    s = t := by
  have hc : s.coeff = t.coeff := by
    funext i
    apply TopCat.Presheaf.section_ext T.sheaf
    exact fun x hx => h i x hx.2
  cases s
  cases t
  congr

def zero (P : Line X) (f : T ⟶ X) (n : ℕ) : PatchSection P f n :=
  ⟨fun _ => 0,by intro i j y hi hj; rw [map_zero,map_zero,mul_zero]⟩

@[simp] theorem value_zero (i : P.I) (x : T) (hi : f x ∈ P.V i) :
    (zero P f n).value i x hi = 0 := map_zero _

def power (s : PatchSection P f n) (r : ℕ) : PatchSection P f (n*r) :=
  ⟨fun i => s.coeff i ^ r,fun i j y hi hj => by
    rw [map_pow,s.matching i j y hi hj,mul_pow,pow_mul,map_pow]⟩

@[simp] theorem value_power (s : PatchSection P f n) (r : ℕ) (i : P.I)
    (x : T) (hi : f x ∈ P.V i) : (s.power r).value i x hi = s.value i x hi ^ r := map_pow _ _ _

theorem NonzeroAt.power {s : PatchSection P f n} {x : T} (h : s.NonzeroAt x) (r : ℕ) :
    (s.power r).NonzeroAt x := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi,by rw [value_power]; exact h.pow _⟩

def pullCoeff (s : PatchSection P f n) (a : S ⟶ T) (ha : a ≫ f = g)
    (i : P.I) : Γ(S,P.window g i) :=
  a.appLE _ _ (show P.window g i ≤ a ⁻¹ᵁ P.window f i by
    rw [← ha]; exact fun _ h => h) (s.coeff i)

theorem value_pullCoeff (s : PatchSection P f n) (a : S ⟶ T) (ha : a ≫ f = g)
    (i : P.I) (y : S) (hi : g y ∈ P.V i) :
    S.presheaf.germ (P.window g i) y ⟨trivial,hi⟩ (pullCoeff s a ha i) = a.stalkMap y
      (s.value i (a y) (by rw [← Scheme.Hom.comp_apply,ha]; exact hi)) := by
  subst g
  unfold pullCoeff value Scheme.Hom.appLE
  erw [CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply,Scheme.Hom.germ_stalkMap_apply]
  rfl

theorem pullCoeff_match (s : PatchSection P f n) (a : S ⟶ T) (ha : a ≫ f = g) :
    P.Matches g n (s.pullCoeff a ha) := by
  subst g
  intro i j y hi hj
  rw [value_pullCoeff _ _ _ i y hi,value_pullCoeff _ _ _ j y hj,s.value_match i j (a y) hi hj,map_mul,map_pow,
    Scheme.Hom.stalkMap_comp a f y,CommRingCat.comp_apply]
  rfl

def pull (s : PatchSection P f n) (a : S ⟶ T) (ha : a ≫ f = g) :
    PatchSection P g n :=
  ⟨s.pullCoeff a ha,s.pullCoeff_match a ha⟩

@[simp] theorem value_pull (s : PatchSection P f n) (a : S ⟶ T) (ha : a ≫ f = g)
    (i : P.I) (y : S) (hi : g y ∈ P.V i) :
    (s.pull a ha).value i y hi = a.stalkMap y
      (s.value i (a y) (by rw [← Scheme.Hom.comp_apply,ha]; exact hi)) :=
  value_pullCoeff s a ha i y hi

theorem nonzero_pull (s : PatchSection P f n) (a : S ⟶ T) (ha : a ≫ f = g) (y : S) :
    (s.pull a ha).NonzeroAt y ↔ s.NonzeroAt (a y) := by
  subst g
  constructor
  · rintro ⟨i,hi,h⟩
    rw [value_pull] at h
    exact ⟨i,hi,(isUnit_map_iff (a.stalkMap y).hom _).mp h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,by rw [value_pull]; exact h.map (a.stalkMap y).hom⟩

theorem pull_power (s : PatchSection P f n) (r : ℕ) (a : S ⟶ T) (ha : a ≫ f = g) :
    (s.power r).pull a ha = (s.pull a ha).power r := by
  apply ext
  intro i y hi
  rw [value_pull,value_power,map_pow,value_power,value_pull]

theorem pull_comp (s : PatchSection P f n) (a : S ⟶ T) (ha : a ≫ f = g)
    (b : R ⟶ S) (hb : b ≫ g = k) :
    (s.pull a ha).pull b hb = s.pull (b ≫ a) (by rw [Category.assoc,ha,hb]) := by
  subst k g
  apply ext
  intro i y hi
  rw [value_pull,value_pull,value_pull]
  exact (congrArg (fun φ : T.presheaf.stalk (a (b y)) ⟶ R.presheaf.stalk y =>
    φ (s.value i (a (b y)) hi)) (Scheme.Hom.stalkMap_comp b a y)).symm

theorem pull_eq (s : PatchSection P f n) {a b : S ⟶ T} (ha : a ≫ f = g)
    (hb : b ≫ f = g) (e : a = b) : s.pull a ha = s.pull b hb := by cases e; rfl

theorem descend {p : ℕ} (hp : p.Prime) (hchar : (p : Γ(T,⊤)) = 0)
    [IsReduced T] [NoetherianSpace T] (a : S ⟶ T) [IsProper a]
    (ha : a ≫ f = g) (hsur : Function.Surjective a) (hc : ConnectedOver a Set.univ)
    (s : PatchSection P g n) :
    ∃ (r : ℕ) (t : PatchSection P f (n*r)), 0 < r ∧ t.pull a ha = s.power r := by
  subst g
  obtain ⟨e,t,ht,he⟩ := hc.descendSection hp hchar hsur s.matching
  refine ⟨p^e,⟨t,ht⟩,pow_pos hp.pos _,?_⟩
  apply ext
  intro i y hi
  rw [value_pull]
  unfold value power
  erw [Scheme.Hom.germ_stalkMap_apply,he]
  rfl

theorem ofGenerator {x : T} (h : P.generator f n ⊤ x) :
    ∃ s : PatchSection P f n, s.NonzeroAt x := by
  obtain ⟨s,hs,i,hi,hu⟩ := h
  exact ⟨⟨s,fun i j y => hs i j y trivial⟩,i,hi.2,hu⟩

theorem generator {x : T} {s : PatchSection P f n} (h : s.NonzeroAt x) :
    P.generator f n ⊤ x := by
  obtain ⟨j,hj,hu⟩ := h
  exact ⟨s.coeff,fun i l y _ => s.matching i l y,j,⟨trivial,hj⟩,hu⟩

end PatchSection
end BCHM.BPF
end
