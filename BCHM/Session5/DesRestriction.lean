module

public import BCHM.Types.Nonvanishing
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-! Pullbacks of divisors on normal models and restriction to curves over arbitrary fields. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W V : Variety k}

lemma normalOfRegular (hx : Regular X) : IsNormal X.S :=
  ⟨fun _ => inferInstance, fun x => by
    have := hx x
    exact isIntegrallyClosed_of_isRegularLocalRing _⟩

lemma realOfCartier {D : Divisor X} (h : Cartier D) : RCartier D := by
  exact ⟨1, fun _ => 1, fun _ => D, fun _ => h, by simp⟩

lemma pullsZero (a : Modification Y X) : PullsTo a 0 0 := by
  intro E
  refine ⟨⊤, 0, Fin.elim0, Fin.elim0, trivial, fun i => Fin.elim0 i, ?_, ?_⟩
  · simp
  · simp

lemma pullsMultiple (a : Modification Y X) {D : Divisor X} {P : Divisor Y}
    (hd : PullsTo a D P) (m : ℕ) : PullsTo a (m • D) (m • P) := by
  simpa only [zero_add, Nat.cast_smul_eq_nsmul] using
    pullbackLinear a 0 D 0 P (pullsZero a) hd m

lemma pullsSum {n : ℕ} (a : Modification Y X)
    {R : Fin n → Divisor X} {G : Fin n → Divisor Y}
    (h : ∀ i, PullsTo a (R i) (G i)) (c : Fin n → ℝ) (s : Finset (Fin n)) :
    PullsTo a (∑ i ∈ s, c i • R i) (∑ i ∈ s, c i • G i) := by
  induction s using Finset.induction_on with
  | empty => simpa using pullsZero a
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (c i • G i)]
    exact pullbackLinear a _ _ _ _ ih (h i) (c i)

lemma equalPulls {a : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G H : Divisor Y} (hd : RCartier D)
    (hg : PullsTo a D G) (hh : PullsTo a D H) : G = H :=
  Finsupp.ext fun F => (pullbackCoeffUnique hx hy a F D hd).unique (hg F) (hh F)

lemma pullEquation {a : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hd : Cartier D) (hg : PullsTo a D G)
    {y : Y.S} {f : X.F} (he : LocalEquation D (a.f y) f) :
    LocalEquation G y (a.pull f) := by
  obtain ⟨O, ho, hf, H⟩ := he
  refine ⟨a.f ⁻¹ᵁ O, ho, (map_ne_zero a.pull).mpr hf, ?_⟩
  intro F hF
  refine (pullbackCoeffUnique hx hy a F D (realOfCartier hd)).unique (hg F) ?_
  exact ⟨O, 1, fun _ => 1, fun _ => f, hF, fun _ => hf,
    fun Q hQ => by simpa using H Q hQ, by simp⟩

lemma pullCartier {a : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hd : Cartier D) (hg : PullsTo a D G) : Cartier G := by
  intro y
  obtain ⟨O, f, hyO, hf⟩ := hd (a.f y)
  obtain ⟨U, hu, he⟩ := pullEquation hx hy hd hg (y := y) (f := f) ⟨O, hyO, hf⟩
  exact ⟨U, a.pull f, hu, he⟩

lemma restrictAfterPull {a : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} {B : Divisor V} (hg : PullsTo a D G)
    (g : V.S ⟶ Y.S) (hr : RestrictsCartier (g ≫ a.f) D B) : RestrictsCartier g G B := by
  obtain ⟨hd, hb, t, s, ht, hs, h⟩ := hr
  refine ⟨pullCartier hx hy hd hg, hb, a.pull t, s, pullEquation hx hy hd hg ht, hs, ?_⟩
  intro P
  obtain ⟨u, v, hu, ⟨z, hz, hv⟩, hn, he⟩ := h P
  refine ⟨a.pull u, v, pullEquation hx hy hd hg hu, ?_, hn, he⟩
  refine ⟨a.f.stalkMap (g (genericPoint V.S)) z, ?_, ?_⟩
  · rw [← map_div₀]
    exact (a.pull_stalk _ z).trans (congrArg a.pull hz)
  · rw [Scheme.Hom.stalkMap_comp] at hv
    exact hv

lemma pullRestricts {a : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} {B : Divisor V} (hg : PullsTo a D G)
    (g : V.S ⟶ Y.S) (hr : Restricts (g ≫ a.f) D B) : Restricts g G B := by
  obtain ⟨n, c, A, H, h, rfl, rfl⟩ := hr
  choose L hL _ _ using fun j => pullbackExists hx hy a (A j) (realOfCartier (h j).1)
  exact ⟨n, c, L, H, fun i => restrictAfterPull hx hy (hL i) g (h i),
    equalPulls hx hy ⟨n, c, A, fun i => (h i).1, rfl⟩ hg (pullsSum a hL c Finset.univ), rfl⟩

lemma restrictsConstant {g : V.S ⟶ X.S} (h : ∀ x y, g x = g y)
    {D : Divisor X} (hd : RCartier D) : Restricts g D 0 := by
  obtain ⟨n, c, A, hA, hD⟩ := hd
  refine ⟨n, c, A, fun _ => 0, ?_, hD, by simp⟩
  intro i
  obtain ⟨O, t, ho, ht, he⟩ := hA i (g (genericPoint V.S))
  refine ⟨hA i, ?_, t, 1, ⟨O, ho, ht, he⟩, one_ne_zero, ?_⟩
  · exact fun _ => ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord, Scheme.ord_one]⟩
  · intro P
    refine ⟨t, 1, ⟨O, ?_, ht, he⟩, ⟨1, by rw [map_one, div_self ht], map_one _⟩,
      one_ne_zero, by simp [ord, Scheme.ord_one]⟩
    rw [h _ (genericPoint V.S)]
    exact ho

lemma fieldTrivialPull (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {D : Divisor X} {G : Divisor Y} (hd : FieldTrivial D)
    (hg : PullsTo a D G) (hc : RCartier G) : FieldTrivial G := by
  refine ⟨hc, fun C => ?_⟩
  by_cases h : ∃ x y, a.f (C.f x) ≠ a.f (C.f y)
  · let C' : Curve X := ⟨C.T, C.normal, C.dim, C.proper, C.f ≫ a.f,
      by rw [Category.assoc, a.projective.2, C.overK], h⟩
    obtain ⟨B, hb, he⟩ := hd.2 C'
    exact ⟨B, pullRestricts hx hy hg C.f hb, he⟩
  · have hs : ∀ x y, (C.f ≫ a.f) x = (C.f ≫ a.f) y :=
      fun x y => by_contra fun hxy => h ⟨x, y, hxy⟩
    exact ⟨0, pullRestricts hx hy hg C.f (restrictsConstant hs hd.1), by simp⟩

end BCHM.NV
end
end
