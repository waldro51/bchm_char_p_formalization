module

public import BCHM.Types.Induction
public import BCHM.Session4.InductionBound
public import BCHM.Session3.FloorComparisons
public import BCHM.Session4.ExFloorAt
public import BCHM.Session5.Ample
public import BCHM.Effective
public import BCHM.BasePointFree
public import BCHM.Nonvanishing

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Dimension

-- @supports close:inputs
-- @proof close:empty | 12205 | routine
/-- Extracting the empty set of exceptional places gives a small morphism. -/
theorem emptyExtraction (a : Modification Y X) (h : Extracts a ∅) : Small a := by
  intro E
  by_contra he
  obtain ⟨v, hv, _⟩ := h.2 E he
  exact Finset.notMem_empty v hv

-- @supports close:inputs
-- @proof close:curve | 12206 | routine
/-- In the input for the bridge one can forget the rationality of the
negative extremal curve and retain the entire degree estimate. -/
theorem forgetRational {π : X.S ⟶ U.S} (D : Divisor X) (n : ℕ) (α : CurveClass X)
    (h : RationalGenerator π D n α) : ShortGenerator π D n α := by
  obtain ⟨C, hv, _, hr, hdeg⟩ := h
  exact ⟨C, hv, hr, hdeg⟩

-- @supports close:inputs
-- @proof close:margin | 12209 | standard
/-- The ample difference in the bridge supplies the base point free
theorem's nef and big margin with multiplier one. -/
theorem margin [IsAlgClosed k] {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
    (K B L : Divisor X) (hk : KltPair K B) (hq : QCartier L) (hn : Nef π L)
    (ha : Ample π (L-(K+B))) : BPF.Margin π K B L := by
  refine ⟨hk, hq, hn, 1, zero_lt_one, ?_⟩
  rw [one_smul]
  exact ⟨Session5.nefOfAmple ha, _, ha, le_rfl⟩

private theorem subCartier {D G : Divisor X} (hd : RCartier D) (hg : RCartier G) :
    RCartier (D-G) := by
  obtain ⟨r, c, A, ha, rfl⟩ := hd
  obtain ⟨s, d, B, hb, rfl⟩ := hg
  refine ⟨r+s, Fin.append c (fun i => -d i), Fin.append A B, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using ha i
    | right i => simpa only [Fin.append_right] using hb i
  · rw [Fin.sum_univ_add (a := r) (b := s)]
    simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

-- @supports close:inputs
-- @proof close:numerical | 12213 | standard
/-- The real linear effectivity obtained after descent supplies an effective
numerical class on the original variety over the original base. -/
theorem numerical [IsAlgClosed k] {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (D : Divisor X) (hd : RCartier D) (h : NV.EffectiveOver π D) :
    EffectiveClass π D := by
  obtain ⟨G, hg, hlin⟩ := h
  have he := numericalOfLinear π hπ hx D G hlin
  refine ⟨G, hg, ?_, he⟩
  simpa only [sub_sub_cancel] using subCartier hd he.1

theorem atDimension {p n : ℕ} (hr : max 5 n < p) (hd : topologicalKrullDim X.S = n) :
    InRange p X := by
  obtain ⟨h5, hnp⟩ := max_lt_iff.mp hr
  exact ⟨h5, hd ▸ Nat.cast_lt.mpr hnp⟩

private theorem lcOfKlt {K B : Divisor X} (h : KltPair K B) : LC K B := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro T ht a E
  obtain ⟨L, hl, hpush, he⟩ := h.2.2 T ht a
  obtain ⟨d, hd, hd'⟩ := he E
  refine ⟨1 + L E - d, ⟨L, hl, hpush, ?_⟩, sub_nonneg.mpr hd'.le⟩
  simpa only [sub_sub_cancel] using hd

/-- The program through dimensions strictly below `n` supplies the floor
steps used to construct dimension `n`. The zero-dimensional case needs
no smaller program, since there is no prime there. -/
@[instance_reducible] def boundOfLower {p n : ℕ} (hp : p.Prime) (hr : max 5 n < p)
    (ih : 0 < n → Through.{u} p (n-1)) : InductionBound.{u} p := by
  have lower : ∀ d : ℕ, 0 < d → d ≤ n → Through.{u} p (d-1) := by
    intro d hd hdn k _ _ _ e he
    exact ih (by omega) k e (by omega)
  refine ⟨n, hr, lower, ?_⟩
  intro k _ _ _ d hd T Z hT hdim a S K B h
  by_cases hpos : 0 < d
  · have prior := lower d hpos hd
    have cmp : Graphs.FloorComparisons k p d :=
      Graphs.floorComparisonsOfThrough hp (by omega) (fun _ => prior)
    exact Session4.primeFloorAtOfFloors (Graphs.floorsAt_of_lower hp prior cmp) hT hdim a S K B h
  exact (hpos (Session4.posDimOfPrime hdim S)).elim

section
variable {p n : ℕ} [alg : IsAlgClosed k] [ch : CharP k p]
    [s : InductionBound.{u} p] (hp : p.Prime) (hle : n ≤ s.maxDim)
include alg ch hp hle

theorem factorializationsInRange : SmallFactorializations k n := by
  intro X hd K B h
  obtain ⟨Y, a, L, G, hf, hk, _, _, _, he⟩ :=
    extractPlaces hp (InScope.of_dim (p := p) hd hle) K B h ∅ (by simp)
  exact ⟨Y, a, hk.1.1, hf, emptyExtraction a he⟩

theorem lengthsInRange : LengthIn k n := by
  intro X U π hπ hd _ K B h α he hneg
  exact forgetRational (K+B) n α
    (realLength hp (InScope.of_dim (p := p) hd hle) hπ hd K B (lcOfKlt h) α he hneg).1

theorem strictModelsInRange : EffectiveModelsIn k n := by
  intro X U π hπ hd
  exact effectiveModel hπ hp (InScope.of_dim (p := p) hd hle)

theorem freedomInRange : FreedomIn k n false := by
  intro X U π hπ hd _ K B L hk _ hq hn _ ha
  exact (BPF.relativeBasePointFree hp (InScope.of_dim (p := p) hd hle) π hπ K B L
    (margin hπ K B L hk hq hn ha)).1

theorem nonvanishInRange : NonvanishingIn k n := by
  intro X U π hπ hd hf K B hk hb hpe
  exact numerical hπ hk.1.1 _ hk.1.2.2
    (NV.nonvanishing hp (InScope.of_dim (p := p) hd hle) hπ hf K B hk hb hpe).1

end

variable {p n : ℕ} [alg : IsAlgClosed k] [ch : CharP k p]
    (hp : p.Prime) (hn : 2 ≤ n) (hr : max 5 n < p) (ih : Through.{u} p (n-1))
include alg ch hp hn hr ih

-- @supports close:inputs
-- @proof close:factor | 12205 | hard
/-- Use lower-dimensional models for the floor steps and extract the
empty list to obtain small factorializations in this dimension. -/
theorem factorializations : SmallFactorializations k n := by
  letI := boundOfLower hp hr (fun _ => ih)
  intro X hd
  exact factorializationsInRange (k := k) (n := n) hp le_rfl hd

-- @supports close:inputs
-- @proof close:length | 12206 | hard
/-- Apply the real cone and length results to the klt case after
the extraction step, retaining only the short generators. -/
theorem lengths (hf : SmallFactorializations k n) : LengthIn k n := by
  letI := boundOfLower hp hr (fun _ => ih)
  intro X U π hπ hd
  exact lengthsInRange (k := k) (n := n) hp le_rfl π hπ hd

-- @supports close:inputs
-- @proof close:strict | 12207 | hard
/-- Resolve the numerical representative and apply strict effective
existence before invoking any current-dimensional nonvanishing result. -/
theorem strictModels (hf : SmallFactorializations k n) (hl : LengthIn k n) :
    EffectiveModelsIn k n := by
  letI := boundOfLower hp hr (fun _ => ih)
  intro X U π hπ hd
  exact strictModelsInRange (k := k) (n := n) hp le_rfl π hπ hd

-- @supports close:inputs
-- @proof close:free | 12209 | hard
/-- Obtain freeness for every nef rational weight with the ample margin,
allowing a weight of smaller numerical dimension. -/
theorem freedom (hf : SmallFactorializations k n) (hl : LengthIn k n)
    (he : EffectiveModelsIn k n) : FreedomIn k n false := by
  letI := boundOfLower hp hr (fun _ => ih)
  intro X U π hπ hd
  exact freedomInRange (k := k) (n := n) hp le_rfl π hπ hd

-- @supports close:inputs
-- @proof close:nonvanish | 12212 | hard
/-- Apply the limiting argument with the preceding inputs available over
all algebraically closed extensions, including the uncountable extension. -/
theorem nonvanish (h : ∀ (L : Type u) [Field L] [IsAlgClosed L] [CharP L p],
    SmallFactorializations L n ∧ LengthIn L n ∧ EffectiveModelsIn L n ∧ FreedomIn L n false) :
    NonvanishingIn k n := by
  letI := boundOfLower hp hr (fun _ => ih)
  intro X U π hπ hd
  exact nonvanishInRange (k := k) (n := n) hp le_rfl π hπ hd

end Dimension

end BCHM
end
end

