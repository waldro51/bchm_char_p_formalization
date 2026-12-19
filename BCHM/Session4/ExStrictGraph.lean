module

public import BCHM.Session4.ExComposeComparison
public import BCHM.Session4.ExRestoreInterval
import Mathlib.Tactic.Abel
import BCHM.Session4.ExGraph

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Strict comparison at the lost source primes on a fixed graph. -/
def StrictOnLost (φ : BirationalContraction π) (E : Divisor φ.W) : Prop :=
  ∀ P, LostPrime φ P → 0 < E P

/-- Effective global graph comparison and strict comparison at lost
source primes give strict negativity. -/
theorem negativeOfStrictGraph (hx : IsNormal X.S) (φ : BirationalContraction π)
    {D : Divisor X} {G : Divisor φ.Y} (hD : RCartier D) (hG : RCartier G)
    (ht : TransformsTo φ D G) {M N : Divisor φ.W}
    (hM : PullsTo φ.a D M) (hN : PullsTo φ.b G N)
    (hle : N ≤ M) (hStrict : StrictOnLost φ (M-N)) : Negative φ D G := by
  refine ⟨⟨hG,fun E => ⟨M E,N E,hM E,hN E,hle E,?_⟩⟩,?_⟩
  · intro hNotLost
    let Q : Prime φ.Y := ⟨φ.b.f E.val,hNotLost⟩
    let P : Prime X := ⟨φ.a.f E.val,φ.noExtraction E hNotLost⟩
    exact (hN.pushesTo φ.normal φ.normalW Q E rfl).trans
      ((ht E P Q rfl rfl).trans (hM.pushesTo hx φ.normalW P E rfl).symm)
  · intro E hE hE'
    exact ⟨M E,N E,hM E,hN E,sub_pos.mp (hStrict E ⟨fun h => h hE,hE'⟩)⟩

/-- The strict source-prime comparison is preserved while composing a
possibly non-nef marked model with a strictly negative wall. -/
theorem strictOnLostComposed (hx : IsNormal X.S) (φ : BirationalContraction π)
    (ψ : BirationalContraction φ.ρ) {R : Variety k}
    (r : Modification R φ.W) (s : Modification R ψ.W) (hR : IsNormal R.S)
    (hc : r.f ≫ φ.b.f = s.f ≫ ψ.a.f)
    {D : Divisor X} {G : Divisor φ.Y} {H : Divisor ψ.Y}
    (hD : RCartier D) (hG : RCartier G) (hH : RCartier H)
    (ht : TransformsTo φ D G)
    {M N : Divisor φ.W} (hM : PullsTo φ.a D M) (hN : PullsTo φ.b G N)
    (hStrict : StrictOnLost φ (M-N)) (hNeg : Negative ψ G H)
    {A B : Divisor R}
    (hA : PullsTo (composedContraction φ ψ r s hR hc).a D A)
    (hB : PullsTo (composedContraction φ ψ r s hR hc).b H B) :
    StrictOnLost (composedContraction φ ψ r s hR hc) (A-B) := by
  let θ := composedContraction φ ψ r s hR hc
  obtain ⟨L,hL,hLr,_⟩ := pullbackExists φ.normal ψ.normalW ψ.a G hG
  obtain ⟨J,hJ,hJr,_⟩ := pullbackExists ψ.normal ψ.normalW ψ.b H hH
  obtain ⟨M',hM',_,hMP⟩ := pullbackExists φ.normalW hR r M (pullRCartier φ.a hx φ.normalW hD hM)
  obtain ⟨N',hN',_,hNP⟩ := pullbackExists φ.normalW hR r N (pullRCartier φ.b φ.normal φ.normalW hG hN)
  obtain ⟨L',hL',_,hLP⟩ := pullbackExists ψ.normalW hR s L hLr
  obtain ⟨J',hJ',_,hJP⟩ := pullbackExists ψ.normalW hR s J hJr
  have hMe : M' = A := samePullback θ.a hx hR hD
    (pullbackComposite φ.a r θ.a rfl hx φ.normalW hR _ _ _ hD hM hM') hA
  have hJe : J' = B := samePullback θ.b ψ.normal hR hH
    (pullbackComposite ψ.b s θ.b rfl ψ.normal ψ.normalW hR _ _ _ hH hJ hJ') hB
  let g := composeModification r φ.b
  let g' := composeModification s ψ.a
  have hcl := modificationEqOfMap g g' hc
  have hLp : PullsTo g G L' := hcl.symm ▸
    pullbackComposite ψ.a s g' rfl φ.normal ψ.normalW hR _ _ _ hG hL hL'
  have he : N' = L' := samePullback g φ.normal hR hG
    (pullbackComposite φ.b r g rfl φ.normal φ.normalW hR _ _ _ hG hN hN') hLp
  have hLJ : J ≤ L := by
    intro E
    obtain ⟨d,e,hd,he',hle,_⟩ := hNeg.1.2 E
    simpa only [← (hL E).unique hd φ.normal,← (hJ E).unique he' ψ.normal] using hle
  have hPos : J' ≤ L' := sub_nonneg.mp (effectivePullback s ψ.normalW hR (L-J) (L'-J')
    (Session1.realSub hLr hJr) (sub_nonneg.mpr hLJ) (pullsSub s hL' hJ'))
  intro E hE
  have hSource : Order.coheight (φ.a.f (r.f E.val)) = 1 := Classical.not_not.mp hE.1
  have hTarget : Order.coheight (ψ.b.f (s.f E.val)) ≠ 1 := hE.2
  let I : Prime φ.W := ⟨r.f E.val,Resolution.coheight_one φ.a hx _ hSource⟩
  let P : Prime X := ⟨φ.a.f I.val,hSource⟩
  have hCentres : φ.b.f I.val = ψ.a.f (s.f E.val) :=
    congrArg (fun f : R.S ⟶ φ.Y.S => f E.val) hc
  rw [← hMe, ← hJe,Finsupp.sub_apply,sub_pos, hMP I E rfl]
  by_cases hI : Exceptional φ.b I
  · have hLt : N I < M I := sub_pos.mp (hStrict I ⟨fun h => h hSource,hI⟩)
    exact (hPos E).trans_lt (by rwa [← he,hNP I E rfl])
  · let Q : Prime φ.Y := ⟨φ.b.f I.val,Classical.not_not.mp hI⟩
    have hJ' : Order.coheight (ψ.a.f (s.f E.val)) = 1 := hCentres ▸ Q.property
    let Z : Prime ψ.W := ⟨s.f E.val,Resolution.coheight_one ψ.a φ.normal _ hJ'⟩
    obtain ⟨d,e,hd,he',hlt⟩ := hNeg.2 Z hJ' hTarget
    rw [← (hL Z).unique hd φ.normal,← (hJ Z).unique he' ψ.normal] at hlt
    rw [← hJP Z E rfl,← hLP Z E rfl,← he,hNP I E rfl] at hlt
    have heq := (hN.pushesTo φ.normal φ.normalW Q I rfl).trans
      ((ht I P Q rfl rfl).trans (hM.pushesTo hx φ.normalW P I rfl).symm)
    exact hlt.trans_eq heq

/-- Strict comparison at a parameter persists on a positive left interval,
since it is a finite set of strict affine inequalities. -/
theorem strictOnLostBefore (φ : BirationalContraction π) (E F : Divisor φ.W)
    (u : ℝ) (hu : 0 < u) (h : StrictOnLost φ (E+u • F)) :
    ∃ v ∈ Set.Ico 0 u, ∀ t ∈ Set.Ioc v u, StrictOnLost φ (E+t • F) := by
  obtain ⟨v,hv,_,hPos,_⟩ := firstLostPrimeZero φ E F 0 u hu h
  exact ⟨v,hv,hPos⟩

/-- Either a first lost source coefficient vanishes before the next wall,
or every such coefficient stays positive down to that wall. There may be
several successive walls at the same parameter. -/
theorem strictIntervalOrFirstZero (φ : BirationalContraction π) (E F : Divisor φ.W)
    {u a : ℝ} (ha : 0 ≤ a) (hau : a ≤ u)
    (h : ∃ b ∈ Set.Ico 0 u, ∀ t ∈ Set.Ioo b u, StrictOnLost φ (E+t • F)) :
    (∃ w ∈ Set.Ico a u, ∃ t ∈ Set.Ioo w u,
      (∀ P, LostPrime φ P → 0 ≤ (E+w • F) P) ∧
      StrictOnLost φ (E+t • F) ∧
      ∃ P, LostPrime φ P ∧ (E+w • F) P = 0) ∨
    ∀ x ∈ Set.Ico a u, StrictOnLost φ (E+x • F) := by
  obtain ⟨b,hb,hPos⟩ := h
  rcases hau.eq_or_lt with rfl | hau'
  · exact Or.inr fun x hx => (not_lt_of_ge hx.1 hx.2).elim
  obtain ⟨c,hc,hcu⟩ := exists_between (max_lt hau' hb.2)
  have hac := (le_max_left a b).trans_lt hc
  have hbc := (le_max_right a b).trans_lt hc
  have hC := hPos c ⟨hbc,hcu⟩
  obtain ⟨w,hw,hNonneg,hInterval,hEq⟩ := firstLostPrimeZero φ E F a c hac hC
  by_cases hZero : ∃ P, LostPrime φ P ∧ (E+w • F) P = 0
  · exact Or.inl ⟨w,⟨hw.1,hw.2.trans hcu⟩,c,⟨hw.2,hcu⟩,hNonneg,hC,hZero⟩
  · have hwa : w = a := hEq.resolve_right hZero
    have hW : StrictOnLost φ (E+w • F) := fun P hP =>
      (hNonneg P hP).lt_of_ne (fun hEq => hZero ⟨P,hP,hEq.symm⟩)
    right
    intro x hx
    by_cases hxc : c < x
    · exact hPos x ⟨hbc.trans hxc,hx.2⟩
    · rcases (show w ≤ x by rw [hwa]; exact hx.1).eq_or_lt with he | he
      · exact he ▸ hW
      · exact hInterval x ⟨he,le_of_not_gt hxc⟩

end BCHM.Session4
end
end
