module

public import BCHM.Session3.GStepsRetainedCuts
public import BCHM.Session3.GStepsOpenLow
public import BCHM.Session3.GStepsOpenAdjunction
public import BCHM.Session3.GStepsHorizontal
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session4.ExDimension

/-!
# One horizontal cut across each wall

Normalize the outgoing prime before shrinking. Record strict
comparison at a point over each changing point of the original prime,
so that exactly the horizontal changes persist on every later open.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Inversion Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U V W : Variety k} {s t : Stage V} {v : ℝ}
    {P : Prime s.X} {Q : Prime t.X} {A : OpenReplacement s P} {B : OpenReplacement t Q}

structure Model (A : OpenReplacement s P) where
  N : PrimeNormalization P
  X : Scaled A N

abbrev Model.pair (T : Model A) : Pair k := T.X.toCut.pair

abbrev Model.π (T : Model A) : T.N.T.S ⟶ V.S := T.N.ν ≫ s.π

structure Across (w : Wall s t v) (X : Model A) (Y : Model B) where
  g : Diagram X.pair Y.pair
  «over» : g.a.f ≫ X.π = g.b.f ≫ Y.π
  H : Divisor g.W
  G : Divisor g.W
  scale : PullsTo g.a X.X.C H
  scale' : PullsTo g.b Y.X.C G
  equal : g.M + v • H = g.N + v • G
  strict : ∀ x ∈ P.locus, ¬ IsoAt w.f.f (w.f.f x) →
    ∃ E, g.N E < g.M E ∧ X.π (g.a.f E.val) ⤳ s.π x

theorem klt_diff (hp : p.Prime) (hd : InRange p s.X) (A : OpenReplacement s P)
    (N : PrimeNormalization P) {J Γ : Divisor N.T}
    (h : IsDifferent N s.K (A.B-P.divisor) J Γ) : KltPair J Γ := by
  have h₂ : Dlt s.K (P.divisor+(A.B-P.divisor)) := by rw [add_sub_cancel]; exact A.pair
  exact (dltAdjunction hp hd _ _ h₂ h.1 s.fac N J Γ h).2.1
    (by rw [add_sub_cancel]; exact Single.plt A)

theorem across (hp : p.Prime) (w : Wall s t v) (hv : 0 < v) (ht : InRange p t.X)
    (hi : IsoAt w.f.f (w.f.f P.val)) (he : w.f.f P.val = w.g.f Q.val)
    (hb : SameTransform w.a w.b A.B B.B) (X : Model A) :
    ∃ Y : Model B, Nonempty (Across w X Y) := by
  obtain ⟨M,_⟩ := normalizeFloor Q
  let r : Wall (altered s A.B A.pair) (altered t B.B B.pair) v :=
    alteredWall w A.pair B.pair A.rel B.rel hb
  obtain ⟨S⟩ := square_exists r X.N M hi he
  obtain ⟨J,Γ,hΓ,⟨F⟩⟩ := S.outgoing hp ht hv X.X.diff X.X.klt B.unit
  have hk := klt_diff hp ht B M hΓ
  have hz : t.C Q = 0 := (w.scaling S.E _ _ S.left S.right).trans X.X.zero
  obtain ⟨C,hC⟩ := Adjunction.properReal t.pair.1.2.1.1 (generic_prime M).1
    t.C (realCartierOfFactorial t.fac _) hz
  let Y : Model B := ⟨M,⟨⟨J,Γ,hΓ,hk⟩,C,hC,hz⟩⟩
  obtain ⟨H,G,hH,hG,h⟩ := F.scaled hv X.X.zero X.X.scale hC
  refine ⟨Y,⟨⟨F.diagram hp A.unit X.X.klt hk,S.over,H,G,hH,hG,h,?_⟩⟩⟩
  intro x hx hn
  rw [← X.N.image] at hx
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := Resolution.surjective X.N.n y
  obtain ⟨a,rfl⟩ := Resolution.surjective S.a z
  have hmem : a ∈ support (F.A-F.B) := by
    by_contra h
    exact hn (F.iso hp A.unit a h).1
  obtain ⟨E,hE,he⟩ := Set.mem_iUnion₂.mp hmem
  refine ⟨E,(F.effective E).lt_of_ne (fun e => Finsupp.mem_support_iff.mp hE ?_),?_⟩
  · rw [Finsupp.sub_apply,e,sub_self]
  · exact (specializes_iff_mem_closure.mpr he).map (S.a.f ≫ X.π).continuous

variable {r : Stage U} {R : Prime r.X} {C : OpenReplacement r R}

structure Restriction (j : r.X.S ⟶ s.X.S) (Y : Model A) (Z : Model C) where
  h : Smaller Y.pair Z.pair
  square : h.j ≫ Y.N.ν = Z.N.ν ≫ j
  image : Set.range h.j = Y.N.ν ⁻¹' Set.range j
  scale : ProperRestriction h.j Y.X.C Z.X.C

theorem next_cut (hp : p.Prime) (hd : InRange p r.X)
    (j : r.X.S ⟶ s.X.S) [IsOpenImmersion j] (hj : j ≫ s.X.toSpec = r.X.toSpec)
    {A : OpenReplacement s (Open.prime j R)} (Y : Model A)
    (hk : ProperRestriction j s.K r.K) (hb : ProperRestriction j A.B C.B)
    (hc : ProperRestriction j s.C r.C) :
    ∃ Z : Model C, Nonempty (Restriction j Y Z) := by
  obtain ⟨M,i,h,he,hs,hr⟩ := restrict_normalization j hj Y.N
  have hdiff := restrict_diff hj i he hs hk hb Y.X.diff
  have hklt := klt_diff hp hd C M hdiff
  have hscale : ProperRestriction M.ν r.C (Open.divisor i Y.X.C) := by
    have hsq := proper_along_open i Y.X.scale
    rw [hs] at hsq
    rw [show r.C = Open.divisor j s.C from Finsupp.ext ((Open.proper _).mp hc).2]
    exact open_proper j _ hsq
  let Z : Model C := ⟨M,⟨⟨_,_,hdiff,hklt⟩,_,hscale,(((Open.proper j).mp hc).2 _).trans Y.X.zero⟩⟩
  have res (D : Divisor Y.N.T) (hd : RCartier D) : ProperRestriction i D (Open.divisor i D) :=
    (Open.proper _).mpr ⟨hd,fun _ => rfl⟩
  refine ⟨Z,⟨⟨⟨i,h,he,rfl,rfl⟩,hs,hr,res _ ?_⟩⟩⟩
  obtain ⟨n,c,_,B,hB,_,eq⟩ := restrictProper s.pair.1.2.1.1 Y.X.scale
  exact ⟨n,c,B,fun l => (hB l).2.1,eq⟩

end BCHM.Graphs.Cuts
end
