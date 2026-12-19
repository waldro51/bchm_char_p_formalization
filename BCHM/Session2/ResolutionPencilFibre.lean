module

public import BCHM.Session2.ResolutionPencilRatio
public import BCHM.Session2.ResolutionFanUnique
public import BCHM.Session2.ResolutionFanOccurs
import BCHM.Divisors
import BCHM.Session3.GStepsSupport
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula

/-! The normalized pencil extracts exactly one exceptional prime.
The primitive chart at this prime computes both pullback orders. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


theorem Blown.away (h : Blown J a) (y : Y.S)
    (hy : a.f y ∉ D.S.locus ∩ D.A.locus) :
    Function.Bijective (a.f.stalkMap y).hom := by
  have hx := D.dlt.1.2.1.1
  have := hx.stalk_normal (a.f y)
  obtain ⟨s,hs,_,hs'⟩ := valueInRing hx J.cartier.1 (a.f y)
  obtain ⟨t,ht,_,ht'⟩ := valueInRing hx J.cartier.2 (a.f y)
  refine ⟨stalk_injective a y,FanBlowup.Initial.full _ (stalk_injective a y) ?_⟩
  have he := h.charts y s t hs ht
  have he' : Ideal.span {s,t} = ⊤ := by
    by_cases hm : a.f y ∈ D.S.locus
    · rw [ht' (fun h' => hy ⟨hm,h'⟩),Set.pair_comm]
      simp [Ideal.span_insert]
    rw [hs' hm];simp [Ideal.span_insert]
  rwa [he'] at he

theorem Blown.degree (h : Blown J a) (y : Y.S) :
    letI := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
    Algebra.trdeg (ResidueField (X.S.presheaf.stalk (a.f y))) (ResidueField (Y.S.presheaf.stalk y))
      ≤ 1 := by
  have := h.graph.1.stalk_normal y
  obtain ⟨s,hs,hs',_⟩ := valueInRing D.dlt.1.2.1.1 J.cartier.1 (a.f y)
  obtain ⟨t,ht,ht',_⟩ := valueInRing D.dlt.1.2.1.1 J.cartier.2 (a.f y)
  have hi := h.charts y s t hs ht
  rcases hi.compare with ⟨v,hv⟩|⟨v,hv⟩
  · exact hi.pair ((map_ne_zero_iff _ (stalk_injective a y)).mpr hs') hv
  rw [Set.pair_comm] at hi
  exact hi.pair ((map_ne_zero_iff _ (stalk_injective a y)).mpr ht') hv

theorem Blown.exceptional (h : Blown J a) (E : Prime Y)
    (he : Order.coheight (a.f E.val) ≠ 1) : a.f E.val = C.x := by
  have hy : a.f E.val ∈ D.S.locus ∩ D.A.locus := by
    by_contra hn
    have hh := (RingEquiv.ofBijective _ (h.away E.val hn)).ringKrullDim
    rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,E.property] at hh
    exact he (WithBot.coe_injective hh)
  have hd := codimension a E.val
  let := (ResidueField.map (a.f.stalkMap E.val).hom).toAlgebra
  have hp : Order.coheight (a.f E.val) ≤ 2 := by
    rw [hd,E.property]
    exact (add_le_add_left (OrderHomClass.mono Cardinal.toENat (h.degree E.val)) 1).trans
      (by rw [map_one];norm_num)
  have hlo : a.f E.val ≤ C.x := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr (show a.f E.val ∈ closure {C.x} from C.cut ▸ hy))
  by_contra hn
  have hlt := lt_of_le_not_ge hlo (fun hge => hn (((Scheme.le_iff_specializes.mp hge).antisymm
    (Scheme.le_iff_specializes.mp hlo)).eq))
  have hh := Order.coheight_add_one_le hlt
  rw [C.codim] at hh
  exact (show ¬ ((2:ℕ∞)+1 ≤ 2) by norm_num) (hh.trans hp)

theorem Blown.over (h : Blown J a) {y : Y.S} (e : a.f y = C.x)
    {s t : X.S.presheaf.stalk C.x} (hp : Pair C s t) :
    FanBlowup.Initial (centreMap a e) (Ideal.span {s^J.m,t^J.l}) := by
  have hl {x : X.S} (e : a.f y = x) (s t : X.S.presheaf.stalk x)
      (hs : LocalEquation D.S.divisor x (algebraMap _ X.S.functionField s))
      (ht : LocalEquation D.A.divisor x (algebraMap _ X.S.functionField t)) :
      FanBlowup.Initial (centreMap a e) (Ideal.span {s^J.m,t^J.l}) := by
    subst x
    exact h.charts y _ _ (powers hs _) (powers ht _)
  exact hl e s t hp.first hp.second

variable {E : Prime Y}

theorem Blown.regular (h : Blown J a) {p : Ray} (hp : det (ray J) p = 1) :
    RegularRay C a E (ray J) p := by
  intro e s t hst
  have := h.graph.1.stalk_normal E.val
  have hi := h.over e hst
  have hs := (map_ne_zero_iff _ (centreMap.inj e)).mpr hst.axes.2.2.1
  have ht := (map_ne_zero_iff _ (centreMap.inj e)).mpr hst.axes.2.2.2
  have hb := both hi (by rw [map_pow];exact pow_ne_zero _ hs)
    (by rw [map_pow];exact pow_ne_zero _ ht) (centreMap.degree e C.codim)
  rw [map_pow,map_pow] at hb
  obtain ⟨u,v,hu,hv,hm,_,hs',ht',hc⟩ := coordinates hi hp hs ht
    (fun h => hst.axes.1 ((isUnit_map_iff (centreMap a e) _).mp h)) hb
  obtain ⟨hg,hi',hf,_⟩ := hst.single h.graph.1 e (r := ray J) (p := p) hc hm hs' ht'
  exact ⟨u,v,hu,hv,hm,hs',ht',hg,hi',hf⟩

theorem Blown.weight (h : Blown J a) (e : a.f E.val = C.x) :
    FanBlowup.Weight D a E (ray J) := by
  obtain ⟨p,hp⟩ := neighbour J
  obtain ⟨s,t,hs⟩ := pair C
  obtain ⟨u,v,_,_,_,hu,hv,_,hi,hf⟩ := h.regular hp e s t hs
  exact ⟨purePower h.graph.1 e hs.first hu hi hf.unit,purePower h.graph.1 e hs.second hv hi hf.unit⟩

theorem Blown.existsPrime (h : Blown J a) : ∃ E : Prime Y, a.f E.val = C.x := by
  obtain ⟨s,t,hp⟩ := pair C
  obtain ⟨y,e,hv⟩ := hp.intercept a (r := (J.l,J.m)) J.pos.2 J.pos.1 (by
    intro y e
    simpa only [map_pow] using (h.over e hp).compare)
  have hx := D.dlt.1.2.1.1
  obtain ⟨G,hG,_,hpush⟩ := pullbackExists hx h.graph.1 a D.S.divisor
    (realCartierOfFactorial D.factorial _)
  have hsup := Graphs.pull_support_eq hx h.graph.1 (D.factorial _ (primeIntegral D.S))
    (primeEffective _) hG
  have hm : y ∈ support G := by
    rw [hsup,Set.mem_preimage,e,show support D.S.divisor = D.S.locus from
      by ext x; simp [support,Prime.divisor]]
    exact (show C.x ∈ D.S.locus ∩ D.A.locus by rw [C.cut];exact subset_closure rfl).1
  obtain ⟨P,hP,hy⟩ := Set.mem_iUnion₂.mp hm
  refine ⟨P,h.exceptional P ?_⟩
  intro hh
  let Q : Prime X := ⟨_,hh⟩
  have hq : D.S = Q := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hP (by rw [hpush Q P rfl];simp [Prime.divisor,hn])
  have eq : a.f P.val = D.S.val := congrArg Subtype.val hq.symm
  have hxy : D.S.val ⤳ C.x := by
    rw [← eq,← e];exact (specializes_iff_mem_closure.mpr hy).map a.f.continuous
  obtain ⟨U,hU,hs⟩ := hp.first
  obtain ⟨V,hV,ht⟩ := hp.second
  have hs' : ord D.S (algebraMap _ X.S.functionField s) = 1 := by
    simpa [Prime.divisor] using (hs.2 D.S (hxy.mem_open U.isOpen hU)).symm
  have ht' : ord D.S (algebraMap _ X.S.functionField t) = 0 := by
    simpa [Prime.divisor,D.distinct.symm] using (ht.2 D.S (hxy.mem_open V.isOpen hV)).symm
  have hf := hv P hy
  rw [a.ord_pull hx h.graph.1 _ _ eq,a.ord_pull hx h.graph.1 _ _ eq,hs',ht',mul_one,mul_zero] at hf
  exact (Nat.cast_ne_zero.mpr J.pos.1.ne' : (J.m:ℤ) ≠ 0) hf

theorem Blown.unique (h : Blown J a) {P : Prime Y} (e : a.f E.val = C.x)
    (hp : Order.coheight (a.f P.val) ≠ 1) : P = E := by
  obtain ⟨p,hd⟩ := neighbour J
  exact (h.regular hd).unique (h.exceptional P hp) (h.regular hd) e

end BCHM.Comparison.PencilBlowup
end
end

