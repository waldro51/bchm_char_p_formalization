module
public import BCHM.Numerical
public import BCHM.Session2.ResolutionProduct

/-! A small modification loses no prime, so the crepant transform and
the strict transform agree. Compare further pullbacks and model data. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X Y W U : Variety k} {π : X.S ⟶ U.S}
variable {a : Modification Y X} {K B : Divisor X} {L G : Divisor Y}

theorem smallPull (hx : IsNormal X.S) (hy : IsNormal Y.S) (ha : Small a)
    (hd : RCartier K) (hl : PushesTo a L K) : PullsTo a K L := by
  obtain ⟨F, hp, _, hf⟩ := pullbackExists hx hy a K hd
  have he : L = F := Finsupp.ext fun E =>
    (hl ⟨_,ha E⟩ E rfl).trans (hf ⟨_,ha E⟩ E rfl).symm
  exact he.symm ▸ hp

theorem pullThrough (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (b : Modification W Y) (hd : RCartier K) (hl : RCartier L) (hp : PullsTo a K L)
    (E : Prime W) (d : ℝ) :
    PullbackCoeff b L E d ↔ PullbackCoeff (Resolution.compose a b) K E d := by
  obtain ⟨F, hf, _⟩ := pullbackExists hy hw b L hl
  have hc := pullbackComposite a b (Resolution.compose a b) rfl hx hy hw K L F hd hp hf
  exact ⟨fun h => (h.unique (hf E) hy).symm ▸ hc E,
    fun h => (h.unique (hc E) hx).symm ▸ hf E⟩

theorem smallBig [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (ha : Small a) (hp : PushesTo a L K) (hb : Big π K) :
    Big (a.f ≫ π) L := by
  obtain ⟨A,hA,hle⟩ := hb
  have hc := Session1.ampleReal hA
  obtain ⟨F,hf,_,hp'⟩ := pullbackExists hx hy a A hc
  have hbig := (birationalPositivity π hπ hx a hy A F hc hf).1.mp ⟨A,hA,le_rfl⟩
  obtain ⟨D,hD,hdf⟩ := hbig
  refine ⟨D,hD,hdf.trans ?_⟩
  intro E
  exact (hp' ⟨_,ha E⟩ E rfl).le.trans ((hle _).trans (hp ⟨_,ha E⟩ E rfl).ge)

theorem smallPair [IsAlgClosed k] (hπ : ProjectiveOver π) (h : KltPair K B)
    (hy : IsNormal Y.S) (ha : Small a) :
    ∃ L G, KltPair L G ∧ PushesTo a L K ∧ PushesTo a G B ∧ PullsTo a (K+B) (L+G) ∧
      (Big π B → Big (a.f ≫ π) G) ∧ (Big π (K+B) → Big (a.f ≫ π) (L+G)) := by
  obtain ⟨L,hL,hl,_⟩ := h.2.2 Y hy a
  obtain ⟨F,hf,hc,hp⟩ := pullbackExists h.1.1 hy a (K+B) h.1.2.2
  let G := F - L
  have he : L + G = F := by rw [add_comm]; exact sub_add_cancel _ _
  have hg : PushesTo a G B := by
    intro P E hE
    rw [show G = F - L from rfl, Finsupp.sub_apply, hp P E hE, hl P E hE,
      Finsupp.add_apply, add_sub_cancel_left]
  have hn : 0 ≤ G := fun E => (h.2.1 ⟨_,ha E⟩).trans (hg ⟨_,ha E⟩ E rfl).ge
  have hf' : PullsTo a (K+B) (L+G) := he.symm ▸ hf
  have hc' : RCartier (L+G) := he.symm ▸ hc
  refine ⟨L,G,⟨⟨hy,hL,hc'⟩,hn,?_⟩,hl,hg,hf',smallBig hπ h.1.1 hy ha hg,
    smallBig hπ h.1.1 hy ha (he.symm ▸ hp)⟩
  intro W hw b
  obtain ⟨M,hM,hm,hd⟩ := h.2.2 W hw (Resolution.compose a b)
  refine ⟨M,hM,?_,fun E => ?_⟩
  · intro Q E hE
    have h' : (Resolution.compose a b).f E.val = a.f Q.val := congrArg a.f hE
    exact (hm ⟨_,ha Q⟩ E h').trans (hl ⟨_,ha Q⟩ Q rfl).symm
  · obtain ⟨d,hd,hlt⟩ := hd E
    exact ⟨d,(pullThrough h.1.1 hy hw b h.1.2.2 hc' hf' E d).mpr hd,hlt⟩

def forget (a : Modification Y X) (ha : Small a)
    (φ : BirationalContraction (a.f ≫ π)) : BirationalContraction π where
  Y := φ.Y
  normal := φ.normal
  ρ := φ.ρ
  projective := φ.projective
  W := φ.W
  normalW := φ.normalW
  a := Resolution.compose a φ.a
  b := φ.b
  overBase := (Category.assoc _ _ _).trans φ.overBase
  noExtraction E h := ha ⟨_, φ.noExtraction E h⟩

variable (ha : Small a) (φ : BirationalContraction (a.f ≫ π))

theorem forgetTransform {M : Divisor φ.Y} (hl : PushesTo a L K)
    (hm : TransformsTo φ L M) : TransformsTo (forget a ha φ) K M := by
  intro E P Q he hq
  let R : Prime Y := ⟨_,φ.noExtraction E (by change φ.b.f E.val = Q.val at hq; rw [hq]; exact Q.property)⟩
  exact (hm E R Q rfl hq).trans (hl P R he)

theorem overSourcePrime (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (E : Prime φ.W) (he : Order.coheight ((Resolution.compose a φ.a).f E.val) = 1) :
    Order.coheight (φ.a.f E.val) = 1 := by
  let P : Prime X := ⟨_,he⟩
  obtain ⟨R,hr,_⟩ := a.primeOver hx P
  obtain ⟨J,hj,_⟩ := φ.a.primeOver hy R
  have he' : (Resolution.compose a φ.a).f J.val = P.val := (congrArg a.f hj).trans hr
  have heq : E = J := ((Resolution.compose a φ.a).primeOver hx P).unique rfl he'
  rw [heq,hj,R.property]

include ha in
theorem forgetModel (h : KltPair K B) (hy : KltPair L G)
    (hl : PushesTo a L K) (hg : PushesTo a G B) (hm : LogTerminalModel φ L G) :
    LogTerminalModel (forget a ha φ) K B := by
  obtain ⟨hf,M,H,hM,hk,hb,hn,hklt,⟨⟨hr,hpos⟩,hneg⟩,hnef⟩ := hm
  have hp : PushesTo a (L+G) (K+B) := by
    intro P E he
    rw [Finsupp.add_apply, Finsupp.add_apply, hl P E he, hg P E he]
  have h' := pullThrough h.1.1 hy.1.1 φ.normalW φ.a h.1.2.2 hy.1.2.2
    (smallPull h.1.1 hy.1.1 ha h.1.2.2 hp)
  refine ⟨hf,M,H,hM,forgetTransform ha φ hl hk,forgetTransform ha φ hg hb,
    hn,hklt,⟨⟨hr,?_⟩,?_⟩,hnef⟩
  · intro E
    obtain ⟨d,e,hd,he,hde,heq⟩ := hpos E
    exact ⟨d,e,(h' E d).mp hd,he,hde,heq⟩
  · intro E hE hQ
    obtain ⟨d,e,hd,he,hde⟩ := hneg E (overSourcePrime φ h.1.1 hy.1.1 E hE) hQ
    exact ⟨d,e,(h' E d).mp hd,he,hde⟩

end BCHM.Session5
end
end
