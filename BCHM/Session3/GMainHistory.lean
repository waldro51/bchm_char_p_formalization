module
public import BCHM.Session3.GMainRestriction
public import BCHM.Session3.GMainInactive
public import BCHM.Session3.GMainRestore
import BCHM.Session4.ExComposeComparison
import BCHM.Session4.ExDimension
import BCHM.Session4.ExFloorWall
import BCHM.Resolution
import BCHM.Numerical

/-! Histories of the open program. Every current stage is reached from
the restriction of one fixed model by a negative contraction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session1 Session4
variable {k : Type u} [Field k] {W U : Variety k} {f : W.S ⟶ U.S} {z : U.S}
    {p n : ℕ} {s : Stage W}

structure History (f : W.S ⟶ U.S) (z : U.S) (p n : ℕ) (s : Stage W) where
  B : Variety k
  j : B.S ⟶ W.S
  openImage : IsOpenImmersion j
  overK : j ≫ W.toSpec = B.toSpec
  start : Stage B
  b : Modification start.X B
  base_map : b.f = start.π
  restricts : Shrink (S := whole s) s ⟨B,j,openImage,overK,start⟩
  T : ExceptionalState start
  range : InRange p T.stage.X
  dim : topologicalKrullDim T.stage.X.S = n
  keeps : f ⁻¹' {z} ⊆ Set.range j
  base : ∃ V : U.S.Opens, Set.range j = f ⁻¹' (V : Set U.S)
  normal : IsNormal B.S

variable [alg : IsAlgClosed k]

abbrev History.model (A : History f z p n s) : Model f z p n :=
  ⟨⟨A.B,A.j,A.openImage,A.overK,A.T.stage⟩,A.T.upper,A.range,A.dim,A.keeps,A.base,
    A.normal,A.T.modification A.b A.base_map⟩

def Reached (s : Stage W) (x : Model f z p n) : Prop :=
  ∃ A : History f z p n s, A.model = x

theorem History.reached (A : History f z p n s) : Reached s A.model :=
  ⟨A,rfl⟩

theorem History.first (f : W.S ⟶ U.S) (z : U.S) (s : Stage W)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1) :
    ∃ x : Model f z p n, Reached s x ∧ Initial x := by
  have hx := s.pair.1.2.1.1
  let id := Modification.identity s.X
  let φ : BirationalContraction s.π :=
    ⟨s.X,hx,s.π,s.proj,s.X,hx,id,id,rfl,fun _ h => h⟩
  have ht (D : Divisor s.X) : TransformsTo φ D D := fun _ _ _ hp hq =>
    congrArg D (Subtype.ext (hq.symm.trans hp))
  have hd' := s.pair.1.2.1.2.2
  obtain ⟨A,hA',_,_⟩ := pullbackExists hx hx id s.D hd'
  have hn' : Negative φ s.D s.D :=
    ⟨⟨hd',fun J => ⟨A J,A J,hA' J,hA' J,le_rfl,fun _ => rfl⟩⟩,
      fun _ h h' => (h' h).elim⟩
  let init : ExceptionalState s :=
    ⟨φ,s.fac,s.K,s.B,s.C,s.pair,ht _,ht _,ht _,hn',v,hv,hu⟩
  let H : History f z p n s :=
    ⟨W,𝟙 _,inferInstance,Category.id_comp _,s,a,ha,Shrink.refl (whole s),init,hd,hn,
      fun x _ => ⟨x,rfl⟩,⟨⊤,by ext x;exact ⟨fun _ => trivial,fun _ => ⟨x,rfl⟩⟩⟩,hw⟩
  exact ⟨H.model,H.reached,hc,hδ,hC,hA,hfloor⟩

theorem History.ample (A : History f z p n s) (ha : AmpleFraction s.π s.B) :
    AmpleFraction A.start.π A.start.B := by
  obtain ⟨u,i,hu,he,hi,hπ,hr,_,hb,_⟩ := A.restricts
  obtain ⟨H,hH,hA,hf⟩ := ha
  refine ⟨Open.divisor i H,fun P => hH (Open.prime i P),Open.ample i u hπ hr hA,
    fun P => ?_⟩
  simp only [Fraction,Finsupp.filter_apply,((Open.proper _).mp hb).2]
  simpa only [Open.coeff,Fraction,Finsupp.filter_apply] using hf (Open.prime i P)

private theorem nest {S : Spread W} (t : Stage S.B)
    (V : S.B.S.Opens) (hv : (V : Set S.B.S).Nonempty)
    (r : Stage (Open.openPart S.B V hv))
    (hj : IsOpenImmersion (V.ι ≫ S.j))
    (hk : (V.ι ≫ S.j) ≫ W.toSpec = (Open.openPart S.B V hv).toSpec)
    (h : Shrink (S := whole t) t (restricted t V hv r)) :
    Shrink (S := S) t ⟨_,V.ι ≫ S.j,hj,hk,r⟩ := by
  obtain ⟨u,i,hu,he,hi,h⟩ := h
  have he' : u = V.ι := (Category.comp_id u).symm.trans he
  exact ⟨u,i,hu,congrArg (fun v => v ≫ S.j) he',hi,h⟩

set_option maxHeartbeats 6000000 in
include alg in
theorem History.restrict (A : History f z p n s) (O : U.S.Opens) (ho : z ∈ O)
    (hz : z ∈ Set.range f) :
    ∃ B : History f z p n s, Inc A.model B.model ∧ B.T.upper = A.T.upper ∧
      Set.range B.j = Set.range A.j ∩ f ⁻¹' (O : Set U.S) := by
  have := A.openImage
  let V := (A.j ≫ f) ⁻¹ᵁ O
  have hv : (V : Set A.B.S).Nonempty := by
    obtain ⟨w,hw⟩ := hz
    obtain ⟨x,hx⟩ := A.keeps hw
    exact ⟨x,show f (A.j x) ∈ O by rwa [hx,hw]⟩
  obtain ⟨t,T,b,hb,hstart,ht,hup,hdim⟩ := restrict_state A.start A.T A.b A.base_map V hv
  have hj : IsOpenImmersion (V.ι ≫ A.j) := inferInstance
  have hk : (V.ι ≫ A.j) ≫ W.toSpec = (Open.openPart A.B V hv).toSpec := by
    rw [Category.assoc,A.overK]
  have hr : Set.range (V.ι ≫ A.j) = Set.range A.j ∩ f ⁻¹' (O : Set U.S) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨⟨V.ι y,rfl⟩,y.property⟩
    · rintro ⟨⟨y,rfl⟩,hy⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  let I : Spread W := ⟨A.B,A.j,A.openImage,A.overK,A.start⟩
  have hrest : Shrink (S := whole s) s ⟨_,V.ι ≫ A.j,hj,hk,t⟩ :=
    A.restricts.trans (nest (S := I) A.start V hv t hj hk hstart)
  have hkeep : f ⁻¹' {z} ⊆ Set.range (V.ι ≫ A.j) := by
    rw [hr]
    intro x hx
    refine ⟨A.keeps hx,?_⟩
    change f x = z at hx
    change f x ∈ O
    rwa [hx]
  have hbase : ∃ Q : U.S.Opens, Set.range (V.ι ≫ A.j) = f ⁻¹' (Q : Set U.S) := by
    obtain ⟨Q,hQ⟩ := A.base
    exact ⟨Q ⊓ O,by rw [hr,hQ];rfl⟩
  let B : History f z p n s :=
    ⟨_,V.ι ≫ A.j,hj,hk,t,b,hb,hrest,T,⟨A.range.1,hdim.trans_lt A.range.2⟩,
      hdim.trans A.dim,hkeep,hbase,Open.normalOpenPart A.B A.normal V⟩
  exact ⟨B,⟨nest (S := A.model.S) A.T.stage V hv T.stage hj hk ht,hup.le⟩,hup,hr⟩

include alg in
theorem shrink_histories (s : Stage W) (hz : z ∈ Set.range f) :
    CanShrink (p := p) (n := n) (z := z) (f := f) (Reached s) := by
  rintro _ ⟨A,rfl⟩ O ho
  obtain ⟨B,hB,_,he⟩ := A.restrict O ho hz
  exact ⟨B.model,B.reached,hB,he.le.trans Set.inter_subset_right⟩

include alg in
theorem History.advance (A : History f z p n s)
    {t : Stage A.B} {r : ℝ} (w : Wall A.T.stage t r)
    (hpos : 0 < r) (hle : r ≤ A.T.upper) (hn : Nef t.π (t.D+r • t.C))
    (hw : w.FloorNegative) (hm : Active A.model w.f.f) :
    ∃ B : History f z p n s, Nonempty (Act A.model B.model) := by
  let φ := A.T.φ
  let ψ := mapOfWall w
  obtain ⟨R,a,b,hR,hc⟩ := commonModel φ.normal φ.b ψ.a
  let θ := composedContraction φ ψ a b hR hc
  have trans {D : Divisor A.start.X} {F : Divisor φ.Y} {J : Divisor ψ.Y}
      (hD : TransformsTo φ D F) (hJ : TransformsTo ψ F J) : TransformsTo θ D J :=
    transformsComposed φ ψ a b hR hc hD hJ
  have hK : TransformsTo ψ A.T.K t.K := transformsWallCanonical w
  have hD : TransformsTo φ A.start.D A.T.stage.D := fun E P Q hp hq =>
    congrArg₂ (· + ·) (A.T.canonical E P Q hp hq) (A.T.boundary E P Q hp hq)
  have hD' : TransformsTo ψ A.T.stage.D t.D := fun E P Q hp hq =>
    congrArg₂ (· + ·) (hK E P Q hp hq) (w.boundary E P Q hp hq)
  have hθ := negativeComposed φ ψ a b hR hc A.start.pair.1.2.1.1 A.start.pair.1.2.1.2.2
    hD hD' A.T.comparison (negativeAtWall w hpos)
  let T : ExceptionalState A.start :=
    ⟨θ,t.fac,t.K,t.B,t.C,t.pair,trans A.T.canonical hK,trans A.T.boundary w.boundary,
      trans A.T.scaling w.scaling,hθ,r,hpos,hn⟩
  have hd : topologicalKrullDim T.stage.X.S = topologicalKrullDim A.T.stage.X.S :=
    (dimensionOfModification w.g).trans (dimensionOfModification w.f).symm
  let B : History f z p n s :=
    { A with T := T
             range := ⟨A.range.1,hd.trans_lt A.range.2⟩
             dim := hd.trans A.dim }
  exact ⟨B,⟨r,hpos,hle,le_rfl,t,w,hw,Shrink.refl B.model.S,hm⟩⟩

include alg in
theorem histories_endpoint [CharP k p] (hp : p.Prime)
    (len : ∀ {Y : Variety k}, topologicalKrullDim Y.S = n → InRange p Y → LengthOn Y)
    (a : Modification s.X W) (ha : a.f = s.π) (hz : z ∈ Set.range f)
    (hproper : ProjectiveOver f)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (hcl : IsClosed ({z} : Set U.S))
    (H : Divisor W) (hH : Cartier H) (hpos : 0 ≤ H) (hs : support H = f ⁻¹' {z})
    (stop : Terminates f z p n)
    (step : ∀ A : History f z p n s, ¬Nef A.T.stage.π A.T.stage.D →
      (∃ (B : History f z p n s) (t : Stage B.B) (r : ℝ) (w : Wall B.T.stage t r),
        Inc A.model B.model ∧ 0 < r ∧ r ≤ B.T.upper ∧ Nef t.π (t.D+r • t.C) ∧
        w.FloorNegative) ∨
      ∃ B : History f z p n s, Inc A.model B.model ∧ Removed A.model.S B.model.S) :
    ∃ A : History f z p n s, Nef A.T.stage.π A.T.stage.D := by
  obtain ⟨x,hx,hi⟩ := History.first f z s a ha hw hd hn v hv hu hc hδ hC hA hfloor
  have hmargin (y : Model f z p n) (hy : Reached s y) : ∃ D J, Margin y.S.stage D J := by
    obtain ⟨A,rfl⟩ := hy
    exact restore hp A.start A.T (A.ample hA)
  suffices h : ∃ y : Model f z p n, Reached s y ∧ Nef y.S.stage.π y.S.stage.D by
    obtain ⟨_,⟨A,rfl⟩,he⟩ := h
    exact ⟨A,he⟩
  refine endpoint len _ x hx hi hcl H hH hpos hs hmargin stop ?_
  rintro _ ⟨A,rfl⟩ hn
  rcases step A hn with ⟨B,t,r,w,hB,hp,hle,hnef,hw⟩|⟨B,hB,hrem⟩
  · by_cases hm : Active B.model w.f.f
    · obtain ⟨C,hC⟩ := B.advance w hp hle hnef hw hm
      exact Or.inl ⟨B.model,C.model,B.reached,C.reached,hB,hC⟩
    obtain ⟨y,hy,hxy,hd⟩ := remove_inactive hproper (Reached s) (shrink_histories s hz)
      B.model B.reached w.f w.q w.proj w.left w.cf.2.1 w.rank w.neg hw hm
    exact Or.inr ⟨B.model,y,hy,hB,hxy,hd⟩
  · exact Or.inr ⟨A.model,B.model,B.reached,⟨Shrink.refl _,le_rfl⟩,hB,hrem⟩

end BCHM.Graphs.Discard
end
