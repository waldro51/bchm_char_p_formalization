module

public import BCHM.Session4.ExAmpleAvoid
public import BCHM.Session4.ExDiscrepancyComparison
import BCHM.Session4.DirSupport
import BCHM.Session4.FibreDimensions
import BCHM.Session3.GMainConnected
import BCHM.Session3.GStepsSaturation
import BCHM.Session5.MovContractions
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
Vanishing of the effective comparison over a source centre. The
comparison is anti-nef over the source and its support is saturated.
A zero on any higher model consequently gives avoidability at each
chosen valuation centred there.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y W : Variety k} {π : X.S ⟶ U.S}

omit [IsAlgClosed k] in
theorem pullZeroOutside (a : Modification W X) (hx : IsNormal X.S)
    {D : Divisor X} {E : Prime W} {d : ℝ} (hd : PullbackCoeff a D E d)
    (h : a.f E.val ∉ support D) : d = 0 := by
  let V : X.S.Opens := ⟨(support D)ᶜ,(supportClosed D).isOpen_compl⟩
  apply Directed.coeff_local_zero hx V h hd
  intro P hp
  by_contra hp'
  exact hp (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hp',subset_closure rfl⟩)

omit [IsAlgClosed k] in
theorem outsideOfPullZero (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} {E : Prime W} (hd : PullbackCoeff a D E 0)
    (he : 0 ≤ D) : a.f E.val ∉ support D := by
  obtain ⟨O,ho,_,hz⟩ := Directed.zero_near hx hw ⊤ trivial hd (fun P _ => he P)
  intro h
  obtain ⟨P,hP,h'⟩ := Set.mem_iUnion₂.mp h
  exact Finsupp.mem_support_iff.mp hP (hz P ((specializes_iff_mem_closure.mpr h').mem_open O.isOpen ho))

/-- If a graph comparison misses the whole fibre over the centre of a
prime on a higher model, then that prime is avoidable for the pulled
class on the higher model. -/
theorem avoidsAbove (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y)
    {D : Divisor X} (hd : RCartier D) {G : Divisor φ.Y} (ht : TransformsTo φ D G)
    {M N : Divisor φ.W} (hm : PullsTo φ.a D M) (hn : PullsTo φ.b G N)
    (he : 0 ≤ M-N) (hnef : Nef φ.ρ G)
    (r : Modification W X) (hw : IsNormal W.S) (hf : QFactorial W)
    (P : Prime W) (hz : r.f P.val ∉ φ.a.f '' support (M-N))
    {L : Divisor W} (hL : PullsTo r D L) {H : Divisor W} (hA : Ample (r.f ≫ π) H) :
    Avoidable (r.f ≫ π) L H P := by
  obtain ⟨R,s,t,hR,hst⟩ := commonModel hx r φ.a
  let b := composeModification t φ.b
  have heq : s.f ≫ r.f ≫ π = b.f ≫ φ.ρ := by
    rw [←Category.assoc,hst,Category.assoc,φ.overBase,←Category.assoc]
    rfl
  have hno (F : Prime R) (hh : Order.coheight (b.f F.val) = 1) :
      Order.coheight (s.f F.val) = 1 := by
    let T : Prime φ.W := ⟨_,Resolution.coheight_one φ.b φ.normal (t.f F.val) hh⟩
    apply Resolution.coheight_one r hx
    rw [←Scheme.Hom.comp_apply,hst,Scheme.Hom.comp_apply]
    exact φ.noExtraction T hh
  let ψ : BirationalContraction (r.f ≫ π) :=
    ⟨φ.Y,φ.normal,φ.ρ,φ.projective,R,hR,s,b,heq,hno⟩
  have ht' : TransformsTo ψ L G := by
    intro F A B hA' hB
    let T : Prime φ.W := ⟨_,Resolution.coheight_one φ.b φ.normal (t.f F.val)
      (show Order.coheight (b.f F.val) = 1 by rw [show b.f F.val = B.val from hB];exact B.property)⟩
    let Z : Prime X := ⟨_,φ.noExtraction T (show Order.coheight (b.f F.val) = 1 by
      rw [show b.f F.val = B.val from hB]; exact B.property)⟩
    have hh : r.f A.val = Z.val := by
      rw [←show s.f F.val = A.val from hA',←Scheme.Hom.comp_apply,hst]
      rfl
    exact (ht T Z B rfl hB).trans ((pullPush r hx hw hd hL) Z A hh).symm
  have hMr := pullRCartier φ.a hx φ.normalW hd hm
  have hNr := pullRCartier φ.b φ.normal φ.normalW hnef.1 hn
  obtain ⟨J,hJ,_,_⟩ := pullbackExists φ.normalW hR t M hMr
  obtain ⟨I,hI,_,_⟩ := pullbackExists φ.normalW hR t N hNr
  obtain ⟨U,hU,_,_⟩ := pullbackExists hw hR s L (pullRCartier r hx hw hd hL)
  let c := composeModification s r
  have hJ' := pullbackComposite φ.a t c hst.symm hx φ.normalW hR _ _ _ hd hm hJ
  have hU' := pullbackComposite r s c rfl hx hw hR _ _ _ hd hL hU
  have hu := samePullback c hx hR hd hU' hJ'
  subst U
  have hI' := pullbackComposite φ.b t b rfl φ.normal φ.normalW hR _ _ _ hnef.1 hn hI
  have hji := pullsSub t hJ hI
  have heff := effectivePullback t φ.normalW hR _ _ (realSub hMr hNr) he hji
  obtain ⟨E,hE⟩ := (s.primeOver hw P).exists
  have hav : t.f E.val ∉ support (M-N) := by
    intro hh
    apply hz
    refine ⟨_,hh,?_⟩
    rw [←Scheme.Hom.comp_apply,←hst,Scheme.Hom.comp_apply,hE]
  have hproj : ProjectiveOver (r.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp r.projective.1 hp.1,by rw [Category.assoc,hp.2,r.projective.2]⟩
  exact avoidsOfZeroCoefficient hproj hw hf ψ hy L H hA (J-I) ⟨G,J,I,ht',hU,hI',rfl⟩
    heff ⟨G,ht',hnef⟩ P E hE (pullZeroOutside t φ.normalW (hji E) hav)

private theorem saturated (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor W} (he : 0 ≤ D) (hn : Nef a.f (-D)) {y : W.S} (hy : y ∉ support D) :
    a.f y ∉ a.f '' support D := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := finiteTypeStructure W
  have := LocallyOfFiniteType.jacobsonSpace W.toSpec
  have h := supportClosed D
  have h' := (a.f.isClosedMap _ h).preimage a.f.continuous
  intro hm
  obtain ⟨z,⟨hz,hout⟩,hcl⟩ := nonempty_inter_closedPoints
    (show (a.f ⁻¹' (a.f '' support D) ∩ (support D)ᶜ).Nonempty from ⟨y,hm,hy⟩)
    (h'.isLocallyClosed.inter h.isOpen_compl.isLocallyClosed)
  have hclosed : IsClosed ({a.f z} : Set X.S) := by
    simpa using a.f.isClosedMap _ (show IsClosed ({z} : Set W.S) from hcl)
  have hc := NV.contractionOfModification a hx
  exact hout (Graphs.saturated_on_connected_fibre a hc hw D he hn (a.f z) hclosed hz
    (Session3.connected_singleton hc (a.f z)) rfl)

theorem missesAbove (hx : IsNormal X.S) (φ : BirationalContraction π)
    {D : Divisor X} (hd : RCartier D) {G : Divisor φ.Y}
    {M N : Divisor φ.W} (hm : PullsTo φ.a D M) (hn : PullsTo φ.b G N)
    (he : 0 ≤ M-N) (hnef : Nef φ.ρ G)
    (r : Modification W φ.W) (hw : IsNormal W.S)
    (P : Prime W) (hz : PullbackCoeff r (M-N) P 0) :
    φ.a.f (r.f P.val) ∉ φ.a.f '' support (M-N) := by
  have hMr := pullRCartier φ.a hx φ.normalW hd hm
  have hNr := pullRCartier φ.b φ.normal φ.normalW hnef.1 hn
  have hanti : Nef φ.a.f (-(M-N)) := by
    rw [neg_sub]
    refine (nefCurveCriterion φ.a.f φ.a.projective φ.normalW _ (realSub hNr hMr)).mpr ?_
    intro C hc
    have hc' : C.Vertical (φ.b.f ≫ φ.ρ) := by
      rw [←φ.overBase]
      exact fun x y => congrArg π (hc x y)
    have hnon := (nefCurveCriterion φ.ρ φ.projective φ.normal _ hnef.1).mp hnef
    have hnon' := degreePullOfVertical φ.b φ.normal φ.normalW hnef.1 hn (0 ≤ ·) le_rfl hnon C hc'
    rwa [degreeSub φ.normalW C hNr hMr,degreePullConstant φ.a hx φ.normalW C hc hd hm,sub_zero]
  exact saturated φ.a hx φ.normalW he hanti (outsideOfPullZero r φ.normalW hw hz he)

end BCHM.Session4.FullProgram
end
