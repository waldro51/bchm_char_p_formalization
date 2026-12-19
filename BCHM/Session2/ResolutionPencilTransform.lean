module

public import BCHM.Session2.ResolutionPencilEquality
import BCHM.Session2.Identification
import BCHM.Session2.RestrictedOrders
import BCHM.Session3.AmpleModels
import BCHM.Session3.FlipPositivity
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.GStepsSupport
import BCHM.Adjunction
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Identify the open pencil model with the finite normalization of
the transformed prime by descending the two ample polarizations. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilGraph
open Session3
variable {k : Type u} [Field k] {X Y Z W U R F : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
  {G : Cut C} {B : Pencil J} {T : PencilModel B G}

private theorem identify {π : R.S ⟶ Z.S} {g : U.S ⟶ Z.S} (hz : IsAffine Z.S)
    (hu : IsNormal U.S) (hr : IsNormal R.S) (hf : IsNormal F.S)
    (c : Modification F R) (d : Modification F U) (_h : c.f ≫ π = d.f ≫ g)
    {i : R.S ⟶ X.S} [IsOpenImmersion i] {H : Divisor X} {A : Divisor U}
    (hq : QCartier H) (hA : QCartier A) (hp : Ample π (Open.divisor i H)) (ha : Ample g A)
    {M : Divisor F} (hc : PullsTo c (Open.divisor i H) M) (hd : PullsTo d A M) :
    ∃ l : U.S ⟶ X.S, IsOpenImmersion l ∧ Set.range l = Set.range i ∧
      d.f ≫ l = c.f ≫ i ∧ Restriction l H A := by
  have hq' : QCartier (Open.divisor i H) := by
    obtain ⟨m,hm,_,h',_⟩ := openRestriction i hq (Open.coeff i H)
    exact ⟨m,hm,h'⟩
  obtain ⟨a,ha'⟩ := factorPolarization d c hf hu hr π hz hA hq' hp hd hc
  obtain ⟨b,hb'⟩ := factorPolarization c d hf hr hu g hz hq' hA ha hc hd
  have := Models.epi_modification c
  have := Models.epi_modification d
  have h1 : a ≫ b = 𝟙 _ := by rw [← cancel_epi d.f,← Category.assoc,ha',hb',Category.comp_id]
  have h2 : b ≫ a = 𝟙 _ := by rw [← cancel_epi c.f,← Category.assoc,hb',ha',Category.comp_id]
  have : IsIso a := ⟨b,h1,h2⟩
  refine ⟨a ≫ i,inferInstance,?_,by rw [← Category.assoc,ha'],openRestriction _ hq (fun Q => ?_)⟩
  · rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      a.surjective,Set.image_univ]
  · obtain ⟨E,hE,_⟩ := d.primeOver hu Q
    rw [← hd.pushesTo hu hf Q E hE,Open.prime_comp,
      ← Open.coeff i H (Open.prime a Q),← hc.pushesTo hr hf _ E]
    rw [← ha',Scheme.Hom.comp_apply,hE]
    rfl

private theorem zero (B : Pencil J) : B.P B.E = 0 := by
  let V : X.S.Opens := ⟨(support C.P)ᶜ,(Graphs.support_closed _).isOpen_compl⟩
  have he : EquationOn C.P V 1 := by
    refine ⟨one_ne_zero,fun P hP => ?_⟩
    have hz : C.P P = 0 := by_contra fun h => hP (Graphs.support_of_coeff h)
    simp [ord,hz]
  have h := (B.pull B.E).unique (he.pullCoeff B.r B.E
    (by rw [B.exceptional];exact C.avoids.1)) D.dlt.1.2.1.1
  simpa [ord] using h

theorem compatible (hb : B.Properties) (T : PencilModel B G) (ht : T.Compares)
    (O : B.V.S.affineOpens) (ho : B.f.f B.E.val ∈ O.1)
    (j : Z.S ⟶ B.V.S) [IsOpenImmersion j] (hj : j ≫ B.V.toSpec = Z.toSpec)
    (hr : Set.range j = (O.1 : Set B.V.S))
    (a : Modification Y Z) (ha : Small a) (hy : IsNormal Y.S)
    (e : B.Y.F ≃+* Y.F) (he : ∀ b, RestrictsFunction (a.f ≫ j) b (e (B.f.pull b)))
    (P : Divisor Y) (hq : QCartier P) (hp : Ample a.f P)
    (hP : ∀ (F : Prime B.Y) (L : Prime Y), B.f.f F.val = j (a.f L.val) → B.P F = P L)
    (L : Prime Y) (hL : B.f.f B.E.val = j (a.f L.val)) (ν : Normalization L U) :
    ∃ (i : U.S ⟶ T.R.T.S) (H : Divisor U),
      IsOpenImmersion i ∧ Set.range i = T.π ⁻¹' (O.1 : Set B.V.S) ∧
      i ≫ T.π = ν.ι ≫ a.f ≫ j ∧ Restriction i T.H H ∧ Restriction ν.ι P H := by
  have hz := normal j B.gw.1
  have h0 : P L = 0 := (hP _ _ hL).symm.trans (zero B)
  obtain ⟨H,hH,hqH,hrH⟩ := restrictionExists hy ν hq h0
  obtain ⟨σ,hσ⟩ := residues B.gx.1 hy T.ν ν (order B.gw.1 hz hb.2.1 ha he hL)
  obtain ⟨R,i,q,hi,hi',hq',h,hir⟩ := base T.π T.projective j hj
    (by rw [PencilRoots.generic ht,hr];exact ho)
  have := Open.dominant i
  obtain ⟨F,c,d,hf,hf',hcd⟩ := overBase ht a e he hL ν σ hσ i q hq' h
  obtain ⟨M,hd,_,_⟩ := pullbackExists ν.normal hf d H hrH
  have hc := equal hb ht O j hr a ha hy e he hq hp hP hL h0 ν hH σ hσ i hi' hir c d hf hcd hd
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have htq : QCartier T.H := by obtain ⟨n,hn,_,hc,_⟩ := T.pol;exact ⟨n,hn,hc⟩
  obtain ⟨l,hl,hlr,hl',hlH⟩ := identify (affine j hr) ν.normal (normal i T.R.normal)
    hf c d hf' htq hqH (Open.ample i j h hir T.ample) (ample hy a.f hq hp h0 hH) hc hd
  refine ⟨l,H,hl,by rw [hlr,hir,hr],?_,hlH,hH⟩
  have := Models.epi_modification d
  rw [← cancel_epi d.f,← Category.assoc,hl',Category.assoc,h,← Category.assoc,hf']
  simp only [Category.assoc]

theorem transform (hb : B.Properties) (T : PencilModel B G) (ht : T.Compares)
    (O : B.V.S.affineOpens) (ho : B.f.f B.E.val ∈ O.1)
    (j : Z.S ⟶ B.V.S) (hj : IsOpenImmersion j) (hr : Set.range j = (O.1 : Set B.V.S))
    (a : Modification Y Z) (ha : Small a) (hy : IsNormal Y.S)
    (e : B.Y.F ≃+* Y.F) (he : ∀ b, RestrictsFunction (a.f ≫ j) b (e (B.f.pull b)))
    (P : Divisor Y) (hq : QCartier P) (hp : Ample a.f P)
    (hP : ∀ (F : Prime B.Y) (L : Prime Y), B.f.f F.val = j (a.f L.val) → B.P F = P L)
    (L : Prime Y) (hL : B.f.f B.E.val = j (a.f L.val)) :
    ∃ (U : Variety k) (ν : Normalization L U) (i : U.S ⟶ T.R.T.S) (H : Divisor U),
      IsOpenImmersion i ∧ Set.range i = T.π ⁻¹' (O.1 : Set B.V.S) ∧
      i ≫ T.π = ν.ι ≫ a.f ≫ j ∧ Restriction i T.H H ∧ Restriction ν.ι P H := by
  obtain ⟨N,_⟩ := reducedPrime L
  let ν := N.comparison
  have := ν.finite
  let Z' := chart j
  let Y' := overSource (Z := Z') a.f a.projective.1
  let a' : Modification Y' Z' := ⟨a.f,⟨a.projective.1,rfl⟩,a.pull,a.generic⟩
  let U' := overSource (Z := Y') ν.ι (Resolution.finiteProjective ν.ι)
  let ν' : Normalization (X := Y') L U' :=
    ⟨ν.ι,ν.finite,ν.normal,rfl,ν.generic,ν.birational⟩
  exact ⟨N.T,ν,compatible (Z := Z') (Y := Y') (U := U') hb T ht O ho j rfl hr a' ha hy e he
    P hq hp hP L hL ν'⟩

end BCHM.Comparison.PencilGraph
end
end
