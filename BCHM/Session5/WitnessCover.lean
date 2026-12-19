module

public import BCHM.FibreSeparation
public import BCHM.Types.Steps
public import BCHM.Session5.MovProbe
import BCHM.Session5.MovPoint
import BCHM.Session5.MovGeneral
import BCHM.Session5.MovStrict
import BCHM.Session5.DesModels
import BCHM.Session5.Compare
import BCHM.Session5.GraphOpen
import BCHM.Session4.DirSNC
import BCHM.Session4.NonLocus
import BCHM.Session3.Crossings
import BCHM.Session1.Linear
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! The non-klt set of a boundary containing the fibre ideal to high
order covers the whole fibre image. Test closed points on a dense open
of the fibre and then use properness of the resolution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.WitnessCover
open MovingJet MovingPlace
variable {k : Type u} [Field k] {X T W V U : Variety k}
  {π : X.S ⟶ U.S}

def Good (R : MapGraph π) (O : X.S.Opens) (z : R.Y.S) : Prop :=
  IsIrreducible (R.b ⁻¹' {z}) ∧
    ((R.b ⁻¹' {z}) ∩ (R.a.f ⁻¹' (O : Set X.S))).Nonempty

theorem general [IsAlgClosed k] [Uncountable k] (R : MapGraph π)
    (hc : Contraction R.b) (O : X.S.Opens) (ho : genericPoint X.S ∈ O) :
    VeryGeneral R.Y (Good R O) := by
  have h := (genericFibreDimension R.b hc R.normal).inter
    ((VeryGeneral.ofOpen O ⟨_,ho⟩).pull R.a.f R.a.projective.2
      (Resolution.surjective R.a).denseRange)
  refine (h.push R.b hc.1.2 hc.2.2.1.denseRange).imp ?_
  rintro _ ⟨x,_,rfl,⟨hi,_⟩,hm⟩
  exact ⟨hi,x,rfl,hm⟩

lemma closed (Γ : Divisor T) : IsClosed (BPF.NonKltSet Γ) := by
  have h : {E : Prime T | 1 ≤ Γ E}.Finite := by
    refine Γ.support.finite_toSet.subset fun E he => Finsupp.mem_support_iff.mpr ?_
    exact (zero_lt_one.trans_le he).ne'
  exact h.isClosed_biUnion fun _ _ => isClosed_closure

lemma overGraph (R : MapGraph π) (O : X.S.Opens) [IsIso (R.a.f ∣_ O)]
    (a : Modification T X) (g : T.S ⟶ R.Y.S) (hr : Resolves R a g)
    {x : R.W.S} (hx : R.a.f x ∈ O) (t : T.S) (ht : a.f t = R.a.f x) : g t = R.b x := by
  obtain ⟨Y,b,d,hb,hd⟩ := hr
  obtain ⟨y,rfl⟩ := Resolution.surjective b t
  have hy : d.f y = x := by
    apply NR.pointUnique ⟨O,hx,inferInstance⟩
    rw [← Scheme.Hom.comp_apply,← hb]
    exact ht
  rw [← Scheme.Hom.comp_apply,hd,Scheme.Hom.comp_apply,hy]

/-- Pass to a common model on which the probe and the quotient map
are simultaneously defined. The graph map is unique over the open. -/
lemma square (R : MapGraph π) (a : Modification T X) (g : T.S ⟶ R.Y.S)
    (hr : Resolves R a g) (hx : IsNormal X.S) (v : Place X) :
    ∃ (W : Variety k) (r : Modification W T) (s : Modification W v.T) (d : W.S ⟶ R.W.S),
      IsNormal W.S ∧ r.f ≫ a.f = s.f ≫ v.a.f ∧
        r.f ≫ a.f = d ≫ R.a.f ∧ r.f ≫ g = d ≫ R.b := by
  obtain ⟨V,b,c,hb,hc⟩ := hr
  obtain ⟨W,u,s,hw,he⟩ := commonModel hx (chainMod b a) v.a
  refine ⟨W,chainMod u b,s,u.f ≫ c.f,hw,?_,?_,?_⟩
  · change (u.f ≫ b.f) ≫ a.f = _
    rw [Category.assoc]
    exact he
  · change (u.f ≫ b.f) ≫ a.f = _
    rw [Category.assoc,hb,Category.assoc]
  change (u.f ≫ b.f) ≫ g = _
  rw [Category.assoc,hc,Category.assoc]

/-- At an isomorphism point of the graph projection, the ideal of
the fibre maps into the extension of the ideal of the source point. -/
lemma ideal (R : MapGraph π) (O : X.S.Opens) [IsIso (R.a.f ∣_ O)]
    (d : W.S ⟶ R.W.S) (p : W.S) (hp : R.a.f (d p) ∈ O) :
    pointIdeal (d ≫ R.b) p ≤ pointIdeal (d ≫ R.a.f) p := by
  have := Directed.iso_stalk R.a (d p) ⟨O,hp,inferInstance⟩
  have he : pointIdeal R.a.f (d p) = maximalIdeal _ :=
    map_maximalIdeal_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  rw [pointIdealComp d R.a.f,he]
  exact pointIdealOp d R.b p

lemma order (v : Place X) (s : Modification W v.T) (hw : IsNormal W.S)
    (P : Prime W) (hp : s.f P.val = v.E.val)
    {t : v.T.S.presheaf.stalk v.E.val} (ht : pointIdeal v.a.f v.E.val = Ideal.span {t})
    (u : W.S.presheaf.stalk P.val) (hu : u ≠ 0)
    (hm : u ∈ pointIdeal (s.f ≫ v.a.f) P.val) :
    (ord v.E (Graphs.germ v.T v.E.val t) : ℝ) ≤
      ord P (algebraMap _ W.S.functionField u) := by
  let b := v.T.S.presheaf.stalkSpecializes (specializes_of_eq hp) t
  have he (x : v.T.S) (h : x = v.E.val) :
      pointIdeal v.a.f x = Ideal.span {v.T.S.presheaf.stalkSpecializes (specializes_of_eq h) t} := by
    subst x
    rw [v.T.S.presheaf.stalkSpecializes_refl]
    exact ht
  have hb : pointIdeal v.a.f (s.f P.val) = Ideal.span {b} := he _ hp
  rw [pointIdealComp,hb,Ideal.map_span,Set.image_singleton] at hm
  obtain ⟨w,hw'⟩ := Ideal.mem_span_singleton.mp hm
  have hne : s.f.stalkMap P.val b * w ≠ 0 := hw' ▸ hu
  have hg : Graphs.germ v.T (s.f P.val) b = Graphs.germ v.T v.E.val t :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (v.T.S.presheaf.stalkSpecializes_comp (genericPoint_specializes (s.f P.val))
        (specializes_of_eq hp))) t
  have hval : ord P (algebraMap _ W.S.functionField (s.f.stalkMap P.val b)) =
      ord v.E (Graphs.germ v.T v.E.val t) := by
    rw [s.pull_stalk]
    exact (s.ord_pull v.normal hw P v.E hp _).trans (congrArg (ord v.E) hg)
  rw [hw',map_mul,← hval]
  unfold ord
  rw [Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero (left_ne_zero_of_mul hne))
    (Scheme.algebraMap_functionField_ne_zero (right_ne_zero_of_mul hne)),Int.cast_add]
  apply le_add_of_nonneg_right
  exact_mod_cast Scheme.ord_algebraMap_nonneg (right_ne_zero_of_mul hne)

lemma pullBound (r : Modification W T) (ht : IsNormal T.S)
    {F M : Divisor T} {P : Prime W} {d c e : ℝ}
    (hM : PullbackCoeff r M P d) (hF : PullbackCoeff r F P e)
    (V : T.S.Opens) (hv : r.f P.val ∈ V)
    (hle : ∀ E : Prime T, E.val ∈ V → c * F E ≤ M E) : c * e ≤ d := by
  have h := Residues.nonnegOn (hM.add_smul hF (-c)) ht V hv fun E hE => by
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,neg_mul,← sub_eq_add_neg]
    exact sub_nonneg.mpr (hle E hE)
  rwa [neg_mul,← sub_eq_add_neg,sub_nonneg] at h

set_option maxHeartbeats 1400000 in
lemma probeWeight (R : MapGraph π) (O : X.S.Opens) [IsIso (R.a.f ∣_ O)]
    (x : R.W.S) (hx : R.a.f x ∈ O)
    (a : Modification T X) (g : T.S ⟶ R.Y.S) (hr : Resolves R a g)
    (hn : IsNormal X.S) (ht : IsNormal T.S) {B : Divisor X} (hb : RCartier B)
    {F M : Divisor T} (hf : FibreEquations g (R.b x) F) (hm : PullsTo a B M)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ E : Prime T, a.f E.val ∈ O → c * F E ≤ M E)
    (v : Place X) (hv : v.center = R.a.f x)
    {t : v.T.S.presheaf.stalk v.E.val} (hpt : pointIdeal v.a.f v.E.val = Ideal.span {t})
    {N : Divisor v.T} (hN : PullsTo v.a B N) (hN' : RCartier N) :
    c * ord v.E (Graphs.germ v.T v.E.val t) ≤ N v.E := by
  obtain ⟨Y,r,s,d,hy,he,he',hg⟩ := square R a g hr hn v
  obtain ⟨P,hp,_⟩ := s.primeOver v.normal v.E
  have hpx : a.f (r.f P.val) = R.a.f x := by
    rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,hp]
    exact hv
  have hpd : R.a.f (d P.val) ∈ O := by
    rw [← Scheme.Hom.comp_apply,← he',Scheme.Hom.comp_apply,hpx]
    exact hx
  have hpz := overGraph R O a g hr hx _ hpx
  obtain ⟨b,hb',⟨V,hV,heq⟩,hbI,_⟩ := hf (r.f P.val)
  let u := r.f.stalkMap P.val b
  have hu : u ≠ 0 := by
    intro hz
    apply (map_ne_zero_iff _ r.pull.injective).mpr (Scheme.algebraMap_functionField_ne_zero hb')
    rw [← r.pull_stalk,show r.f.stalkMap P.val b = 0 from hz,map_zero]
  have hi : u ∈ pointIdeal (s.f ≫ v.a.f) P.val := by
    rw [← he,he']
    apply ideal R O d _ hpd
    rw [← hg,pointIdealComp,hbI hpz,Ideal.map_span,Set.image_singleton]
    exact Ideal.mem_span_singleton_self _
  have ho := order v s hy P hp hpt u hu hi
  rw [show algebraMap _ Y.S.functionField u = _ from r.pull_stalk P.val b] at ho
  obtain ⟨J,hJ,_,hj⟩ := pullbackExists v.normal hy s N hN'
  have hrM := (pullCoeffComposite (c := chainMod s v.a) he hn ht hb hm P _).mpr
    ((pullCoeffComposite (c := chainMod s v.a) rfl hn v.normal hb hN P _).mp (hJ P))
  rw [hj v.E P hp] at hrM
  exact (mul_le_mul_of_nonneg_left ho hc).trans
    (pullBound r ht hrM (heq.pullCoeff r P hV) (a.f ⁻¹ᵁ O)
      (show a.f (r.f P.val) ∈ O by rw [hpx];exact hx) hle)

lemma crossings (a : Modification T X) {B K : Divisor X} {L Γ : Divisor T}
    (hs : BPF.Resolves a B) (hx : IsNormal X.S)
    (hp : PushesTo a L K) (hd : PullsTo a (K+B) (L+Γ)) :
    ∀ t, SNCAt Γ t := by
  obtain ⟨ht,Z,hZ,hex,_,hs⟩ := hs
  intro t
  apply Session3.sncAtOfStrictAt finiteOrderSupport ht Z Γ _ t (hs t)
  simp only [support,Set.iUnion_subset_iff]
  intro E hE
  by_cases he : BCHM.Exceptional a E
  · exact hex E he
  let P : Prime X := ⟨a.f E.val,not_not.mp he⟩
  have eq := hd.pushesTo hx ht P E rfl
  rw [Finsupp.add_apply,Finsupp.add_apply,hp P E rfl] at eq
  have hP : B P ≠ 0 := (add_left_cancel eq : Γ E = B P) ▸ Finsupp.mem_support_iff.mp hE
  apply closure_minimal _ Z.isClosed
  exact Set.singleton_subset_iff.mpr (hZ
    (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hP,subset_closure rfl⟩))

variable [IsAlgClosed k]

lemma centre (a : Modification T X) {B K : Divisor X} {L Γ : Divisor T}
    (hs : BPF.Resolves a B) (hk : SubPair K B) (hl : IsCanonical L)
    (hp : PushesTo a L K) (hd : PullsTo a (K+B) (L+Γ))
    {x : X.S} (hx : x ∈ NonLocus K B) :
    ∃ t ∈ BPF.NonKltSet Γ, a.f t = x := by
  obtain ⟨E,hE,hx⟩ := Session4.nonLocusOnResolution hk a hs.1 hl hp hd
    (crossings a hs hk.1 hp hd) hx
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have he : a.f E.val ∈ a.f '' E.locus := ⟨E.val,subset_closure rfl,rfl⟩
  have h : x ∈ a.f '' E.locus := closure_minimal
    (Set.singleton_subset_iff.mpr he) (a.f.isClosedMap E.locus isClosed_closure) hx
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,Set.mem_iUnion₂.mpr ⟨E,hE.le,ht⟩,he⟩

set_option maxHeartbeats 1500000 in
lemma atPoint (R : MapGraph π) (O : X.S.Opens) [IsIso (R.a.f ∣_ O)]
    (ho : ∀ x ∈ O, IsRegularLocalRing (X.S.presheaf.stalk x))
    {n : ℕ} (hn : 0 < n) (hd : topologicalKrullDim X.S = n)
    (x : R.W.S) (hx : R.a.f x ∈ O) (hcl : IsClosed ({x} : Set R.W.S))
    (a : Modification T X) (g : T.S ⟶ R.Y.S) (hr : Resolves R a g)
    {K B : Divisor X} (hk : KltPair K 0) (hb : RCartier B) (ht : IsNormal T.S)
    {F M : Divisor T} (hf : FibreEquations g (R.b x) F) (hm : PullsTo a B M)
    (hle : ∀ E : Prime T, a.f E.val ∈ O → ((n:ℝ)+1) * F E ≤ M E) :
    R.a.f x ∈ NonLocus K B := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨v,t,c,hv,hpt,ht',hα,hc⟩ := pointProbe hk hd _ (NR.closedImage R.a.f
    R.a.projective.2 x hcl) (ho _ hx)
  obtain ⟨N,hN,hN',_⟩ := pullbackExists hk.1.1 v.normal v.a B hb
  have h := probeWeight R O x hx a g hr hk.1.1 ht hb hf hm (by positivity) hle v hv hpt hN hN'
  have ht'' : (0 : ℝ) < ord v.E (Graphs.germ v.T v.E.val t) := by exact_mod_cast ht'
  obtain ⟨L,hL,hpush,hK⟩ := hα
  refine ⟨v,c - N v.E,⟨L,hL,hpush,?_⟩,?_,hv ▸ subset_closure rfl⟩
  · have hp := hK.add_smul (hN v.E) 1
    rw [add_zero,one_smul,one_mul] at hp
    rw [sub_sub_eq_add_sub]
    convert hp using 1
    ring
  linarith

theorem covers (R : MapGraph π) (O : X.S.Opens) [IsIso (R.a.f ∣_ O)]
    (ho : ∀ x ∈ O, IsRegularLocalRing (X.S.presheaf.stalk x))
    {n : ℕ} (hn : 0 < n) (hd : topologicalKrullDim X.S = n)
    {z : R.Y.S} (hz : IsClosed ({z} : Set R.Y.S)) (hZ : Good R O z)
    (a : Modification T X) (g : T.S ⟶ R.Y.S) (hr : Resolves R a g)
    {K B : Divisor X} (hk : KltPair K 0) (hb : RCartier B) (hs : BPF.Resolves a B)
    {L Γ : Divisor T} (hl : IsCanonical L) (hp : PushesTo a L K)
    (hd' : PullsTo a (K+B) (L+Γ)) {F M : Divisor T}
    (hf : FibreEquations g z F) (hm : PullsTo a B M)
    (hle : ∀ E : Prime T, a.f E.val ∈ O → ((n:ℝ)+1) * F E ≤ M E) :
    FibreImage R z ⊆ a.f '' (BPF.NonKltSet Γ ∩ g ⁻¹' {z}) := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := NR.varietyFiniteType R.W
  have := LocallyOfFiniteType.jacobsonSpace R.W.toSpec
  have hc := a.f.isClosedMap _ ((closed Γ).inter (hz.preimage g.continuous))
  rintro _ ⟨q,hq,rfl⟩
  by_contra hbad
  have hU := O.isOpen.preimage R.a.f.continuous
  have hV := hc.isOpen_compl.preimage R.a.f.continuous
  have hne := hZ.1.2 _ _ hU hV hZ.2 ⟨q,hq,hbad⟩
  obtain ⟨x,⟨hx,hxo,hx'⟩,hcl⟩ := nonempty_inter_closedPoints hne
    ((hz.preimage R.b.continuous).isLocallyClosed.inter (hU.inter hV).isLocallyClosed)
  change R.b x = z at hx
  have h := atPoint R O ho hn hd x hxo hcl a g hr hk hb hs.1 (hx.symm ▸ hf) hm hle
  have hk' : SubPair K B := ⟨hk.1.1,hk.1.2.1,Session1.realAdd
    (show RCartier K by simpa using hk.1.2.2) hb⟩
  obtain ⟨t,ht,he⟩ := centre a hs hk' hl hp hd' h
  exact hx' ⟨t,⟨ht,(overGraph R O a g hr hxo t he).trans hx⟩,he⟩

end BCHM.NV.WitnessCover
end
