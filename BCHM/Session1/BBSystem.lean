module

public import BCHM.Session1.BBTuple
public import BCHM.Session1.DegreeFrame
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! The split linear system on a product. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T P S : Variety k} {ι : Type} [Fintype ι]

structure Pull (f : S.S ⟶ T.S) (i : T.F →ₐ[k] S.F)
    (A : Divisor T) (M : Divisor S) : Prop where
  comp : Degree.Compatible f i.toRingHom
  normal : IsNormal T.S
  source : Cartier A
  target : Cartier M
  frames : ExtendedFrames f i.toRingHom A M

variable {f : S.S ⟶ T.S} {i : T.F →ₐ[k] S.F} {A : Divisor T} {M : Divisor S}

theorem pull (h : Degree.Compatible f i.toRingHom) (hn : IsNormal T.S) (ha : Cartier A) :
    ∃ M : Divisor S, Pull f i A M := by
  obtain ⟨M,hm,hf⟩ := MixedCartier hn (f := f) (i := i.toRingHom) h ha
  exact ⟨M,h,hn,ha,hm,hf⟩

theorem Pull.restrict (h : Pull f i A M) : RestrictsCartier f A M := by
  obtain ⟨t,ht⟩ := frames_of_cartier h.source (f (genericPoint S.S))
  have ht' : i t ≠ 0 := (map_ne_zero_iff _ i.injective).mpr ht.choose_spec.2.1
  refine ⟨h.source,h.target,t,i t,ht,ht',fun Q => ?_⟩
  obtain ⟨u,hu⟩ := frames_of_cartier h.source (f Q.val)
  obtain ⟨U,hU,hn,hM⟩ := h.frames Q.val u hu
  have hn' : i u ≠ 0 := hn
  refine ⟨u,i (u/t),hu,h.comp.function _,?_,?_⟩
  · rw [map_div₀];exact div_ne_zero hn' ht'
  rw [map_div₀,mul_div_cancel₀ _ ht']
  exact hM Q hU

theorem Pull.frame (h : Pull f i A M) {y : S.S} {t : T.F} (ha : LocalEquation A (f y) t) :
    LocalEquation M y (i t) := h.frames y t ha

theorem addFrame {V : Divisor S} {y : S.S} {a b : S.F}
    (ha : LocalEquation M y a) (hb : LocalEquation V y b) :
    LocalEquation (M+V) y (a*b) := by
  obtain ⟨U,hu,h0,hU⟩ := ha
  obtain ⟨W,hw,h1,hW⟩ := hb
  refine ⟨U ⊓ W,⟨hu,hw⟩,mul_ne_zero h0 h1,fun Q hQ => ?_⟩
  rw [Finsupp.add_apply,hU Q hQ.1,hW Q hQ.2,ord,ord,ord,Scheme.ord_mul h0 h1,Int.cast_add]

theorem unitIff (h : IsNormal S.S) {y : S.S} {v w : S.F} (hw : LocalEquation M y w)
    (a : S.S.presheaf.stalk y) (ha : algebraMap _ S.S.functionField a = w*v) :
    GeneratesAt M 1 v y ↔ IsUnit a := by
  refine ⟨fun hv => ?_,fun h => Pairing.unit_generates hw a h ha⟩
  obtain ⟨b,hb,hb'⟩ := ratio_unit h hw (genInv hv)
  rw [div_inv_eq_mul] at hb'
  exact (IsFractionRing.injective _ S.S.functionField (hb'.trans ha.symm)) ▸ hb

def tensor (i : T.F →ₐ[k] S.F) (j : P.F →ₐ[k] S.F) (v : ι → T.F) (w : ι → P.F) : S.F :=
  ∑ l, j (w l) * i (v l)

variable {g : S.S ⟶ P.S} {j : P.F →ₐ[k] S.F} {B : Divisor P} {L : Divisor S}

theorem tensorGerm (h : Pull f i A M) (h' : Pull g j B L) {y : S.S}
    {a : T.F} {b : P.F} (ha : LocalEquation A (f y) a) (hb : LocalEquation B (g y) b)
    {v : ι → T.F} {w : ι → P.F} (hv : ∀ l, IsSection A ⊤ 1 (v l))
    (hw : ∀ l, IsSection B ⊤ 1 (w l)) :
    ∃ u : S.S.presheaf.stalk y,
      algebraMap _ S.S.functionField u = i a * j b * tensor i j v w := by
  choose r hr using fun l => Pairing.section_germ h.normal ha (hv l)
  choose s hs using fun l => Pairing.section_germ h'.normal hb (hw l)
  refine ⟨∑ l, (g.stalkMap y (s l)) * (f.stalkMap y (r l)),?_⟩
  rw [map_sum,tensor,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul,← h'.comp.germ,← h.comp.germ,hs,hr]
  change j (b*w l) * i (a*v l) = _
  rw [map_mul,map_mul];ring

theorem tensorSection (h : Pull f i A M) (h' : Pull g j B L)
    {v : ι → T.F} {w : ι → P.F} (hv : ∀ l, IsSection A ⊤ 1 (v l))
    (hw : ∀ l, IsSection B ⊤ 1 (w l)) : IsSection (M+L) ⊤ 1 (tensor i j v w) := by
  by_cases he : tensor i j v w = 0
  · exact Or.inl he
  apply (unroundedSectionTest _ _ _ _ he).mpr
  intro Q _
  obtain ⟨a,ha⟩ := frames_of_cartier h.source (f Q.val)
  obtain ⟨b,hb⟩ := frames_of_cartier h'.source (g Q.val)
  obtain ⟨U,hu,ht,hU⟩ := addFrame (h.frame ha) (h'.frame hb)
  obtain ⟨u,hg⟩ := tensorGerm h h' ha hb hv hw
  have hn : u ≠ 0 := fun e => mul_ne_zero ht he (by rw [← hg,e,map_zero])
  rw [Nat.cast_one,one_mul,hU Q hu,add_comm,← Int.cast_add,ord,ord,← Scheme.ord_mul ht he,← hg]
  exact_mod_cast Scheme.ord_algebraMap_nonneg hn

end BCHM.BB.Products
end

/-! Generation at the generic point of each closed fibre, and along one
entire fibre of the family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T P S : Variety k} {ι : Type} [Fintype ι]
    {A : Divisor T} {M : Divisor S} {B : Divisor P} {L : Divisor S}
    {v : ι → T.F} {w : ι → P.F}

theorem evalUnit (R R' W : Type u) [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
    [CommRing W] [IsLocalRing W] (f : R →+* W) [IsLocalHom f] (g : R' →+* W) [IsLocalHom g]
    (σ : k →+* R) (α : k →+* R') (β : R' →+* k)
    (hc : ∀ a, f (σ a) = g (α a))
    (hβ : ∀ a, β (α a) = a) (hker : ∀ x, β x = 0 ↔ x ∈ maximalIdeal R')
    (u : ι → R) (w : ι → R') :
    IsUnit (∑ j, g (w j) * f (u j)) ↔ IsUnit (∑ j, σ (β (w j)) * u j) := by
  have h (i) : residue W (g (w i)) = residue W (f (σ (β (w i)))) := by
    rw [hc,← sub_eq_zero,← map_sub,← map_sub,residue_eq_zero_iff]
    apply map_nonunit
    rw [← hker,map_sub,hβ,sub_self]
  have hu (z : R) : residue W (f z) ≠ 0 ↔ IsUnit z :=
    (residue_ne_zero_iff_isUnit _).trans ⟨isUnit_of_map_unit _ _, fun h => h.map _⟩
  rw [← residue_ne_zero_iff_isUnit,← hu]
  simp only [map_sum,map_mul,h]

theorem genSpecial [IsAlgClosed k] {C : Product T P S} (h : Pull C.a C.i A M)
    (h' : Pull C.b C.flip.i B L)
    (hv : ∀ l, IsSection A ⊤ 1 (v l))
    {z : ι → k} {y : S.S} {Q : Prime P} (hy : C.b y = Q.val)
    (hb : LocalEquation B Q.val 1)
    (hs : ∀ j, w j = algebraMap k P.F (z j) ∨
      0 < ord Q (w j - algebraMap k P.F (z j)))
    (hg : GeneratesAt A 1 (∑ j, z j • v j) (C.a y)) :
    GeneratesAt (M+L) 1 (tensor C.i C.flip.i v w) y := by
  have := P.locallyFiniteType
  obtain ⟨α,β,hα,hβ,hker⟩ := evaluationAtClosed (X := P) _ (Dimension.CurveTheory.closedPrime C.dP Q)
  choose u hu hu' using fun j => integralAt C.nP Q α β hα hβ hker (z j) (w j) (hs j)
  obtain ⟨g,hg',hg''⟩ := stalkLift C.b C.flip.i.toRingHom C.flip.compatible y _ hy
  let f := (C.a.stalkMap y).hom
  let σ := ((Scheme.ΓSpecIso (.of k)).inv ≫ T.toSpec.appTop ≫
    T.S.presheaf.germ ⊤ (C.a y) trivial).hom
  let r := algebraMap (T.S.presheaf.stalk (C.a y)) T.S.functionField
  have hr (a : k) : r (σ a) = algebraMap k T.F a :=
    T.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
  have hf (a) : algebraMap _ S.S.functionField (f a) = C.i (r a) :=
    (C.compatible.germ y a).symm
  have hc (a) : f (σ a) = g (α a) := by
    apply IsFractionRing.injective _ S.S.functionField
    rw [hf,hr,hg'',hα,AlgHom.commutes]
    exact (C.flip.i.commutes a).symm
  obtain ⟨t,ht⟩ := frames_of_cartier h.source (C.a y)
  choose b hB using fun l => Pairing.section_germ h.normal ht (hv l)
  have hsum : r (∑ l, σ (β (u l)) * b l) = t * ∑ j, z j • v j := by
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul,hr,hu',show r (b l) = t*v l from hB l,Algebra.smul_def,mul_left_comm]
  have hu₁ := (unitIff C.nT ht _ hsum).mp hg
  have hu₂ := (evalUnit _ _ _ f g σ α β hc hβ hker b u).mpr hu₁
  have hb' : LocalEquation B (C.b y) 1 := by rw [hy];exact hb
  refine Pairing.unit_generates (addFrame (h.frame ht) (h'.frame hb')) _ hu₂ ?_
  rw [map_sum,tensor,Finset.mul_sum,map_one,mul_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul,hg'',hu,hf,show r (b l) = t*v l from hB l,map_mul]
  rw [mul_comm, mul_assoc,mul_comm (C.i (v l))] <;> rfl

theorem genGeneric [IsAlgClosed k] {C : Product T P S} (h : Pull C.a C.i A M)
    (h' : Pull C.b C.flip.i B L)
    (hv : LinearIndependent k v) {Q : Prime P} {t : P.F} (ht : LocalEquation B Q.val t)
    (hw : ∀ l, IsSection B ⊤ 1 (w l))
    (hj : ∃ j, t * w j = 1) :
    ∃ y, C.b y = Q.val ∧ C.a y = genericPoint T.S ∧
      GeneratesAt (M+L) 1 (tensor C.i C.flip.i v w) y := by
  have := P.locallyFiniteType
  obtain ⟨α,β,hα,hβ,hker⟩ := evaluationAtClosed (X := P) _ (Dimension.CurveTheory.closedPrime C.dP Q)
  obtain ⟨y,f,g,ha,hb,hg,hf,hg'⟩ := C.spot Q
  have hc (c : k) : f (algebraMap k T.F c) = g (α c) := by
    apply IsFractionRing.injective _ S.S.functionField
    rw [hf,hg',hα,AlgHom.commutes,AlgHom.commutes]
  choose r hr using fun l => Pairing.section_germ C.nP ht (hw l)
  have hn : (∑ i, β (r i) • v i) ≠ 0 := by
    intro e
    obtain ⟨j,hj⟩ := hj
    have hz := Fintype.linearIndependent_iff.mp hv (fun i => β (r i)) e j
    have he : r j = 1 := IsFractionRing.injective _ P.S.functionField
      (by rw [hr,hj,map_one])
    rw [he,map_one] at hz
    exact one_ne_zero hz
  have hu := (leadingTerm f g α β hc hβ hker v r).mpr hn
  have ht' : LocalEquation B (C.b y) t := by rw [hb];exact ht
  have ha' : LocalEquation A (C.a y) 1 := by rw [ha];exact frameAtGeneric C.dT _ _ one_ne_zero
  refine ⟨y,hb,ha,Pairing.unit_generates (addFrame (h.frame ha') (h'.frame ht')) _ hu ?_⟩
  rw [map_sum,tensor,Finset.mul_sum,map_one,one_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul,hf,hg',hr,map_mul,mul_assoc]
end BCHM.BB.Products
end

/-! Passing to the open locus on which the tensor coordinates generate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T P S V : Variety k} {ι : Type} [Fintype ι]

theorem openVariety (hn : IsNormal S.S) (hp : IsHProjective S.toSpec) (U : S.S.Opens)
    [Nonempty U] : ∃ (V : Variety k) (j : V.S ⟶ S.S) (e : S.F →ₐ[k] V.F),
      IsOpenImmersion j ∧ Set.range j = U ∧ j ≫ S.toSpec = V.toSpec ∧ IsNormal V.S ∧
      Degree.Compatible j e.toRingHom := by
  have := S.compact
  have : AlgebraicGeometry.IsNoetherian S.S := ⟨⟩
  have : IsProper S.toSpec := isProper_of_isProjectiveMorphism _ hp
  have hq : Stacks.HProjective.IsHQuasiProjective (U.ι ≫ S.toSpec) :=
    isHQuasiProjective_of_hasHProjectiveImmersion inferInstance
      ⟨S.S,S.toSpec,U.ι,inferInstance,rfl,hp⟩
  let V : Variety k := ⟨U,U.ι ≫ S.toSpec,hq⟩
  have : IsDominant U.ι := by
    constructor
    rw [denseRange_iff_closure_range,Scheme.Opens.range_ι]
    exact (U.isOpen.dense (Set.nonempty_coe_sort.mp ‹Nonempty U›)).closure_eq
  have he : Degree.Compatible (Y := V) (X := S) U.ι (functionFieldMap U.ι) :=
    (functionFieldMap_fromSpecStalk _).symm
  letI : Algebra k V.F := V.scalars
  let e : S.F →ₐ[k] V.F := { functionFieldMap U.ι with commutes' := he.scalars rfl }
  exact ⟨V,U.ι,e,inferInstance,U.range_ι,rfl,isNormal_open U,he⟩

theorem genOpen (D : Divisor S) (w : ι → S.F) :
    IsOpen {y : S.S | ∃ i, GeneratesAt D 1 (w i) y} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨i,h0,U,hU,h⟩
  exact ⟨U,fun z hz => ⟨i,h0,U,hz,h⟩,U.isOpen,hU⟩

theorem compatComp {f : S.S ⟶ T.S} {j : V.S ⟶ S.S} {i : T.F →ₐ[k] S.F}
    {e : S.F →ₐ[k] V.F} (he : Degree.Compatible j e.toRingHom)
    (hi : Degree.Compatible f i.toRingHom) :
    Degree.Compatible (j ≫ f) (e.comp i).toRingHom := by
  unfold Degree.Compatible at *
  rw [← Category.assoc,he,Category.assoc,hi,← Category.assoc,← Spec.map_comp]
  rfl

theorem genPull {D : Divisor S} {E : Divisor V} {e : S.F →ₐ[k] V.F} {j : V.S ⟶ S.S}
    (h : Pull j e D E) {x : V.S} {s : S.F} (hs : GeneratesAt D 1 s (j x)) :
    GeneratesAt E 1 (e s) x := by
  obtain ⟨U,hU,he,hE⟩ := h.frame (genInv hs)
  rw [map_inv₀] at hE
  refine ⟨(map_ne_zero_iff _ e.injective).mpr hs.1,U,hU,fun Q hQ => ?_⟩
  rw [Nat.cast_one,one_mul,hE Q hQ,ord,ord,Scheme.ord_inv,Int.cast_neg,add_neg_cancel]

theorem tensorComp {f : S.S ⟶ T.S} {g : S.S ⟶ P.S} {j : V.S ⟶ S.S}
    {i : T.F →ₐ[k] S.F} {r : P.F →ₐ[k] S.F}
    {e : S.F →ₐ[k] V.F} (he : Degree.Compatible j e.toRingHom)
    (hn : IsNormal S.S)
    {A : Divisor T} {M : Divisor S} {B : Divisor P} {L : Divisor S}
    {E E' : Divisor V}
    (h : Pull f i A M) (h' : Pull g r B L)
    (he₁ : Pull (j ≫ f) (e.comp i) A E) (he₂ : Pull (j ≫ g) (e.comp r) B E') :
    Pull j e (M+L) (E+E') := by
  obtain ⟨D,hD⟩ := pull he hn (cartier_add h.target h'.target)
  have eq : D = E+E' := by
    ext Q
    obtain ⟨a,ha⟩ := frames_of_cartier h.source (f (j Q.val))
    obtain ⟨b,hb⟩ := frames_of_cartier h'.source (g (j Q.val))
    obtain ⟨U,hU,_,hW⟩ := addFrame (he₁.frame ha) (he₂.frame hb)
    obtain ⟨V,hV,_,hV'⟩ := hD.frame (addFrame (h.frame ha) (h'.frame hb))
    rw [hV' Q hV,hW Q hU,map_mul]
    rfl
  exact eq ▸ hD

end BCHM.BB.Products
end

/-! The morphism defined on the complement of the finite base locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S X : Variety k} {N h : ℕ}
    {A : Divisor T} {B : Divisor P} {H : Divisor X} {s : Fin N → X.F}
    {u : Fin h → T.F} {w : Fin N × Fin h → P.F}

def family {V : Variety k} (i : T.F →ₐ[k] V.F) (j : P.F →ₐ[k] V.F)
    (u : Fin h → T.F) (w : Fin N × Fin h → P.F) (l : Fin N) : V.F :=
  tensor i j u (fun a => w (l,a))

theorem family_comp {V : Variety k} (C : Product T P S) (e : S.F →ₐ[k] V.F)
    (u : Fin h → T.F) (w : Fin N × Fin h → P.F) (l : Fin N) :
    family (e.comp C.i) (e.comp C.flip.i) u w l = e (family C.i C.flip.i u w l) := by
  simp only [family,tensor,map_sum,map_mul,AlgHom.comp_apply]

theorem image_comp {V : Variety k} (C : Product T P S) (e : S.F →ₐ[k] V.F)
    (hs : OnImage s (family C.i C.flip.i u w)) :
    OnImage s (family (e.comp C.i) (e.comp C.flip.i) u w) := by
  intro r hr p hp
  rw [family_comp] at hr
  have he := congrArg e (hs r ((map_ne_zero_iff _ e.injective).mp hr) p hp)
  rw [map_zero] at he
  simp only [family_comp,← map_div₀]
  simpa only [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq,map_sum,map_mul,map_prod,
    map_pow,AlgHom.commutes] using he

structure Moving {T P S X : Variety k} (C : Product T P S) (A : Divisor T)
    (B : Divisor P) (s : Fin N → X.F) (H : Divisor X) (u : Fin h → T.F)
    (w : Fin N × Fin h → P.F) where
  V : Variety k
  normal : IsNormal V.S
  j : V.S ⟶ S.S
  hj : IsOpenImmersion j
  finite : (Set.range j)ᶜ.Finite
  ko : j ≫ S.toSpec = V.toSpec
  g : V.S ⟶ X.S
  kg : g ≫ X.toSpec = V.toSpec
  i : T.F →ₐ[k] V.F
  r : P.F →ₐ[k] V.F
  M : Divisor V
  L : Divisor V
  hi : Pull (j ≫ C.a) i A M
  hr : Pull (j ≫ C.b) r B L
  pull : RestrictsCartier g H (M+L)
  gen : ∀ y, ∃ l, GeneratesAt (M+L) 1 (family i r u w l) y
  image : ∀ y l, GeneratesAt (M+L) 1 (family i r u w l) y → GeneratesAt H 1 (s l) (g y)
  ratio : ∀ l, family i r u w l ≠ 0 → ∀ a, RestrictsFunction g (s a / s l)
     (family i r u w a / family i r u w l)

set_option maxHeartbeats 1000000 in
theorem liftSystem (C : Product T P S) (he : Embedding H s)
    (ha : Cartier A) (hb : Cartier B)
    (hu : LinearIndependent k u) (hs : ∀ a, IsSection A ⊤ 1 (u a))
    (hw : ∀ a, IsSection B ⊤ 1 (w a))
    (ht : ∀ R : Prime P, ∃ t, LocalEquation B R.val t ∧ ∃ a, t * w a = 1)
    (him : OnImage s (family C.i C.flip.i u w)) {z : Fin N × Fin h → k}
    (Q : Prime P) (hQ : LocalEquation B Q.val 1)
    (hz : ∀ a, w a = algebraMap k P.F (z a) ∨
      0 < ord Q (w a - algebraMap k P.F (z a)))
    (hg : ∀ x, ∃ i, GeneratesAt A 1 (∑ a, z (i,a) • u a) x) :
    Nonempty (Moving C A B s H u w) := by
  obtain ⟨M,hM⟩ := pull C.compatible C.nT ha
  obtain ⟨L,hL⟩ := pull C.flip.compatible C.nP hb
  let Z := family C.i C.flip.i u w
  let U : S.S.Opens := ⟨_,genOpen (M+L) Z⟩
  have hη (R : Prime P) : ∃ y, C.b y = R.val ∧ C.a y = genericPoint T.S ∧ y ∈ U := by
    obtain ⟨t,hb,⟨i,a⟩,h⟩ := ht R
    obtain ⟨y,hy,hy',hy''⟩ := genGeneric hM hL hu hb
      (w := fun l => w (i,l)) (fun l => hw _) ⟨a,h⟩
    exact ⟨y,hy,hy',i,hy''⟩
  have hf : (U : Set S.S)ᶜ.Finite := by
    apply C.finiteBad _ U.isOpen.isClosed_compl
    · refine ⟨Q,fun y hy => not_not.mpr ?_⟩
      obtain ⟨i,hi⟩ := hg (C.a y)
      exact ⟨i,genSpecial hM hL hs hy hQ (fun l => hz (i,l)) hi⟩
    intro R
    obtain ⟨y,hy,hy',hy''⟩ := hη R
    exact ⟨y,hy,hy',not_not.mpr hy''⟩
  have : Nonempty U := by
    obtain ⟨y,_,_,hy⟩ := hη Q
    exact ⟨⟨y,hy⟩⟩
  obtain ⟨V,j,e,hj,hU,hj',hn,he'⟩ := openVariety C.normal C.projective U
  obtain ⟨E,hE⟩ := pull (compatComp he' C.compatible) C.nT ha
  obtain ⟨F,hF⟩ := pull (compatComp he' C.flip.compatible) C.nP hb
  have hD := tensorComp he' C.normal hM hL hE hF
  let Y := family (e.comp C.i) (e.comp C.flip.i) u w
  have gen (x) : ∃ a, GeneratesAt (E+F) 1 (Y a) x := by
    obtain ⟨a,ha⟩ := (show j x ∈ U from by change j x ∈ (U : Set S.S); rw [← hU]; exact Set.mem_range_self x)
    exact ⟨a,by rw [show Y a = e (Z a) from family_comp C e u w a];exact genPull hD ha⟩
  have sec (a) : IsSection (E+F) ⊤ 1 (Y a) :=
    tensorSection hE hF hs (fun l => hw (a,l))
  obtain ⟨g,kg,pull',image,ratio⟩ :=
    tupleMap hn he (image_comp C e him) hD.target sec gen
  exact ⟨⟨V,hn,j,hj,hU.symm ▸ hf,hj',g,kg,_,_,E,F,hE,hF,pull',gen,image,ratio⟩⟩

end BCHM.BB.Products
end
