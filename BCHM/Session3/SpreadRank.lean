module

public import BCHM.Types.Graphs
public import BCHM.Session3.ValRegular
import BCHM.Session4.DirRank
import BCHM.Session5.DesRestriction
import BCHM.Session2.ResolutionStalk
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import BCHM.Session3.SpreadGeometry
import BCHM.Session1.BBRestriction
import BCHM.Session1.CurveBounds
import BCHM.Session5.DesGenerated
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-! Split the numerical space of a regular model as the pullback space
and the span of the exceptional primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W : Variety k}

private theorem restrict_generic (a : Modification X Y) (z : Y.F) :
    RestrictsFunction a.f z (a.pull z) := by
  have he : a.f (genericPoint X.S) = genericPoint Y.S := by
    obtain ⟨x, hx⟩ := Resolution.surjective a (genericPoint Y.S)
    have hs : a.f (genericPoint X.S) ⤳ genericPoint Y.S :=
      hx ▸ (genericPoint_specializes x).map a.f.continuous
    exact (hs.antisymm (genericPoint_specializes _)).eq
  have hid (T : Variety k) (u : T.F) :
      T.S.presheaf.stalkSpecializes (specializes_refl (genericPoint T.S)) u = u := by
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have hu : ∃ u : Y.S.presheaf.stalk (a.f (genericPoint X.S)),
      algebraMap _ Y.S.functionField u = z := by rw [he]; exact ⟨z, hid Y z⟩
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, hu, by rw [← hu, Resolution.stalk_comm]; exact (hid X _).symm⟩

theorem restrict_basis_pull (a : Modification X Y) (hn : IsNormal X.S) (hm : IsNormal Y.S)
    {D : Divisor Y} {G : Divisor X} (hd : Cartier D) (hg : PullsTo a D G) :
    RestrictsCartier a.f D G := by
  obtain ⟨V, t, hv, ht, he⟩ := hd (a.f (genericPoint X.S))
  refine ⟨hd, NV.pullCartier hm hn hd hg, t, a.pull t, ⟨V, hv, ht, he⟩,
    (map_ne_zero _).mpr ht, ?_⟩
  intro P
  obtain ⟨A, z, ha, hz, h⟩ := hd (a.f P.val)
  have he' : LocalEquation D (a.f P.val) z := ⟨A, ha, hz, h⟩
  obtain ⟨O, ho, _, hu⟩ := NV.pullEquation hm hn hd hg he'
  refine ⟨z, a.pull (z/t), he', restrict_generic _ _, (map_ne_zero _).mpr
    (div_ne_zero hz ht), ?_⟩
  rw [← map_mul, mul_div_cancel₀ _ ht]
  exact hu P ho

theorem coordinates_sum {π : X.S ⟶ W.S} (c : CartierCoordinates π)
    (z : Fin c.rank → ℝ) : c.coord (∑ i, z i • c.basis i) = z := by
  funext j
  simp [map_sum, Finset.sum_apply, c.independent]

private theorem class_zero {π : X.S ⟶ W.S} {α : CurveClass X}
    (ha : α ∈ Cone π) {D : Divisor X} (hd : RCartier D) (hz : NumEq π D 0) : α D = 0 := by
  rw [NumEq,sub_zero] at hz
  refine closure_minimal ?_ (isClosed_eq (continuous_apply D) continuous_const) ha
  rintro _ ⟨n,C,r,hc,rfl⟩
  change (∑ i, r i • (C i).cls) D = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [Curve.cls,hd,hz.2 _ (hc i).1]

theorem pull_restrict (a : Modification Y X) (hx : Regular X) (hy : Regular Y)
    {D : Divisor X} {G : Divisor Y} (hg : PullsTo a D G) : Restricts a.f D G := by
  have hd := hx.realCartier D
  obtain ⟨n,c,A,hA,h⟩ := hd
  subst D
  choose B hB _ _ using fun i => pullbackExists hx.normal hy.normal a (A i) (hx.realCartier _)
  refine ⟨n,c,A,B,fun i => restrict_basis_pull a hy.normal hx.normal (hA i) (hB i),rfl,?_⟩
  exact NV.equalPulls hx.normal hy.normal (hx.realCartier _) hg (NV.pullsSum a hB c Finset.univ)

theorem pull_trivial_iff [IsAlgClosed k] (a : Modification Y X) (hx : Regular X) (hy : Regular Y)
    (π : X.S ⟶ W.S) (hπ : ProjectiveOver π) {D : Divisor X} {G : Divisor Y}
    (hg : PullsTo a D G) : NumEq (a.f ≫ π) G 0 ↔ NumEq π D 0 := by
  have hr := pull_restrict a hx hy hg
  constructor
  · intro hz
    rw [NumEq,sub_zero]
    refine ⟨hx.realCartier _,fun C hv => ?_⟩
    have hc : C.cls ∈ ConeOn π (Set.range a.f) := by
      rw [Set.range_eq_univ.mpr (Resolution.surjective a)]
      apply subset_closure
      exact ⟨1, fun _ => C, fun _ => 1, fun _ => ⟨hv,Set.subset_univ _,zero_le_one⟩,by simp⟩
    obtain ⟨β,hβ,hp⟩ := pushClosedCone hx.normal hy.normal π hπ a.f a.projective C.cls hc
    simpa [Curve.cls,hx.realCartier D] using (hp _ _ hr).symm.trans
      (class_zero hβ (hy.realCartier G) hz)
  · intro hz
    rw [NumEq,sub_zero]
    refine ⟨hy.realCartier _,fun C hv => ?_⟩
    obtain ⟨α,hα,hp⟩ := Session1.push_curve_class hx.normal hy.normal a.projective C hv
    simpa [Curve.cls,hy.realCartier G] using (hp _ _ hr).trans
      (class_zero hα (hx.realCartier D) hz)

theorem exception_zero [IsAlgClosed k] (a : Modification Y X)
    (hx : Regular X) (hy : Regular Y) {H : Divisor Y} (he : PushesTo a H 0)
    (hz : ∀ C : Curve Y, C.Vertical a.f → degree C H = 0) : H = 0 := by
  have hn : Nef a.f H :=
    (nefCurveCriterion a.f a.projective hy.normal _ (hy.realCartier H)).mpr fun C h =>
      (hz C h).ge
  have hm : Nef a.f (-H) := by
    apply (nefCurveCriterion a.f a.projective hy.normal _ (hy.realCartier _)).mpr
    intro C h
    have hd := Session1.degree_smul hy.normal C (hy.realCartier H) (-1)
    simpa [hz C h] using hd.ge
  have he' : PushesTo a (-H) 0 := by
    intro P F hF
    rw [Finsupp.neg_apply,he P F hF,Finsupp.zero_apply,neg_zero]
  exact le_antisymm (neg_nonneg.mp (negativity a hx.normal hy.normal (-H) 0
    (by rwa [neg_neg]) he' le_rfl)) (negativity a hx.normal hy.normal H 0 hm he le_rfl)

private theorem coefficient_exc {r : ℕ} (E : Fin r → Prime Y) (hi : Function.Injective E)
    (z : Fin r → ℝ) (i : Fin r) :
    (∑ j, z j • (E j).divisor) (E i) = z i := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [Prime.divisor]
  · intro j _ hne
    have hne' : E j ≠ E i := fun h => hne (hi h)
    simp [Prime.divisor,hne']
  · simp

private theorem off_exc {r : ℕ} (E : Fin r → Prime Y) (z : Fin r → ℝ)
    (Q : Prime Y) (hq : Q ∉ Set.range E) : (∑ j, z j • (E j).divisor) Q = 0 := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    have hne : E i ≠ Q := fun h => hq ⟨i,h⟩
    simp [Prime.divisor,hne]

theorem rankChangeProof [IsAlgClosed k] (a : Modification Y X) (hx : Regular X) (hy : Regular Y)
    (π : X.S ⟶ W.S) (hπ : ProjectiveOver π)
    (c : CartierCoordinates π) (d : CartierCoordinates (a.f ≫ π))
    {r : ℕ} (E : Fin r → Prime Y) (he : Enumerates a E) : d.rank = c.rank + r := by
  choose G hG _ _ using fun i => pullbackExists hx.normal hy.normal a (c.basis i) (hx.realCartier _)
  let p := Fintype.linearCombination ℝ G
  let q := Fintype.linearCombination ℝ (fun i => (E i).divisor)
  let F := d.coord.comp (p.coprod q)
  have hF (u v) : F (u,v) = d.coord (p u + q v) := rfl
  have hp (u) : PullsTo a (∑ i, u i • c.basis i) (p u) :=
    NV.pullsSum a hG u Finset.univ
  have hq (v) : PushesTo a (q v) 0 := by
    intro P Q h
    exact off_exc E v Q (fun h' => (he.2 Q).mp h' (h.symm ▸ P.property))
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ hz
    rw [hF] at hz
    have hn := (d.detects _ 0 (hy.realCartier _) (hy.realCartier _)).mpr
      (hz.trans (map_zero _).symm)
    have hzero : q v = 0 := by
      refine exception_zero a hx hy (hq v) fun C hv => ?_
      have hv' : C.Vertical (a.f ≫ π) := fun x y => congrArg π (hv x y)
      have hh := hn.2 C hv'
      have hc := NV.pullRestricts hx.normal hy.normal (hp u) C.f
        (NV.restrictsConstant (g := C.f ≫ a.f) hv (hx.realCartier _))
      have h1 : degree C (p u) = 0 := by
        simpa using (degreeRestriction C (p u) (hy.realCartier _) hy.normal).2 0 hc
      have h2 := linearDegree hy.normal C (p u) (q v) 1 (hy.realCartier _) (hy.realCartier _)
      rw [one_smul,one_mul,h1,zero_add] at h2
      rwa [sub_zero,h2] at hh
    rw [hzero,add_zero] at hn
    have ht := (pull_trivial_iff a hx hy π hπ (hp u)).mp hn
    refine Prod.ext ?_ ?_
    · change u = 0
      simpa only [coordinates_sum,map_zero] using
        (c.detects _ _ (hx.realCartier _) (hx.realCartier _)).mp ht
    · funext i
      exact (coefficient_exc E he.1 v i).symm.trans (DFunLike.congr_fun hzero (E i))
  have hsur : Function.Surjective F := by
    intro z
    let L := ∑ i, z i • d.basis i
    obtain ⟨D,hD,_⟩ := pushforwardUnique a hx.normal hy.normal L
    obtain ⟨A,hA,_,ha⟩ := pullbackExists hx.normal hy.normal a D (hx.realCartier _)
    let v (i) := (L-A) (E i)
    have hdec : L-A = q v := by
      ext Q
      by_cases h : Q ∈ Set.range E
      · obtain ⟨i,rfl⟩ := h
        exact (coefficient_exc E he.1 v i).symm
      have ho : Order.coheight (a.f Q.val) = 1 := by_contra fun h' => h ((he.2 Q).mpr h')
      let P : Prime X := ⟨_,ho⟩
      exact (show (L-A) Q = 0 by rw [Finsupp.sub_apply,hD P Q rfl,ha P Q rfl,sub_self]).trans
        (off_exc E v Q h).symm
    have hdiff : PullsTo a (D - ∑ i, c.coord D i • c.basis i) (A - p (c.coord D)) := by
      simpa only [neg_one_smul,← sub_eq_add_neg] using
        pullbackLinear a _ _ _ _ hA (hp (c.coord D)) (-1)
    have ht := (pull_trivial_iff a hx hy π hπ hdiff).mpr
      (by rw [NumEq,sub_zero]; exact c.expression D (hx.realCartier _))
    have heq := (d.detects _ _ (hy.realCartier _) (hy.realCartier _)).mp ht
    rw [map_sub,map_zero,sub_eq_zero] at heq
    refine ⟨(c.coord D,v),?_⟩
    rw [hF,← hdec,map_add,← heq,map_sub,show d.coord L = z from coordinates_sum d z]
    abel
  have heq := (LinearEquiv.ofBijective F ⟨hinj,hsur⟩).finrank_eq
  simpa using heq.symm

end BCHM.Graphs
end

/-! Numerical ranks under shrinking. The wall calculation is from
Session4.DirRank, whose private lemmas concern a single wall. The remaining
comparison extends Cartier classes across the complement of the open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Shrinking
variable {k : Type u} [Field k] {X Y W U : Variety k} {s t : Stage U} {v : ℝ}

open Stacks.Chow in
private theorem extend_multiple (hf : QFactorial X) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (D : Divisor Y) (hd : Cartier D) :
    ∃ (m : ℕ) (G : Divisor X), 0 < m ∧ RestrictsCartier i G (m • D) := by
  have : IsDominant i := ((tfae_isDominant_of_isIntegral i).out 1 2).mpr
    (genericPoint_eq_of_isOpenImmersion i)
  let j : Prime Y ↪ Prime X :=
    ⟨fun P => ⟨i P.val, (coheight_eq_of_isOpenImmersion i).trans P.property⟩,
      fun P Q h => Subtype.ext (i.isOpenEmbedding.injective (congrArg Subtype.val h))⟩
  let G := D.embDomain j
  have hG (Q : Prime Y) : G (j Q) = D Q := Finsupp.embDomain_apply_self _ _ _
  have hi : IntegralDiv G := by
    intro P
    by_cases hP : P ∈ Set.range j
    · obtain ⟨Q,rfl⟩ := hP
      obtain ⟨V,f,hv,_,he⟩ := hd Q.val
      exact ⟨ord Q f, (hG Q).trans (he Q hv)⟩
    · exact ⟨0, by simp [G, Finsupp.embDomain_of_notMem_range j D P hP]⟩
  obtain ⟨m, hm, hC⟩ := hf _ hi
  obtain ⟨V,t,hv,ht,he⟩ := hC (i (genericPoint Y.S))
  let p := dominantFunctionFieldMap i
  refine ⟨m,m • G,hm,hC,NV.cartierNat hd m,t,p t,⟨V,hv,ht,he⟩,
    (map_ne_zero p).mpr ht,?_⟩
  intro Q
  obtain ⟨A,a,ha,ha0,heq⟩ := hC (i Q.val)
  refine ⟨a,p (a / t),⟨A,ha,ha0,heq⟩,restrictsDominant i _,
    (map_ne_zero p).mpr (div_ne_zero ha0 ht),?_⟩
  rw [← map_mul, mul_div_cancel₀ _ ht,ord]
  have hh := heq (j Q) ha
  rw [Finsupp.smul_apply,hG] at hh
  rw [Finsupp.smul_apply,hh]
  exact congrArg (Int.cast : ℤ → ℝ)
    (ord_dominantFunctionFieldMap_of_isOpenImmersion i a Q.val).symm

private theorem restrict_num [IsAlgClosed k] {π : X.S ⟶ U.S} {ρ : Y.S ⟶ W.S}
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (j : W.S ⟶ U.S) (he : i ≫ π = ρ ≫ j)
    {D : Divisor X} {G : Divisor Y} (hr : Restricts i D G) (hz : NumEq π D 0) :
    NumEq ρ G 0 := by
  rw [NumEq,sub_zero] at hz ⊢
  obtain ⟨n,c,A,L,h,rfl,rfl⟩ := hr
  have hG : RCartier (∑ r, c r • L r) := ⟨n,c,L,fun r => (h r).2.1,rfl⟩
  refine ⟨hG,fun C hv => ?_⟩
  have hn : ∃ x y, i (C.f x) ≠ i (C.f y) := by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact ⟨x,y,fun h => hxy (i.isOpenEmbedding.injective h)⟩
  let E : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ i,by rw [Category.assoc,hi,C.overK],hn⟩
  have hv' : E.Vertical π := by
    intro x y
    change (i ≫ π) (C.f x) = (i ≫ π) (C.f y)
    rw [he]
    exact congrArg j (hv x y)
  choose B hB using fun r => Session1.restrictCartier_exists hx E.f (h r).1
  have h1 : Restricts E.f (∑ r, c r • A r) (∑ r, c r • B r) := ⟨n,c,A,B,hB,rfl,rfl⟩
  have h2 : Restricts C.f (∑ r, c r • L r) (∑ r, c r • B r) :=
    ⟨n,c,L,B,fun r => Session1.restrictCartierThrough hx (h r) (hB r),rfl,rfl⟩
  exact (Session1.degree_value hy C h2).trans ((Session1.degree_value hx E h1).symm.trans
    (hz.2 E hv'))

open BCHM.Directed
private theorem vertical_zero [IsAlgClosed k] (a : Modification X Y)
    (hn : IsNormal X.S) (hm : IsNormal Y.S) {D : Divisor Y} {G : Divisor X}
    (hd : RCartier D) (hg : PullsTo a D G) (hc : RCartier G)
    (C : Curve X) (hv : C.Vertical a.f) : degree C G = 0 := by
  have hr := NV.pullRestricts hm hn hg C.f (NV.restrictsConstant (g := C.f ≫ a.f) hv hd)
  simpa using (degreeRestriction C G hc hn).2 0 hr

private theorem coordinates_sum {π : X.S ⟶ U.S} (c : CartierCoordinates π)
    (z : Fin c.rank → ℝ) : c.coord (∑ i, z i • c.basis i) = z := by
  funext j
  simp [map_sum, Finset.sum_apply, c.independent]

private def coordMap (c : CartierCoordinates s.π) {m : ℕ} (D : Fin m → Divisor s.X) :=
  c.coord.comp (Fintype.linearCombination ℝ D)

private theorem rank_le (c : CartierCoordinates s.π) (d : CartierCoordinates t.π)
    (D : Fin d.rank → Divisor s.X) (hi : Function.Injective (coordMap c D)) :
    d.rank ≤ c.rank := by
  simpa using LinearMap.finrank_le_finrank_of_injective hi

private theorem rank_small [IsAlgClosed k] (w : Wall s t v) (hs : Small w.f)
    (c : CartierCoordinates s.π) (d : CartierCoordinates t.π) : d.rank ≤ c.rank := by
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have he : ∀ E : Prime w.W, w.f.f (w.a.f E.val) = w.g.f (w.b.f E.val) :=
    fun E => congrArg (fun f : w.W.S ⟶ w.Z.S => f E.val) w.comm
  let φ : BirationalContraction t.π :=
    { Y := s.X, normal := hx, ρ := s.π, projective := s.proj, W := w.W
      normalW := w.normal, a := w.b, b := w.a
      overBase := by rw [← w.left, ← w.right, ← Category.assoc, ← w.comm, Category.assoc]
      noExtraction := fun E h => Resolution.coheight_one w.g w.cg.2.1 _
        (by rw [← he E]; exact hs ⟨_, h⟩) }
  have hsmall : SmallMap φ := fun E h => Resolution.coheight_one w.f w.cf.2.1 (w.a.f E.val)
    (by rw [he E]; exact w.small ⟨_, h⟩)
  choose D hD using fun i => (transformUnique hy φ (d.basis i)).exists
  apply rank_le c d D
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  change c.coord (∑ i, z i • D i) = 0 at hz
  have ht : TransformsTo φ (∑ i, z i • d.basis i) (∑ i, z i • D i) := by
    intro E P Q hp hq
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hD i E P Q hp hq]
  have h0 : TransformsTo φ 0 0 := fun _ _ _ _ _ => rfl
  have hnum := (smallNumerical t.π t.proj hy φ hsmall t.fac s.fac _ _ _ _ ht h0).1.mpr
    ((c.detects _ _ (realCartierOfFactorial s.fac _) (realCartierOfFactorial s.fac _)).mpr
      (hz.trans (map_zero _).symm))
  simpa only [coordinates_sum, map_zero] using
    (d.detects _ _ (realCartierOfFactorial t.fac _) (realCartierOfFactorial t.fac _)).mp hnum

/-- When the right leg is an isomorphism, identify the contraction with
a modification of the next stage. -/
private def contraction (w : Wall s t v) [IsIso w.g.f] : Modification s.X t.X where
  f := w.f.f ≫ inv w.g.f
  projective := ⟨IsProjectiveMorphism.of_iso (Iso.refl _) (asIso w.g.f).symm
    (by simp) w.f.projective.1, by
      rw [Category.assoc, ← w.g.projective.2, IsIso.inv_hom_id_assoc, w.f.projective.2]⟩
  pull := w.g.pull.symm.trans w.f.pull
  generic := by
    rw [← cancel_mono w.g.f, Category.assoc, Category.assoc w.f.f, IsIso.inv_hom_id, Category.comp_id,
      w.f.generic, Category.assoc, w.g.generic, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    exact RingHom.ext fun z => by simp


private theorem num_trivial_of_pull [IsAlgClosed k] (a : Modification s.X t.X)
    (he : a.f ≫ t.π = s.π) {D : Divisor t.X} {G : Divisor s.X}
    (hres : Restricts a.f D G) (hz : NumEq s.π G 0) : NumEq t.π D 0 := by
  have hD := realCartierOfFactorial t.fac D
  have hG := realCartierOfFactorial s.fac G
  rw [NumEq, sub_zero] at hz ⊢
  refine ⟨hD, fun C hv => ?_⟩
  have hc : C.cls ∈ ConeOn t.π (Set.range a.f) := by
    rw [Set.range_eq_univ.mpr (Resolution.surjective a)]
    apply subset_closure
    exact ⟨1, fun _ => C, fun _ => 1, fun _ => ⟨hv, Set.subset_univ _, zero_le_one⟩, by simp⟩
  obtain ⟨β, hβ, hp⟩ := pushClosedCone t.pair.1.2.1.1 s.pair.1.2.1.1 t.π t.proj
    a.f a.projective C.cls hc
  rw [he] at hβ
  have hzero : β G = 0 := by
    refine closure_minimal ?_ (isClosed_eq (continuous_apply G) continuous_const) hβ
    rintro _ ⟨n, C', r, hc', rfl⟩
    change (∑ i, r i • (C' i).cls) G = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [Curve.cls, hG, hz.2 _ (hc' i).1]
  simpa [Curve.cls, hD] using (hp _ _ hres).symm.trans hzero

private theorem rank_divisorial [IsAlgClosed k] (w : Wall s t v) [IsIso w.g.f]
    (c : CartierCoordinates s.π) (d : CartierCoordinates t.π) : d.rank < c.rank := by
  let a := contraction w
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have he : a.f ≫ t.π = s.π := by
    change (w.f.f ≫ inv w.g.f) ≫ t.π = s.π
    rw [← w.right, Category.assoc, IsIso.inv_hom_id_assoc, w.left]
  choose G hg _ _ using fun i =>
    pullbackExists hy hx a (d.basis i) (NV.realOfCartier (d.cartier i))
  have hinj : Function.Injective (coordMap c G) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    change c.coord (∑ i, z i • G i) = 0 at hz
    have hn := (c.detects (∑ i, z i • G i) 0 (realCartierOfFactorial s.fac _)
      (realCartierOfFactorial s.fac _)).mpr (hz.trans (map_zero _).symm)
    have hr : Restricts a.f (∑ i, z i • d.basis i) (∑ i, z i • G i) :=
      ⟨d.rank, z, d.basis, G, fun i => restrict_basis_pull a hx hy (d.cartier i) (hg i), rfl, rfl⟩
    have ht := num_trivial_of_pull a he hr hn
    simpa only [coordinates_sum, map_zero] using
      (d.detects _ _ (realCartierOfFactorial t.fac _) (realCartierOfFactorial t.fac _)).mp ht
  refine (rank_le c d G hinj).lt_of_ne ?_
  intro heq
  have hsur : Function.Surjective (coordMap c G) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [heq])).mp hinj
  obtain ⟨H, hH, hn, _⟩ := w.rank
  obtain ⟨z, hz⟩ := hsur (c.coord H)
  change c.coord (∑ i, z i • G i) = c.coord H at hz
  have hnum := (c.detects H _ hH (realCartierOfFactorial s.fac _)).mpr hz.symm
  apply hn
  rw [NumEq, sub_zero]
  refine ⟨hH, fun C hv => ?_⟩
  have hv' : C.Vertical s.π := by
    rw [← w.left]
    exact fun x y => congrArg w.q (hv x y)
  have hv'' : C.Vertical a.f := fun x y => congrArg (inv w.g.f) (hv x y)
  have hlin := linearDegree hx C H (∑ i, z i • G i) (-1) hH (realCartierOfFactorial s.fac _)
  have hzero := vertical_zero a hx hy (realCartierOfFactorial t.fac _)
    (NV.pullsSum a hg z Finset.univ) (realCartierOfFactorial s.fac _) C hv''
  simpa only [neg_one_smul, ← sub_eq_add_neg, hnum.2 C hv', hzero, mul_zero, add_zero]
    using hlin.symm


theorem rank_shrink [IsAlgClosed k] {S T : Spread W} (R : Stage S.B)
    (h : Shrink (S := S) R T) (c : CartierCoordinates R.π) (d : CartierCoordinates T.stage.π) :
    d.rank ≤ c.rank := by
  obtain ⟨u,i,hu,he,hi,hi',_⟩ := h
  have hk : i ≫ R.X.toSpec = T.stage.X.toSpec := by
    rw [← R.proj.2,← Category.assoc,hi',Category.assoc,← S.overK,← Category.assoc u,he,
      T.overK,T.stage.proj.2]
  choose m G hm hg using fun r => extend_multiple R.fac i (d.basis r) (d.cartier r)
  let H (r) := (m r : ℝ)⁻¹ • G r
  let F := c.coord.comp (Fintype.linearCombination ℝ H)
  suffices hinj : Function.Injective F by simpa using LinearMap.finrank_le_finrank_of_injective hinj
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  change c.coord (∑ r, z r • H r) = 0 at hz
  have hn := (c.detects _ 0 (realCartierOfFactorial R.fac _) (realCartierOfFactorial R.fac _)).mpr
    (hz.trans (map_zero _).symm)
  have hr : Restricts i (∑ r, z r • H r) (∑ r, z r • d.basis r) := by
    refine ⟨d.rank, fun r => z r * (m r : ℝ)⁻¹, G, fun r => m r • d.basis r,hg,?_,?_⟩
    · simp only [H,smul_smul]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have h0 : (m r : ℝ) ≠ 0 := by exact_mod_cast (hm r).ne'
      change z r • d.basis r = (z r * (m r : ℝ)⁻¹) • (m r • d.basis r)
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_assoc, inv_mul_cancel₀ h0, mul_one]
  have ht := restrict_num R.pair.1.2.1.1 T.stage.pair.1.2.1.1 i hk u hi' hr hn
  simpa only [coordinates_sum, map_zero] using (d.detects _ _ (realCartierOfFactorial T.stage.fac _)
    (realCartierOfFactorial T.stage.fac _)).mp ht

theorem rank_wall [IsAlgClosed k] (w : Wall s t v)
    (c : CartierCoordinates s.π) (d : CartierCoordinates t.π) :
    d.rank ≤ c.rank ∧ (¬ Small w.f → d.rank < c.rank) := by
  rcases w.step with h | h
  · exact ⟨rank_small w h.1 c d,fun hh => (hh h.1).elim⟩
  · have := h.2
    exact ⟨(rank_divisorial w c d).le, fun _ => rank_divisorial w c d⟩

end BCHM.Graphs.Shrinking
end
