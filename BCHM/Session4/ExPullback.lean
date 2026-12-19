module

public import BCHM.Numerical
public import BCHM.Session1.Linear

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X Y U : Variety k}

theorem samePullback (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {J G : Divisor Y} (hd : RCartier D)
    (hJ : PullsTo a D J) (hG : PullsTo a D G) : J = G := by
  ext P
  obtain ⟨c, _, hc⟩ := pullbackCoeffUnique hx hy a P D hd
  exact (hc _ (hJ P)).trans (hc _ (hG P)).symm

private theorem pullsZero (a : Modification Y X) : PullsTo a 0 0 :=
  fun _ => ⟨⊤, 0, 0, Fin.elim0, trivial, fun i => i.elim0, by simp, by simp⟩

theorem pullsSum {ι : Type*} (a : Modification Y X) (S : Finset ι) (c : ι → ℝ)
    (D : ι → Divisor X) (G : ι → Divisor Y) (h : ∀ i ∈ S, PullsTo a (D i) (G i)) :
    PullsTo a (∑ i ∈ S, c i • D i) (∑ i ∈ S, c i • G i) := by
  induction S using Finset.induction_on with
  | empty => simpa using pullsZero a
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (c i • G i)]
    exact pullbackLinear a _ _ _ _
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) (h i (Finset.mem_insert_self i S)) (c i)

private theorem pull_localEquation (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {D : Divisor X} {G : Divisor Y} (hd : Cartier D)
    (h : PullsTo a D G) {x : Y.S} {f : X.F} (he : LocalEquation D (a.f x) f) :
    LocalEquation G x (a.pull f) := by
  obtain ⟨V, hxV, hf, hv⟩ := he
  refine ⟨a.f ⁻¹ᵁ V, hxV, (map_ne_zero a.pull).mpr hf, ?_⟩
  intro P hP
  have hcoeff : PullbackCoeff a D P (ord P (a.pull f) : ℝ) := by
    refine ⟨V, 1, fun _ => 1, fun _ => f, hP, fun _ => hf, ?_, by simp⟩
    intro Q hQ
    simpa using hv Q hQ
  obtain ⟨q, _, hq⟩ := pullbackCoeffUnique hx hy a P D (Session1.realCartier hd)
  exact (hq _ (h P)).trans (hq _ hcoeff).symm

theorem cartierPull (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hd : Cartier D)
    (h : PullsTo a D G) : Cartier G := by
  intro x
  obtain ⟨V, f, hv, hf, hV⟩ := hd (a.f x)
  obtain ⟨W, hw, he, hW⟩ := pull_localEquation a hx hy hd h (x := x) (f := f) ⟨V, hv, hf, hV⟩
  exact ⟨W, a.pull f, hw, he, hW⟩

private theorem genericAlgebraMap (T : Variety k) (t : T.F) :
    @algebraMap _ _ _ _ (stalkFunctionFieldAlgebra T.S (genericPoint T.S)) t = t := by
  change T.S.presheaf.stalkSpecializes ((genericPoint_spec T.S).specializes trivial) t = t
  rw [TopCat.Presheaf.stalkSpecializes_refl] <;> rfl

private theorem restrictsFunctionModification (a : Modification Y X) (t : X.F) :
    RestrictsFunction a.f t (a.pull t) := by
  have hη : a.f (genericPoint Y.S) = genericPoint X.S := by
    have hb := a.birational
    rw [isBirational_iff, genericPoints_eq_singleton, genericPoints_eq_singleton,
      Set.bijOn_singleton] at hb
    exact hb.1
  have hs : Function.Surjective
      (algebraMap (X.S.presheaf.stalk (a.f (genericPoint Y.S))) X.S.functionField) := by
    rw [hη]
    exact fun f => ⟨f, genericAlgebraMap X f⟩
  obtain ⟨f, hf⟩ := hs t
  exact ⟨f, hf, by
    simpa only [genericAlgebraMap Y, hf] using a.pull_stalk (genericPoint Y.S) f⟩

theorem restrictsCartierOfPull (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {D : Divisor X} {G : Divisor Y} (hD : Cartier D)
    (hG : PullsTo a D G) : RestrictsCartier a.f D G := by
  obtain ⟨V, t, hV, ht, hE⟩ := hD (a.f (genericPoint Y.S))
  refine ⟨hD, cartierPull a hx hy hD hG, t, a.pull t, ⟨V, hV, ht, hE⟩,
    (map_ne_zero a.pull).mpr ht, ?_⟩
  intro P
  obtain ⟨O, f, hO, hf, hEq⟩ := hD (a.f P.val)
  have he : LocalEquation D (a.f P.val) f := ⟨O, hO, hf, hEq⟩
  obtain ⟨U, hU, _, hp⟩ := pull_localEquation a hx hy hD hG he
  refine ⟨f, a.pull (f/t), he, restrictsFunctionModification a (f/t),
    (map_ne_zero a.pull).mpr (div_ne_zero hf ht), ?_⟩
  rw [← map_mul, mul_comm t, div_mul_cancel₀ _ ht]
  exact hp P hU

/-- Over a modification the local coefficient pullback gives the
restriction defined by the induced map of function fields. -/
theorem restrictsOfPull (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hD : RCartier D) (hG : PullsTo a D G) :
    Restricts a.f D G := by
  obtain ⟨r, c, A, hA, hEq⟩ := hD
  choose B hB _ _ using fun i => pullbackExists hx hy a (A i) (Session1.realCartier (hA i))
  refine ⟨r, c, A, B, fun i => restrictsCartierOfPull a hx hy (hA i) (hB i), hEq, ?_⟩
  apply samePullback a hx hy ⟨r, c, A, hA, hEq⟩ hG
  rw [hEq]
  exact pullsSum a Finset.univ c A B (fun i _ => hB i)

/-- A divisor descending to the wall on the old model also pulls back
to its strict transform on a small model over the same wall. -/
theorem pullsToWallTransform (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (φ : BirationalContraction a.f) (b : Modification φ.Y X)
    (hb : b.f = φ.ρ) (hsmall : Small b)
    {H : Divisor X} {D : Divisor Y} {G : Divisor φ.Y}
    (hH : RCartier H) (hD : PullsTo a H D) (hG : TransformsTo φ D G) : PullsTo b H G := by
  obtain ⟨J, hJ, _, hJp⟩ := pullbackExists hx φ.normal b H hH
  have hDp := hD.pushesTo hx hy
  have heq : J = G := by
    ext Q
    obtain ⟨E, hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime Y := ⟨φ.a.f E.val, φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    let V : Prime X := ⟨b.f Q.val, hsmall Q⟩
    have hComm : a.f P.val = b.f Q.val := by
      dsimp [P]
      rw [← hE, hb]
      exact congrArg (fun f : φ.W.S ⟶ X.S => f E.val) φ.overBase
    calc
      J Q = H V := hJp V Q rfl
      _ = D P := (hDp V P hComm).symm
      _ = G Q := (hG E P Q rfl hE).symm
  exact heq ▸ hJ

private theorem restrictsFunction_pull {T : Variety k} (a : Modification Y X) (g : T.S ⟶ Y.S)
    {t : X.F} {s : T.F} (h : RestrictsFunction (g ≫ a.f) t s) :
    RestrictsFunction g (a.pull t) s := by
  obtain ⟨z, hz, hs⟩ := h
  let η := genericPoint T.S
  change X.S.presheaf.stalk (a.f (g η)) at z
  refine ⟨a.f.stalkMap (g η) z, ?_, ?_⟩
  · exact (a.pull_stalk (g η) z).trans (congrArg a.pull hz)
  · rw [Scheme.Hom.stalkMap_comp] at hs
    exact hs

private theorem restricts_cartier_pull {T : Variety k} (a : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (g : T.S ⟶ Y.S)
    {D : Divisor X} {G : Divisor Y} {J : Divisor T} (hp : PullsTo a D G)
    (h : RestrictsCartier (g ≫ a.f) D J) : RestrictsCartier g G J := by
  obtain ⟨hd, hJ, t, s, ht, hs, hall⟩ := h
  refine ⟨cartierPull a hx hy hd hp, hJ, a.pull t, s,
    pull_localEquation a hx hy hd hp ht, hs, ?_⟩
  intro P
  obtain ⟨f, b, hf, hb, hne, he⟩ := hall P
  refine ⟨a.pull f, b, pull_localEquation a hx hy hd hp hf, ?_, hne, he⟩
  rw [← map_div₀]
  exact restrictsFunction_pull a g hb

private theorem restricts_cartier_constant {T : Variety k} {g : T.S ⟶ Y.S} {D : Divisor Y}
    (hd : Cartier D) (t : Y.F) (ht : ∀ x : T.S, LocalEquation D (g x) t) :
    RestrictsCartier g D 0 := by
  refine ⟨hd, ?_, t, 1, ht _, one_ne_zero, ?_⟩
  · intro x
    exact ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord, Scheme.ord_one]⟩
  · intro P
    refine ⟨t, 1, ht _, ⟨1, ?_, ?_⟩, one_ne_zero, ?_⟩
    · obtain ⟨V, hx, ht0, he⟩ := ht (genericPoint T.S)
      rw [map_one, div_self ht0]
    · exact map_one _
    · simp [ord, Scheme.ord_one]

def curveImage (a : Modification Y X) (C : Curve Y)
    (hn : ∃ x y : C.T.S, a.f (C.f x) ≠ a.f (C.f y)) : Curve X :=
  ⟨C.T, C.normal, C.dim, C.proper, C.f ≫ a.f,
    by rw [Category.assoc, a.projective.2, C.overK], hn⟩

theorem degreePullNonconstant [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (C : Curve Y)
    (hn : ∃ x y : C.T.S, a.f (C.f x) ≠ a.f (C.f y))
    {D : Divisor X} {G : Divisor Y} (hd : RCartier D) (h : PullsTo a D G) :
    degree C G = degree (curveImage a C hn) D := by
  let C₀ := curveImage a C hn
  obtain ⟨⟨J, n, c, A, B, hAB, hD, hJ⟩, hdeg⟩ := degreeRestriction C₀ D hd hx
  choose Q hQ hQR _ using fun i => pullbackExists hx hy a (A i) (Session1.realCartier (hAB i).1)
  have hG : G = ∑ i, c i • Q i := by
    apply samePullback a hx hy hd h
    rw [hD]
    exact pullsSum a Finset.univ c A Q (fun i _ => hQ i)
  have hRC : RCartier G := by
    rw [hG]
    exact Session1.realSum _ _ (fun i => Session1.realSmul (hQR i) (c i))
  have hres : Restricts C.f G J :=
    ⟨n, c, Q, B, fun i => restricts_cartier_pull a hx hy C.f (hQ i) (hAB i), hG, hJ⟩
  exact ((degreeRestriction C G hRC hy).2 _ hres).trans
    (hdeg _ ⟨n, c, A, B, hAB, hD, hJ⟩).symm

theorem degreePullConstant [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (C : Curve Y) (hv : C.Vertical a.f)
    {D : Divisor X} {G : Divisor Y} (hd : RCartier D) (h : PullsTo a D G) :
    degree C G = 0 := by
  obtain ⟨n, c, A, hA, hD⟩ := hd
  choose Q hQ hQR _ using fun i => pullbackExists hx hy a (A i) (Session1.realCartier (hA i))
  have hG : G = ∑ i, c i • Q i := by
    apply samePullback a hx hy ⟨n, c, A, hA, hD⟩ h
    rw [hD]
    exact pullsSum a Finset.univ c A Q (fun i _ => hQ i)
  have hRC : RCartier G := by
    rw [hG]
    exact Session1.realSum _ _ (fun i => Session1.realSmul (hQR i) (c i))
  have hres : Restricts C.f G 0 := by
    refine ⟨n, c, Q, fun _ => 0, ?_, hG, by simp⟩
    intro i
    obtain ⟨V, f, hxV, hf, hV⟩ := hA i (a.f (C.f (genericPoint C.T.S)))
    apply restricts_cartier_constant (cartierPull a hx hy (hA i) (hQ i)) (a.pull f)
    intro x
    apply pull_localEquation a hx hy (hA i) (hQ i)
    exact ⟨V, (hv x _).symm ▸ hxV, hf, hV⟩
  simpa using (degreeRestriction C G hRC hy).2 _ hres

theorem degreeZero [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X) :
    degree C 0 = 0 := by
  have hr : Restricts C.f 0 0 := ⟨0, 0, 0, 0, fun i => i.elim0, by simp, by simp⟩
  simpa using (degreeRestriction C 0 Session1.realZero hx).2 _ hr

theorem pullRCartier (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hd : RCartier D) (h : PullsTo a D G) : RCartier G := by
  obtain ⟨J, hJ, hJ', _⟩ := pullbackExists hx hy a D hd
  rwa [samePullback a hx hy hd h hJ]

theorem pullPush (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hd : RCartier D) (h : PullsTo a D G) : PushesTo a G D := by
  obtain ⟨J, hJ, _, hJ'⟩ := pullbackExists hx hy a D hd
  rwa [samePullback a hx hy hd h hJ]

theorem pullsSmul (a : Modification Y X) {D : Divisor X} {M : Divisor Y}
    (hM : PullsTo a D M) (c : ℝ) : PullsTo a (c • D) (c • M) := by
  simpa only [zero_add] using pullbackLinear a 0 D 0 M (pullsZero a) hM c

theorem pullsSub (a : Modification Y X) {D E : Divisor X} {M N : Divisor Y}
    (hM : PullsTo a D M) (hN : PullsTo a E N) : PullsTo a (D-E) (M-N) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using pullbackLinear a D E M N hM hN (-1)

theorem degreeSub [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D E : Divisor X} (hd : RCartier D) (he : RCartier E) :
    degree C (D-E) = degree C D - degree C E := by
  simpa only [sub_eq_add_neg, neg_one_smul, neg_one_mul] using linearDegree hx C D E (-1) hd he

theorem degreeNeg [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hd : RCartier D) : degree C (-D) = -degree C D := by
  simpa only [zero_sub, degreeZero hx] using degreeSub hx C Session1.realZero hd

theorem degreePullOfVertical [IsAlgClosed k] (a : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) {f : X.S ⟶ U.S}
    {D : Divisor X} {G : Divisor Y} (hd : RCartier D) (hp : PullsTo a D G)
    (q : ℝ → Prop) (hzero : q 0)
    (h : ∀ C : Curve X, C.Vertical f → q (degree C D))
    (C : Curve Y) (hc : C.Vertical (a.f ≫ f)) : q (degree C G) := by
  by_cases hv : C.Vertical a.f
  · rwa [degreePullConstant a hx hy C hv hd hp]
  · simp only [Curve.Vertical, not_forall] at hv
    rw [degreePullNonconstant a hx hy C hv hd hp]
    exact h (curveImage a C hv) hc

end BCHM.Session4
end
end
