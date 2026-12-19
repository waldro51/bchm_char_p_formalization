module
import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import BCHM.Session4.ExDimension
public import BCHM.Session3.GraphAvoid
public import BCHM.Session3.PencilWindow

/-! Keeping the original regular functions and slope equations through
open restrictions and birational modifications of the source. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] {X W Y T M N : Variety k} {p : ℕ}
    {a : Modification X W} {D : Prime W} {F : Finset X.F}
    {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
    {b : Modification Y T} {K B : Divisor Y}

/-- The map from the affine chart to the old base factors through a
modification of the coordinate graph. The extra components of the
source over the old base lie among the unit boundary components. -/
structure Patch (R : CoordinateGraph a D F) (E : SlopeEquations a D F)
    (b : Modification Y T) (B : Divisor Y) where
  Z : Variety k
  normal : IsNormal Z.S
  d : Modification Z R.Z
  i : Y.S ⟶ Z.S
  oi : IsOpenImmersion i
  hi : i ≫ Z.toSpec = Y.toSpec
  r : T.S ⟶ W.S
  comm : i ≫ (Resolution.compose R.b d).f = b.f ≫ r
  ordinary : ∀ Q : Prime Y, B Q ≠ 1 → Order.coheight ((Resolution.compose R.b d).f (i Q.val)) = 1
  clear : ∀ y : Y.S, d.f (i y) ∉ support R.H
  patch : ∃ (U : W.S.Opens) (t : X.F) (n : ℕ), t ∈ F ∧ t ≠ 0 ∧ 0 < n ∧
    (∀ y : Y.S, (Resolution.compose R.b d).f (i y) ∈ U) ∧
    ∀ Q : Prime W, Q ≠ D → Q.val ∈ U → (ord Q (a.pull.symm t) : ℝ) = (n:ℝ)*E.Θ Q

attribute [instance] Patch.oi

theorem Patch.dimension (C : Patch R E b B) :
    topologicalKrullDim Y.S = topologicalKrullDim W.S := by
  have := Session4.finiteTypeStructure C.Z
  refine C.i.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans ?_
  exact (topologicalKrullDim_eq_of_isOpen k C.Z.S C.Z.toSpec (Set.range C.i)
    C.i.isOpenEmbedding.isOpen_range (Set.range_nonempty _)).symm.trans
      (Session4.dimensionOfModification (Resolution.compose R.b C.d))

theorem Patch.restrict_map (C : Patch R E b B) (J : Window b K B) :
    ∃ C' : Patch R E J.b (Open.divisor J.i B), C'.r = J.j ≫ C.r := by
  obtain ⟨V,t,n,ht,hn,hpos,hu,ho⟩ := C.patch
  exact ⟨⟨C.Z,C.normal,C.d,J.i ≫ C.i,inferInstance,by rw [Category.assoc,C.hi,J.hi],
    J.j ≫ C.r,by rw [Category.assoc,C.comm,← Category.assoc,J.comm,Category.assoc],
    fun Q h => C.ordinary (Open.prime J.i Q) h,fun y => C.clear (J.i y),
    V,t,n,ht,hn,hpos,fun y => hu (J.i y),ho⟩,rfl⟩

theorem Patch.restrict (C : Patch R E b B) (J : Window b K B) :
    Nonempty (Patch R E J.b (Open.divisor J.i B)) := by
  obtain ⟨Z,_⟩ := C.restrict_map J
  exact ⟨Z⟩

theorem Patch.lift_map (C : Patch R E b B) (g : Modification M Y) (f : Modification M N)
    (s : N.S ⟶ T.S) (hf : f.f ≫ s = g.f ≫ b.f) (hm : IsNormal M.S)
    (G : Divisor M) (ho : ∀ P : Prime M, G P ≠ 1 →
      ∃ Q : Prime Y, B Q ≠ 1 ∧ g.f P.val = Q.val) : ∃ Z : Patch R E f G, Z.r = s ≫ C.r := by
  obtain ⟨Z,d,j,hz,hj,he⟩ := Open.extend C.i C.hi g hm
  have hbase : j ≫ Z.toSpec = M.toSpec := by
    rw [← d.projective.2,← Category.assoc,he,Category.assoc,C.hi,g.projective.2]
  have ee (y : M.S) : d.f (j y) = C.i (g.f y) :=
    congrArg (fun q : M.S ⟶ C.Z.S => q y) he
  have eh (y : M.S) :
      (Resolution.compose R.b (Resolution.compose C.d d)).f (j y) =
        (Resolution.compose R.b C.d).f (C.i (g.f y)) :=
    congrArg (Resolution.compose R.b C.d).f (ee y)
  obtain ⟨V,t,n,ht,hn,hpos,hu,hord⟩ := C.patch
  refine ⟨⟨Z,hz,Resolution.compose C.d d,j,hj,hbase,s ≫ C.r,?_,?_,?_,
    V,t,n,ht,hn,hpos,fun y => (eh y).symm ▸ hu (g.f y),hord⟩,rfl⟩
  · change j ≫ (d.f ≫ C.d.f) ≫ R.b.f = _
    rw [Category.assoc d.f,← Category.assoc,he,Category.assoc]
    change g.f ≫ C.i ≫ (Resolution.compose R.b C.d).f = _
    rw [C.comm,← Category.assoc,← hf,Category.assoc]
  · intro P hp
    obtain ⟨Q,hq,hg⟩ := ho P hp
    rw [eh,hg]
    exact C.ordinary Q hq
  · intro y
    change C.d.f (d.f (j y)) ∉ _
    rw [ee]
    exact C.clear _

theorem Patch.lift (C : Patch R E b B) (g : Modification M Y) (f : Modification M N)
    (s : N.S ⟶ T.S) (hf : f.f ≫ s = g.f ≫ b.f) (hm : IsNormal M.S)
    (G : Divisor M) (ho : ∀ P : Prime M, G P ≠ 1 →
      ∃ Q : Prime Y, B Q ≠ 1 ∧ g.f P.val = Q.val) : Nonempty (Patch R E f G) := by
  obtain ⟨Z,_⟩ := C.lift_map g f s hf hm G ho
  exact ⟨Z⟩

variable [IsAlgClosed k]

theorem Patch.single (C : Patch R E b B) (d : Data p b K B)
    (ha : IsAffine T.S) (P : Prime Y) (hp : B P = 1) (hn : Ample b.f (-P.divisor))
    (hu : ∀ Q, B Q = 1 → Q = P)
    (hmiss : ∀ G, PushesTo b P.divisor G → ¬Model G) : Nonempty (SingleFloor R E) := by
  have : IsDominant C.i := Open.dominant C.i
  have : IsDominant (Resolution.compose R.b C.d).f :=
    ⟨(Resolution.surjective _).denseRange⟩
  have : IsDominant (b.f ≫ C.r) := by rw [← C.comm]; infer_instance
  obtain ⟨V,t,n,ht,hnt,hpos,hv,ho⟩ := C.patch
  exact ⟨⟨Y,T,b,ha,d.small,d.contraction,d.rank,d.fac,K,P,bare_plt d P hp,hn,hmiss,
    C.Z,C.normal,C.d,C.i,C.oi,C.hi,C.r,IsDominant.of_comp b.f C.r,C.comm,
    fun Q h => C.ordinary Q (fun e => h (hu Q e)),C.clear,
    V,t,n,ht,hnt,hpos,fun Q => hv Q.val,ho⟩⟩

theorem single (C : Patch R E b B) (d : Data p b K B) (hf : ¬FlipExists b K B)
    (S : Prime Y) (hs : B S = 1) (hn : Ample b.f (-S.divisor))
    (hu : ∀ Q, B Q = 1 → Q = S)
    (hd : ∀ A, QCartier A → NumEq b.f A 0 → Descends b.f A) : Nonempty (SingleFloor R E) := by
  have hy := d.dlt.1.2.1.1
  obtain ⟨x,hx⟩ := failure_point b K B hy d.fac d.dlt.1.2.1.2.1 d.rat d.contraction.2.1 hf
  obtain ⟨Z,_,hneg,hzero⟩ := negative_test b hy d.fac d.rank
  obtain ⟨q,hq,hc,ht⟩ := slope b hy d.fac Z hzero S (hneg _ hn) _
    (ratAdd (ratOfCanonical d.dlt.1.2.1.2.1) d.rat) (hneg _ d.neg)
  obtain ⟨U,hU,hp⟩ := principal_open x (hd _ hc ht)
  obtain ⟨J,_,hj⟩ := window d.contraction x hx U hU
  obtain ⟨P,rfl⟩ := J.survives d S hn
  obtain ⟨C'⟩ := C.restrict J
  apply C'.single (J.restrict d) J.affine P hs (J.anti P hn)
    (fun Q h => (Open.prime J.i).injective (hu _ h))
  apply missing (J.restrict d) (J.noFlip d.fac) P hq
  rw [← prime_eq J.i P]
  have he := hp J.Y J.i (by rw [J.image]; exact Set.preimage_mono hj)
  convert he using 1
  ext; rfl

variable [CharP k p]

theorem initial (hp : p.Prime) (hz : ZeroFloorInput k p (topologicalKrullDim W.S)) (M : MissingGraph R p)
    (E : SlopeEquations a D F) :
    ∃ J : Window M.f.f M.s.K M.s.B, Data p J.b (Open.divisor J.i M.s.K) (Open.divisor J.i M.s.B) ∧
      Nonempty (Patch R E J.b (Open.divisor J.i M.s.B)) ∧
      (∃ P : Prime J.Y, Open.divisor J.i M.s.B P = 1) ∧
      ∀ P : Prime J.Y, Open.divisor J.i M.s.B P = 1 → Ample J.b.f (-P.divisor) := by
  obtain ⟨x,O,hx,hO,havoid,hneg⟩ := M.clear hp hz
  let r := M.f.q ≫ R.b.f
  obtain ⟨U,t,n,hu,ht,ht0,hn,ho⟩ := E.local_eq (r x)
  obtain ⟨J,_,hj⟩ := window M.f.contraction x hx (O ⊓ r ⁻¹ᵁ U) ⟨hO,hu⟩
  have d : Data p M.f.f M.s.K M.s.B :=
    ⟨M.range,M.s.fac,M.f.small,M.f.contraction,M.f.rank,M.s.pair,M.rat,M.f.negative⟩
  have hmem (y : J.Y.S) : M.f.f.f (J.i y) ∈ O ⊓ r ⁻¹ᵁ U :=
    hj (show J.i y ∈ M.f.f.f ⁻¹' Set.range J.j by rw [← J.image]; exact Set.mem_range_self _)
  have he : M.d.f = M.f.f.f ≫ M.f.q := M.overBase.trans M.f.overBase.symm
  refine ⟨J,J.restrict d,⟨⟨M.s.X,M.s.pair.1.2.1.1,M.d,J.i,J.oi,J.hi,J.j ≫ r,?_,
    fun Q h => by_contra fun e => h (M.reduced (Open.prime J.i Q) e),?_,U,t,n,ht,ht0,hn,?_,ho⟩⟩,
    ?_,fun P h => J.anti P (hneg _ (hmem P.val).1 h)⟩
  · change J.i ≫ M.d.f ≫ R.b.f = _
    rw [he,Category.assoc M.f.f.f,← Category.assoc J.i,J.comm,Category.assoc]
  · intro y
    rw [he]
    exact havoid _ (hmem y).1
  · intro y
    change R.b.f (M.d.f (J.i y)) ∈ U
    rw [he]
    exact (hmem y).2
  · obtain ⟨S,hS,hs⟩ := M.f.crosses
    obtain ⟨P,hP⟩ := J.survives d S (M.f.anti S hs)
    exact ⟨P,(congrArg M.s.B hP).trans hS⟩

end BCHM.Graphs.Reduction
end
