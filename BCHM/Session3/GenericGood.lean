module
public import BCHM.Session3.GMainFibreGood
public import BCHM.Session3.GMainHistory
public import BCHM.Session3.GraphClean
import BCHM.Session4.RealLength
import BCHM.Session4.ExPullback
import BCHM.Session3.GStepsSupport
import BCHM.Session3.ZeroCase
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The first marked program at a point over the generic point of a smooth base.
The divisor is supported over the closure of the point. Only its actual fibre is
kept throughout the sequence of open restrictions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session1 Session3 Session3.Zero Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {K B : Divisor X}

/-- A failure over the generic point has no distinct generalizing failures.
This also applies when the original boundary has several unit coefficients. -/
theorem isolated_over {U : Variety k} {p n b : ℕ} [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (hi : LargerBases k n b)
    (a : Modification X W) (h : Dlt K B)
    (hf : QFactorial X) (hb : RationalDiv B) (hc : Contraction a.f)
    (ha : Small a) (hr : RankOne a.f) (hneg : Ample a.f (-(K+B)))
    (S : Prime X) (hs : B S = 1) (hS : Ample a.f (-S.divisor))
    {α : CurveClass X} (hcurves : ∀ C : Curve X, C.Vertical a.f → OnRay α C.cls)
    (hdesc : ∀ D : Divisor X, QCartier D → NumEq a.f D 0 → Descends a.f D)
    (g : W.S ⟶ U.S) (hg : g ≫ U.toSpec = W.toSpec)
    (hsmooth : Regular U) (hb' : topologicalKrullDim U.S = b)
    (x : W.S) (hx : g x = genericPoint U.S) :
    ∃ V : W.S.Opens, x ∈ V ∧ ∀ y ∈ V, FailsAt a K B y → x ⤳ y := by
  obtain ⟨E,hE,hfail⟩ := one_failure a h hf hb hc ha hr hneg S hs hS hcurves hdesc

  have hdom : DenseRange g := by
    intro y
    exact closure_mono (show {genericPoint U.S} ⊆ Set.range g from
      Set.singleton_subset_iff.mpr ⟨x,hx⟩)
      (specializes_iff_mem_closure.mp (genericPoint_specializes y))
  obtain ⟨_,hcl⟩ := finiteFailures hp hd a S K E hE g hg hsmooth hdom n b hn hb' hi
  apply Open.neighbourhood g _ (failureClosed a K B) x hx
  intro y hy he hyx
  exact (hcl y ⟨he,hfail y hy⟩ x hyx.mem_closure hx).symm

variable {U : Variety k} {f : W.S ⟶ U.S} {z : U.S}
    {p n : ℕ} {s : Stage W} (A : History f z p n s)

/-- Each component of a pulled back effective Cartier divisor of the
base has degree zero if all its components lie in the floor. -/
theorem History.pulled_support (H : Divisor W) (hH : Cartier H) (he : 0 ≤ H)
    (hfloor : ∀ P : Prime s.X, s.π P.val ∈ support H → s.B P = 1)
    (F : GraphFailure A.T.stage) :
    ∃ G : Divisor A.T.stage.X, support G = (A.T.stage.π ≫ A.j) ⁻¹' support H ∧
      ∀ P, G P ≠ 0 → A.T.stage.B P = 1 ∧ F.ray P.divisor = 0 := by
  have := A.openImage
  let L := Open.divisor A.j H
  have hL : Cartier L := Open.cartier _ hH
  have hpos : 0 ≤ L := fun P => he (Open.prime _ P)
  obtain ⟨b,hb⟩ := A.T.modification A.b A.base_map
  have hx := A.T.stage.pair.1.2.1.1
  have rc := realCartierOfFactorial A.T.fac
  obtain ⟨G,hG,_⟩ := pullbackExists A.normal hx b L (realCartier hL)
  have hsup : support G = (A.T.stage.π ≫ A.j) ⁻¹' support H := by
    rw [pull_support_eq A.normal hx ⟨1,one_pos,by simpa using hL⟩ hpos hG,hb]
    unfold L
    rw [Open.support_divisor]
    rfl
  have hz : F.ray G = 0 := by
    have h (C : Curve A.T.stage.X) (hv : C.Vertical A.T.stage.π) :
        degree C G = degree C 0 := by
      rw [degreeZero hx]
      exact degreePullConstant b A.normal hx C (by rw [hb];exact hv) (realCartier hL) hG
    rw [cone_eq (rc _) (rc _) h F.extremal.1]
    simpa using coneSmul hx (rc (0 : Divisor A.T.stage.X)) 0 F.extremal.1
  have hunit (P : Prime A.T.stage.X) (hP : G P ≠ 0) : A.T.stage.B P = 1 := by
    obtain ⟨Q,hπ,hB,_⟩ := A.prime P
    apply hB.trans
    apply hfloor
    rw [← hπ]
    have hmem := support_of_coeff hP
    rw [hsup] at hmem
    exact hmem
  have hform : FloorForm A.T.stage.π A.T.stage.B G G :=
    ⟨effectivePullback b A.normal hx L G (realCartier hL) hpos hG,hunit,rc _,
      fun C _ => by rw [sub_self,degreeZero hx]⟩
  refine ⟨G,hsup,fun P hP => ⟨hunit P hP,?_⟩⟩
  refine le_antisymm (F.nonpos P (hunit P hP)) (le_of_not_gt fun h => hP ?_)
  exact hform.vanish hx A.T.fac F.extremal.1 hz F.nonpos h

/-- Keep the specified point when removing all zero-degree components.
The induction over larger bases is only needed at this point. -/
theorem History.clean_at {V : Variety k} {b : ℕ} [CharP k p] (hp : p.Prime)
    (hzero : ZeroFloorInput k p n)
    (g : U.S ⟶ V.S) (hg : g ≫ V.toSpec = U.toSpec) (hzg : g z = genericPoint V.S)
    (hv : Regular V) (hdim : topologicalKrullDim V.S = b)
    (hi : LargerBases k n b) (hf : ProjectiveOver f)
    (F : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B)
    (y : F.T.S) (hy : FailsAt F.f A.T.stage.K A.T.stage.B y) (heq : f (A.j (F.q y)) = z) :
    ∃ O : F.T.S.Opens, y ∈ O ∧ ∀ P : Prime A.T.stage.X,
      A.T.stage.B P = 1 → F.ray P.divisor = 0 →
        Disjoint (O : Set F.T.S) (F.f.f '' P.locus) := by
  obtain ⟨S,hS,hn⟩ := F.crosses
  obtain ⟨U',hu,hgood⟩ := isolated_over hp A.range A.dim hi F.f A.T.stage.pair A.T.fac hr
    F.contraction F.small F.rank F.negative S hS (F.anti S hn) F.curves F.descend_num
    (F.q ≫ A.j ≫ f ≫ g) (by rw [Category.assoc,Category.assoc,Category.assoc,hg,hf.2,A.overK,F.proj.2])
    hv hdim y (by simp only [Scheme.Hom.comp_apply,heq,hzg])
  let I := A.T.stage.B.support.filter fun P => A.T.stage.B P = 1 ∧ F.ray P.divisor = 0
  have : IsProper F.f.f := isProper_of_isProjectiveMorphism _ F.f.projective.1
  let L := ⋃ P ∈ I, F.f.f '' P.locus
  have hl : IsClosed L := isClosed_biUnion_finset fun _ _ =>
    F.f.f.isClosedMap _ isClosed_closure
  refine ⟨⟨Lᶜ,hl.isOpen_compl⟩,fun h => ?_,fun P hP hz => Set.disjoint_left.mpr ?_⟩
  · obtain ⟨P,hI,h⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨_,hP,hz⟩ := Finset.mem_filter.mp hI
    exact avoid_dimension hp A.range F.f A.T.fac F.small F.contraction F.rank A.T.stage.K
      A.T.stage.B A.T.stage.pair F.negative hr S P hS (F.anti S hn) hP
      (trivial_on_ray F.f A.T.fac F.curves hz) y hy h U' hu hgood F.descend_num
      (hzero.atDim A.dim)
  · intro x hx h
    exact hx (Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (by rw [hP];exact one_ne_zero),hP,hz⟩,h⟩)

/-- A principal graph chart around a chosen failure can exclude the first
coordinate divisor and all zero components simultaneously. -/
theorem History.clear_at {V : Variety k} {b : ℕ} [CharP k p] (hp : p.Prime)
    (hzero : ZeroFloorInput k p n)
    (g : U.S ⟶ V.S) (hg : g ≫ V.toSpec = U.toSpec) (hzg : g z = genericPoint V.S)
    (hv : Regular V) (hdim : topologicalKrullDim V.S = b)
    (hi : LargerBases k n b) (hf : ProjectiveOver f)
    (H : Divisor W) (hH : Cartier H) (he : 0 ≤ H)
    (hfloor : ∀ P : Prime s.X, s.π P.val ∈ support H → s.B P = 1)
    (F : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B)
    (y : F.T.S) (hy : FailsAt F.f A.T.stage.K A.T.stage.B y) (heq : f (A.j (F.q y)) = z) :
    ∃ O : F.T.S.Opens, y ∈ O ∧ (∀ x ∈ O, A.j (F.q x) ∉ support H) ∧
      ∀ P : Prime A.T.stage.X, F.f.f P.val ∈ O → A.T.stage.B P = 1 →
        Ample F.f.f (-P.divisor) := by
  obtain ⟨O,hO,ho⟩ := A.clean_at hp hzero g hg hzg hv hdim hi hf F hr y hy heq
  obtain ⟨G,hG,hunit⟩ := A.pulled_support H hH he hfloor F
  refine ⟨O,hO,fun x hx hx' => ?_,fun P hx hP => F.anti P ?_⟩
  · obtain ⟨w,rfl⟩ := Resolution.surjective F.f x
    have hw : w ∈ support G := by rw [hG,← F.overBase]; exact hx'
    obtain ⟨P,hP,hwP⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨hb,hz⟩ := hunit P (Finsupp.mem_support_iff.mp hP)
    exact Set.disjoint_left.mp (ho P hb hz) hx ⟨w,hwP,rfl⟩
  · exact lt_of_le_of_ne (F.nonpos P hP) fun h =>
      Set.disjoint_left.mp (ho P hP h) hx ⟨P.val,subset_closure rfl,rfl⟩

/-- No point of the marked fibre is a failure. The closed image of the
bad locus can therefore be discarded from the base of the entire program. -/
theorem History.good_over {V : Variety k} {b : ℕ} [CharP k p] (hp : p.Prime) (hzero : ZeroFloorInput k p n)
    (g : U.S ⟶ V.S) (hg : g ≫ V.toSpec = U.toSpec) (hzg : g z = genericPoint V.S)
    (hv : Regular V) (hdim : topologicalKrullDim V.S = b)
    (hi : LargerBases k n b) (hf : ProjectiveOver f)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) ∈ closure {z} → s.B P = 1)
    (H : Divisor W) (hH : Cartier H) (he : 0 ≤ H) (hs : support H = f ⁻¹' closure {z})
    (F : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B) :
    ∃ O : U.S.Opens, z ∈ O ∧ ∀ y : F.T.S, f (A.j (F.q y)) ∈ O →
      ¬FailsAt F.f A.T.stage.K A.T.stage.B y := by
  let bad := {y : F.T.S | FailsAt F.f A.T.stage.K A.T.stage.B y}
  have hbad : IsClosed bad := failureClosed F.f _ _
  have : IsProper F.q := isProper_of_isProjectiveMorphism _ F.proj.1
  have hoff : ∀ b ∈ F.q '' bad, f (A.j b) ≠ z := by
    rintro _ ⟨y,hy,rfl⟩ heq
    obtain ⟨_,hO,hclear,_⟩ := A.clear_at hp hzero g hg hzg hv hdim hi hf H hH he
      (fun P hP => hfloor P (by rw [hs] at hP; exact hP)) F hr y hy heq
    apply hclear y hO
    rw [hs,Set.mem_preimage,heq]
    exact subset_closure rfl
  obtain ⟨O,hO,hgood⟩ := away_base A.model hf _ (F.q.isClosedMap _ hbad) hoff
  exact ⟨O,hO,fun y hy hy' => hgood _ ⟨y,hy',rfl⟩ hy⟩

end BCHM.Graphs.Discard
end
