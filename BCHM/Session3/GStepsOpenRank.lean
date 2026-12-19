module

public import BCHM.Session3.GStepsLimitAdjoint
public import BCHM.Session3.GStepsOpenModel
import BCHM.Session3.GStepsCutRank
import BCHM.Session4.FibreDimensions
import BCHM.Session4.AdjointPush
import BCHM.Session1.Linear

/-!
# Numerical rank on restrictions

An open restriction induces a surjection of relative numerical
spaces. If the ranks agree, a divisor lost on that open has zero
numerical class. This permits the choice of one fixed spread even if
infinitely many distinct closed subsets are subsequently removed.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3.Open SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y V W U : Variety k}
    {π : X.S ⟶ W.S} {ρ : Y.S ⟶ V.S}

theorem rank_open (hx : IsNormal X.S) (hy : IsNormal Y.S) (hf : QFactorial X)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) (he : i ≫ π = ρ ≫ j)
    (c : CartierCoordinates π) (d : CartierCoordinates ρ) :
    d.rank ≤ c.rank ∧ (d.rank = c.rank → ∀ A : Divisor X, divisor i A = 0 → NumEq π A 0) := by
  let D := fun a => (d.basis a).embDomain (prime i)
  let F := c.coord.comp (Fintype.linearCombination ℝ D)
  have hg : QFactorial Y := factorial i hf
  have hr (A : Divisor X) : Restricts i A (divisor i A) :=
    Session4.restrictProper hx ((proper i).mpr ⟨realCartierOfFactorial hf _,fun _ => rfl⟩)
  have hu (z : Fin d.rank → ℝ) (A : Divisor X) (ha : divisor i A = 0)
      (hz : F z = c.coord A) : z = 0 := by
    let G := ∑ l, z l • D l
    have hn := (c.detects G A (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)).mpr hz
    have hm := restrict_num hx hy hi (hr G) (hr A) hn
    have hm' : NumEq ρ (divisor i G) (divisor i A) := by
      refine ⟨hm.1,fun C hc => hm.2 C ?_⟩
      rw [he]
      exact fun x y => congrArg j (hc x y)
    have eq : divisor i G = ∑ l, z l • d.basis l := by
      ext P
      simp only [G,coeff,Finsupp.finsetSum_apply,Finsupp.smul_apply,D,Finsupp.embDomain_apply_self]
    have ht := (d.detects _ _ (realCartierOfFactorial hg _) (realCartierOfFactorial hg _)).mp hm'
    rw [eq,ha,map_zero] at ht
    ext l
    simpa [map_sum,Finset.sum_apply,d.independent] using congrFun ht l
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    exact hu z 0 (Finsupp.ext fun _ => rfl) (hz.trans (map_zero _).symm)
  refine ⟨by simpa using LinearMap.finrank_le_finrank_of_injective hinj,?_⟩
  intro h A ha
  have hsur : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h])).mp hinj
  obtain ⟨z,hz⟩ := hsur (c.coord A)
  rw [hu z A ha hz,map_zero] at hz
  exact (c.detects _ _ (realCartierOfFactorial hf _) Session1.realZero).mpr
    (hz.symm.trans (map_zero _).symm)

structure Domain (π : X.S ⟶ W.S) (f : W.S ⟶ U.S) (z : U.S) where
  Y : Variety k
  V : Variety k
  ρ : Y.S ⟶ V.S
  proj : ProjectiveOver ρ
  normal : IsNormal Y.S
  fac : QFactorial Y
  i : Y.S ⟶ X.S
  j : V.S ⟶ W.S
  op : IsOpenImmersion i
  baseOpen : IsOpenImmersion j
  overK : i ≫ X.toSpec = Y.toSpec
  baseK : j ≫ W.toSpec = V.toSpec
  square : i ≫ π = ρ ≫ j
  image : Set.range i = π ⁻¹' Set.range j
  includes : ∀ x, f x ⤳ z → x ∈ Set.range j

attribute [local instance] Domain.op Domain.baseOpen
variable {f : W.S ⟶ U.S} {z : U.S}

def Domain.refl (f : W.S ⟶ U.S) (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) : Domain π f z :=
  ⟨X,W,π,hπ,hx,hf,𝟙 _,𝟙 _,inferInstance,inferInstance,by simp,by simp,by simp,
    by ext x; simp,fun x _ => ⟨x,rfl⟩⟩

theorem Domain.horizontal (S : Domain π f z) (x : X.S)
    (h : (π ≫ f) x ⤳ z) : ∃ y, (S.ρ ≫ S.j ≫ f) y ⤳ z := by
  obtain ⟨y,rfl⟩ := S.image.ge (S.includes _ h)
  exact ⟨y,by rw [← Category.assoc,← S.square,Category.assoc]; exact h⟩

theorem Domain.cut (S : Domain π f z)
    (h : ∃ x, (π ≫ f) x ⤳ z) (O : U.S.Opens)
    (ho : z ∈ O) :
    ∃ (T : Domain π f z) (i : T.Y.S ⟶ S.Y.S) (j : T.V.S ⟶ S.V.S),
      IsOpenImmersion i ∧ i ≫ S.Y.toSpec = T.Y.toSpec ∧
      i ≫ S.ρ = T.ρ ≫ j ∧ ∀ x, (S.ρ ≫ S.j ≫ f) (i x) ∈ O := by
  let V := (S.j ≫ f) ⁻¹ᵁ O
  let A := S.ρ ⁻¹ᵁ V
  obtain ⟨y,hy⟩ := S.horizontal _ h.choose_spec
  have ha : (A : Set S.Y.S).Nonempty :=
    ⟨y,show (S.ρ ≫ S.j ≫ f) y ∈ O from hy.mem_open O.isOpen ho⟩
  have hv : (V : Set S.V.S).Nonempty := ⟨S.ρ y,show (S.ρ ≫ S.j ≫ f) y ∈ O from hy.mem_open O.isOpen ho⟩
  let i := A.ι ≫ S.i
  let j := V.ι ≫ S.j
  have he : i ≫ π = SmallModels.cut S.ρ V hv ha ≫ j := by
    unfold i j SmallModels.cut
    rw [Category.assoc,S.square,← Category.assoc,← morphismRestrict_ι]
    exact Category.assoc _ _ _
  have him : Set.range i = π ⁻¹' Set.range j := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,congrArg (fun q : A.toScheme ⟶ W.S => q x) he.symm⟩
    · rintro ⟨a,ha⟩
      obtain ⟨x,rfl⟩ := S.image.ge (show π z ∈ Set.range S.j from ⟨_,ha⟩)
      have hx : S.ρ x = a.val := by
        apply S.j.isOpenEmbedding.injective
        change (S.ρ ≫ S.j) x = _
        rw [← S.square]
        exact ha.symm
      exact ⟨⟨x,show S.ρ x ∈ V from hx.symm ▸ a.property⟩,rfl⟩
  have hkeeps (x) (hx : f x ⤳ z) : x ∈ Set.range j := by
    obtain ⟨a,rfl⟩ := S.includes x hx
    exact ⟨⟨a,show f (S.j a) ∈ O from hx.mem_open O.isOpen ho⟩,rfl⟩
  let T : Domain π f z := ⟨Session3.Open.openPart S.Y A ha,Session3.Open.openPart S.V V hv,_,cutProjective S.proj V hv ha,
    normalOpenPart S.Y S.normal _,factorial (Y := Session3.Open.openPart S.Y A ha) A.ι S.fac,i,j,inferInstance,inferInstance,
    by unfold i; rw [Category.assoc,S.overK],
    by unfold j; rw [Category.assoc,S.baseK],he,him,hkeeps⟩
  exact ⟨T,A.ι,V.ι,inferInstance,rfl,(morphismRestrict_ι _ _).symm,fun x => x.property⟩

/-- Minimize over the opens which retain all generizations of the given
point. A prime whose image closure misses that point disappears after
another such restriction, so already has zero numerical class. -/
theorem zero_vertical (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    (h : ∃ x, (π ≫ f) x ⤳ z) :
    ∃ S : Domain π f z, ∀ P : Prime S.Y, ¬ (S.ρ ≫ S.j ≫ f) P.val ⤳ z →
      NumEq S.ρ P.divisor 0 := by
  let coord (S : Domain π f z) := (numericalLattice S.ρ S.proj S.normal).some
  let rank (S : Domain π f z) := (coord S).rank
  have : Nonempty (Domain π f z) := ⟨Domain.refl f hπ hx hf⟩
  obtain ⟨S,hS⟩ := Nat.sInf_mem (Set.range_nonempty rank)
  refine ⟨S,fun P hp => ?_⟩
  let y := (S.ρ ≫ S.j ≫ f) P.val
  let O : U.S.Opens := ⟨(closure {y})ᶜ,isClosed_closure.isOpen_compl⟩
  have ho : z ∈ O := fun hh =>
    hp (specializes_iff_mem_closure.mpr hh)
  obtain ⟨T,i,j,hi,hk,he,ht⟩ := S.cut h O ho
  obtain ⟨hle,heq⟩ := rank_open S.normal T.normal S.fac i hk j he (coord S) (coord T)
  have he : rank T = rank S := le_antisymm hle
    (hS.trans_le (Nat.sInf_le (s := Set.range rank) (Set.mem_range_self T)))
  apply heq he
  ext Q
  have hn : P ≠ prime i Q := by
    intro he
    have hy : (S.ρ ≫ S.j ≫ f) (i Q.val) = y :=
      congrArg (fun Z : Prime S.Y => (S.ρ ≫ S.j ≫ f) Z.val) he.symm
    exact ht Q.val (show (S.ρ ≫ S.j ≫ f) (i Q.val) ∈ closure {y} by
      rw [hy]; exact subset_closure rfl)
  simp [Prime.divisor,hn]

end BCHM.Graphs.Cuts
end
