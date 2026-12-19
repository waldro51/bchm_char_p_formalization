module

public import BCHM.Session3.GStepsStable
import BCHM.Session4.ExPullback
import BCHM.Session5.DesModels

/-! Strict improvement of adjoint pullbacks persists on all later
models. Only comparisons of consecutive cuts are used as input. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.SmallModels
open Session1
variable {k : Type u} [Field k] {X U W V : Variety k} {π : X.S ⟶ U.S}
    {φ ψ χ : BirationalContraction π}
    {G : Divisor φ.Y} {H : Divisor ψ.Y} {J : Divisor χ.Y} {active next : Prop}

/-- On a common refinement of the two graphs, the difference of
the earlier and later traces is effective, and nonzero at a change. -/
def Decreases (φ ψ : BirationalContraction π) (G : Divisor φ.Y) (H : Divisor ψ.Y)
    (active : Prop) : Prop :=
  ∃ (W : Variety k) (a : Modification W φ.W) (b : Modification W ψ.W),
    IsNormal W.S ∧ a.f ≫ φ.a.f = b.f ≫ ψ.a.f ∧
    ∃ L M : Divisor W,
      PullsTo (NV.chainMod a φ.b) G L ∧ PullsTo (NV.chainMod b ψ.b) H M ∧
      M ≤ L ∧ (active → M ≠ L)

theorem pull_comparison (hW : IsNormal W.S) {L M : Divisor W}
    (hr : RCartier L) (hs : RCartier M) (hle : M ≤ L) (hne : active → M ≠ L)
    (u : Modification V W) (hV : IsNormal V.S) :
    ∃ L' M' : Divisor V,
      PullsTo u L L' ∧ PullsTo u M M' ∧ M' ≤ L' ∧ (active → M' ≠ L') := by
  obtain ⟨L',hl,_,hp⟩ := pullbackExists hW hV u L hr
  obtain ⟨M',hm,_,hq⟩ := pullbackExists hW hV u M hs
  have he := effectivePullback u hW hV _ _ (realSub hr hs) (sub_nonneg.mpr hle)
    (Session4.pullsSub u hl hm)
  refine ⟨L',M',hl,hm,sub_nonneg.mp he,fun ha h => hne ha ?_⟩
  ext P
  obtain ⟨E,hE⟩ := NV.liftPrime u hW P
  exact (hq P E hE).symm.trans ((congrArg (fun D : Divisor V => D E) h).trans (hp P E hE))

private theorem refine_comparison (a : Modification W φ.W) (b : Modification W ψ.W)
    (hW : IsNormal W.S) (hG : RCartier G) (hH : RCartier H)
    {L M : Divisor W} (hL : PullsTo (NV.chainMod a φ.b) G L)
    (hM : PullsTo (NV.chainMod b ψ.b) H M) (hle : M ≤ L) (hne : active → M ≠ L)
    (u : Modification V W) (hV : IsNormal V.S) :
    ∃ L' M' : Divisor V,
      PullsTo (NV.chainMod (NV.chainMod u a) φ.b) G L' ∧
      PullsTo (NV.chainMod (NV.chainMod u b) ψ.b) H M' ∧
      M' ≤ L' ∧ (active → M' ≠ L') := by
  obtain ⟨L',M',hl,hm,h,h'⟩ := pull_comparison hW
    (Session4.pullRCartier _ φ.normal hW hG hL)
    (Session4.pullRCartier _ ψ.normal hW hH hM) hle hne u hV
  exact ⟨L',M',pullbackComposite _ u _ (Category.assoc _ _ _).symm
    φ.normal hW hV _ _ _ hG hL hl,pullbackComposite _ u _ (Category.assoc _ _ _).symm
    ψ.normal hW hV _ _ _ hH hM hm,h,h'⟩

theorem Decreases.trans (hf : QFactorial φ.Y) (hg : QFactorial ψ.Y) (hh : QFactorial χ.Y)
    (h₁ : Decreases φ ψ G H active) (h₂ : Decreases ψ χ H J next) :
    Decreases φ χ G J active := by
  obtain ⟨W,a,b,hw,he,L,M,hL,hM,hle,hne⟩ := h₁
  obtain ⟨W',c,d,hw',he',N,R,hN,hR,hle',hne'⟩ := h₂
  obtain ⟨V,u,v,hV,heq⟩ := commonModel ψ.normalW b c
  have hG := realCartierOfFactorial hf G
  have hH := realCartierOfFactorial hg H
  have hJ := realCartierOfFactorial hh J
  obtain ⟨L',M',hl,hm,hle,hne⟩ := refine_comparison a b hw hG hH hL hM hle hne u hV
  obtain ⟨N',R',hn,hr,hle',_⟩ := refine_comparison c d hw' hH hJ hN hR hle' hne' v hV
  have hm' : M' = N' := by
    obtain ⟨A,hA,hAC,_⟩ := pullbackExists ψ.normal ψ.normalW ψ.b H hH
    obtain ⟨B,hB,_,_⟩ := pullbackExists ψ.normalW hV (NV.chainMod u b) A hAC
    have hb := pullbackComposite ψ.b (NV.chainMod u b) (NV.chainMod (NV.chainMod u b) ψ.b)
      rfl ψ.normal ψ.normalW hV _ _ _ hH hA hB
    have hc := pullbackComposite ψ.b (NV.chainMod u b) (NV.chainMod (NV.chainMod v c) ψ.b)
      (congrArg (fun f : V.S ⟶ ψ.W.S => f ≫ ψ.b.f) heq)
      ψ.normal ψ.normalW hV _ _ _ hH hA hB
    exact (NV.equalPulls ψ.normal hV hH hm hb).trans (NV.equalPulls ψ.normal hV hH hc hn)
  subst N'
  refine ⟨V,NV.chainMod u a,NV.chainMod v d,hV,?_,L',R',hl,hr,hle'.trans hle,?_⟩
  · change (u.f ≫ a.f) ≫ φ.a.f = (v.f ≫ d.f) ≫ χ.a.f
    rw [Category.assoc,he,← Category.assoc,heq,Category.assoc,he',Category.assoc]
  · exact fun h => (hle'.trans_lt (hle.lt_of_ne (hne h))).ne

theorem persistent (φ : ℕ → BirationalContraction π) (hs : ∀ i, SmallFactorial (φ i))
    (D : Divisor X) (G : ∀ i, Divisor (φ i).Y)
    (hg : ∀ i, TransformsTo (φ i) D (G i)) (changes : ℕ → Prop)
    (step : ∀ i, Decreases (φ i) (φ (i+1)) (G i) (G (i+1)) (changes i))
    {i j : ℕ} (h : changes i) (hij : i < j) :
    Differs D (φ i) (φ j) := by
  have hdec : Decreases (φ i) (φ j) (G i) (G j) (changes i) := by
    change i+1 ≤ j at hij
    induction j, hij using Nat.le_induction with
    | base => exact step i
    | succ j _ ih => exact Decreases.trans (hs i).2 (hs j).2 (hs _).2 ih (step j)
  obtain ⟨W,a,b,hw,he,L,M,hL,hM,_,hne⟩ := hdec
  exact ⟨W,a,b,hw,he,G i,G j,L,M,hg i,hg j,hL,hM,hne h⟩

/-- No sequence of scaled nef classes through a limit represented by a
big-boundary klt pair admits infinitely many strict decreases. -/
theorem stops [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hf : QFactorial X)
    (K B : Divisor X) (cover : Cover π K) (hk : KltPair K B) (hb : Big π B)
    (D C : Divisor X) (r : ℕ → ℝ) (t : ℝ) (ht : Tendsto r atTop (𝓝 t))
    (he : NumEq π (K+B) (D+t • C))
    (φ : ℕ → BirationalContraction π) (hs : ∀ i, SmallFactorial (φ i))
    (G H : ∀ i, Divisor (φ i).Y)
    (hg : ∀ i, TransformsTo (φ i) D (G i)) (hh : ∀ i, TransformsTo (φ i) C (H i))
    (hn : ∀ i, Nef (φ i).ρ (G i + r i • H i)) (changes : ℕ → Prop)
    (step : ∀ i, Decreases (φ i) (φ (i+1)) (G i) (G (i+1)) (changes i)) :
    ∀ᶠ i in atTop, ¬ changes i := by
  obtain ⟨e⟩ := numericalLattice π hπ hk.1.1
  let A (x : ℝ) := D+x • C
  have hcont : Continuous (fun x : ℝ => e.coord (A x)) := by
    refine continuous_pi fun i => ?_
    simp only [A,map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have heq : e.coord (K+B) = e.coord (A t) :=
    (e.detects _ _ hk.1.2.2 (realCartierOfFactorial hf _)).mp he
  have hlim : Tendsto (fun i => e.coord (A (r i))) atTop (𝓝 (e.coord (K+B))) := by
    rw [heq]
    exact (hcont.tendsto t).comp ht
  have hn' (i : ℕ) : NefOn (φ i) (A (r i)) := by
    refine ⟨_,?_,hn i⟩
    intro E P Q hP hQ
    simp only [A,Finsupp.add_apply,Finsupp.smul_apply,hg i E P Q hP hQ,hh i E P Q hP hQ]
  filter_upwards [stable hp hπ hf e K B cover hk hb φ hs _ hn' hlim D] with i hi
  intro h
  obtain ⟨j,hj,hlt⟩ := (hi.and_eventually (eventually_gt_atTop i)).exists
  exact hj (persistent φ hs D G hg changes step h hlt)

end BCHM.Graphs.SmallModels
end
