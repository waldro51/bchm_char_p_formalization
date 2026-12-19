module

public import BCHM.Types.Induction
public import BCHM.Session2.ResolutionFan
public import BCHM.Divisors
import BCHM.Session2.ResolutionProduct
import BCHM.Session3.SmallModel
import BCHM.Session5.Residues
import BCHM.Session5.Compare
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transport section algebras through the consecutive small wall crossings
and back down the initial morphism of the fan. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.FanDescent
variable {k : Type u} [Field k] {X Y Z W : Variety k} {D : TwoFloors X W}

/-- Compare sections of each degree inside the common function field. -/
def Agrees (a : Modification X W) (H : Divisor X) (b : Modification Y W)
    (G : Divisor Y) : Prop :=
  ∀ (V : W.S.Opens) (m : ℕ) (s : W.F),
    IsSection H (a.f ⁻¹ᵁ V) m (a.pull s) ↔ IsSection G (b.f ⁻¹ᵁ V) m (b.pull s)

private theorem scalarPull (a : Modification X W) (V : W.S.Opens)
    [Nonempty V] [Nonempty (a.f ⁻¹ᵁ V)] (s : Γ(W.S,V)) :
    a.pull (W.S.germToFunctionField V s) = Residues.scalar a.f V s := by
  obtain ⟨x,hx⟩ := Classical.arbitrary (a.f ⁻¹ᵁ V)
  have ht : a.f x ∈ V := hx
  have h := a.pull_stalk x (W.S.presheaf.germ V (a.f x) ht s)
  erw [a.f.germ_stalkMap_apply V x ht, W.S.algebraMap_germ_eq_germToFunctionField ht,
    X.S.algebraMap_germ_eq_germToFunctionField] at h
  exact h.symm

/-- Transfer finite generation on an open set using the common function field. -/
theorem finiteLocal {a : Modification X W} {H : Divisor X}
    {b : Modification Y W} {G : Divisor Y} {O : Set W.S}
    (h : ∀ (V : W.S.Opens), (V : Set W.S) ⊆ O → ∀ (m : ℕ) (s : W.F),
      IsSection H (a.f ⁻¹ᵁ V) m (a.pull s) ↔ IsSection G (b.f ⁻¹ᵁ V) m (b.pull s))
    (hfg : FinitelyGeneratedOver b.f G) : LocalFG a.f H O := by
  intro U hU hu
  obtain ⟨x,hx⟩ := Classical.arbitrary (a.f ⁻¹ᵁ U.val)
  have : Nonempty U.val := ⟨⟨a.f x,hx⟩⟩
  obtain ⟨y,hy⟩ := Resolution.surjective b (a.f x)
  have : Nonempty (b.f ⁻¹ᵁ U.val) := ⟨⟨y,show b.f y ∈ U.val by rw [hy]; exact hx⟩⟩
  obtain ⟨S, hs, hS, hspan⟩ := hfg U
  let σ := b.pull.symm.trans a.pull
  let e := Polynomial.mapEquiv σ
  have hi : e '' SectionAlgebra b.f G U.val = SectionAlgebra a.f H U.val := by
    ext q
    obtain ⟨p,rfl⟩ := e.surjective q
    simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right]
    change (∀ n, IsSection G (b.f ⁻¹ᵁ U.val) n (p.coeff n)) ↔
      ∀ n, IsSection H (a.f ⁻¹ᵁ U.val) n ((Polynomial.map σ.toRingHom p).coeff n)
    simp only [Polynomial.coeff_map]
    apply forall_congr'
    intro n
    have he := h U.val hu n (b.pull.symm (p.coeff n))
    rw [b.pull.apply_symm_apply] at he
    exact he.symm
  let B := Set.range fun t : Γ(W.S,U.val) => C (Residues.scalar b.f U.val t)
  let A := Set.range fun t : Γ(W.S,U.val) => C (Residues.scalar a.f U.val t)
  have hb : e '' B = A := by
    unfold B A
    rw [← Set.range_comp']
    apply congrArg Set.range
    funext s
    change Polynomial.map σ.toRingHom (C (Residues.scalar b.f U.val s)) =
      C (Residues.scalar a.f U.val s)
    rw [Polynomial.map_C,← scalarPull b U.val,← scalarPull a U.val]
    change C (a.pull (b.pull.symm (b.pull _))) = _
    rw [b.pull.symm_apply_apply]
  refine ⟨e '' S, hs.image _, (Set.image_mono hS).trans hi.le, ?_⟩
  change SectionAlgebra b.f G U.val = (Subring.closure (B ∪ S) : Set (Polynomial Y.F)) at hspan
  change SectionAlgebra a.f H U.val = (Subring.closure (A ∪ e '' S) : Set (Polynomial X.F))
  rw [← hi, hspan, ← hb, ← Set.image_union]
  exact congrArg (fun R : Subring (Polynomial X.F) => (R : Set (Polynomial X.F)))
    (RingHom.map_closure e.toRingHom (B ∪ S))

/-- This form also works in the direction where the target extracts primes. -/
theorem Agrees.finite {a : Modification X W} {H : Divisor X}
    {b : Modification Y W} {G : Divisor Y} (h : Agrees a H b G)
    (hfg : FinitelyGeneratedOver b.f G) : FinitelyGeneratedOver a.f H := by
  intro U hU
  exact finiteLocal (O := Set.univ) (fun V _ => h V) hfg U (Set.subset_univ _)

theorem agreesSmall (a : Modification X W) (b : Modification Y W)
    (g : Modification Y X) (hx : IsNormal X.S)
    (hc : g.f ≫ a.f = b.f) (hg : Small g)
    {H : Divisor X} {G : Divisor Y} (h : PushesTo g G H) : Agrees a H b G := by
  intro V m s
  rw [← Resolution.pull_comp a g b hc]
  have hu (y : Y.S) : y ∈ b.f ⁻¹ᵁ V ↔ g.f y ∈ a.f ⁻¹ᵁ V := by rw [← hc]; rfl
  by_cases hs : a.pull s = 0
  · simp [hs, IsSection]
  have ht := (map_ne_zero_iff _ g.pull.injective).mpr hs
  rw [unroundedSectionTest _ _ _ _ hs,unroundedSectionTest _ _ _ _ ht]
  constructor
  · intro h' Q hQ
    let P : Prime X := ⟨_, hg Q⟩
    have he : ord Q (g.pull (a.pull s)) = ord P (a.pull s) :=
      Resolution.ord_pull g hx Q.val (hg Q) _
    rw [he,h P Q rfl]
    exact h' P ((hu _).mp hQ)
  · intro h' P hP
    obtain ⟨Q,hQ,_⟩ := g.primeOver hx P
    have hQ' := h' Q ((hu _).mpr (hQ.symm ▸ hP))
    have he : ord Q (g.pull (a.pull s)) = ord P (a.pull s) := by
      have hp := Resolution.ord_pull g hx Q.val (hg Q) (a.pull s)
      rw [hQ] at hp
      exact hp
    rwa [he,h P Q hQ] at hQ'

theorem agreesPull (a : Modification X W) (b : Modification Y W)
    (g : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hc : g.f ≫ a.f = b.f)
    {H : Divisor X} {G : Divisor Y} (h : PullsTo g H G) : Agrees a H b G := by
  intro V m s
  rw [← Resolution.pull_comp a g b hc]
  have hu (y : Y.S) : y ∈ b.f ⁻¹ᵁ V ↔ g.f y ∈ a.f ⁻¹ᵁ V := by rw [← hc]; rfl
  by_cases hs : a.pull s = 0
  · simp [hs,IsSection]
  have ht := (map_ne_zero_iff _ g.pull.injective).mpr hs
  constructor
  · intro h'
    exact (unroundedSectionTest _ _ _ _ ht).mpr fun Q hQ =>
      Residues.section_up (h Q) hx ((hu _).mp hQ) hs h'
  · intro h'
    exact Residues.section_down g hx hy _ _ _ _ fun Q hQ _ =>
      ⟨_,h Q,(unroundedSectionTest _ _ _ _ ht).mp h' Q ((hu _).mpr hQ)⟩

/-- Finite generation of an integral representative linearly equivalent to
the floor gives the desired small ample model. -/
theorem flipOfFG [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (D : TwoFloors X W) (hr : RankOne D.f.f)
    (E : Divisor X) (he : IntegralDiv E) (hEq : LinEq D.S.divisor E)
    (hfg : FinitelyGeneratedOver D.f.f E) : HasFlip D := by
  have hw := D.contr.2.1
  have hx := D.dlt.1.2.1.1
  obtain ⟨H,hH,_⟩ := pushforwardUnique D.f hw hx E
  have hi : IntegralDiv H := by
    intro P
    obtain ⟨Q,hQ,_⟩ := D.f.primeOver hw P
    rw [← hH P Q hQ]
    exact he Q
  have hfin := (agreesSmall (Modification.identity W) D.f D.f hw
    (Category.comp_id _) D.small hH).finite hfg
  have : IsAffine W.S := D.affine
  obtain ⟨Y,b,G,hy,hb,hg,ha⟩ := Session3.Models.small_of_generation hw H hi 1 one_pos
    (by rw [one_smul]; exact hfin)
  obtain ⟨s,hs⟩ := hEq
  let t := b.pull (D.f.pull.symm s)
  have ht : t ≠ 0 := (map_ne_zero_iff _ b.pull.injective).mpr
    ((map_ne_zero_iff _ D.f.pull.symm.injective).mpr hs.1)
  obtain ⟨F,hF,_⟩ := principalExists t ht
  apply flipOfModel hp dim prior hd D hr b hy hb (G+F) _ (ampleTranslate b hy G F ha
    ⟨1,t,one_pos,by simpa using hF⟩)
  intro P Q hPQ
  let R : Prime W := ⟨_,hb Q⟩
  have ho : ord Q t = ord P s := by
    unfold t
    rw [b.ord_pull hw hy Q R rfl,← D.f.ord_pull hw hx P R hPQ,D.f.pull.apply_symm_apply]
  rw [Finsupp.add_apply,hF.2 Q,ho,← hs.2 P,Finsupp.sub_apply,hg R Q rfl,← hH R P hPQ]
  abel


variable {m : ℕ} {F : Fan m}

theorem pushDivisor (g : Modification Y X) (hx : IsNormal X.S) (G : Divisor Y) :
    ∃ L, PushesTo g G L := by
  choose E he using fun P => (g.primeOver hx P).exists
  have hinj : Function.Injective E := fun P Q h =>
    Subtype.ext ((he P).symm.trans ((congrArg (fun J : Prime Y => g.f J.val) h).trans (he Q)))
  refine ⟨G.comapDomain E hinj.injOn, fun P Q hQ => ?_⟩
  rw [(g.primeOver hx P).unique hQ (he P)]
  rfl

/-- The marked primes map to the same prime of the wall. Smallness of both
projections gives equal pushforwards of their weighted sums. -/
theorem across (T U : FanModel F W) (i : Fin m) (ha : Advances T U i) :
    Agrees T.f T.total U.f U.total := by
  obtain ⟨V,g,h,v,_,hg,hh,sg,sh,cg,_,_,_,_,_,_,he,_⟩ := ha
  have hv := cg.2.1
  obtain ⟨L,hL⟩ := pushDivisor g hv T.total
  have hL' : PushesTo h U.total L := by
    intro P Q hQ
    obtain ⟨R,hR,_⟩ := g.primeOver hv P
    rw [← hL P R hR]
    simp only [FanModel.total,Finset.sum_apply',Finsupp.nsmul_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hj : U.E j = Q ↔ T.E j = R := by
      constructor
      · intro e
        exact (g.primeOver hv P).unique ((he j).trans (e.symm ▸ hQ)) hR
      · intro e
        exact (h.primeOver hv P).unique ((he j).symm.trans (e.symm ▸ hR)) hQ
    simp only [Prime.divisor,Finsupp.single_apply,hj]
  exact fun A n t => (agreesSmall v T.f g hv hg sg hL A n t).symm.trans
    (agreesSmall v U.f h hv hh sh hL' A n t)

/-- All the section algebras along the fan agree, including the one before
the initial extraction. -/
theorem fromLastAlgebra {C : Crossing D}
    (R : Fin (m+1) → FanModel F W) (h : Starts C (R 0))
    (ha : ∀ i : Fin m, Advances (R i.castSucc) (R i.succ) i)
    (hfg : FinitelyGeneratedOver (R (Fin.last m)).f.f (R (Fin.last m)).total) :
    FinitelyGeneratedOver D.f.f D.S.divisor := by
  obtain ⟨a,_,_,hc,_,_,_,_,he,_,_,_,_,hdlt,_⟩ := h
  have hh (j : Fin (m+1)) : Agrees D.f D.S.divisor (R j).f (R j).total := by
    induction j using Fin.induction with
    | zero => exact agreesPull D.f (R 0).f a D.dlt.1.2.1.1 hdlt.1.2.1.1 hc he
    | succ i ih =>
      exact fun A n s => (ih A n s).trans (across _ _ i (ha i) A n s)
  exact (hh _).finite hfg

/-- Return from a finitely generated total weight on the last model of a fan. -/
theorem fromLastFG [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hr : RankOne D.f.f) {C : Crossing D}
    (R : Fin (m+1) → FanModel F W) (h : Starts C (R 0))
    (ha : ∀ i : Fin m, Advances (R i.castSucc) (R i.succ) i)
    (hfg : FinitelyGeneratedOver (R (Fin.last m)).f.f (R (Fin.last m)).total) : HasFlip D := by
  exact flipOfFG hp dim prior hd D hr _ (primeIntegral D.S)
    ⟨1,one_ne_zero,fun P => by simp [ord,Scheme.ord_one]⟩ (fromLastAlgebra R h ha hfg)

end BCHM.Comparison.FanDescent
end
end
