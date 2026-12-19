module
public import BCHM.Session3.ZeroShift
import BCHM.Session3.ExtraBase
import BCHM.Session3.FailedComponent
import BCHM.Session2.Lower
import BCHM.Session2.Sections

/-! Affine opens around the failure locus of a small contraction. Every
anti-ample floor survives on every such neighbourhood. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] {X W Y T : Variety k} {p : ℕ}
    {a : Modification X W} {K B : Divisor X}

structure Data (p : ℕ) (a : Modification X W) (K B : Divisor X) : Prop where
  range : InRange p X
  fac : QFactorial X
  small : Small a
  contraction : Contraction a.f
  rank : RankOne a.f
  dlt : Dlt K B
  rat : RationalDiv B
  neg : Ample a.f (-(K+B))

structure Window (a : Modification X W) (K B : Divisor X) where
  Y : Variety k
  T : Variety k
  b : Modification Y T
  i : Y.S ⟶ X.S
  j : T.S ⟶ W.S
  oi : IsOpenImmersion i
  oj : IsOpenImmersion j
  hi : i ≫ X.toSpec = Y.toSpec
  hj : j ≫ W.toSpec = T.toSpec
  comm : i ≫ a.f = b.f ≫ j
  image : Set.range i = a.f ⁻¹' Set.range j
  affine : IsAffine T.S
  hc : Contraction b.f
  x : T.S
  fail : FailsAt a K B (j x)
  dim : topologicalKrullDim Y.S = topologicalKrullDim X.S

attribute [instance] Window.oi Window.oj

theorem window (hc : Contraction a.f) (x : W.S) (hx : FailsAt a K B x)
    (U : W.S.Opens) (hu : x ∈ U) :
    ∃ J : Window a K B, J.j J.x = x ∧ Set.range J.j ⊆ (U : Set W.S) := by
  obtain ⟨V,hV,hv,hvu⟩ := exists_isAffineOpen_mem_and_subset hu
  obtain ⟨z,hzx⟩ := Resolution.surjective a x
  let R := a.f ⁻¹ᵁ V
  have hr : (R : Set X.S).Nonempty := ⟨z,show a.f z ∈ V by rwa [hzx]⟩
  have hv' : (V : Set W.S).Nonempty := ⟨x,hv⟩
  obtain ⟨b,hb⟩ := Open.openModel a V hv' hr
  have he : R.ι ≫ a.f = b.f ≫ V.ι := by rw [hb]; exact (morphismRestrict_ι a.f V).symm
  have hm : Set.range R.ι = a.f ⁻¹' Set.range V.ι := by rw [R.range_ι,V.range_ι]; rfl
  have hbc : Contraction b.f := hb.symm ▸ Open.contractionOpen hc V hv' hr
  refine ⟨⟨Open.openPart X R hr,Open.openPart W V hv',b,R.ι,V.ι,inferInstance,inferInstance,
    rfl,rfl,he,hm,hV,hbc,⟨x,hv⟩,hx,ExtraBase.dimension X R hr⟩,rfl,?_⟩
  change Set.range V.ι ⊆ _
  rw [V.range_ι]
  exact hvu

theorem prime_eq (i : Y.S ⟶ X.S) [IsOpenImmersion i] (P : Prime Y) :
    Open.divisor i (Open.prime i P).divisor = P.divisor := by
  ext Q
  simp [Prime.divisor,Finsupp.single_apply,(Open.prime i).injective.eq_iff]

variable [IsAlgClosed k]

namespace Window
variable (J : Window a K B)

theorem noFlip (hf : QFactorial X) :
    ¬ FlipExists J.b (Open.divisor J.i K) (Open.divisor J.i B) := by
  intro h
  exact J.fail J.j.opensRange ⟨J.x,rfl⟩ ⟨J.Y,J.T,J.i,J.j,J.b,_,_,J.oi,J.oj,J.hi,J.hj,
    J.comm,J.image,rfl,(Open.proper J.i).mpr ⟨realCartierOfFactorial hf _,fun _ => rfl⟩,
    (Open.proper J.i).mpr ⟨realCartierOfFactorial hf _,fun _ => rfl⟩,h⟩

theorem noAmple (d : Data p a K B) :
    ¬ Ample J.b.f (Open.divisor J.i K + Open.divisor J.i B) :=
  fun h => J.noFlip d.fac (Open.flip_self J.b (normal J.i d.dlt.1.2.1.1)
    (Open.factorial J.i d.fac) (small a J.b J.i J.j J.comm d.small) J.hc _ _ h)

theorem survives (d : Data p a K B) (S : Prime X) (hs : Ample a.f (-S.divisor)) :
    S ∈ Set.range (Open.prime J.i) := by
  by_contra hn
  apply (Open.nontrivial J.b (normal J.i d.dlt.1.2.1.1) (Open.factorial J.i d.fac)
    (Open.ample J.i J.j J.comm J.image hs) (J.noAmple d)).1
  ext P
  simp [Prime.divisor,show S ≠ Open.prime J.i P from fun e => hn ⟨P,e.symm⟩]

theorem restrict (d : Data p a K B) :
    Data p J.b (Open.divisor J.i K) (Open.divisor J.i B) := by
  have hx := d.dlt.1.2.1.1
  have hy := normal J.i hx
  have hf := Open.factorial J.i d.fac
  have hn := Open.ample J.i J.j J.comm J.image d.neg
  have hne := (Open.nontrivial J.b hy hf hn (J.noAmple d)).2
  refine ⟨⟨d.range.1,J.dim.trans_lt d.range.2⟩,hf,small a J.b J.i J.j J.comm d.small,J.hc,
    Open.rank hx hy d.fac J.i J.hi J.j J.comm d.rank ⟨_,hne⟩,
    Open.dlt J.i J.hi hy d.fac hf d.dlt d.dlt.1.1 le_rfl,fun P => d.rat (Open.prime J.i P),?_⟩
  convert hn using 1
  ext; rfl

theorem anti (P : Prime J.Y) (h : Ample a.f (-(Open.prime J.i P).divisor)) :
    Ample J.b.f (-P.divisor) := by
  rw [← prime_eq J.i P]
  rw [show -Open.divisor J.i (Open.prime J.i P).divisor =
    Open.divisor J.i (-(Open.prime J.i P).divisor) by ext; rfl]
  exact Open.ample J.i J.j J.comm J.image h

end Window

theorem missing (d : Data p a K B) (hn : ¬ FlipExists a K B)
    (S : Prime X) {q : ℚ} (hq : 0 < q) (he : QPrincipal (K+B-(q:ℝ) • S.divisor)) :
    ∀ G, PushesTo a S.divisor G → ¬Model G := by
  intro G hg hmodel
  have hx := d.dlt.1.2.1.1
  have hw := d.contraction.2.1
  obtain ⟨m,hm,hM⟩ := qcOfRat d.fac (ratAdd (ratOfCanonical d.dlt.1.2.1.2.1) d.rat)
  obtain ⟨D,hd,hD⟩ := Resolution.push_integral a hw _ hM
  have h' := recover hw hd hmodel (mul_pos (Nat.cast_pos.mpr hm) (Rat.cast_pos.mpr hq))
    (shift_base a hx hw hD hg he)
  apply hn
  refine flip_of_model a hx hw ?_ (scaleModel h' (inv_pos.mpr (Nat.cast_pos.mpr hm)))
  intro P Q hQ
  rw [Finsupp.smul_apply,smul_eq_mul,← hD P Q hQ,Finsupp.nsmul_apply,nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

theorem bare_plt (d : Data p a K B) (S : Prime X) (hs : B S = 1) : Plt K S.divisor := by
  apply Floors.plt d.fac d.dlt _ (primeEffective S) _ S
  · intro P hp
    simp [Prime.divisor,Ne.symm hp]
  intro P
  by_cases he : S = P
  · subst P; simp [Prime.divisor,hs]
  simpa [Prime.divisor,he] using d.dlt.1.1 P

end BCHM.Graphs.Reduction
end
