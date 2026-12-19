module

public import BCHM.Session3.GStepsPortion
import BCHM.Session3.LocalFlips

/-! # Restriction of a comparison and its markings

Every strict inequality witnessed over the generic point persists
after restriction. The comparison is also compatible with the strict
transforms of arbitrary divisors, not only of the two chosen classes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3 SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {U W V : Variety k}
    {f : W.S ⟶ U.S} {S T : CutModel W} {A B : CutModel V} {u : V.S ⟶ W.S}
    {z : U.S} {change : Prop}

attribute [local instance] Portion.op

theorem Active.restrict (w : Active f z S T change) (p : Portion S A u)
    (q : Portion T B u) [IsOpenImmersion u] (hu : ∀ x, f x ⤳ z → x ∈ Set.range u) :
    ∃ l : Link A B, l.improves change ∧ ∀ D G, SameTransform w.l.a w.l.b D G →
      SameTransform l.a l.b (Open.divisor p.i D) (Open.divisor q.i G) := by
  let L := w.l
  obtain ⟨Y,a,i,hi,hk,hy,ha,hr⟩ := Glue.base_open L.a L.graph.normal p.i p.overK
  have ht : Set.range i = L.b.f ⁻¹' Set.range q.i := by
    rw [hr,p.image,q.image]
    ext x
    change (L.a.f ≫ S.π) x ∈ Set.range u ↔ (L.b.f ≫ T.π) x ∈ Set.range u
    rw [L.graph.over]
  obtain ⟨b,hb⟩ := open_modification L.b L.graph.normal i hk q.i q.overK ht
  have ho : a.f ≫ A.π = b.f ≫ B.π := by
    apply (cancel_mono u).mp
    rw [Category.assoc,← p.square,Category.assoc b.f,← q.square,← Category.assoc,← ha,
      ← Category.assoc b.f,← hb,Category.assoc,L.graph.over,Category.assoc]
  have hs (E : Prime Y) : Order.coheight (a.f E.val) = 1 ↔ Order.coheight (b.f E.val) = 1 := by
    rw [← coheight_eq_of_isOpenImmersion q.i,← coheight_eq_of_isOpenImmersion p.i]
    change Order.coheight ((a.f ≫ p.i) E.val) = 1 ↔ Order.coheight ((b.f ≫ q.i) E.val) = 1
    rw [← ha,← hb]
    exact L.graph.small (Open.prime i E)
  have tr (D : Divisor S.X) (G : Divisor T.X) (h : SameTransform L.a L.b D G) :
      SameTransform a b (Open.divisor p.i D) (Open.divisor q.i G) := by
    intro E P Q hp hq
    apply h (Open.prime i E) (Open.prime p.i P) (Open.prime q.i Q)
    · change (i ≫ L.a.f) E.val = p.i P.val
      rw [ha,Scheme.Hom.comp_apply,hp]
    · change (i ≫ L.b.f) E.val = q.i Q.val
      rw [hb,Scheme.Hom.comp_apply,hq]
  let l : Link A B := ⟨Y,a,b,⟨A.proj,B.proj,ho,hy,A.normal,B.normal,A.fac,B.fac,hs⟩,
    by rw [p.adj,q.adj]; exact tr _ _ L.adj,
    by rw [p.scale,q.scale]; exact tr _ _ L.scale⟩
  obtain ⟨M,N,hM,hN,hle,hch⟩ := w.improves
  refine ⟨l,⟨Open.divisor i M,Open.divisor i N,?_,?_,fun E => hle (Open.prime i E),?_⟩,tr⟩
  · rw [p.adj]
    exact fun P => Discard.pull_open L.a a p.i i ha (hM (Open.prime i P))
  · rw [q.adj]
    exact fun P => Discard.pull_open L.b b q.i i hb (hN (Open.prime i P))
  · intro hc he
    obtain ⟨E,hE,hf⟩ := hch hc
    obtain ⟨y,hy'⟩ := hr.ge (p.image.ge (hu _ hf))
    let F : Prime Y := ⟨y,by rw [← coheight_eq_of_isOpenImmersion i,hy',E.property]⟩
    have hF : Open.prime i F = E := Subtype.ext hy'
    apply hE.ne
    rw [← hF]
    exact congrArg (fun D : Divisor Y => D F) he

end BCHM.Graphs.Cuts
end
