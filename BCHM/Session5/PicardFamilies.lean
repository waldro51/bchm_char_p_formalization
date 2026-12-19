module

public import BCHM.Session5.PicardLine
public import BCHM.Session5.PicardFibre

/-! A classifying line bundle gives the divisor family and the see-saw implication. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Line
open Stacks.Picard
variable {k : Type u} [Field k] [IsAlgClosed k] {X C : Variety k}

def value (P : Product X C) (L : ofScheme P.W.S) (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
    ofScheme C.S := schemePullbackClass (fibre P x hx) L

theorem atFirst_iff (P : Product X C) (hn : IsNormal C.S)
    {D : Divisor P.W} (hd : Cartier D) {E : Divisor C} (he : Cartier E)
    {x : X.S} (hx : IsClosed ({x} : Set X.S)) :
    P.atFirst D x E ↔ value P (cls P.normal hd) x hx = cls hn he := by
  rw [value,pull_iff]
  constructor
  · rintro ⟨i,hi,hi',h⟩
    rwa [← Completion.firstUnique P hx hi hi' (fibre_snd P x hx) (fibre_fst P x hx)]
  · exact fun h => ⟨_,fibre_snd P x hx,fibre_fst P x hx,h⟩

theorem atFirst_cartier {P : Product X C} {D : Divisor P.W} {E : Divisor C}
    {x : X.S} (h : P.atFirst D x E) : Cartier E := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.2.1

theorem degree_iff {δ : ofScheme C.S → Prop} (hn : IsNormal C.S)
    (hδ : ∀ E : Divisor C, ∀ he : Cartier E, δ (cls hn he) ↔ E.sum (fun _ t => t) = 0)
    (P : Product X C) {D : Divisor P.W} (hd : Cartier D) :
    P.DegreeZero D ↔ ∀ (x : X.S) (hx : IsClosed ({x} : Set X.S)),
      δ (value P (cls P.normal hd) x hx) := by
  constructor
  · intro h x hx
    obtain ⟨E,hE,he⟩ := h x hx
    rw [(atFirst_iff P hn hd (atFirst_cartier hE) hx).mp hE,hδ]
    exact he
  · intro h x hx
    obtain ⟨E,he,eq⟩ := represented hn (value P (cls P.normal hd) x hx)
    exact ⟨E,(atFirst_iff P hn hd he hx).mpr eq.symm,(hδ E he).mp (eq.symm ▸ h x hx)⟩

structure Classifier (C : Variety k) (δ : ofScheme C.S → Prop) where
  J : Variety k
  projective : IsHProjective J.toSpec
  normal : IsNormal J.S
  P : Product J C
  L : ofScheme P.W.S
  zero : ∀ j hj, δ (value P L j hj)
  points : ∀ E, δ E → ∃! j : J.S, ∃ hj, value P L j hj = E
  families : ∀ (T : Variety k), IsNormal T.S → ∀ (Q : Product T C) (B : ofScheme Q.W.S),
    (∀ t ht, δ (value Q B t ht)) → ∃ f : T.S ⟶ J.S, f ≫ J.toSpec = T.toSpec ∧
      ∃ g : Q.W.S ⟶ P.W.S, g ≫ P.fst = Q.fst ≫ f ∧ g ≫ P.snd = Q.snd ∧
      ∃ N : ofScheme T.S, B = schemePullbackClass g L + schemePullbackClass Q.fst N

namespace Classifier
variable {δ : ofScheme C.S → Prop} (R : Classifier C δ)
  (hn : IsNormal C.S)

include hn in
theorem compatible (hx : IsNormal X.S) (Q : Product X C) (B : ofScheme Q.W.S)
    {f : X.S ⟶ R.J.S} (hf : f ≫ R.J.toSpec = X.toSpec)
    {g : Q.W.S ⟶ R.P.W.S} (hg : g ≫ R.P.fst = Q.fst ≫ f) (hg' : g ≫ R.P.snd = Q.snd)
    {N : ofScheme X.S} (hb : B = schemePullbackClass g R.L + schemePullbackClass Q.fst N)
    (x : X.S) (hx' : IsClosed ({x} : Set X.S)) :
    value Q B x hx' = value R.P R.L (f x) (closed_image f hf hx') := by
  rw [hb,value,value,schemePullbackClass_add,schemePullbackClass_comp,
    schemePullbackClass_comp,fibre_map hf hg hg',pull_constant hx hn _ _ N,add_zero]
  intro a b
  simp only [Scheme.Hom.comp_apply,fibre_fst]

include R hn in
theorem jacobian
    (hδ : ∀ E : Divisor C, ∀ he : Cartier E, δ (cls hn he) ↔ E.sum (fun _ t => t) = 0) :
    Nonempty (Jacobian C) := by
  obtain ⟨D,hd,e⟩ := represented R.P.normal R.L
  refine ⟨⟨R.J,R.projective,R.normal,R.P,D,hd,?_,?_,?_⟩⟩
  · rw [degree_iff hn hδ R.P hd,e]
    exact R.zero
  · intro E he hE
    have eq (j : R.J.S) : (IsClosed ({j} : Set R.J.S) ∧ R.P.atFirst D j E) ↔
        ∃ hj, value R.P R.L j hj = cls hn he := by
      rw [← e]
      exact ⟨fun ⟨hj,h⟩ => ⟨hj,(atFirst_iff R.P hn hd he hj).mp h⟩,
        fun ⟨hj,h⟩ => ⟨hj,(atFirst_iff R.P hn hd he hj).mpr h⟩⟩
    simp_rw [eq]
    exact R.points _ ((hδ E he).mpr hE)
  · intro T ht Q B hb hB
    obtain ⟨f,hf,g,hg,hg',N,eq⟩ := R.families T ht Q _ ((degree_iff hn hδ Q hb).mp hB)
    refine ⟨f,hf,fun t htc E hE => ?_⟩
    have he := atFirst_cartier hE
    rw [atFirst_iff R.P hn hd he (closed_image f hf htc),e,
      ← R.compatible hn ht Q _ hf hg hg' eq t htc]
    exact (atFirst_iff Q hn hb he htc).mp hE

include R hn in
theorem seeSaw (hδ : δ 0) (hx : IsNormal X.S) (Q : Product X C)
    (D : Divisor Q.W) (hd : Cartier D)
    (hz : ∀ x : X.S, IsClosed ({x} : Set X.S) → Q.atFirst D x 0) :
    ∃ A : Divisor X, RestrictsCartier Q.fst A D := by
  have hv (x : X.S) (hx' : IsClosed ({x} : Set X.S)) :
      value Q (cls Q.normal hd) x hx' = 0 := by
    have h := hz x hx'
    exact ((atFirst_iff Q hn hd (atFirst_cartier h) hx').mp h).trans (cls_zero hn _)
  obtain ⟨f,hf,g,hg,hg',N,eq⟩ := R.families X hx Q (cls Q.normal hd)
    (fun x hx' => by rw [hv]; exact hδ)
  obtain ⟨j,⟨hj,hj'⟩,hu⟩ := R.points 0 hδ
  have c (x : X.S) (hx' : IsClosed ({x} : Set X.S)) : f x = j :=
    hu _ ⟨closed_image f hf hx',(R.compatible hn hx Q _ hf hg hg' eq x hx').symm.trans
      (hv x hx')⟩
  have h0 : schemePullbackClass g R.L = 0 := by
    rw [fibre_factor hg hg' hj c,← schemePullbackClass_comp]
    exact (congrArg (schemePullbackClass Q.snd) hj').trans (pull_zero _)
  rw [h0,zero_add] at eq
  obtain ⟨A,ha,e⟩ := represented hx N
  exact ⟨A,of_pull hx Q.normal _ ha hd ((congrArg _ e).trans eq.symm)⟩

end Classifier
end BCHM.NR.Line
end
