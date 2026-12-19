module

public import BCHM.Session5.WitnessData
import BCHM.Session2.ChartOpen
import BCHM.Session2.ResolutionLocus
import BCHM.Session5.DesGenerator
import BCHM.Session5.DesGraph

/-! Simultaneous resolution of the fixed support and finitely many graphs
over the quotient, including the two prescribed point modifications. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.FreeLimit.Series
variable {k : Type u} [Field k] {X U Z : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} {D : FreeLimit S Q}

private lemma liftMarked {Y T V : Variety k} (b : Modification Y D.W)
    (a : Modification V D.V) (e : Modification T D.W) (f : T.S ⟶ V.S)
    (hf : f ≫ a.f = e.f ≫ D.g) (h : ∃ u : Y.S ⟶ T.S, u ≫ e.f = b.f) :
    ∃ r : Y.S ⟶ V.S, r ≫ a.f = b.f ≫ D.g ∧ Function.Surjective r := by
  obtain ⟨u,hu⟩ := h
  have he : (u ≫ f) ≫ a.f = b.f ≫ D.g := by rw [Category.assoc,hf,← Category.assoc,hu]
  exact ⟨_,he,surjectiveLift a _ b D.g D.contraction.1 D.contraction.2.2.1 he⟩

set_option maxHeartbeats 1000000 in
theorem resolve [IsAlgClosed k] (J : D.Series) {p : ℕ} [CharP k p] (hp : p.Prime)
    (i : ℕ) {s : ℕ} (j : Fin s → ℕ) {V' V'' : Variety k}
    (v : Modification V' D.V) (w : Modification V'' D.V) (B : Divisor D.W) :
    ∃ (Y : Variety k) (b : Modification Y D.W) (c : Modification Y (S.T i).φ.W)
      (r : ∀ l, Y.S ⟶ (J.part (j l)).Y.S) (p : Y.S ⟶ V'.S) (q : Y.S ⟶ V''.S)
      (A : Closeds Y.S),
      IsNormal Y.S ∧ Regular Y ∧ b.f ≫ D.a.f = c.f ≫ (S.T i).φ.a.f ∧
      (∀ l, r l ≫ (J.part (j l)).a.f = b.f ≫ D.g) ∧
      (∀ l, Function.Surjective (r l)) ∧
      p ≫ v.f = b.f ≫ D.g ∧ Function.Surjective p ∧
      q ≫ w.f = b.f ≫ D.g ∧ Function.Surjective q ∧
      (∀ E : Prime Y, b.f E.val ∈ support B → E.val ∈ A) ∧
      (∀ y, ¬IsoAt b.f (b.f y) → y ∈ A) ∧ ∀ y, StrictAt Y.S A y := by
  obtain ⟨T,e,z,_,he⟩ := commonModel P.normal D.a (S.T i).φ.a
  obtain ⟨R,x,f,_,hf⟩ := contractionGraph D.g D.contraction v
  obtain ⟨W,y,g,_,hg⟩ := contractionGraph D.g D.contraction w
  choose U a h _ hh using fun l => contractionGraph D.g D.contraction (J.part (j l)).a
  let C : Closeds D.W.S := ⟨support B,Session3.supportClosed B⟩
  have hc : C ≠ ⊤ := by
    intro htop
    exact Session3.genericOutside B (show genericPoint D.W.S ∈ C by rw [htop]; trivial)
  let H := Σ W : Variety k, Modification W D.W
  let F : Fin s → H := fun l => ⟨U l,a l⟩
  let L : H := ⟨T,e⟩
  let M : H := ⟨R,x⟩
  let N : H := ⟨W,y⟩
  let data : Markings D.W := ⟨{C},fun _ h => (Finset.mem_singleton.mp h).symm ▸ hc,
    ∅,by simp,insert L (insert M (insert N (Finset.univ.image F))),∅,by simp⟩
  have hC : data.closedUnion = C := by simp [data,Markings.closedUnion]
  have hok : data.GoodOn ⊥ :=
    ⟨by simp,by simp [data],fun I _ => Resolution.iso_of_local I.2.f ⊥ (by simp),by simp [data]⟩
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨Y,b,_,hy,hm,_,_,⟨A,hA,hbad,hstrict⟩,_⟩ :=
    simultaneousResolution hfrob (normalOfRegular D.regW) data ⊥ hok
  obtain ⟨u,hu⟩ := hm L (Finset.mem_insert_self _ _)
  obtain ⟨d,hd⟩ := Comparison.Refinement.factor b e u hu
  obtain ⟨r₁,hr₁,hs₁⟩ := liftMarked b v x f hf
    (hm M (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  obtain ⟨r₂,hr₂,hs₂⟩ := liftMarked b w y g hg
    (hm N (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hmem (l : Fin s) : F l ∈ data.models :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem F (Finset.mem_univ l))))
  choose r hr hs using fun l => liftMarked b (J.part (j l)).a (a l) (h l) (hh l)
    (hm (F l) (hmem l))
  rw [hC] at hA
  refine ⟨Y,b,chainMod d z,r,r₁,r₂,A,hy,fun t => (hstrict t).1,?_,hr,hs,hr₁,hs₁,hr₂,hs₂,
    fun E hE => hA hE,hbad,hstrict⟩
  change b.f ≫ D.a.f = (d.f ≫ z.f) ≫ _
  rw [Category.assoc,← he,← Category.assoc,hd]
  exact congrArg (· ≫ D.a.f) hu.symm

end BCHM.NV.FreeLimit.Series
end
