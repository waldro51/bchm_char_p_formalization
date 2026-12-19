module

public import BCHM.Session5.MovCoverOrder
public import BCHM.Session5.MovShare
import BCHM.Session5.DesProper
import BCHM.Session5.MovJet
import BCHM.Session5.MovSingle
import BCHM.Session5.UniformOrder

/-! A point-order constant taken on one fixed late model. It will be
used for all the others via equality of the pulled-back primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {t s m η : ℝ} {T : PositivePart P t} {S : PositivePart P s}
    {G G' : Polarized ζ} {z : Z.S} {y : S.C.S}
    {J : Marked S m η y} {A : Extraction J.v} {R : Tilt J A}
namespace Diagram
variable {D : Chart T G z} {N : Chart S G' z} {v : Place T.φ.Y}
    {M : Late R} (B : Diagram D N v M)

theorem orderBound (hz : IsClosed ({z} : Set Z.S)) :
    ∃ e : ℕ, 0 < e ∧ ∀ (W : Variety k) (a : Modification W B.r.W), IsNormal W.S →
    ∀ F, PullsTo (chainMod a B.target) M.F.divisor F →
    ∀ (C : Curve W) (Q : Curve Z) (g : C.T.S ⟶ Q.T.S),
      Function.Surjective g → g ≫ Q.f = C.f ≫ a.f ≫ B.base →
      ∀ (d : ℕ) (i : Q.T.F →+* C.T.F),
        C.T.S.fromSpecStalk (genericPoint C.T.S) ≫ g =
          Spec.map (CommRingCat.ofHom i) ≫ Q.T.S.fromSpecStalk (genericPoint Q.T.S) →
        (letI := i.toAlgebra; Module.finrank Q.T.F C.T.F = d) →
        Meets Q z → ∀ n, pointOrder Q z n → (d:ℝ)*n ≤ e * degree C F := by
  have hy : IsClosed ({y} : Set S.C.S) := B.ys.symm ▸ N.closed
  obtain ⟨e,he,hbound⟩ := boundPointOrder M.φ.ρ M.φ.normal y hy M.F.divisor
    (primeQC M.qfact _) (primeNonneg _) (M.fibreEqual hy)
  refine ⟨e,he,fun W a hw F hF C Q g hs hg d i hi hd hm n hn => ?_⟩
  let p := chainMod a B.target
  let f := C.f ≫ a.f ≫ B.base
  let u := C.f ≫ p.f ≫ M.φ.ρ
  let l := C.f ≫ a.f ≫ B.l'
  have hl : l ≫ G'.a.f = f := by
    unfold l; rw [Category.assoc,Category.assoc,B.second]
  have hl' : l ≫ N.q = u := by
    change (C.f ≫ a.f ≫ B.l') ≫ N.q = C.f ≫ (a.f ≫ B.target.f) ≫ M.φ.ρ
    rw [Category.assoc,Category.assoc,B.endLift,Category.assoc]
  obtain ⟨r,hr⟩ := hm
  obtain ⟨x,hx⟩ := hs r
  have hfx : f x = z := by
    unfold f
    rw [← hg,Scheme.Hom.comp_apply,hx,hr]
  have hf : ∃ x y, f x ≠ f y := by
    obtain ⟨x,y,hxy⟩ := Q.nonconstant
    obtain ⟨s,hsx⟩ := hs x
    obtain ⟨t,ht⟩ := hs y
    exact ⟨s,t,by unfold f; rw [← hg,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hsx,ht];exact hxy⟩
  have hu : ∃ x y, u x ≠ u y := by
    by_contra! h
    have hux : u x = y := (B.link _).mp hfx
    have hct (w : C.T.S) : f w = z := (B.link _).mpr ((h w x).trans hux)
    obtain ⟨s,t,hst⟩ := hf
    exact hst ((hct s).trans (hct t).symm)
  let E : Curve Z := { C with
    f := f
    nonconstant := hf
    overK := by unfold f; rw [Category.assoc,Category.assoc,B.baseProjective.2,a.projective.2,C.overK] }
  let H : Curve S.C := { C with
    f := u
    nonconstant := hu
    overK := by unfold u; rw [Category.assoc,Category.assoc,M.φ.projective.2,p.projective.2,C.overK] }
  obtain ⟨m,hm⟩ := orderExists E hz
  obtain ⟨j,hj⟩ := orderExists H hy
  have := N.iso
  have hst := (stalkAndFibre G'.a.f N.O N.w N.mem).1
  have hle := liftOrder E G'.a.f (w := N.w) hst N.ua l hl N.q H rfl (heq_of_eq hl')
    (m := m) (n := j) (by rw [N.src];exact hm)
    (by rw [show N.q N.w = y from B.ys.symm];exact hj)
  apply (scaledOrder Q E g hg hs d i hi hd hn hm).trans
  apply (Nat.cast_le.mpr hle).trans
  exact hbound W p.f hw p.projective (Resolution.surjective p) F
    (pullProper _ M.φ.normal hw (realCartierOfFactorial M.qfact _) hF)
    C H (Iso.refl _) (Category.id_comp _).symm j hj

end Diagram
end BCHM.NV.MovingPlace
end
