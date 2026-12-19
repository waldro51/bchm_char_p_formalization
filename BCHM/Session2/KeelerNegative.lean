module

public import BCHM.Session2.KeelerPairing
public import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
import StacksFrontier.AlgebraicGeometry.AmpleCharacterization.IdealSheafFiniteType
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFunctor.InternalHom
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic

/-! A local map with a nonzero value at a point is a sum, near that
point, of evaluations through finitely many negative twists. One of
these evaluations still has a nonzero value there. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.Frobenius Stacks.Algebraization
open Stacks.ModuleStalkSpecialization
open Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage
open scoped Classical TensorProduct
universe u
namespace BCHM.Comparison.Keeler

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {P Q : X.Modules}

theorem localLift {B H : X.Modules} (g : B ⟶ H) [Epi g] (x : X)
    (U : X.Opens) (hxU : x ∈ U) (s : Γ(H,U)) :
    ∃ (W : X.Opens) (_ : x ∈ W) (i : W ⟶ U) (b : Γ(B,W)),
      H.presheaf.map i.op s = g.val.app (op W) b := by
  obtain ⟨w,hw⟩ := epi_stalk_surjective g x (H.presheaf.germ U x hxU s)
  obtain ⟨V,hxV,t,rfl⟩ := B.presheaf.exists_germ_eq w
  have he : H.presheaf.germ U x hxU s = H.presheaf.germ V x hxV (g.val.app (op V) t) :=
    hw.symm.trans (AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf x g V hxV t)
  obtain ⟨W,hw,i,j,h⟩ := H.presheaf.germ_eq x hxU hxV s (g.val.app (op V) t) he
  exact ⟨W,hw,i,B.presheaf.map j.op t,h.trans
    (PresheafOfModules.naturality_apply g.val j.op t).symm⟩

theorem chooseSummand {r : ℕ} {T : Fin r → X.Modules}
    {B : Bicone T} (hB : B.IsBilimit)
    (g : B.pt ⟶ (sheafHomFunctor X P).obj Q) [Epi g]
    (x : X) (U : X.Opens) (hxU : x ∈ U)
    (f : Γ((sheafHomFunctor X P).obj Q,U)) (p : Γ(P,U))
    (hf : Q.presheaf.germ U x hxU (internalHomEvaluation P Q U f p) ≠ 0) :
    ∃ (j : Fin r) (W : X.Opens) (h : x ∈ W) (t : Γ(T j,W)) (u : Γ(P,W)),
      Q.presheaf.germ W x h (internalHomEvaluation P Q W
        ((B.ι j ≫ g).val.app (op W) t) u) ≠ 0 := by
  let H := (sheafHomFunctor X P).obj Q
  obtain ⟨W,hw,i,b,hb⟩ := localLift g x U hxU f
  let p' : Γ(P,W) := P.presheaf.map i.op p
  have hne : Q.presheaf.germ W x hw
      (internalHomEvaluation P Q W (g.val.app (op W) b) p') ≠ 0 := by
    rw [← hb]
    have he : internalHomEvaluation P Q W (H.presheaf.map i.op f) p' =
        Q.presheaf.map i.op (internalHomEvaluation P Q U f p) :=
      Stacks.SheafOfModules.evalSection_naturality X.presheaf P.val Q.val i.op f p
    rw [he,Q.presheaf.germ_res_apply]
    exact hf
  let ev : Γ(B.pt,W) →+ Q.presheaf.stalk x :=
    AddMonoidHom.mk' (fun t => Q.presheaf.germ W x hw
      (internalHomEvaluation P Q W (g.val.app (op W) t) p'))
      (fun a b => by
        have hg : g.val.app (op W) (a+b) = g.val.app (op W) a + g.val.app (op W) b :=
          map_add (g.val.app (op W)).hom _ _
        rw [hg,map_add]
        exact map_add (Q.presheaf.germ W x hw).hom _ _)
  have hn : ev b ≠ 0 := hne
  rw [Stacks.ModuleBicone.eq_sum_app hB W b,map_sum] at hn
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨j,W,hw,(B.π j).val.app (op W) b,p',hj⟩

theorem negativeMap [IsNoetherian X] (L : X.Modules) [IsInvertibleModule X L]
    (ha : Stacks.Ample.IsAmple X L) (P Q : X.Modules) [P.IsCoherent] [Q.IsCoherent]
    (x : X) (hx : x ∈ SheafOfModules.supp P)
    (hs : letI := stalkModule Q x
          IsSimpleModule (X.presheaf.stalk x) (Q.presheaf.stalk x)) :
    ∃ (d : ℤ) (_ : 0 ≤ d) (g : tensorModules X P (tensorPowModule X L (-d)) ⟶ Q),
      x ∉ SheafOfModules.supp (cokernel g) := by
  let H := (sheafHomFunctor X P).obj Q
  have : H.IsCoherent :=
    (internalHomCoherent X ⟨P,inferInstance⟩ ⟨Q,inferInstance⟩).property
  have hH' := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent H
  have : P.IsQuasicoherent := isQuasicoherent_of_isCoherent P
  have : P.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have : Q.IsQuasicoherent := isQuasicoherent_of_isCoherent Q
  obtain ⟨U,hU,f,p,hf⟩ := localWitness P Q x hx hs
  obtain ⟨S,r,d,B,hB,e,hS,hH,_,hd⟩ :=
    Stacks.AmpleLocalGeneration.isQuotientOfNegativeTwists_of_isAmple L ha 0 H
      hH'.1 hH'.2
  let g := e.inv ≫ S.g ≫ (eqToIso hH).hom
  have := hS.epi_g
  have : Epi g := by unfold g; infer_instance
  obtain ⟨j,W,h,t,u,hv⟩ := chooseSummand hB g x U hU f p hf
  exact ⟨d j,hd j,evaluate P Q (B.ι j ≫ g),
    evaluate_surjective P Q (B.ι j ≫ g) x hs W h u t hv⟩

end BCHM.Comparison.Keeler
end
