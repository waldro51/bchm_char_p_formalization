module

public import BCHM.Session2.FoundationsSheaf
public import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackGenerator

/-! The frame calculation from Session 5's LineFrame, LineRestriction and
LinePull, isolated from DivisorIso. It only uses the rational section
sheaf and the comparison of frames. -/
universe u

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
namespace BCHM.Session1.KleimanFrames
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X}
  {U V : X.S.Opens} {hx : IsNormal X.S}

def Spans (s : space hx D U) : Prop :=
  ∀ (V : X.S.Opens) (h : V ≤ U), Function.Surjective fun c : Γ(X.S,V) => c • restrict hx D h s

theorem divide (s : space hx D U) (hs : Spans s) (h : V ≤ U) (a : space hx D V)
    (hV : Nonempty V) (hU : Nonempty U) :
    ∃ c : Γ(X.S,V), X.S.germToFunctionField V c * s.val ⟨hU⟩ = a.val ⟨hV⟩ := by
  obtain ⟨c,hc⟩ := hs V h a
  exact ⟨c,congrArg (fun z : space hx D V => z.val ⟨hV⟩) hc⟩

theorem equation (hd : Cartier D) (hU : Nonempty U) (s : space hx D U) (hs : Spans s) :
    EquationOn D U (s.val ⟨hU⟩)⁻¹ := by
  let z := s.val ⟨hU⟩
  have aux (x : X.S) (hxU : x ∈ U) :
      ∃ (V : X.S.Opens) (_ : Nonempty V) (t : X.F) (c : Γ(X.S,V)),
        x ∈ V ∧ EquationOn D V t ∧ X.S.germToFunctionField V c * z = t⁻¹ := by
    obtain ⟨A,t,ha,ht,he⟩ := hd x
    let V := U ⊓ A
    have hV : x ∈ V := ⟨hxU,ha⟩
    have hv : Nonempty V := ⟨⟨_,hV⟩⟩
    have h : EquationOn D V t := ⟨ht,fun P hp => he P hp.2⟩
    obtain ⟨c,hc⟩ := divide s hs (show V ≤ U from inf_le_left)
      (frame hx D h.1 h.2) hv hU
    exact ⟨V,hv,t,c,hV,h,hc⟩
  have hz : z ≠ 0 := by
    obtain ⟨⟨x,hx'⟩⟩ := hU
    obtain ⟨V,hv,t,c,hxV,ht,hc⟩ := aux x hx'
    exact fun he => inv_ne_zero ht.1 (hc.symm.trans (by rw [he,mul_zero]))
  refine ⟨inv_ne_zero hz,fun P hp => ?_⟩
  obtain ⟨V,hv,t,c,hP,ht,hc⟩ := aux P.val hp
  have hcn : X.S.germToFunctionField V c ≠ 0 :=
    fun he => inv_ne_zero ht.1 (hc.symm.trans (by rw [he,zero_mul]))
  have hl := (unroundedSectionTest D U 1 z hz).mp (s.property ⟨hU⟩) P hp
  have ho := congrArg (ord P) hc
  have hnon : (0 : ℤ) ≤ ord P (X.S.germToFunctionField V c) :=
    Scheme.ord_algebraMap_section_nonneg (U := V) ⟨P.val,hP⟩
      (fun he => hcn (by rw [he,map_zero]))
  rw [ht.2 P hP,Nat.cast_one,one_mul] at hl
  change D P = (ord P z⁻¹ : ℝ)
  rw [ht.2 P hP]
  unfold ord at *
  rw [Scheme.ord_mul hcn hz,Scheme.ord_inv] at ho
  rw [Scheme.ord_inv,Int.cast_neg]
  have hh : ((Scheme.ord (X.S.germToFunctionField V c) P.val : ℤ) : ℝ) +
      (Scheme.ord z P.val : ℝ) = -(Scheme.ord t P.val : ℝ) := by exact_mod_cast ho
  linarith [Int.cast_nonneg (R := ℝ) hnon]

end BCHM.Session1.KleimanFrames
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
namespace BCHM.Session1.KleimanFrames
open Foundations.Rational
variable {k : Type u} [Field k] {X Y : Variety k} {D : Divisor X} {E : Divisor Y}
  {hx : IsNormal X.S} {hy : IsNormal Y.S} {f : Y.S ⟶ X.S}

structure Transport (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (f : Y.S ⟶ X.S) (D : Divisor X) (E : Divisor Y) where
  app : ∀ U : X.S.Opens, space hx D U → space hy E (f ⁻¹ᵁ U)
  gen : ∀ {U : X.S.Opens} {t : X.F} (h : EquationOn D U t),
    Spans (app U (frame hx D h.1 h.2))
  res : ∀ {U V : X.S.Opens} (h : V ≤ U) (s : space hx D U),
    app V (restrict hx D h s) = restrict hy E (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from
      fun _ h' => h h') (app U s)
  smul : ∀ (U : X.S.Opens) (c : Γ(X.S,U)) (s : space hx D U),
    app U (c • s) = f.app U c • app U s

variable (F : Transport hx hy f D E)

private theorem transition {U V : X.S.Opens} {t a : X.F}
    (hE : Cartier E) (ht : EquationOn D U t) (ha : EquationOn D V a)
    (hu : Nonempty (f ⁻¹ᵁ U)) (hv : Nonempty (f ⁻¹ᵁ V)) :
    RestrictsFunction f (a/t) ((F.app U (frame hx D ht.1 ht.2)).val ⟨hu⟩ /
      (F.app V (frame hx D ha.1 ha.2)).val ⟨hv⟩) := by
  let W := U ⊓ V
  let η := genericPoint Y.S
  have hη : f η ∈ W := ⟨generic hu,generic hv⟩
  have hw : Nonempty W := ⟨⟨_,hη⟩⟩
  have hf : Nonempty (f ⁻¹ᵁ W) := ⟨⟨η,hη⟩⟩
  let u : space hx D U := frame hx D ht.1 ht.2
  let v : space hx D V := frame hx D ha.1 ha.2
  obtain ⟨c,hc⟩ := (Foundations.Rational.trivial hx D ha.1 ha.2 W inf_le_right).surjective
    (restrict hx D (show W ≤ U from inf_le_left) u)
  change c • restrict hx D (show W ≤ V from inf_le_right) v =
    restrict hx D (show W ≤ U from inf_le_left) u at hc
  have eq : X.S.germToFunctionField W c * a⁻¹ = t⁻¹ :=
    congrArg (fun z : space hx D W => z.val ⟨hw⟩) hc
  have he : X.S.germToFunctionField W c = a/t := by
    have e := (div_eq_iff ha.1).mp (show X.S.germToFunctionField W c / a = t⁻¹ from eq)
    rw [e,mul_comm,div_eq_mul_inv]
  have h := congrArg (F.app W) hc
  rw [F.smul,F.res,F.res] at h
  have h' : Y.S.germToFunctionField (f ⁻¹ᵁ W) (f.app W c) * (F.app V v).val ⟨hv⟩ =
      (F.app U u).val ⟨hu⟩ := congrArg (fun z : space hy E (f ⁻¹ᵁ W) => z.val ⟨hf⟩) h
  have hn : (F.app V v).val ⟨hv⟩ ≠ 0 := by
    intro hz
    have hne := (equation hE hv _ (F.gen ha)).1
    exact hne (by change ((F.app V v).val ⟨hv⟩)⁻¹ = 0;rw [hz,inv_zero])
  refine ⟨X.S.presheaf.germ W _ hη c, (X.S.algebraMap_germ_eq_germToFunctionField hη c).trans he,?_⟩
  exact (f.germ_stalkMap_apply W η hη c).trans ((eq_div_iff hn).mpr h')

theorem Transport.restricts (F : Transport hx hy f D E) (hd : Cartier D) (he : Cartier E) :
    RestrictsCartier f D E := by
  obtain ⟨U,t,hη,ht⟩ := hd (f (genericPoint Y.S))
  have hu : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_,hη⟩⟩
  let s := (F.app U (frame hx D ht.1 ht.2)).val ⟨hu⟩
  have hs : s⁻¹ ≠ 0 := (equation he hu _ (F.gen ht)).1
  refine ⟨hd,he,t,s⁻¹,⟨U,hη,ht⟩,hs,fun P => ?_⟩
  obtain ⟨V,a,hP,ha⟩ := hd (f P.val)
  have hv : Nonempty (f ⁻¹ᵁ V) := ⟨⟨P.val,hP⟩⟩
  let z := (F.app V (frame hx D ha.1 ha.2)).val ⟨hv⟩
  have hz : EquationOn E (f ⁻¹ᵁ V) z⁻¹ := equation he hv _ (F.gen ha)
  have hs' : s ≠ 0 := fun h => hs (by rw [h,inv_zero])
  refine ⟨a,s/z,⟨V,hP,ha⟩,transition F he ht ha hu hv,
    div_ne_zero hs' (fun h => hz.1 (by rw [h,inv_zero])),?_⟩
  rw [div_eq_mul_inv,inv_mul_cancel_left₀ hs']
  exact hz.2 P hP

end BCHM.Session1.KleimanFrames
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
namespace BCHM.Session1.KleimanFrames
open Foundations.Rational
open Stacks.SheafOfModules (GeneratorSections)
open Stacks.RingedSpace (pullbackUnit pullbackUnit_smul pullbackUnit_restrict pullbackFunctor)
variable {k : Type u} [Field k] {X Y : Variety k} {D : Divisor X} {E : Divisor Y}
  {hx : IsNormal X.S} {hy : IsNormal Y.S}

theorem natural {S : Scheme.{u}} {M N : S.Modules} (e : M ⟶ N)
    {U V : S.Opens} (h : V ≤ U) (s : Γ(M,U)) :
    e.val.app (op V) (M.val.map (homOfLE h).op s) =
      N.val.map (homOfLE h).op (e.val.app (op U) s) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.val.naturality (homOfLE h).op)) s

theorem spans_of_iso {M : Y.S.Modules}
    (e : M ≅ (show Y.S.Modules from sheaf hy E)) {U : Y.S.Opens}
    (s : GeneratorSections Y.S.toRingedSpace M U) :
    Spans (hx := hy) (D := E) (U := U) (e.hom.val.app (op U) s.val) := by
  intro V h t
  obtain ⟨c,hc⟩ := (s.property V h).surjective (e.inv.val.app (op V) t)
  refine ⟨c,?_⟩
  have he : e.hom.val.app (op V) (e.inv.val.app (op V) t) = t :=
    congrArg (fun m : (show Y.S.Modules from sheaf hy E) ⟶ sheaf hy E =>
      m.val.app (op V) t) e.inv_hom_id
  have h' : e.hom.val.app (op V) (c • M.val.map (homOfLE h).op s.val) = t :=
    (congrArg (e.hom.val.app (op V)) hc).trans he
  have hn := natural e.hom h s.val
  exact (congrArg (fun x : space hy E V => c • x) hn.symm).trans
    ((Scheme.Modules.Hom.app_smul e.hom c (M.val.map (homOfLE h).op s.val)).symm.trans h')

variable (f : Y.S ⟶ X.S)

abbrev inverseImage (f : Y.S ⟶ X.S) (M : X.S.Modules) : Y.S.Modules :=
  (pullbackFunctor f.toLRSHom.toShHom).obj M

def induced (hd : Cartier D) (e : inverseImage f (sheaf hx D) ≅ sheaf hy E) :
    Transport hx hy f D E where
  app U s := e.hom.val.app (op (f ⁻¹ᵁ U))
    (pullbackUnit f.toLRSHom.toShHom (sheaf hx D) (op U) s)
  gen {U t} h := by
    let z : GeneratorSections X.S.toRingedSpace (sheaf hx D) U :=
      ⟨frame hx D h.1 h.2,Foundations.Rational.trivial hx D h.1 h.2⟩
    exact spans_of_iso e (Stacks.SheafOfModules.pullbackGenerator f (sheaf hx D)
      (invertible hx D hd) U z)
  res {U V} h s := by
    have h' : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun _ h' => h h'
    exact (congrArg (e.hom.val.app (op (f ⁻¹ᵁ V)))
      (pullbackUnit_restrict f.toLRSHom.toShHom (sheaf hx D) (homOfLE h).op s).symm).trans
      (natural e.hom h' _)
  smul U c s := by
    exact (congrArg (e.hom.val.app (op (f ⁻¹ᵁ U)))
      (pullbackUnit_smul f.toLRSHom.toShHom (sheaf hx D) (op U) c s)).trans
      (Scheme.Modules.Hom.app_smul e.hom _ _)

end BCHM.Session1.KleimanFrames
end
