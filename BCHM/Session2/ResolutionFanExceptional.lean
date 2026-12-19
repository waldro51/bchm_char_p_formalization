module

public import BCHM.Session2.ResolutionFanSurface
import BCHM.Divisors
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula

/-! A prime over the crossing has a single vanishing coordinate.
That coordinate is a uniformizer and the other coordinate has
transcendental residue. Its two multiplicities form the primitive ray. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

variable {C : Crossing D} {s t : X.S.presheaf.stalk C.x} {E : Prime Y}

def Weight (D : TwoFloors X W) (a : Modification Y X) (E : Prime Y) (r : Ray) : Prop :=
  PullbackCoeff a D.S.divisor E (r.1:ℝ) ∧ PullbackCoeff a D.A.divisor E (r.2:ℝ)

theorem Weight.unique {r p : Ray} (hr : Weight D a E r) (hp : Weight D a E p) : r = p := by
  have hn := D.dlt.1.2.1.1
  exact Prod.ext (Nat.cast_injective (R := ℝ) (hr.1.unique hp.1 hn))
    (Nat.cast_injective (R := ℝ) (hr.2.unique hp.2 hn))

theorem local_order {x : X.S} (e : a.f E.val = x) {s : X.S.presheaf.stalk x}
    {P : Divisor X} (he : LocalEquation P x (algebraMap _ X.S.functionField s)) :
    PullbackCoeff a P E (ord E (algebraMap _ Y.S.functionField (centreMap a e s)) : ℝ) := by
  rw [centreMap.comm]
  obtain ⟨U,hU,hs⟩ := he
  exact hs.pullCoeff a E (by rwa [e])

theorem purePower (hy : IsNormal Y.S) (e : a.f E.val = C.x)
    {u v : Y.S.presheaf.stalk E.val} {n l : ℕ} {P : Divisor X}
    (he : LocalEquation P C.x (algebraMap _ X.S.functionField s))
    (hs : centreMap a e s = u^n*v^l)
    (hu : Irreducible u) (hv : IsUnit v) :
    PullbackCoeff a P E (n:ℝ) := by
  have := primeDVR hy E
  have h := local_order e he
  rw [hs,map_mul,map_pow,map_pow,ord,Scheme.ord_mul
    (pow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hu.ne_zero))
    (pow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hv.ne_zero)),
    Scheme.ord_pow,Scheme.ord_pow,Scheme.ord_algebraMap_irreducible hu,
    Scheme.ord_algebraMap_eq_zero_of_isUnit hv,mul_one,mul_zero,add_zero,Int.cast_natCast] at h
  exact h

theorem Pair.single (h : Pair C s t) (hy : IsNormal Y.S) (e : a.f E.val = C.x)
    {u v : Y.S.presheaf.stalk E.val} {r p : Ray} (hc : Coordinates (centreMap a e) u v)
    (hu : u ∈ maximalIdeal _) (hs : centreMap a e s = u^r.1*v^p.1)
    (ht : centreMap a e t = u^r.2*v^p.2) :
    generated (centreMap a e) u v ∧ Irreducible u ∧ Free (centreMap a e) v ∧ Weight D a E r := by
  have := primeDVR hy E
  have h' := h.axes
  have hm : Axes (centreMap a e) u v ∅ := by
    refine ⟨Set.empty_subset _,?_⟩
    refine h.span.ge.trans (Ideal.span_mono ?_)
    rintro z (rfl|rfl)
    · exact Or.inr ⟨h'.1,_,_,hs⟩
    · exact Or.inr ⟨h'.2.1,_,_,ht⟩
  have hf := hc.free hu (centreMap.degree e C.codim)
  have hd : ((Set.ncard (∅ : Set (X.S.presheaf.stalk C.x)) + 1 + 0 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (Y.S.presheaf.stalk E.val) := by
    rw [ringKrullDim_stalk_eq_coheight,E.property]
    simp
  have hg := (hc.regular hm Set.finite_empty hu 0 (Or.inr ⟨rfl,hf⟩) hd).2
  obtain ⟨Z,hZ,hz,hu',_,_,he⟩ := hm.parameters Set.finite_empty hu hg 0 (Or.inr ⟨rfl,hf⟩)
  have he' : Z = {u} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hu',fun _ ha => (Set.ncard_le_one_iff hZ).mp (by simpa using hz) ha hu'⟩
  rw [he'] at he
  have hi := (IsDiscreteValuationRing.irreducible_iff_uniformizer u).mpr he.symm
  exact ⟨hg,hi,hf,purePower hy e h.first hs hi hf.unit,purePower hy e h.second ht hi hf.unit⟩

theorem Pair.positive (h : Pair C s t) (hy : IsNormal Y.S) (e : a.f E.val = C.x)
    {r : Ray} (hr : Weight D a E r) : 0 < r.1 ∧ 0 < r.2 := by
  have := primeDVR hy E
  have hpos {x : X.S.presheaf.stalk C.x} (hn : x ∈ maximalIdeal _) (hx : x ≠ 0)
      {n : ℕ} {P : Divisor X} (he : LocalEquation P C.x (algebraMap _ X.S.functionField x))
      (hp : PullbackCoeff a P E (n:ℝ)) : 0 < n := by
    have h' := (local_order e he).unique hp D.dlt.1.2.1.1
    have hlo := (Scheme.mem_maximalIdeal_iff_one_le_ord
      ((map_ne_zero_iff _ (centreMap.inj e)).mpr hx)).mp
        (fun hu => hn ((isUnit_map_iff (centreMap a e) x).mp hu))
    have he' : (1:ℝ) ≤ n := by rw [← h']; exact_mod_cast hlo
    exact Nat.succ_le_iff.mp (by exact_mod_cast he')
  obtain ⟨hs,ht,hs',ht'⟩ := h.axes
  exact ⟨hpos hs hs' h.first hr.1,hpos ht ht' h.second hr.2⟩

theorem Model.weight (h : Model D F a N) {C : Crossing D} (e : a.f E.val = C.x) :
    ∃ i, Weight D a E (F.v i) ∧ i ≠ 0 ∧ i ≠ Fin.last m := by
  obtain ⟨s,t,hp⟩ := pair C
  have := h.normal.stalk_normal E.val
  let f := centreMap a e
  have hr : ∃ i, Weight D a E (F.v i) := by
    obtain ⟨i,u,v,hc,hs,ht⟩ := (h.over e _ _ hp.first hp.second).chart h.positive
      ((map_ne_zero_iff _ (centreMap.inj e)).mpr hp.axes.2.2.1)
      ((map_ne_zero_iff _ (centreMap.inj e)).mpr hp.axes.2.2.2)
    by_cases hu : IsUnit u
    · have hv : v ∈ maximalIdeal _ := fun hv =>
        hp.axes.1 ((isUnit_map_iff f s).mp (hs.symm ▸ ((hu.pow _).mul (hv.pow _))))
      exact ⟨i.succ,(hp.single h.normal e (r := F.v i.succ) (p := F.v i.castSucc) hc.swap hv
        (hs.trans (mul_comm _ _)) (ht.trans (mul_comm _ _))).2.2.2⟩
    exact ⟨i.castSucc,(hp.single h.normal e (r := F.v i.castSucc) (p := F.v i.succ)
      hc hu hs ht).2.2.2⟩
  obtain ⟨i,hi⟩ := hr
  obtain ⟨hl,hr⟩ := hp.positive h.normal e hi
  exact ⟨i,hi,fun h => by simp [h,F.first] at hr,fun h => by simp [h,F.last] at hl⟩

end BCHM.Comparison.FanBlowup
end
end

