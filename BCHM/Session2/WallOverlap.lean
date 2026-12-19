module
public import BCHM.Session2.WallReached
import BCHM.Session2.AdjunctionBranches
import BCHM.Session2.AdjunctionPerturb
import BCHM.Adjunction
import BCHM.Session4.DirCuts
import Mathlib.Tactic.NormNum

/-! All generic intersections of consecutive floors dominate the
old crossing. Track places of discrepancy zero, and use adjunction
at a double point to see that its image has codimension at most two. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {m : ℕ}
  {D : TwoFloors X W} {C : Crossing D} {F : Fan m}

theorem overlapCodim (T : FanModel F W) {K : Divisor T.Y} (hn : IsNormal T.Y.S)
    (hk : IsCanonical K) (i : Fin m) {y : T.Y.S}
    (hi : (T.E i.castSucc).val ⤳ y) (hj : (T.E i.succ).val ⤳ y)
    (hmax : ∀ z : T.Y.S, z ⤳ y → (T.E i.castSucc).val ⤳ z → (T.E i.succ).val ⤳ z → z = y) :
    Order.coheight y = 2 := by
  let P := T.E i.castSucc
  let R := T.E i.succ
  have hne : P ≠ R := T.distinct.ne (show i.castSucc ≠ i.succ from (show i.castSucc < i.succ from Nat.lt_succ_self _).ne)
  obtain ⟨N,hN⟩ := reducedPrime P
  obtain ⟨x,hx⟩ := hN.ge (show y ∈ P.locus from hi.mem_closure)
  obtain ⟨Q,hQ,hq⟩ := Adjunction.branchThrough hn N.normal P R hne (T.fac _ (primeIntegral R))
    N.ν hN.ge x (hx.symm ▸ hi.mem_closure) (hx.symm ▸ hj.mem_closure)
  have hz : N.ν Q.val = y := hmax _
    (hx ▸ (specializes_iff_mem_closure.mpr hq).map N.ν.continuous)
    (specializes_iff_mem_closure.mpr (hN.le (Set.mem_range_self Q.val)))
    (specializes_iff_mem_closure.mpr hQ)
  obtain ⟨K',L,_,⟨d,e,u,v,t,s,_,_,_,_,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩,_⟩ := simpleFrame K hn hk N
  let A : Frame T.Y (d+1) := ⟨hX,(u/e) • Adjunction.wedge T.Y (Fin.cons e t),hw,K',hK⟩
  let B : Frame N.T d := ⟨hY,v • Adjunction.wedge N.T s,hs,L,hL⟩
  rw [← hz]
  exact (Adjunction.codimensionOfPrime N.comparison A B Q).1

namespace WallStart

theorem innerCenter {l : Fin (m+1)} {T : FanModel F W} (ht : Reached C l T)
    (j : Fin (m+1)) (hj : j ≠ 0) (hj' : j ≠ Fin.last m) :
    T.f.f (T.E j).val = D.f.f C.x := by
  obtain ⟨R,h0,rfl,hn,ha⟩ := ht
  induction l using Fin.induction with
  | zero =>
    obtain ⟨a,_,_,he,_,_,hc,_⟩ := h0
    rw [← he,Scheme.Hom.comp_apply,hc j hj hj']
  | succ i ih =>
    have hlt : i.castSucc < i.succ := Nat.lt_succ_self _
    obtain ⟨V,g,h,v,M,eg,eh,_,_,_,_,_,_,_,_,_,same,_⟩ := ha i hlt
    have hi := ih (fun t h => hn t (h.trans hlt.le)) (fun t h => ha t (h.trans hlt))
    rw [← eg,Scheme.Hom.comp_apply,same] at hi
    rw [← eh,Scheme.Hom.comp_apply]
    exact hi

theorem oldCodim (hc : Retained C) {x : X.S}
    (h : Stratum (D.S.divisor+D.A.divisor+D.B) (closure {x})) :
    Order.coheight (D.f.f x) ≤ 2 := by
  obtain ⟨J,⟨P,hP⟩,hh,hmax⟩ := Directed.stratum_point.mp h
  have hf (R : Prime X) (hr : R ∈ J) : R = D.S ∨ R = D.A := by
    by_contra! hn
    have he := (hh R hr).1
    exact (D.floor.2.2.2 R).ne (by simpa [Prime.divisor,Ne.symm hn.1,Ne.symm hn.2] using he)
  by_cases ha : D.S ∈ J ∧ D.A ∈ J
  · have hpt : x ∈ D.S.locus ∩ D.A.locus := ⟨(hh _ ha.1).2,(hh _ ha.2).2⟩
    have hx : C.x ⤳ x := specializes_iff_mem_closure.mpr (C.cut ▸ hpt)
    have hy : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
    have he : C.x = x := hmax _ hx (fun R hr => by
      rcases hf R hr with rfl|rfl
      · exact hy.1
      · exact hy.2)
    rw [← he]
    exact le_of_eq hc
  have hsing (R : Prime X) (hr : R ∈ J) : R = P := by
    rcases hf R hr with h|h <;> rcases hf P hP with h'|h'
    · exact h.trans h'.symm
    · exact (ha ⟨h ▸ hr,h' ▸ hP⟩).elim
    · exact (ha ⟨h' ▸ hP,h ▸ hr⟩).elim
    · exact h.trans h'.symm
  have he := hmax P.val (specializes_iff_mem_closure.mpr (hh _ hP).2) (fun R hr => by
    rw [hsing R hr]
    exact subset_closure rfl)
  rw [← he,D.small]
  norm_num

end WallStart

theorem centerOfOverlapFrame {p : ℕ} [CharP k p] (hp : p.Prime)
    (hc : Retained C) (T : FanModel F W) (st : WallStart.Frame D T)
    (ho : WallStart.Origin D T st.K st.B)
    (i : Fin m) {y : T.Y.S} (hy : Order.coheight y = 2)
    (hi : (T.E i.castSucc).val ⤳ y) (hj : (T.E i.succ).val ⤳ y)
    (hsp : D.f.f C.x ⤳ T.f.f y) : T.f.f y = D.f.f C.x := by
  by_contra hne
  have hlt := Order.coheight_add_one_le (lt_of_le_not_ge
    (Scheme.le_iff_specializes.mpr hsp) (fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hsp).eq))
  rw [show Order.coheight (D.f.f C.x) = 2 from hc] at hlt
  let V : T.Y.S.Opens := ⟨(closure {y})ᶜ,isClosed_closure.isOpen_compl⟩
  let B := (∑ j, (T.E j).divisor) + st.B
  have hz : Adjunction.ContainsZeroCentres st.K B V := by
    intro Y hn a E he hmem
    obtain ⟨v,hv,hv'⟩ := ho Y hn a E he
    have h := WallStart.oldCodim hc (Directed.zero_stratum hp D.dlt v hv)
    rw [hv'] at h
    have hle : T.f.f (a.f E.val) ≤ T.f.f y :=
      Scheme.le_iff_specializes.mpr ((specializes_iff_mem_closure.mpr hmem).map T.f.f.continuous)
    have hb : (2 : WithTop ℕ) + 1 ≤ 2 := hlt.trans ((Order.coheight_anti hle).trans h)
    norm_num at hb
  have hu (j : Fin (m+1)) : B (T.E j) = 1 := by
    simp [B,Finsupp.finsetSum_apply,st.small.2.1,Prime.divisor,Finsupp.single_apply,
      T.distinct.eq_iff]
  have h := doubleInOpenPositive hp st.dlt.1 hz y hy _ _ (hu i.castSucc) (hu i.succ)
    hi.mem_closure hj.mem_closure (T.distinct.ne (show i.castSucc ≠ i.succ from (show i.castSucc < i.succ from Nat.lt_succ_self _).ne))
  exact h (subset_closure rfl)

theorem centerOfOverlap {p : ℕ} [CharP k p] (hp : p.Prime) (hr : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) (hc : Retained C) (T : FanModel F W)
    (ht : Reached C (Fin.last m) T) (i : Fin m) {y : T.Y.S}
    (hy : Order.coheight y = 2) (hi : (T.E i.castSucc).val ⤳ y)
    (hj : (T.E i.succ).val ⤳ y) : T.f.f y = D.f.f C.x := by
  obtain ⟨st,ho⟩ := stateWithOrigin hr pos hc ht
  have hsp : D.f.f C.x ⤳ T.f.f y := by
    have hm := F.size
    have h₁ : i.castSucc.val = i.val := rfl
    have h₂ : i.succ.val = i.val + 1 := rfl
    have h₃ : (Fin.last m).val = m := rfl
    have h₄ : (0 : Fin (m+1)).val = 0 := rfl
    by_cases he : i.castSucc = 0
    · rw [← WallStart.innerCenter ht i.succ (by omega) (by omega)]
      exact hj.map T.f.f.continuous
    rw [← WallStart.innerCenter ht i.castSucc he (by omega)]
    exact hi.map T.f.f.continuous
  exact centerOfOverlapFrame hp hc T st.toFrame ho i hy hi hj hsp

end BCHM.Comparison
end
