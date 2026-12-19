module
public import BCHM.Session3.ValMarkedOpen
public import BCHM.Session3.GMainPrograms
import BCHM.Session3.GMainJoin
import BCHM.Session3.LocalFlips
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.GMainRestriction
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! A nef endpoint on any open containing the selected prime
would give finite generation on a basic open around that prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
open Session3 Session4 Discard
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}
    {Ω : Type u} [Field Ω] {χ : T.F → Ω}

theorem obstruction (D : MarkedOpen Z G χ)
    (s : Γ(G.Z.S,D.V)) (hs : D.z ∈ G.Z.S.basicOpen s)
    [IsOpenImmersion j] (hj : j ≫ G.Z.toSpec = W.toSpec)
    (him : Set.range j = (G.Z.S.basicOpen s : Set G.Z.S))
    (hw : IsNormal W.S) (ha : IsAffine W.S) (hx : IsNormal X.S) (hf : QFactorial X)
    (t : PointTrace a z K B C E L)
    (h : G.OldFloor j a B) (hsp : FloorSpan a B) :
    ¬Nef a.f (K+B) := by
  intro hn
  apply D.obstruct s hs
  have := Open.dominant j
  let u : G.Z.F ≃+* W.F := RingEquiv.ofBijective (dominantFunctionFieldMap j)
    (Open.open_bijective j)
  let e : T.F ≃+* X.F := (G.fieldMap.trans u).trans a.pull
  have he (c : k) : e (scalar T c) = scalar X c := by
    have h' : G.fieldMap (scalar T c) = scalar G.Z c := by
      change G.b.pull (Z.a.pull.symm (Z.ι (scalar T c))) = _
      have hs' : Z.a.pull.symm (Z.ι (scalar T c)) = scalar Z.W c :=
        Z.a.pull.symm_apply_eq.mpr ((Z.const c).trans (Z.a.pull_constants c).symm)
      exact (congrArg G.b.pull hs').trans (G.b.pull_constants c)
    change a.pull (dominantFunctionFieldMap j (G.fieldMap (scalar T c))) = _
    rw [h']
    exact (congrArg a.pull (Open.constants j hj c)).trans (a.pull_constants c)
  refine transport_finite e he (fun f => ?_) (t.nef_finite hsp hx hf hw ha hn)
  have ho (P : Prime X) (Q : Prime W) (hp : a.f P.val = Q.val) :
      ord P (e f) = ord (Open.prime j Q) (G.fieldMap f) := by
    change ord P (a.pull (dominantFunctionFieldMap j (G.fieldMap f))) = _
    rw [a.ord_pull hw hx P Q hp,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl
  constructor
  · intro g P hP
    have hi : Order.coheight (G.b.f (j (a.f P.val))) = 1 :=
      not_not.mp (mt (h P).mpr hP)
    let Q : Prime W := ⟨_,(coheight_eq_of_isOpenImmersion j).symm.trans
      (Resolution.coheight_one G.b Z.data.2.2.2.2.2.2.1.2.1 _ hi)⟩
    rw [ho P Q rfl]
    exact g (Open.prime j Q) (him.le (Set.mem_range_self _)) hi
  · intro g R hR h₁
    obtain ⟨w,hw'⟩ := him.ge hR
    let Q : Prime W := ⟨w,(coheight_eq_of_isOpenImmersion j).symm.trans (by rw [hw']; exact R.property)⟩
    obtain ⟨P,hP⟩ := (a.primeOver hw Q).exists
    have hr : R = Open.prime j Q := Subtype.ext hw'.symm
    rw [hr,← ho P Q hP]
    exact g P (fun hp => (h P).mp hp (by rw [hP];change Order.coheight (G.b.f (j w)) = 1; rwa [hw']))

theorem smaller (D : MarkedOpen Z G χ) [IsOpenImmersion j]
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z)
    (O : W.S.Opens) (ho : z ∈ O) :
    ∃ (V : Variety k) (i : V.S ⟶ W.S) (_ : IsOpenImmersion i)
      (w : V.S) (s : Γ(G.Z.S,D.V)), i w = z ∧ Set.range i ⊆ O ∧
      i ≫ W.toSpec = V.toSpec ∧ IsNormal V.S ∧ IsAffine V.S ∧
      D.z ∈ G.Z.S.basicOpen s ∧ Set.range (i ≫ j) = (G.Z.S.basicOpen s : Set G.Z.S) := by
  let A : G.Z.S.Opens := ⟨j '' (O : Set W.S),j.isOpenEmbedding.isOpenMap _ O.isOpen⟩
  have ha : D.z ∈ A := ⟨z,ho,hz⟩
  obtain ⟨s,hs,hzs⟩ := D.affine.exists_basicOpen_le (V := A) ⟨D.z,ha⟩ D.mem
  let P := G.Z.S.basicOpen s
  let V := Open.openPart G.Z P ⟨D.z,hzs⟩
  have hsub : Set.range P.ι ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,_,he⟩ := hs x.property
    exact ⟨y,he⟩
  let i := IsOpenImmersion.lift j P.ι hsub
  have hi : i ≫ j = P.ι := IsOpenImmersion.lift_fac j P.ι hsub
  have : IsOpenImmersion (i ≫ j) := by rw [hi];infer_instance
  have : IsOpenImmersion i := IsOpenImmersion.of_comp i j
  let w : V.S := ⟨D.z,hzs⟩
  refine ⟨V,i,this,w,s,?_,?_,?_,Open.normalOpenPart G.Z G.normal P,
    D.affine.basicOpen s,hzs,?_⟩
  · apply j.isOpenEmbedding.injective
    change (i ≫ j) w = _
    rw [hi,hz]
    rfl
  · rintro _ ⟨x,rfl⟩
    have h : (i ≫ j) x ∈ A := by rw [hi];exact hs x.property
    obtain ⟨y,hy,he⟩ := h
    have hxy : y = i x := j.isOpenEmbedding.injective he
    rwa [← hxy]
  · rw [← hj,← Category.assoc,hi]
  · rw [hi];exact P.range_ι

theorem no_nef (D : MarkedOpen Z G χ) [IsOpenImmersion j]
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z)
    (hx : IsNormal X.S) (hf : QFactorial X)
    (t : PointTrace a z K B C E L)
    (h : G.OldFloor j a B) (hsp : FloorSpan a B) : ¬ Nef a.f (K+B) := by
  intro hn
  obtain ⟨V,u,hu,w,s,hw,_,hk,hv,hva,hs,him⟩ := D.smaller hj hz ⊤ trivial
  obtain ⟨Y,b,i,hi,hik,hy,he,_⟩ := Glue.base_open a hx u hk
  have hf' := Open.factorial i hf
  have hbase : (u ≫ j) ≫ G.Z.toSpec = V.toSpec := by rw [Category.assoc,hj,hk]
  apply D.obstruction s hs hbase him hv hva hy hf' (t.restrict b i u he hw)
    (h.restrict b i u he) (hsp.restrict b i u hik he hx hy hf')
  rw [show Open.divisor i K + Open.divisor i B = Open.divisor i (K+B) by ext;rfl]
  exact nef_open hx hy a.projective b.projective hf' i hik u he hn

end BCHM.Graphs.Generic.MarkedOpen
end
