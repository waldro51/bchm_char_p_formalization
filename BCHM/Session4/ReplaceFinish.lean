module

public import BCHM.Session4.ReplaceWeight
public import BCHM.Session4.ReplaceSupport
public import BCHM.Session4.ReplaceRefine
public import BCHM.Session4.ReplaceCurves
public import BCHM.Session4.ReplaceBoundary
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session1 Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U O : Variety k}
    {π : X.S ⟶ U.S} {K Θ L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {T : LocalReplacement A}

private theorem normalChartFromTarget (i : O.S ⟶ X.S) [IsOpenImmersion i]
    (hx : IsNormal X.S) : IsNormal O.S := by
  apply (isNormal_iff_stalk_normal _).mpr
  intro y
  let e := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv
  have : IsDomain (O.S.presheaf.stalk y) := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩

set_option maxHeartbeats 2200000 in
theorem packaged (P : ReplacementGraph T) (h : CompatiblePlace A K Θ)
    {v : Place X} (honly : OnlyPlace K Θ v) (hv : v.center ∈ R.I.support)
    {m : ℕ} (hlin : QLin (K+Θ) ((m+1) • L))
    (hπ : ProjectiveOver π) (hq : QCartier L)
    (G : Gluing T) (hn : IsNormal G.Y) (hp : IsHProjective G.v)
    (hi : G.i ≫ X.toSpec = G.O.toSpec) : Nonempty (Replacement R) := by
  let Y := target G hn hp
  let j : G.O.S ⟶ Y.S := G.j
  let t : T.T.S ⟶ Y.S := G.t
  let q : Y.S ⟶ U.S := G.v
  have hq' : ProjectiveOver q := ⟨hp,rfl⟩
  have hy : IsNormal Y.S := hn
  have hx := honly.1.2.1.1
  have := G.openMaps.1
  have : IsOpenImmersion j := G.openMaps.2.1
  have : IsOpenImmersion t := G.openMaps.2.2
  have := A.openSource.1
  have hj : j ≫ Y.toSpec = G.O.toSpec := by
    change G.j ≫ G.v ≫ U.toSpec = _
    rw [← Category.assoc,← G.maps.1,Category.assoc,hπ.2,hi]
  have ht : t ≫ Y.toSpec = T.T.toSpec := by
    change G.t ≫ G.v ≫ U.toSpec = _
    rw [← Category.assoc,G.maps.2,Category.assoc,Category.assoc,R.projective.2,A.openBase.2.1,
      T.proper.1.2]
  have ho := normalChartFromTarget G.i hx
  let e := composeModification P.a A.extract
  obtain ⟨W,g,l,hw,hl,he⟩ := Session3.Open.extend A.i A.openSource.2 e P.normal
  obtain ⟨V,u,d,hu,h₁,h₂⟩ := P.overlap
  have hu' : u ≫ l ≫ g.f = d ≫ T.i ≫ A.i := by
    rw [he,← Category.assoc,← Category.assoc d]
    exact congrArg (fun f => f ≫ A.i) h₁
  obtain ⟨Z,a,b,c,hz,hcomm,ha,hout,hnew⟩ :=
    refined G hn hp hx hπ g l P.b.f u d hu' h₂
  obtain ⟨D,hd,M,H,hM,hH,hb⟩ := weight hx hq G hn hp a b hz hout
  obtain ⟨S,hs,hr,hsj,hf,hst⟩ := onTarget G hn hp a b hout
  have hD := realOfQ hd
  have hS := realOfQ hr
  have hL := realOfQ hq
  have ho' (z : Z.S) (x : G.O.S) (hz : (composeModification c g).f z = G.i x) :
      b.f z = j x := by
    apply (hout z x).mp
    change (a.f ≫ R.a.f) z = G.i x
    rwa [ha]
  have hV : v.center ∉ Set.range G.i := by rw [G.original]; exact fun h => h hv
  have hH' : PullsTo (composeModification c g) L H :=
    PullsTo.compose ha hx R.normal hM hH hL
  obtain ⟨K',B',hk,hb'⟩ := boundary P h honly hlin g l he hw hz hy ho c b G.i j t hi hj ht
    G.cover hV ho' hnew hsj hst hS hD hH' hb
  obtain ⟨hnef,hzero⟩ :=
    weightCurves hx hy hz a b hD hL ⟨M,H,hM,hH,hb⟩ hq' hf
  refine ⟨⟨Y,q,hq',Z,hz,a,b,hcomm,D,hd,hnef,⟨M,H,hM,hH,hb⟩,S,hs,hr,hf,
    ⟨G.O,G.i,j,G.openMaps.1,G.openMaps.2.1,hi,hj,G.original,hsj,fun z x => (hout z x).mp⟩,
    K',B',hk,m,hb',?_⟩⟩
  intro C hC
  exact degreeAdjoint hy hD hS hb' C hC
    (negativeFibre (T := T) hy j t hj ht (outsideIff G) ho G.cover hsj hst hS C (hzero C hC))

end BCHM.BPF.Patch
end
