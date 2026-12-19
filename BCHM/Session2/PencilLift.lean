module
public import BCHM.Session2.PencilComm
public import BCHM.Session2.PencilDomains
public import BCHM.Session2.PencilField
public import BCHM.Session2.PencilAffine
import BCHM.Session2.PencilClear
import BCHM.Session2.ResolutionPencilPolar

/-! The marked pencil model. Choose the field identification before
constructing the morphism and extend exactly its map on the base stalk. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open PencilExtension
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

theorem makeFrame (hb : B.Properties) (hg : G.Valid)
    (R : Bundle (Pencil.twist G J)) (ν : Normalization B.E Y)
    {z : G.G.F} (hz : G.reduces J.z z) (hpr : Principal (J.g • Pencil.twist G J) z) :
    ∃ T : Frame B G, ∃ s, RestrictsFunction T.ν.ι (B.r.pull J.μ) s ∧
      T.field s = T.coordinate := by
  obtain ⟨H,hH⟩ := restrictBundle R G.normal hg.2.1
  obtain ⟨L⟩ := rootExists G hb ν
  obtain ⟨e,ht,hc⟩ := L.field hb R
  let T : Frame B G := ⟨R,H,hH,z,hz,hpr,Y,ν,e,⟨L.t,L.root,ht⟩,
    fun _ b h => ⟨_,L.res h,hc b⟩⟩
  refine ⟨T,_,L.coordinate hz hpr.1,?_⟩
  change e ((L.ι z)⁻¹ * L.t ^ J.g) = (R.ι z)⁻¹ * R.ζ ^ J.g
  rw [map_mul,map_inv₀,map_pow,hc,ht]

theorem makeModel [IsAlgClosed k] (hc : Retained C) (hb : B.Properties)
    (hg : G.Valid) (hw : Bound G J) (T : Frame B G)
    {s : T.U.F} (hs : RestrictsFunction T.ν.ι (B.r.pull J.μ) s)
    (ht : T.field s = T.coordinate) : ∃ M : PencilModel B G, Compatible M := by
  have hn (P : Prime X) : B.r.f B.E.val ≠ P.val := by
    intro e
    have h := C.codim
    rw [← B.exceptional,e,P.property] at h
    norm_num at h
  have htor : T.point ∈ B.torus := by
    rw [T.point_eq]
    exact ⟨chartPrime hb true B.E (fun _ => hn _) (fun _ => hn _),
      chartPrime hb false B.E (fun _ => hn _) (fun _ => hn _)⟩
  have hp : ∀ σ, T.point ∈ region B σ := by
    intro σ
    cases σ with
    | true => exact htor.1
    | false => exact htor.2
  obtain ⟨π,he⟩ := T.morphism hb hw (regionAffine B) hp
    (fun x h => (T.domains x).1.mp h) (fun x h => (T.domains x).2.mp h)
  have hcoord : RestrictsFunction π (base B) T.coordinate := by
    rw [← ht]
    apply Frame.mark (f := base B) he htor.1
    rwa [pullBase]
  obtain ⟨h₀,hᵢ⟩ := T.regions hcoord
  have hcomm := Frame.overBase hc hg he
  have ha := PencilReturn.polar G hg B T.R π h₀ hᵢ T.pol
  let M : PencilModel B G := ⟨T.R,π,Frame.projective hcomm,hcomm,T.H,T.pol,ha,T.z,
    T.resz,T.relation,hcoord,T.U,T.ν,T.field,T.primitive,T.coefficients⟩
  refine ⟨M,(centre he).trans T.point_eq,?_⟩
  intro f b v hb' hv
  have hr : Reg T.point f := by
    rw [← centre he]
    obtain ⟨a,ha,_⟩ := hv
    exact ⟨a,ha⟩
  exact restrictUnique (Frame.mark he hr hb') hv

end BCHM.Comparison.PencilExpansion
end
