module

public import BCHM.Session4.Factor
public import BCHM.Applications
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import BCHM.Session4.FibreDimensions
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {K B L : Divisor X}

/-- A finite map after the Stein factor preserves generation and the nef and big tests. -/
theorem globalSteinMargin (hπ : ProjectiveOver π) (h : Margin π K B L) :
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S), Contraction f ∧ Margin f K B L ∧
      (Big π L → Big f L) ∧ (0 < topologicalKrullDim (Set.range (⇑π)) →
        0 < topologicalKrullDim Y.S) ∧ (SemiampleQ f L → SemiampleQ π L) := by
  obtain ⟨Y,f,q,hf,hq,hfin,he⟩ := Applications.projectiveStein π hπ h.1.1.1
  have hv (C : Curve X) : C.Vertical π ↔ C.Vertical f := by
    rw [← he]
    refine ⟨fun h x y => ?_,fun h x y => congrArg q (h x y)⟩
    exact isPreconnected_univ.constant_of_mapsTo (q.isDiscrete_preimage_singleton (q (f (C.f x))))
      (f.continuous.comp C.f.continuous).continuousOn (fun z _ => h z x) trivial trivial
  have hx := h.1.1.1
  have hnef {D : Divisor X} (hd : Nef π D) : Nef f D := by
    refine (nefCurveCriterion _ hf.1 hx D hd.1).mpr fun C hc => ?_
    exact (nefCurveCriterion _ hπ hx D hd.1).mp hd C ((hv C).mpr hc)
  have hbig {D : Divisor X} (hd : Big π D) : Big f D := by
    obtain ⟨A,hA,hle⟩ := hd
    refine ⟨A,?_,hle⟩
    have hcone : Cone π = Cone f := by simp only [Cone,ConeOn,hv]
    rw [ampleConeCriterion f hf.1 hx A (ampleReal hA),← hcone]
    exact (ampleConeCriterion π hπ hx A (ampleReal hA)).mp hA
  obtain ⟨hk,hl,hn,a,ha,hm,hmb⟩ := h
  refine ⟨Y,f,hf,⟨hk,hl,hnef hn,a,ha,hnef hm,hbig hmb⟩,hbig,?_,?_⟩
  · intro hpos
    obtain ⟨d,hd⟩ := dimensionNatural Y
    by_cases h0 : d = 0
    · have := pointSubsingleton (U := Y) (by rw [PointBase,hd,h0,Nat.cast_zero])
      have : Subsingleton (Set.range (⇑π)) := by
        constructor
        rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
        apply Subtype.ext
        change π x = π y
        rw [← he,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,Subsingleton.elim (f x) (f y)]
      exact (hpos.not_ge (topologicalKrullDim_zero_of_discreteTopology _)).elim
    rw [hd]
    exact_mod_cast Nat.pos_of_ne_zero h0
  · rintro ⟨m,hm,hL,hgen⟩
    rw [← he]
    exact ⟨m,hm,hL,fun V => hgen ⟨q ⁻¹ᵁ V.1,V.2.preimage q⟩⟩

end BCHM.Session4
end
end
