module

public import BCHM.Session2.WallSideWitness
import BCHM.Session2.InitialForm
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Sections
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! At a point of codimension at most one on the cut, each of the
given side sections is represented by a quotient of two old sections.
The denominator generates along the cut and is a unit at the crossing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : Prime X} {G : Cut C} {S : Side C J}

def Represents (S : Side C J) (a : S.T.F) (f : X.F) : Prop :=
  Reg C.x f ∧ ∃ c, RestrictsFunction S.ν.ι f c ∧ S.field c = a

theorem Represents.reduce {a : S.T.F} {f : X.F} {b : G.G.F}
    (h : Represents S a f) (A : Cuts.Witness S G G.H) (hb : RestrictsFunction A.ν.ι a b) :
    G.reduces f b := by
  obtain ⟨⟨r,hr⟩,s,hs,rfl⟩ := h
  obtain ⟨t,ht,h'⟩ := A.compatible f _ ⟨r,hr,rfl⟩
  rw [← restrictUnique hs ht] at h'
  exact ⟨r,hr,restrictUnique h' hb⟩

theorem Represents.div {a b : S.T.F} {f g : X.F} (h : Represents S a f)
    (h' : Represents S b g) {s : G.G.F} (hr : G.reduces g s) (hs : s ≠ 0)
    (hb : b ≠ 0) (d : ℕ) : Represents S (a / b^d) (f/g^d) := by
  obtain ⟨hf,t,ht,rfl⟩ := h
  obtain ⟨_,u,hu,rfl⟩ := h'
  obtain ⟨x,hx,hz⟩ := hr
  have hx' : IsUnit x := by
    by_contra hc
    apply hs
    rw [← hz,← RingHom.mem_ker,G.ker,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact hc
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hx'
  have hgi : Reg C.x g⁻¹ := by
    have he := congrArg (algebraMap _ X.S.functionField) hv
    rw [map_mul,hx,map_one] at he
    exact ⟨v,(inv_eq_of_mul_eq_one_right he).symm⟩
  refine ⟨?_,t/u^d,?_,by rw [map_div₀,map_pow]⟩
  · rw [div_eq_mul_inv,← inv_pow]
    exact (InitialForm.germs C.x).mul_mem hf (pow_mem (show g⁻¹ ∈ InitialForm.germs C.x from hgi) d)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact restrictMul ht (Session1.restrict_inv (restrictPow hu d)
    (pow_ne_zero _ ((map_ne_zero _).mp hb)))

theorem representsImage {m : ℕ} {a : S.T.F} (h : a ∈ S.image m 0) :
    ∃ f, f ∈ Sections (m • C.P) ∧ Represents S a f := by
  obtain ⟨b,⟨f,hf,hb⟩,rfl⟩ := h
  exact ⟨f,by simpa [Weight] using hf,InitialForm.wtReg hf,b,hb,rfl⟩

theorem representatives (A : Cuts.Witness S G G.H) {m : ℕ} (h : SourceWeight G S m)
    (hoff : ∀ y : G.G.S, Order.coheight y ≤ 1 → A.ν.ι y ∉ S.I.support) :
    ∃ (r : ℕ) (a : Fin r → S.T.F) (s : Fin r → G.G.F),
      (∀ i, RestrictsFunction A.ν.ι (a i) (s i)) ∧
      (∀ y : G.G.S, ∃ i, GeneratesAt G.H m (s i) y) ∧
      ∀ y : G.G.S, Order.coheight y ≤ 1 → ∀ d : ℕ, 0 < d → ∀ i,
        ∃ (e h : ℕ) (g b : X.F) (t : G.G.F), d ∣ e ∧ g ∈ Sections ((m+h*e) • C.P) ∧
          b ∈ Sections (e • C.P) ∧ G.reduces b t ∧ GeneratesAt G.H e t y ∧
          Represents S (a i) (g/b^h) := by
  obtain ⟨_,_,r,a,ha,hg,hl⟩ := h
  have he (i : Fin r) : ∃ s, RestrictsFunction A.ν.ι (a i) s := by
    have hi := ha i A.E.val
    have hr : Reg A.E.val (a i) := by
      have := primeDVR S.normal A.E
      apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
      rcases hi with h|h
      · simp [h]
      have ho := h A.E (specializes_refl _)
      rw [Finsupp.smul_apply,A.avoids,smul_zero,add_zero] at ho
      change 0 ≤ ord A.E (a i)
      exact_mod_cast ho
    exact restrictOfReg A.ν hr
  choose s hs using he
  refine ⟨r,a,s,hs,fun y => ?_,fun y hy d hd i => ?_⟩
  · obtain ⟨i,hi⟩ := hg (A.ν.ι y)
    obtain ⟨t,ht,ht'⟩ := A.leading (ha i) hi
    rw [← restrictUnique (hs i) ht] at ht'
    exact ⟨i,ht'⟩
  obtain ⟨e,l,b,g,_,hd',hb,hb',hg',he'⟩ := hl _ (hoff y hy) d hd i
  obtain ⟨N,hN⟩ := A.valid.2.2.2.2.2.2.2
  have hb'' : b ∈ Sections (e • S.H) := by simpa [Side.weight] using (hN _ _).1 hb
  obtain ⟨t,ht,ht'⟩ := A.leading hb'' hb'
  obtain ⟨f,hf,hg⟩ := representsImage hg'
  obtain ⟨u,hu,hb⟩ := representsImage hb
  have hr := hb.reduce A ht
  refine ⟨e,l,f,u,t,hd',hf,hu,hr,ht',?_⟩
  rw [he']
  exact hg.div hb hr ht'.1 hb'.1 l

end BCHM.Comparison.WallChart
end
