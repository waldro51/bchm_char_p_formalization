module

public import BCHM.Session2.WallProjected
public import BCHM.Session2.WallAmple
public import BCHM.Session2.WallJetOrder
import BCHM.Session2.BundlePositive
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.WallPolar
import BCHM.Session2.WallDenominator
import BCHM.Session2.WallPolynomial
import BCHM.Session2.Lattice
import BCHM.Session2.Joint
import BCHM.Session2.Residues
import BCHM.Session2.Sections
import BCHM.Session2.LocalOrders
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! The base and the leading generators for an interior wall. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint.Coordinates
open Session3 Lattice
variable {k : Type u} [Field k] {X W Y Z S : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}
  {B : View R o Z}

variable (L : Coordinates G T ν) {π : L.chart.S ⟶ Z.S}

def H₀ := Open.divisor L.j L.H
def constant (s : G.G.F) := L.field (L.ι s)

theorem openCartier {m : ℕ} (hc : Cartier (m • G.H)) : Cartier (m • L.H₀) := by
  have he : m • L.H₀ = Open.divisor L.j (m • L.H) := by
    ext P
    rw [H₀,Finsupp.smul_apply,Open.coeff,Open.coeff,Finsupp.smul_apply]
  rw [he]
  exact Open.cartier _ (pullCartier L.U G.normal (restrictionNat L.pol m) hc)

theorem liftGenerator {m : ℕ} {s : G.G.F} {y : L.chart.S}
    (h : GeneratesAt G.H m s (L.U.π (L.j y))) : GeneratesAt L.H₀ m (L.constant s) y := by
  have hs : Local (m • G.H) (L.U.π (L.j y)) s := by
    obtain ⟨_,V,hV,he⟩ := h
    refine .inr fun P hP => ?_
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact (he P (hP.mem_open V.isOpen hV)).ge
  have hi := (Bundle.generator_iff h.1 hs).mp h
  have ht : Restriction L.U.π (-(m • G.H)) (-(m • L.H)) := by
    simpa using restrictionSub (restrictionNat L.pol 0) (restrictionNat L.pol m)
  have hu : GeneratesAt L.H m (L.U.ι s) (L.j y) := by
    apply (Bundle.generator_iff ((map_ne_zero _).mpr h.1)
      (L.U.pullLocal G.normal (restrictionNat L.pol m) hs)).mpr
    simpa using L.U.pullLocal G.normal ht hi
  rw [constant,field,RingEquiv.trans_apply,L.coeff]
  exact (Open.generates L.j y).mpr hu

theorem upperLeading [IsAlgClosed k] (hc : Retained C) (hg : G.Valid) (A : Polar B C)
    (hπ : L.Leads B π) (n : ℤ) (f : Z.F) (s : L.chart.F)
    (hf : f ∈ Sections (n • A.P)) (hs : RestrictsFunction π f s) :
    s ∈ Sections (n • L.H₀) := by
  obtain ⟨u,rfl⟩ := (B.move D).surjective f
  obtain ⟨b,hb,hb'⟩ := L.upperView hc hg A hf
  rw [restrictUnique hs (hπ _ _ hb)]
  exact fun x => openLocal L.j (hb' (L.j x) x.property)

theorem denominator [IsAlgClosed k] (hc : Retained C) (hg : G.Valid) (A : Polar B C)
    (he : π (genericPoint L.chart.S) = B.E.val) (hπ : L.Leads B π)
    (x : L.chart.S) {d : ℕ} {t : Z.F} (ht : LocalEquation (d • A.P) (π x) t)
    {e : ℕ} (hd : d ∣ e) {b : X.F} {v : G.G.F}
    (hb : b ∈ Sections (e • C.P)) (hr : G.reduces b v)
    (hv : GeneratesAt G.H e v (L.U.π (L.j x))) :
    Local (-(e • A.P)) (π x) (B.move D b)⁻¹ := by
  have := B.affine
  have hu : ∀ (f : Z.F) (s : L.chart.F), f ∈ Sections (e • A.P) →
      RestrictsFunction π f s → s ∈ Sections (e • L.H₀) := by
    simpa only [natCast_zsmul] using L.upperLeading hc hg A hπ e
  have ht' : ∃ u, LocalEquation (e • A.P) (π x) u := by
    obtain ⟨q,rfl⟩ := hd
    rw [Nat.mul_comm,mul_smul]
    exact ⟨_,eqnPow ht _⟩
  have hs : GeneratesAt (e • L.H₀) 1 (L.constant v) x := by
    simpa only [GeneratesAt,Finsupp.smul_apply,Nat.cast_one,one_mul,nsmul_eq_mul] using
      L.liftGenerator hv
  have hm : (e • A.P) B.E = 0 := by rw [Finsupp.smul_apply,(A.avoids T.start).1,smul_zero]
  have hh := T.fromOld A hb
  have hgen := detects B.normal L.chartNormal he hm hu ht'.choose_spec hh (hπ _ _ (L.res hr)) hs
  simpa only [one_smul] using (Bundle.generator_iff hgen.1
    (show Local ((1:ℕ) • e • A.P) (π x) (B.move D b) by simpa using hh (π x))).mp hgen

end BCHM.Comparison.WallChart.Joint.Coordinates
end
