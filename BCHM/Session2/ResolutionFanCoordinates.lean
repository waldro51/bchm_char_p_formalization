module

public import BCHM.Session2.ResolutionFanAxes
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! The ordinary local chart already has enough parameters to be
regular. Normalization leaves this chart unchanged. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S] {f : R →+* S} {u v : S}

omit [IsLocalRing S] in
private theorem hull_generated (A : Subring S)
    (h : letI := f.toAlgebra
         A = (Algebra.adjoin R ({u,v} : Set S)).toSubring)
    (g : R →+* hull A) (hg : (hull A).subtype.comp g = f)
    (a b : hull A) (ha : a.val = u) (hb : b.val = v) :
    generated g a b := by
  let := f.toAlgebra
  let := g.toAlgebra
  let k : (hull A) →ₐ[R] S := { (hull A).subtype with commutes' := DFunLike.congr_fun hg }
  let B := Algebra.adjoin R ({a,b} : Set (hull A))
  have hk : (B.map k).toSubring = A := by
    unfold B
    rw [AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton,show k a = u from ha,
      show k b = v from hb]
    exact h.symm
  intro z
  obtain ⟨d,hd,hd',he⟩ := z.property
  obtain ⟨d',hd'',hkd⟩ := hk.ge hd
  obtain ⟨n,hn,hkn⟩ := hk.ge he
  change k d' = d at hkd
  change k n = z.val * d at hkn
  refine ⟨d',hd'',(isUnit_map_iff (hull A).subtype d').mp ?_,?_⟩
  · change IsUnit (k d')
    rwa [hkd]
  change z * d' ∈ B
  have hz : z*d' = n := by
    apply Subtype.ext
    change k (z*d') = k n
    rw [map_mul,hkd,hkn]
    rfl
  rwa [hz]

variable [IsLocalRing R] [IsLocalHom f] [IsDomain S]

def Coordinates (f : R →+* S) (u v : S) : Prop :=
  letI := f.toAlgebra
  Controls (Algebra.adjoin R ({u,v} : Set S)).toSubring

theorem Coordinates.regular [IsIntegrallyClosed S] [IsNoetherianRing R]
    (h : Coordinates f u v) {w : Set R} (hw : Axes f u v w) (hf : w.Finite)
    (hu : u ∈ maximalIdeal S)
    (r : ℕ) (hr : r = 1 ∨ r = 0 ∧ Free f v)
    (hd : ((w.ncard + 1 + r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim S) :
    IsRegularLocalRing S ∧ generated f u v := by
  let := f.toAlgebra
  let A := (Algebra.adjoin R ({u,v} : Set S)).toSubring
  have hm : Controls (hull A) := fun _ _ _ _ h' => h _ ((le_hull A).trans h')
  have hf' := Algebra.FiniteType.adjoin_of_finite (R := R) (show ({u,v} : Set S).Finite from by simp)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R (Algebra.adjoin R ({u,v} : Set S))
  have := hull.noetherian A
  let g : R →+* hull A := f.codRestrict (hull A) (fun x => le_hull A
    ((Algebra.adjoin R ({u,v} : Set S)).algebraMap_mem x))
  have hg : (hull A).subtype.comp g = f := rfl
  have : IsLocalHom ((hull A).subtype.comp g) := by rw [hg];infer_instance
  have := isLocalHom_of_comp g (hull A).subtype
  let a : hull A := ⟨u,le_hull A (Algebra.subset_adjoin (Set.mem_insert _ _))⟩
  let b : hull A := ⟨v,le_hull A (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))⟩
  have hc := hull_generated (f := f) A rfl g hg a b (show a.val = u from rfl)
    (show b.val = v from rfl)
  have ha : a ∈ maximalIdeal (hull A) := fun h => hu (h.map (hull A).subtype)
  have hb : r = 1 ∨ r = 0 ∧ Free g b :=
    hr.imp_right (fun h => ⟨h.1,h.2.descend (hull A).subtype hg rfl⟩)
  have hp := hw.descend (hull A).subtype Subtype.val_injective hg (show (hull A).subtype a = u from rfl)
    (show (hull A).subtype b = v from rfl)
  obtain ⟨Z,hZ,hz,_,_,_,he⟩ := hp.parameters hf ha hc r hb
  have hregular : IsRegularLocalRing (hull A) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← he]
    refine le_trans ?_ (hd.trans hm.dimension)
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (R := hull A) hZ).trans hz
  have he' := hm.surjective
  refine ⟨IsRegularLocalRing.of_ringEquiv
    (RingEquiv.ofBijective (hull A).subtype ⟨Subtype.val_injective,he'⟩),?_⟩
  intro z
  obtain ⟨x,rfl⟩ := he' z
  exact x.property

end BCHM.Comparison.FanBlowup
end
end

