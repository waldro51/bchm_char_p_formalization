module

public import BCHM.Session1.BoundedResolveCharts
public import BCHM.Session1.BoundedResolveLocal
import BCHM.Session1.BoundedEmbedding
import BCHM.Session1.BoundedLoss
import BCHM.Session1.JetLength
import BCHM.Session2.ResolutionLocus
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization

/-! # Limits in compatible systems of affine coordinate rings -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Filter IsLocalRing MvPolynomial
universe u
namespace BCHM.Bounded.Resolve
open Ultra
variable {n m d p r : ℕ} {U : Ultrafilter ℕ} {k F : ℕ → Type u}
    [∀ i, Field (k i)] [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)]
    {Z : Scheme.{u}} {Y : ℕ → Scheme.{u}}
local instance : Algebra (Star U k) (Star U F) := starScalars U k F

theorem renamed (e : Fin n → Fin m)
    (f : Bounded.Poly n (Star U k)) (v : ∀ i, Bounded.Poly n (k i))
    (hv : embed U k (Fin n) f = mk U _ v) :
    embed U k (Fin m) (rename e f) = mk U _ (fun i => rename e (v i)) := by
  let b i := (rename (R := k i) e).toRingHom
  have h : (embed U k (Fin m)).comp (rename e).toRingHom =
      (induce U b).comp (embed U k (Fin n)) := by
    ext x : 1
    · apply RingHom.ext
      intro x
      obtain ⟨a,rfl⟩ := onto U k x
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        rename_C,embed,eval₂Hom_C,induce_mk]
      simp only [b,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_C]
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      rename_X,embed,eval₂Hom_X',induce_mk,b]
  change (embed U k _).comp (rename e).toRingHom f = _
  rw [h,RingHom.comp_apply,hv,induce_mk]
  rfl

theorem ker_limit (x : ∀ i, Fin n → F i)
    (h : ∀ᶠ i in U, Equations (relations (K := k i) (x i)) d) :
    (relations (K := Star U k) (coordinates U F x)).map (embed U k (Fin n)) =
      internal U (fun i => relations (K := k i) (x i)) := by
  let f (i) : Fin d → Bounded.Poly n (k i) :=
    if h : Equations (relations (K := k i) (x i)) d then h.choose else 0
  have hf : ∀ᶠ i in U, (∀ j, (f i j).totalDegree ≤ d) ∧
      relations (K := k i) (x i) = Ideal.span (Set.range (f i)) := by
    filter_upwards [h] with i hi
    unfold f
    rw [dif_pos hi]
    exact hi.choose_spec
  choose g hg using fun j => bounded_lift U k (Fin n) (fun i => f i j) d
    (hf.mono fun i hi => hi.1 j)
  have hI : (Ideal.span (Set.range g)).map (embed U k (Fin n)) =
      internal U (fun i => relations (K := k i) (x i)) :=
    (span_map hg).trans ((internal_eq _ _).mpr (hf.mono (fun _ h => h.2))).symm
  rw [← specialize,← hI,(transfer U k n).1]

variable {b : Spec (.of (Star U F)) ⟶ Z} {a : ∀ i, Spec (.of (F i)) ⟶ Y i}
    {w : ∀ i, Fin n → F i} {v : Fin n → Star U F}

def chartFamily (C : Chart (Star U k) v b) (D : ∀ i, Chart (k i) (w i) (a i))
    (hv : v = coordinates U F w)
    (h : ∀ᶠ i in U, Equations (relations (K := k i) (w i)) d) :
    Presentation U k n C.A (fun i => (D i).A) where
  standard := C.eval
  st_surj := C.eval_surj
  factor i := (D i).eval
  fa_surj i := (D i).eval_surj
  compatible := by
    simp_rw [Chart.ker,hv]
    exact ker_limit w h

def Tends (C : Chart (Star U k) v b) (D : ∀ i, Chart (k i) (w i) (a i))
    (x : ∀ i, PrimeSpectrum (D i).A) (z : PrimeSpectrum C.A) : Prop :=
  ∀ (g : Bounded.Poly n (Star U k)) (t : ∀ i, Bounded.Poly n (k i)),
    embed U k (Fin n) g = mk U _ t →
    (C.eval g ∈ z.asIdeal ↔ ∀ᶠ i in U, (D i).eval (t i) ∈ (x i).asIdeal)

theorem tends_iff (C : Chart (Star U k) v b) (D : ∀ i, Chart (k i) (w i) (a i))
    (hv : v = coordinates U F w)
    (h : ∀ᶠ i in U, Equations (relations (K := k i) (w i)) d)
    (x : ∀ i, PrimeSpectrum (D i).A) (z : PrimeSpectrum C.A) :
    Tends C D x z ↔ (chartFamily C D hv h).converges x z := by
  constructor
  · intro hz
    ext g
    obtain ⟨t,ht⟩ := onto U _ (embed U k (Fin n) g)
    rw [Ideal.mem_comap,Ideal.mem_comap,← ht,internal_mem]
    exact hz _ _ ht.symm
  exact fun hz => (chartFamily C D hv h).vanishing x hz

theorem tends_limit (C : Chart (Star U k) v b) (D : ∀ i, Chart (k i) (w i) (a i))
    (hv : v = coordinates U F w)
    (h : ∀ᶠ i in U, Equations (relations (K := k i) (w i)) d)
    (x : ∀ i, PrimeSpectrum (D i).A) : ∃ z, Tends C D x z := by
  obtain ⟨z,hz⟩ := (chartFamily C D hv h).limit x
  exact ⟨z,(tends_iff C D hv h x z).mpr hz⟩

theorem regular_limit (C : Chart (Star U k) v b) (D : ∀ i, Chart (k i) (w i) (a i))
    (hv : v = coordinates U F w)
    (h : ∀ᶠ i in U, Equations (relations (K := k i) (w i)) d)
    (hp : p.Prime) [∀ i, CharP (k i) p] (hr : ∀ i, pRankBound (k i) p r)
    (x : ∀ i, PrimeSpectrum (D i).A) (z : PrimeSpectrum C.A) (hz : Tends C D x z) :
    IsRegularLocalRing (Z.presheaf.stalk (C.ι z)) ↔
      ∀ᶠ i in U, IsRegularLocalRing ((Y i).presheaf.stalk ((D i).ι (x i))) := by
  have he := (chartFamily C D hv h).parameters x ((tends_iff C D hv h x z).mp hz) hp hr
    (σ := Empty) Empty.elim Empty.elim (fun j => nomatch j) (fun j => nomatch j)
  have hh {A : Type u} [CommRing A] [IsLocalRing A] (e : Empty → A) : Independent e :=
    fun _ _ j => nomatch j
  simp only [Parameters,hh,and_true] at he
  obtain ⟨e,_⟩ := chart_stalk C z
  constructor
  · intro h
    filter_upwards [he.mp (IsRegularLocalRing.of_ringEquiv e.commRingCatIsoToRingEquiv)] with i hi
    obtain ⟨u,_⟩ := chart_stalk (D i) (x i)
    exact IsRegularLocalRing.of_ringEquiv u.commRingCatIsoToRingEquiv.symm
  intro h
  have := he.mpr (h.mono fun i hi =>
    IsRegularLocalRing.of_ringEquiv (chart_stalk (D i) (x i)).choose.commRingCatIsoToRingEquiv)
  exact IsRegularLocalRing.of_ringEquiv e.commRingCatIsoToRingEquiv.symm

end BCHM.Bounded.Resolve
end

/-! # Clearing one denominator at a limit point -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
namespace BCHM.Bounded.Resolve.Chart
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {Y : Scheme.{u}} {n m : ℕ}
    {w : Fin n → F} {v : Fin m → F} {b : Spec (.of F) ⟶ Y}
    (C : Chart k w b) (x : PrimeSpectrum C.A)

def Regular (u : F) : Prop :=
  ∃ a d : Poly n k, C.eval d ∉ x.asIdeal ∧
    u * C.f (C.eval d) = C.f (C.eval a)

theorem regular_iff (u : F) (r : Localization.AtPrime x.asIdeal →+* F)
    (hr : Function.Injective r)
    (he : r.comp (algebraMap C.A (Localization.AtPrime x.asIdeal)) = C.f) :
    C.Regular x u ↔ u ∈ Set.range r := by
  let R := Localization.AtPrime x.asIdeal
  let l := algebraMap C.A R
  have h (a) : r (l a) = C.f a := DFunLike.congr_fun he a
  constructor
  · rintro ⟨a,d,hd,hnum⟩
    let s : x.asIdeal.primeCompl := ⟨C.eval d,hd⟩
    refine ⟨IsLocalization.mk' R (C.eval a) s,?_⟩
    apply ((IsLocalization.map_units R s).map r).mul_left_cancel
    rw [← map_mul,mul_comm,IsLocalization.mk'_spec]
    change r (l (C.eval a)) = r (l (C.eval d)) * u
    rw [h,h,mul_comm,hnum]
  rintro ⟨t,rfl⟩
  obtain ⟨⟨a,d⟩,h'⟩ := IsLocalization.surj x.asIdeal.primeCompl t
  obtain ⟨p,hp⟩ := C.eval_surj a
  obtain ⟨q,hq⟩ := C.eval_surj d.val
  refine ⟨p,q,by rw [hq];exact d.property,?_⟩
  rw [hp,hq,← h,← h,← map_mul]
  exact congrArg r h'

theorem change_chart {D : Chart k v b} (y : PrimeSpectrum D.A)
    (h : C.ι x = D.ι y) (u : D.A) :
    C.Regular x (D.f u) ∧
      ∀ a d : C.A, d ∉ x.asIdeal → D.f u * C.f d = C.f a →
        (u ∈ y.asIdeal ↔ a ∈ x.asIdeal) := by
  obtain ⟨r,hr,he,hc,hx⟩ := C.local_field x
  let R := Localization.AtPrime x.asIdeal
  let l := algebraMap C.A R
  let θ := Spec.map (CommRingCat.ofHom l) ≫ C.ι
  have hθ : θ (closedPoint R) = D.ι y := by unfold θ; erw [Scheme.Hom.comp_apply,hx,h]
  have ht : Set.range θ ⊆ Set.range D.ι := by
    have hf : θ ⁻¹ᵁ D.ι.opensRange = ⊤ :=
      Scheme.preimage_eq_top_of_closedPoint_mem θ (by rw [hθ];exact Set.mem_range_self _)
    rintro _ ⟨z,rfl⟩
    exact hf.ge (show z ∈ (⊤ : (Spec (.of R)).Opens) from trivial)
  obtain ⟨g,hg⟩ := Spec.map_surjective (IsOpenImmersion.lift D.ι θ ht)
  have hg' : Spec.map g ≫ D.ι = θ := by rw [hg,IsOpenImmersion.lift_fac]
  have hcomp : g ≫ CommRingCat.ofHom r = CommRingCat.ofHom D.f := by
    apply Spec.map_injective
    apply (cancel_mono D.ι).mp
    rw [Spec.map_comp,Category.assoc,hg',D.generic]
    unfold θ
    rw [← Category.assoc,← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (r.comp l)) ≫ _ = _
    rw [he,C.generic]
  have hy : (Spec.map g) (closedPoint R) = y := by
    apply D.ι.isOpenEmbedding.injective
    erw [← Scheme.Hom.comp_apply,hg',hθ]
  have hu : r (g u) = D.f u := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) u
  refine ⟨(C.regular_iff x _ r hr he).mpr ⟨g u,hu⟩,fun a d hd heq => ?_⟩
  have hprod : g u * l d = l a := by
    apply hr
    rw [map_mul,hu]
    exact (congrArg (D.f u * ·) (DFunLike.congr_fun he _)).trans
      (heq.trans (DFunLike.congr_fun he _).symm)
  rw [← hy,← IsLocalization.AtPrime.to_map_mem_maximal_iff R x.asIdeal]
  change g u ∈ maximalIdeal R ↔ l a ∈ maximalIdeal R
  have hd' : l d ∉ maximalIdeal R := mt (IsLocalization.AtPrime.to_map_mem_maximal_iff R x.asIdeal _).mp hd
  rw [← hprod,Ideal.IsPrime.mul_mem_iff_mem_or_mem,or_iff_left hd']
  exact inferInstance

end BCHM.Bounded.Resolve.Chart
end

/-! # Independence of the chart used for a limit point -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Filter
universe u
namespace BCHM.Bounded.Resolve
open Ultra
variable {n m : ℕ} {U : Ultrafilter ℕ} {k F : ℕ → Type u}
    [∀ i, Field (k i)] [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)]
    {Z : Scheme.{u}} {Y : ℕ → Scheme.{u}}
local instance : Algebra (Star U k) (Star U F) := starScalars U k F
variable {b : Spec (.of (Star U F)) ⟶ Z} {a : ∀ i, Spec (.of (F i)) ⟶ Y i}
    {w : ∀ i, Fin n → F i} {v : Fin n → Star U F}
    {C : Chart (Star U k) v b} {D : ∀ i, Chart (k i) (w i) (a i)}
    {x : ∀ i, PrimeSpectrum (D i).A} {z : PrimeSpectrum C.A}

theorem eval_chart (C : Chart (Star U k) v b) (D : ∀ i, Chart (k i) (w i) (a i))
    (hv : v = coordinates U F w) (p : Bounded.Poly n (Star U k))
    (q : ∀ i, Bounded.Poly n (k i)) (hq : embed U k (Fin n) p = mk U _ q) :
    C.f (C.eval p) = mk U F (fun i => (D i).f ((D i).eval (q i))) := by
  simp_rw [Chart.eval_f,hv]
  have he := DFunLike.congr_fun (eval_star U k F w) p
  rw [RingHom.comp_apply,hq,induce_mk] at he
  exact he.symm

theorem Tends.clear (hz : Tends C D x z) (hv : v = coordinates U F w)
    (y : ∀ i, F i) (h : C.Regular z (mk U F y)) :
    ∃ (p d : Bounded.Poly n (Star U k)) (q g : ∀ i, Bounded.Poly n (k i)),
      embed U k (Fin n) p = mk U _ q ∧
      C.eval d ∉ z.asIdeal ∧ mk U F y * C.f (C.eval d) = C.f (C.eval p) ∧
      ∀ᶠ i in U, (D i).eval (g i) ∉ (x i).asIdeal ∧
        y i * (D i).f ((D i).eval (g i)) = (D i).f ((D i).eval (q i)) := by
  obtain ⟨p,d,hd,he⟩ := h
  obtain ⟨q,hq⟩ := onto U _ (embed U k (Fin n) p)
  obtain ⟨g,hg⟩ := onto U _ (embed U k (Fin n) d)
  refine ⟨p,d,q,g,hq.symm,hd,he,?_⟩
  rw [eventually_and,Ultrafilter.eventually_not,← hz d g hg.symm]
  refine ⟨hd,?_⟩
  rw [eval_chart C D hv _ _ hg.symm,eval_chart C D hv _ _ hq.symm,← map_mul,mk_eq_iff] at he
  exact he

theorem Tends.regular (hz : Tends C D x z) (hv : v = coordinates U F w)
    (y : ∀ i, F i) (h : C.Regular z (mk U F y)) :
    ∀ᶠ i in U, (D i).Regular (x i) (y i) := by
  obtain ⟨_,_,q,g,_,_,_,ht⟩ := hz.clear hv y h
  exact ht.mono fun i hi => ⟨q i,g i,hi⟩

theorem Tends.transition (hz : Tends C D x z) (hv : v = coordinates U F w)
    {w' : ∀ i, Fin m → F i} {v' : Fin m → Star U F}
    (C' : Chart (Star U k) v' b) (D' : ∀ i, Chart (k i) (w' i) (a i))
    (hv' : v' = coordinates U F w')
    (x' : ∀ i, PrimeSpectrum (D' i).A) (z' : PrimeSpectrum C'.A)
    (hx : ∀ᶠ i in U, (D i).ι (x i) = (D' i).ι (x' i)) (he : C.ι z = C'.ι z') :
    Tends C' D' x' z' := by
  intro p q hq
  let y i := (D' i).f ((D' i).eval (q i))
  have hy : C'.f (C'.eval p) = mk U F y := eval_chart C' D' hv' _ _ hq
  obtain ⟨h,heq⟩ := C.change_chart z z' he (C'.eval p)
  obtain ⟨u,d,t,g,hu,hd,h',ht⟩ := hz.clear hv y (hy ▸ h)
  rw [heq _ _ hd (by rwa [hy]),hz u t hu]
  apply eventually_congr
  filter_upwards [hx,ht] with i hi hq'
  exact ((D i).change_chart (x i) (x' i) hi ((D' i).eval (q i))).2 _ _ hq'.1 hq'.2 |>.symm

end BCHM.Bounded.Resolve
end

/-! # Equations at the generic point of a marking -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
namespace BCHM.Bounded.Resolve
open GrowthBound GraphChange
variable {k : Type u} [Field k] {X T : Variety k} {n : ℕ}
    {H : Divisor X} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

theorem mark_ideal (g : T.S ⟶ X.S) (hg : g ≫ X.toSpec = T.toSpec)
    (i : Fin n) {b : Spec (.of X.F) ⟶ X.S} (C : Chart k (fun j => s j / s i) b)
    (hb : b = X.S.fromSpecStalk (genericPoint X.S))
    (x : PrimeSpectrum C.A) (hx : C.ι x = g (genericPoint T.S)) :
    ∃ t : Fin n → T.F, (∀ j, RestrictsFunction g (s j / s i) (t j)) ∧
      x.asIdeal.comap C.eval = relations (K := k) t := by
  let η := genericPoint T.S
  let y := g η
  let R := X.S.presheaf.stalk y
  let q := X.S.fromSpecStalk y
  have ht : Set.range q ⊆ Set.range C.ι := by
    have hf : q ⁻¹ᵁ C.ι.opensRange = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem q (by
      unfold q
      rw [Scheme.fromSpecStalk_closedPoint]
      exact ⟨x,hx⟩)
    rintro _ ⟨z,rfl⟩
    exact hf.ge (show z ∈ (⊤ : (Spec R).Opens) from trivial)
  obtain ⟨u,hu⟩ := Spec.map_surjective (IsOpenImmersion.lift C.ι q ht)
  have he : Spec.map u ≫ C.ι = q := by rw [hu,IsOpenImmersion.lift_fac]
  have hf : u ≫ X.S.presheaf.stalkSpecializes (genericPoint_specializes y) = CommRingCat.ofHom C.f := by
    apply Spec.map_injective
    apply (cancel_mono C.ι).mp
    rw [Spec.map_comp,Category.assoc,he,C.generic,hb]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  have ht (p : Poly n k) : algebraMap R X.S.functionField (u (C.eval p)) =
      MvPolynomial.aeval (fun j => s j / s i) p :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hf) _).trans (C.eval_f p)
  have hx' : (Spec.map u) (closedPoint R) = x := by
    apply C.ι.isOpenEmbedding.injective
    erw [← Scheme.Hom.comp_apply,he,hx]
    exact Scheme.fromSpecStalk_closedPoint
  let ρ := (g.stalkMap η).hom.comp (u.hom.comp C.eval)
  let t := ρ ∘ MvPolynomial.X
  have ht' : ρ = (MvPolynomial.aeval (R := k) t).toRingHom := by
    ext a
    · letI := stalkScalar X y
      have h : u (C.eval (MvPolynomial.C a)) = algebraMap k R a := by
        apply IsFractionRing.injective R X.S.functionField
        exact (ht _).trans ((MvPolynomial.aeval_C _ _).trans ((stalkInclusion X y).commutes _).symm)
      change (g.stalkMap η) (u (C.eval (MvPolynomial.C a))) = MvPolynomial.aeval t (MvPolynomial.C a)
      rw [h,MvPolynomial.aeval_C]
      exact scalar_restrict g hg a
    exact (MvPolynomial.aeval_X t a).symm
  refine ⟨t,fun j => ⟨_,(ht _).trans (MvPolynomial.aeval_X _ j),rfl⟩,?_⟩
  ext p
  rw [relations,← ht',← hx',Ideal.mem_comap,RingHom.mem_ker]
  change u (C.eval p) ∈ maximalIdeal R ↔ (g.stalkMap η).hom (u (C.eval p)) = 0
  rw [← maximalIdeal_comap (g.stalkMap η).hom,Ideal.mem_comap]
  change (g.stalkMap η).hom (u (C.eval p)) ∈ maximalIdeal T.S.functionField ↔ _
  rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_ne_zero,not_not]

theorem restrict_unique (g : T.S ⟶ X.S) {a : X.F} {u v : T.F}
    (hu : RestrictsFunction g a u) (hv : RestrictsFunction g a v) : u = v := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  rw [IsFractionRing.injective _ X.S.functionField (hx.trans hy.symm)]

theorem norm_mark (g : T.S ⟶ X.S) (j a : Fin n)
    (hj : s j ≠ 0) (ha : s a ≠ 0) (t w : Fin n → T.F)
    (ht : ∀ i, RestrictsFunction g (s i / s a) (t i))
    (hw : ∀ i, RestrictsFunction g (s i / s j) (w i)) :
    t j ≠ 0 ∧ w = fun i => t i / t j := by
  have h (i) : t i = w i * t j := by
    obtain ⟨x,hx,hx'⟩ := hw i
    obtain ⟨y,hy,hy'⟩ := ht j
    refine restrict_unique g (ht i) ⟨x*y,?_,?_⟩
    · rw [map_mul,hx,hy]
      field_simp
    rw [map_mul,hx',hy']
  have h1 : t a = 1 := restrict_unique g (ht a) ⟨1,by rw [map_one,div_self ha],map_one _⟩
  have hn : t j ≠ 0 := by intro h0; rw [h a,h0,mul_zero] at h1; exact zero_ne_one h1
  exact ⟨hn,funext fun i => (eq_div_iff hn).mpr (h i).symm⟩

theorem mark_equations (d : ℕ) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] (X : Variety k)
      (n : ℕ) (H : Divisor X) (s : Fin n → X.F), n ≤ d → Embedding H s →
      ∀ (T : Variety k) (g : T.S ⟶ X.S) (a : Fin n) (t : Fin n → T.F)
        (f : ℕ) (v : ℝ), IsClosedImmersion g → g ≫ X.toSpec = T.toSpec →
        (∀ j, RestrictsFunction g (s j / s a) (t j)) → topologicalKrullDim T.S = f →
        MovingDegree T (Set.range t) f v → v ≤ d →
        ∀ (i : Fin n) {b : Spec (.of X.F) ⟶ X.S} (C : Chart k (fun j => s j / s i) b)
    (hb : b = X.S.fromSpecStalk (genericPoint X.S))
          (x : PrimeSpectrum C.A), C.ι x = g (genericPoint T.S) →
          GeneratesAt H 1 (s i) (g (genericPoint T.S)) → Equations (x.asIdeal.comap C.eval) B := by
  obtain ⟨B,hB⟩ := EquationsBound.all_charts_of_growth.{u} d
  refine ⟨B,fun k _ X n H s hn he T g a t f v hi hg ht hd hv hvd i b C hb x hx hgen => ?_⟩
  obtain ⟨w,hw,he'⟩ := mark_ideal g hg i C hb x hx
  obtain ⟨hneq,hwi⟩ := norm_mark g i a (he.2.1 i).1 (he.2.1 a).1 t w ht hw
  have halg := (marking_algebraic he g hg i w hgen hw).2
  rw [he',hwi]
  rw [hwi] at halg
  exact hB k T n t hn i hneq f v hd hv hvd halg

end BCHM.Bounded.Resolve
end

/-! # Specializations of points of bounded presentation -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Filter
universe u
namespace BCHM.Bounded.Resolve
open Ultra
variable {n d : ℕ} {U : Ultrafilter ℕ} {k F : ℕ → Type u}
    [∀ i, Field (k i)] [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)]
    {Z : Scheme.{u}} {Y : ℕ → Scheme.{u}}
local instance : Algebra (Star U k) (Star U F) := starScalars U k F
variable {b : Spec (.of (Star U F)) ⟶ Z} {a : ∀ i, Spec (.of (F i)) ⟶ Y i}
    {w : ∀ i, Fin n → F i} {v : Fin n → Star U F}
    {C : Chart (Star U k) v b} {D : ∀ i, Chart (k i) (w i) (a i)}
    {x y : ∀ i, PrimeSpectrum (D i).A} {z t : PrimeSpectrum C.A}

theorem ideal_transfer (I : ∀ i, Ideal (Bounded.Poly n (k i))) (h : ∀ᶠ i in U, Equations (I i) d) :
    ((internal U I).comap (embed U k (Fin n))).map (embed U k (Fin n)) = internal U I := by
  let f (i) : Fin d → Bounded.Poly n (k i) :=
    if h : Equations (I i) d then h.choose else 0
  have hf : ∀ᶠ i in U, (∀ j, (f i j).totalDegree ≤ d) ∧ I i = Ideal.span (Set.range (f i)) := by
    filter_upwards [h] with i hi
    unfold f
    rw [dif_pos hi]
    exact hi.choose_spec
  choose g hg using fun j => bounded_lift U k (Fin n) (fun i => f i j) d
    (hf.mono fun i hi => hi.1 j)
  have hI : (Ideal.span (Set.range g)).map (embed U k (Fin n)) = internal U I :=
    (span_map hg).trans ((internal_eq _ _).mpr (hf.mono (fun _ h => h.2))).symm
  rw [← hI,(transfer U k n).1]

theorem Tends.ideal (hz : Tends C D x z) :
    z.asIdeal.comap C.eval = (internal U
      (fun i => (x i).asIdeal.comap (D i).eval)).comap (embed U k (Fin n)) := by
  ext g
  obtain ⟨t,ht⟩ := onto U _ (embed U k (Fin n) g)
  rw [Ideal.mem_comap,Ideal.mem_comap,← ht,internal_mem]
  exact hz _ _ ht.symm

theorem Chart.specializes {k F : Type u} [Field k] [Field F] [Algebra k F]
    {Y : Scheme.{u}} {b : Spec (.of F) ⟶ Y} {v : Fin n → F} (C : Chart k v b)
    (x y : PrimeSpectrum C.A) :
    C.ι y ⤳ C.ι x ↔ y.asIdeal.comap C.eval ≤ x.asIdeal.comap C.eval := by
  erw [C.ι.isOpenEmbedding.isInducing.specializes_iff,← PrimeSpectrum.le_iff_specializes]
  constructor
  · intro h
    exact Ideal.comap_mono h
  intro h a ha
  obtain ⟨p,rfl⟩ := C.eval_surj a
  exact h (show p ∈ y.asIdeal.comap C.eval from ha)

theorem Tends.specializes (hz : Tends C D x z) (ht : Tends C D y t)
    (h : ∀ᶠ i in U, Equations ((y i).asIdeal.comap (D i).eval) d) :
    C.ι t ⤳ C.ι z ↔ ∀ᶠ i in U, (D i).ι (y i) ⤳ (D i).ι (x i) := by
  simp_rw [Chart.specializes]
  rw [ht.ideal,hz.ideal,← Ideal.map_le_iff_le_comap,ideal_transfer _ h,internal_le]

end BCHM.Bounded.Resolve
end

/-! # Limits and closed sets on the projective models -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace MvPolynomial
universe u
namespace BCHM.Bounded.Resolve
open Ultra
variable {n d : ℕ} {U : Ultrafilter ℕ} {k F : ℕ → Type u}
    [∀ i, Field (k i)] [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)]
local instance : Algebra (Star U k) (Star U F) := starScalars U k F

theorem pick {α : ℕ → Type u} [∀ i, Nonempty (α i)] (P : ∀ i, α i → Prop)
    (h : ∀ᶠ i in U, ∃ x, P i x) : ∃ x : ∀ i, α i, ∀ᶠ i in U, P i (x i) := by
  by_contra! hn
  have he : ∀ᶠ i in U, ∀ x, ¬P i x := (all_iff _).mpr fun x => hn x
  obtain ⟨i,⟨x,hx⟩,hi⟩ := (h.and he).exists
  exact hi x hx

theorem ratio_star {w : ∀ i, Fin n → F i} (hw : ∀ i j, w i j ≠ 0) (j : Fin n) :
    (fun l => coordinates U F w l / coordinates U F w j) =
      coordinates U F (fun i l => w i l / w i j) := by
  funext l
  have hn : coordinates U F w j ≠ 0 := (mk_ne_zero_iff U).mpr (Eventually.of_forall fun i => hw i j)
  rw [div_eq_iff hn]
  unfold coordinates
  rw [← map_mul,mk_eq_iff]
  exact Eventually.of_forall fun i => (div_mul_cancel₀ _ (hw i j)).symm

variable {w : ∀ i, Fin n → F i} {Z : Variety (Star U k)} {Y : ∀ i, Variety (k i)}
    {B : Atlas Z (coordinates U F w)} {A : ∀ i, Atlas (Y i) (w i)}

structure AtlasLimit (B : Atlas Z (coordinates U F w)) (A : ∀ i, Atlas (Y i) (w i)) : Prop where
  nz : ∀ i j, w i j ≠ 0
  equations : ∃ d : ℕ, ∀ j, ∀ᶠ i in U, Equations
    (relations (K := k i) (fun l => w i l / w i j)) d

namespace AtlasLimit

theorem limit (h : AtlasLimit B A) (y : ∀ i, (Y i).S) :
    ∃ (j : Fin n) (x : ∀ i, PrimeSpectrum ((A i).chart j).A)
      (z : PrimeSpectrum (B.chart j).A),
      Tends (B.chart j) (fun i => (A i).chart j) x z ∧
      ∀ᶠ i in U, ((A i).chart j).ι (x i) = y i := by
  have ht : ∀ᶠ i in U, ∃ j, y i ∈ Set.range ((A i).chart j).ι :=
    Eventually.of_forall fun i => (A i).cover _
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp ht
  haveI : ∀ i, Nonempty (PrimeSpectrum ((A i).chart j).A) :=
    fun i => ⟨⟨⊥,inferInstance⟩⟩
  obtain ⟨x,hx⟩ := pick (fun i x => ((A i).chart j).ι x = y i) hj
  obtain ⟨d,hd⟩ := h.equations
  obtain ⟨z,hz⟩ := tends_limit (B.chart j) (fun i => (A i).chart j) (ratio_star h.nz j) (hd j) x
  exact ⟨j,x,z,hz,hx⟩

theorem hit (h : AtlasLimit B A) {j : Fin n}
    {x : ∀ i, PrimeSpectrum ((A i).chart j).A} {z : PrimeSpectrum (B.chart j).A}
    (hz : Tends (B.chart j) (fun i => (A i).chart j) x z) (l : Fin n) :
    (B.chart j).ι z ∈ Set.range (B.chart l).ι ↔
      ∀ᶠ i in U, ((A i).chart j).ι (x i) ∈ Set.range ((A i).chart l).ι := by
  have hn (i) : coordinates U F w i ≠ 0 :=
    (mk_ne_zero_iff U).mpr (Eventually.of_forall fun a => h.nz a i)
  have := separated Z
  haveI : ∀ i, (Y i).S.IsSeparated := fun i => separated _
  rw [Chart.overlap _ hn j l _ _ z]
  simp_rw [fun i => Chart.overlap _ (h.nz i) j l ((A i).chart j) ((A i).chart l) (x i)]
  rw [Ultrafilter.eventually_not]
  exact not_congr (hz (X l) (fun i => X l) (by rw [embed,eval₂Hom_X']))

theorem marking (h : AtlasLimit B A) (y : ∀ i, (Y i).S)
    (hn : ∀ i, ∃ u, ¬ y i ⤳ u)
    (hd : ∀ i j (z : PrimeSpectrum ((A i).chart j).A), ((A i).chart j).ι z = y i →
      Equations (z.asIdeal.comap ((A i).chart j).eval) d) :
    ∃ W : Set Z.S, IsClosed W ∧ W ≠ Set.univ ∧
      ∀ (j : Fin n) (x : ∀ i, PrimeSpectrum ((A i).chart j).A) (z : PrimeSpectrum (B.chart j).A),
        Tends (B.chart j) (fun i => (A i).chart j) x z →
        ((B.chart j).ι z ∈ W ↔ ∀ᶠ i in U, y i ⤳ ((A i).chart j).ι (x i)) := by
  obtain ⟨a,u,t,ht,hu⟩ := h.limit y
  let W := closure ({(B.chart a).ι t} : Set Z.S)
  have hw (j : Fin n) (x : ∀ i, PrimeSpectrum ((A i).chart j).A) (z : PrimeSpectrum (B.chart j).A)
      (hz : Tends (B.chart j) (fun i => (A i).chart j) x z) :
      (B.chart j).ι z ∈ W ↔ ∀ᶠ i in U, y i ⤳ ((A i).chart j).ι (x i) := by
    change (B.chart j).ι z ∈ closure _ ↔ _
    rw [← specializes_iff_mem_closure]
    by_cases hj : (B.chart a).ι t ∈ Set.range (B.chart j).ι
    · have he := (h.hit ht j).mp hj
      obtain ⟨z',hz'⟩ := hj
      haveI : ∀ i, Nonempty (PrimeSpectrum ((A i).chart j).A) :=
        fun i => ⟨⟨⊥,inferInstance⟩⟩
      obtain ⟨x',hx'⟩ := pick (fun i z => ((A i).chart j).ι z = ((A i).chart a).ι (u i)) he
      have ht' := ht.transition (ratio_star h.nz a) _ _ (ratio_star h.nz j) x' z'
        (hx'.mono fun _ h => h.symm) hz'.symm
      have hy : ∀ᶠ i in U, ((A i).chart j).ι (x' i) = y i :=
        (hx'.and hu).mono fun _ h => h.1.trans h.2
      rw [← hz',hz.specializes ht' (hy.mono fun i hi => hd i j _ hi)]
      exact eventually_congr (hy.mono fun i hi => by rw [hi])
    have hf (he : (B.chart a).ι t ⤳ (B.chart j).ι z) : False :=
      hj (he.mem_open (B.chart j).ι.opensRange.isOpen (Set.mem_range_self z))
    refine iff_of_false hf (fun he => hj ((h.hit ht j).mpr ?_))
    filter_upwards [he,hu] with i hi hi'
    rw [hi']
    exact hi.mem_open ((A i).chart j).ι.opensRange.isOpen (Set.mem_range_self _)
  refine ⟨W,isClosed_closure,?_,hw⟩
  intro hW
  choose v hv using hn
  obtain ⟨j,x,z,hz,hx⟩ := h.limit v
  obtain ⟨i,hi,hi'⟩ := (((hw _ _ _ hz).mp (by rw [hW];trivial)).and hx).exists
  exact hv i (hi' ▸ hi)

end AtlasLimit
end BCHM.Bounded.Resolve
end

/-! # The marked inputs to the boundedness argument -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Stacks.HProjective
universe u
namespace BCHM.Bounded.Resolve
open Ultra
attribute [local instance] Variety.scalars
variable {n l d p r : ℕ}

structure Input (k : Type u) [Field k] (n l d : ℕ) where
  X : Variety k
  H : Divisor X
  s : Fin n → X.F
  Z : Fin l → Set X.S
  projective : IsHProjective X.toSpec
  size : n ≤ d
  degree : EmbeddedDegree H s d
  marked : ∀ j, MarkedDegree H s (Z j) d ∧ Z j ≠ Set.univ

def bad {k : Type u} [Field k] (X : Variety k) (Z : Fin l → Set X.S) : Set X.S :=
  (⋃ j, Z j) ∪ {x : X.S | ¬ IsRegularLocalRing (X.S.presheaf.stalk x)}

theorem mark_center {k : Type u} [Field k] (D : Input k n l d)
    (B : Atlas D.X D.s) (hb : B.b = D.X.S.fromSpecStalk (genericPoint D.X.S))
    (hg : ∀ i x, x ∈ Set.range (B.chart i).ι ↔ GeneratesAt D.H 1 (D.s i) x)
    (j : Fin l) :
    ∃ y : D.X.S, (∀ x, x ∈ D.Z j ↔ y ⤳ x) ∧
      ∀ i (x : PrimeSpectrum (B.chart i).A), (B.chart i).ι x = y →
        Equations (x.asIdeal.comap (B.chart i).eval) (mark_equations.{u} d).choose := by
  obtain ⟨T,g,a,t,f,v,hi,hg',he,ha,ht,hd,hv,hvd⟩ := (D.marked j).1
  let y := g (genericPoint T.S)
  refine ⟨y,fun x => ?_,fun i x hx => ?_⟩
  · rw [← he]
    constructor
    · rintro ⟨w,rfl⟩
      exact (genericPoint_specializes w).map g.continuous
    exact fun h => h.mem_closed g.isClosedEmbedding.isClosed_range (Set.mem_range_self _)
  exact (mark_equations.{u} d).choose_spec k D.X n D.H D.s D.size D.degree.1 T g a t f v hi
    hg' ht hd hv hvd i (B.chart i) hb x hx ((hg _ _).mp ⟨x,hx⟩)

variable {U : Ultrafilter ℕ} {k : ℕ → Type u} [∀ i, Field (k i)]
    (D : ∀ i, Input (k i) n l d)
local instance : Algebra (Star U k) (Star U (fun i => (D i).X.F)) :=
  starScalars U k (fun i => (D i).X.F)

def inputs : ∀ i, Atlas (D i).X (D i).s := fun i =>
  (input_atlas (D i).degree.1).choose
theorem inputs_gen (i : ℕ) : (inputs D i).b = (D i).X.S.fromSpecStalk (genericPoint (D i).X.S) :=
  (input_atlas (D i).degree.1).choose_spec.1

variable {Z : Variety (Star U k)}
    (B : Atlas Z (coordinates U (fun i => (D i).X.F) (fun i => (D i).s)))

theorem input_limit : AtlasLimit B (inputs D) := by
  obtain ⟨a,ha⟩ := EquationsBound.all_charts.{u} d
  exact ⟨fun i j => ((D i).degree.1.2.1 j).1,a,fun j => Eventually.of_forall fun i =>
    ha (k i) (D i).X _ _ _ (D i).size (D i).degree j⟩

theorem marked_limit (j : Fin l) :
    ∃ W : Set Z.S, IsClosed W ∧ W ≠ Set.univ ∧
      ∀ (a : Fin n) (x : ∀ i, PrimeSpectrum ((inputs D i).chart a).A)
        (z : PrimeSpectrum (B.chart a).A),
        Tends (B.chart a) (fun i => (inputs D i).chart a) x z →
        ((B.chart a).ι z ∈ W ↔ ∀ᶠ i in U, ((inputs D i).chart a).ι (x i) ∈ (D i).Z j) := by
  choose y hy ht using fun i => mark_center (D i) (inputs D i) (inputs_gen D i)
    (input_atlas (D i).degree.1).choose_spec.2 j
  have hn (i) : ∃ x, ¬y i ⤳ x := by
    by_contra! h
    exact ((D i).marked j).2 (Set.eq_univ_of_forall (fun x => (hy i x).mpr (h x)))
  obtain ⟨W,hw,hw',he⟩ := (input_limit D B).marking y hn ht
  exact ⟨W,hw,hw',fun a x z hz => (he a x z hz).trans
    (eventually_congr (Eventually.of_forall fun i => (hy i _).symm))⟩

theorem bad_limit (hp : p.Prime) [∀ i, CharP (k i) p] (hr : ∀ i, pRankBound (k i) p r) :
    ∃ W : Fin l → Set Z.S, (∀ j, IsClosed (W j)) ∧ (∀ j, W j ≠ Set.univ) ∧
      ∀ (a : Fin n) (x : ∀ i, PrimeSpectrum ((inputs D i).chart a).A)
        (z : PrimeSpectrum (B.chart a).A),
        Tends (B.chart a) (fun i => (inputs D i).chart a) x z →
        ((B.chart a).ι z ∈ bad Z W ↔ ∀ᶠ i in U,
          ((inputs D i).chart a).ι (x i) ∈ bad (D i).X (D i).Z) := by
  choose W hw hn he using marked_limit D B
  refine ⟨W,hw,hn,fun a x z hz => ?_⟩
  have ht := input_limit D B
  obtain ⟨e,hE⟩ := ht.equations
  have hreg := regular_limit (B.chart a) (fun i => (inputs D i).chart a)
    (ratio_star ht.nz a) (hE a) hp hr x z hz
  simp only [bad,Set.mem_union,Set.mem_iUnion,Set.mem_setOf_eq,
    Ultrafilter.eventually_or,Ultrafilter.eventually_exists_iff,Ultrafilter.eventually_not,hreg]
  exact or_congr (exists_congr fun j => he j a x z hz) Iff.rfl

end BCHM.Bounded.Resolve
end

/-! # A relative embedding with nonzero generic coordinates -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
universe u
namespace BCHM.Bounded.Resolve
open Projective GraphChange
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n m : ℕ}
    {X Y : Variety k} {s : Fin n → F}
attribute [local instance] Variety.scalars

theorem atlas_fraction (B : Atlas X s) (i : Fin n) (ρ : X.F →+* F)
    (hρ : Spec.map (CommRingCat.ofHom ρ) ≫ X.S.fromSpecStalk (genericPoint X.S) = B.b) (v : X.F) :
    ∃ u d : (B.chart i).A, d ≠ 0 ∧ ρ v * (B.chart i).f d = (B.chart i).f u := by
  let C := B.chart i
  let x : PrimeSpectrum C.A := Spec.map (CommRingCat.ofHom C.f) (closedPoint F)
  have hx : C.ι x = genericPoint X.S := by
    unfold x
    erw [← Scheme.Hom.comp_apply,C.generic,B.gen]
  obtain ⟨e,he⟩ := chart_stalk C x
  let R := Localization.AtPrime x.asIdeal
  let l := algebraMap C.A R
  obtain ⟨r,hr,he',_,_⟩ := C.local_field x
  have hm : Set.range ρ ⊆ Set.range r := by
    let e' := eqToIso (congrArg X.S.presheaf.stalk hx.symm) ≪≫ e
    have h : e'.hom ≫ CommRingCat.ofHom r = CommRingCat.ofHom ρ := by
      apply Spec.map_injective
      apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
      have hsp : Spec.map e'.hom ≫ X.S.fromSpecStalk (genericPoint X.S) =
          Spec.map (CommRingCat.ofHom l) ≫ C.ι := by
        rw [show e'.hom = _ from Iso.trans_hom _ _,Spec.map_comp,Category.assoc,← he]
        congr 1
        exact (show ∀ (y : X.S) (h : y = genericPoint X.S),
          Spec.map (eqToIso (congrArg X.S.presheaf.stalk h.symm)).hom ≫
            X.S.fromSpecStalk (genericPoint X.S) = X.S.fromSpecStalk y from by
          rintro y rfl
          simp) _ hx
      rw [Spec.map_comp,Category.assoc,hsp,hρ,← Category.assoc,← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (r.comp l)) ≫ _ = _
      rw [he',C.generic]
    rintro _ ⟨u,rfl⟩
    exact ⟨e'.hom u,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) u⟩
  obtain ⟨a,d,hd,h⟩ := (C.regular_iff x _ r hr he').mpr (hm (Set.mem_range_self v))
  exact ⟨C.eval a,C.eval d,fun e => hd (e.symm ▸ x.asIdeal.zero_mem),h⟩

theorem common (B : Atlas X s) (i : Fin n) (ρ : X.F →+* F)
    (hρ : Spec.map (CommRingCat.ofHom ρ) ≫ X.S.fromSpecStalk (genericPoint X.S) = B.b)
    (v : Fin m → F) (hv : ∀ j, v j ∈ Set.range ρ) :
    ∃ z : F, z ≠ 0 ∧ ∀ j, z * v j ∈ Set.range (B.chart i).f := by
  let C := B.chart i
  have h (j) : ∃ d : C.A, C.f d ≠ 0 ∧ v j * C.f d ∈ Set.range C.f := by
    obtain ⟨u,hu⟩ := hv j
    obtain ⟨a,d,hd,he⟩ := atlas_fraction B i ρ hρ u
    exact ⟨d,(map_ne_zero_iff _ C.inj).mpr hd,⟨a,by rw [← hu,he]⟩⟩
  choose d hd hmem using h
  let y := ∏ j, d j
  refine ⟨C.f y,by rw [show y = _ from rfl,map_prod];exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i,fun j => ?_⟩
  obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  obtain ⟨a,ha⟩ := hmem j
  refine ⟨a*r,?_⟩
  unfold y
  rw [hr,map_mul,map_mul,ha]
  ring

def Chart.rewrite {Y : Scheme.{u}} {b : Spec (.of F) ⟶ Y} {s t : Fin n → F}
    (C : Chart k s b) (h : s = t) : Chart k t b :=
  { C with image := by rw [← h];exact C.image }

theorem GraphAtlas.scale {B : Atlas X s} {a : Modification Y X} {t : Fin m → F}
    (G : GraphAtlas B a t) {u : Fin m → F} (z : F) (hz : z ≠ 0) (h : ∀ j, u j = z*t j) :
    Nonempty (GraphAtlas B a u) := by
  have he (i j) : joined s t i j = joined s u i j := by
    unfold joined
    congr 1
    funext l
    rw [h,h,mul_div_mul_left _ _ hz]
  exact ⟨⟨G.b,G.gen,G.over,fun i j => (G.chart i j).rewrite (he i j),G.cover,G.liesOver⟩⟩

theorem relative_atlas (B : Atlas X s) (i : Fin n) (a : Modification Y X) :
    ∃ (m : ℕ) (t : Fin (m+1) → F), (∀ j, t j ≠ 0) ∧
      (∀ j, t j ∈ Set.range (B.chart i).f) ∧ Nonempty (GraphAtlas B a t) := by
  obtain ⟨ρ,hρ⟩ := from_generic B.b B.gen
  let δ := ρ.comp a.pull.symm.toRingHom
  let b := Spec.map (CommRingCat.ofHom δ) ≫ Y.S.fromSpecStalk (genericPoint Y.S)
  have hb : b (closedPoint F) = genericPoint Y.S := by
    unfold b
    erw [Scheme.Hom.comp_apply,show Spec.map (CommRingCat.ofHom δ) (closedPoint F) = closedPoint Y.F from
      Subsingleton.elim (α := PrimeSpectrum Y.F) _ _,
      Scheme.fromSpecStalk_closedPoint]
  have hf : b ≫ a.f = B.b := by
    unfold b
    rw [Category.assoc,a.generic,← Category.assoc,← Spec.map_comp,← hρ]
    congr 2
    ext x
    exact congrArg ρ (a.pull.symm_apply_apply x)
  obtain ⟨m,ι,hι,ha⟩ := a.projective.1
  let g := Y.S.fromSpecStalk (genericPoint Y.S) ≫ ι ≫ projectiveSpaceOver.toIntegralAtUniverse m X.S
  obtain ⟨t,j,ht,ht',hp,hg⟩ := BCHM.Bounded.Resolve.Projective.coordinates_of δ g
  obtain ⟨e,he,he'⟩ := replaceZeros t j (by rw [ht];exact one_ne_zero)
  have h : Spec.map (CommRingCat.ofHom δ) ≫ g = b ≫ ι ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).symm
  rw [h] at hp hg
  obtain ⟨G⟩ := graph_atlas B a ι ha b hb hf t hp
    (fun i hi => (Category.assoc _ _ _).trans (hg i hi)) e he he'
  obtain ⟨z,hz,hz'⟩ := common B i ρ hρ (t ∘ e) fun j => by
    obtain ⟨v,hv⟩ := ht' (e j)
    exact ⟨a.pull.symm v,hv⟩
  exact ⟨m,fun j => z*t (e j),fun j => mul_ne_zero hz (he j),hz',G.scale z hz (fun _ => rfl)⟩

end BCHM.Bounded.Resolve
end

/-! # Writing the graph equations with a common bounded degree -/
@[expose] public noncomputable section
open scoped Classical Pointwise
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Filter Submodule MvPolynomial
universe u
namespace BCHM.Bounded.Resolve
open Ultra Projective GraphChange GrowthBound
variable {n l d m c : ℕ}
attribute [local instance] Variety.scalars

structure Model {k : Type u} [Field k] (D : Input k n l d) (m c : ℕ) where
  Y : Variety k
  a : Modification Y D.X
  t : Fin m → D.X.F
  nz : ∀ j, t j ≠ 0
  power : ∀ j, t j ∈ (span k (Set.range D.s))^c
  graph : GraphAtlas (input_atlas D.degree.1).choose a t

theorem model {k : Type u} [Field k] (D : Input k n l d)
    (t : Fin (m+1) → D.X.F) (ht : ∀ j, t j ≠ 0)
    (hc : ∀ j, t j ∈ (span k (Set.range D.s))^c) :
    ∃ M : Model D (m+1) c, M.t = t := by
  obtain ⟨Y,a,ι,b,hι,_,ha,hf,hg,hb,_⟩ := Projective.graph D.projective t ht
  let B := (input_atlas D.degree.1).choose
  have hB : b ≫ a.f = B.b := by
    rw [← ha,← Category.assoc,hf]
    exact (input_atlas D.degree.1).choose_spec.1.symm
  have hj (j) : t j ≠ 0 ↔ (b ≫ ι ≫ pullback.snd _ _) (closedPoint D.X.F) ∈ Set.range (BCHM.Bounded.Resolve.Projective.affine m j) := by
    erw [← Category.assoc,hg,point_chart t ht j,Scheme.Hom.comp_apply]
    exact iff_of_true (ht j) (Set.mem_range_self _)
  obtain ⟨G⟩ := graph_atlas B a ι ha b hb hB t hj
    (fun j _ => hg.trans (point_chart t ht j)) id ht (fun _ _ => rfl)
  exact ⟨⟨Y,a,t,ht,hc,G⟩,rfl⟩

variable {U : Ultrafilter ℕ} {k : ℕ → Type u} [∀ i, Field (k i)]
    (D : ∀ i, Input (k i) n l d)
local instance : Algebra (Star U k) (Star U (fun i => (D i).X.F)) :=
  starScalars U k (fun i => (D i).X.F)
variable {Z W : Variety (Star U k)}
    (B : Atlas Z (coordinates U (fun i => (D i).X.F) (fun i => (D i).s)))

theorem products_lift (a : Fin n)
    (t : Fin m → Star U (fun i => (D i).X.F)) (ht : ∀ j, t j ≠ 0)
    (hr : ∀ j, t j ∈ Set.range (B.chart a).f) :
    ∃ (c : ℕ) (w : ∀ i, Fin m → (D i).X.F), 0 < c ∧
      (∀ i j, w i j ≠ 0) ∧ (∀ i j, w i j ∈ (span (k i) (Set.range (D i).s))^c) ∧
      ∃ z : Star U (fun i => (D i).X.F), z ≠ 0 ∧
        ∀ j, coordinates U _ w j = z*t j := by
  let F := fun i => (D i).X.F
  let C := B.chart a
  let A := fun i => (inputs D i).chart a
  have hp (j) : ∃ p, C.f (C.eval p) = t j := by
    obtain ⟨x,hx⟩ := hr j
    obtain ⟨p,hp⟩ := C.eval_surj x
    exact ⟨p,by rw [hp];exact hx⟩
  choose q hq using hp
  choose d' r hr' he using fun j => bounded U k (Fin n) (q j)
  let c := Finset.univ.sup d' + 1
  let x (i j) := (A i).f ((A i).eval (r j i))
  have hn (i j) : (D i).s j ≠ 0 := ((D i).degree.1.2.1 j).1
  have hx (j) : mk U F (fun i => x i j) = t j :=
    (eval_chart C A (ratio_star hn a) (q j) _ (he j)).symm.trans (hq j)
  let w (i j) := (D i).s a ^ c * (if x i j = 0 then 1 else x i j)
  have hw (i j) : w i j ≠ 0 := mul_ne_zero (pow_ne_zero _ (hn i a)) (by split <;> simp_all only [ne_eq,not_false_eq_true,one_ne_zero])
  let z := mk U F (fun i => (D i).s a ^ c)
  have hz : z ≠ 0 := (mk_ne_zero_iff U).mpr (Eventually.of_forall fun i => pow_ne_zero _ (hn i a))
  refine ⟨c,w,Nat.succ_pos _,hw,fun i j => ?_,z,hz,fun j => ?_⟩
  · unfold w
    split
    · rw [mul_one]
      exact Submodule.pow_mem_pow _ (subset_span (Set.mem_range_self _)) _
    have hm : (r j i).totalDegree ≤ c := (hr' j i).trans
      ((Finset.le_sup (f := d') (Finset.mem_univ j)).trans (Nat.le_succ _))
    unfold x
    rw [Chart.eval_f,Submodule.span_pow,← Loss.products_pow]
    exact EquationsBound.evaluated _ _ (hn i a) id _ _ ((mem_restrictTotalDegree _ _ _).mpr hm)
  unfold coordinates z
  rw [← hx j,← map_mul,mk_eq_iff]
  filter_upwards [(mk_ne_zero_iff U).mp ((hx j).symm ▸ ht j)] with i hi
  exact congrArg ((D i).s a ^ c * ·) (if_neg hi)

theorem realize (a : Modification W Z) (j : Fin n) :
    ∃ m c : ℕ, 0 < c ∧ ∃ M : ∀ i, Model (D i) (m+1) c,
      Nonempty (GraphAtlas B a (coordinates U _ (fun i => (M i).t))) := by
  obtain ⟨m,t,ht,hr,⟨G⟩⟩ := relative_atlas B j a
  obtain ⟨c,w,hc,hw,he,z,hz,h⟩ := products_lift D B j t ht hr
  choose M hM using fun i => model (D i) (w i) (hw i) (he i)
  exact ⟨m,c,hc,M,G.scale z hz (by simp_rw [hM]; exact h)⟩

end BCHM.Bounded.Resolve
end

/-! # Limits on the graph and transfer of the isomorphism locus -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory IsLocalRing Filter MvPolynomial
universe u
namespace BCHM.Bounded.Resolve
open Ultra
attribute [local instance] Variety.scalars
variable {n l d m c : ℕ}

section Graph
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Variety k} {s : Fin n → F} {t : Fin m → F}
    {B : Atlas X s} {a : Modification Y X}
    (G : GraphAtlas B a t)

include G in
theorem GraphAtlas.local_iso (i : Fin n) (x : PrimeSpectrum (B.chart i).A) :
    IsoAt a.f ((B.chart i).ι x) ↔ ∃ j, ∀ l, (B.chart i).Regular x (t l / t j) := by
  obtain ⟨r,hr,he,_,hx⟩ := (B.chart i).local_field x
  rw [chart_iso G i x r hr he hx]
  exact exists_congr fun j => forall_congr' fun l =>
    ((B.chart i).regular_iff x _ r hr he).symm

theorem GraphAtlas.projects (i : Fin n) (j : Fin m) :
    ∃ p : PrimeSpectrum (G.chart i j).A → PrimeSpectrum (B.chart i).A,
      (∀ x, (B.chart i).ι (p x) = a.f ((G.chart i j).ι x)) ∧
      ∀ x f, (B.chart i).eval f ∈ (p x).asIdeal ↔
        (G.chart i j).eval (rename (Fin.castAdd m) f) ∈ x.asIdeal := by
  obtain ⟨u,hu,h⟩ := G.liesOver i j
  refine ⟨PrimeSpectrum.comap u,fun x => ?_,fun x f => ?_⟩
  · exact congrArg (fun q : Spec (G.chart i j).A ⟶ X.S => q x) h.symm
  have he : u ((B.chart i).eval f) = (G.chart i j).eval (rename (Fin.castAdd m) f) := by
    apply (G.chart i j).inj
    rw [← RingHom.comp_apply,hu,Chart.eval_f,Chart.eval_f,aeval_rename]
    congr 2
    funext z
    simp only [Function.comp_apply,joined,Fin.append_left]
  change u ((B.chart i).eval f) ∈ x.asIdeal ↔ _
  rw [he]

end Graph

variable {U : Ultrafilter ℕ} {k : ℕ → Type u} [∀ i, Field (k i)]
    (D : ∀ i, Input (k i) n l d)
local instance : Algebra (Star U k) (Star U (fun i => (D i).X.F)) :=
  starScalars U k (fun i => (D i).X.F)
variable {Z W : Variety (Star U k)}
    (B : Atlas Z (coordinates U (fun i => (D i).X.F) (fun i => (D i).s)))
    (a : Modification W Z) (M : ∀ i, Model (D i) m c)
    (G : GraphAtlas B a (coordinates U _ (fun i => (M i).t)))

def Tracks (bad' : Set Z.S) : Prop :=
  ∀ (j : Fin n) (x : ∀ i, PrimeSpectrum ((inputs D i).chart j).A)
    (z : PrimeSpectrum (B.chart j).A),
    Tends (B.chart j) (fun i => (inputs D i).chart j) x z →
    ((B.chart j).ι z ∈ bad' ↔ ∀ᶠ i in U,
      ((inputs D i).chart j).ι (x i) ∈ bad (D i).X (D i).Z)

theorem transfer_mark {V : Set Z.S} (h : Tracks D B V)
    (j : Fin n) (l : Fin m) (x : ∀ i, PrimeSpectrum ((M i).graph.chart j l).A)
    (z : PrimeSpectrum (G.chart j l).A)
    (hz : Tends (G.chart j l) (fun i => (M i).graph.chart j l) x z) :
    a.f ((G.chart j l).ι z) ∈ V ↔ ∀ᶠ i in U,
      (M i).a.f (((M i).graph.chart j l).ι (x i)) ∈ bad (D i).X (D i).Z := by
  obtain ⟨p,hp,he⟩ := G.projects j l
  choose q hq hq' using fun i => (M i).graph.projects j l
  have ht : Tends (B.chart j) (fun i => (inputs D i).chart j) (fun i => q i (x i)) (p z) := by
    intro f g hg
    rw [he,hz _ _ (renamed (Fin.castAdd m) _ _ hg)]
    exact eventually_congr (Eventually.of_forall fun i => (hq' i (x i) (g i)).symm)
  rw [← hp,h _ _ _ ht]
  exact eventually_congr (Eventually.of_forall fun i => by
    rw [show ((inputs D i).chart j).ι (q i (x i)) = _ from hq i (x i)])

include G in
theorem transfer_iso {V : Set Z.S} (h : Tracks D B V)
    (hi : ∀ x, x ∉ V → IsoAt a.f x) :
    ∀ᶠ i in U, ∀ x, x ∉ bad (D i).X (D i).Z → IsoAt (M i).a.f x := by
  apply (all_iff _).mpr
  intro y
  rw [Ultrafilter.eventually_imp]
  intro hy
  have ht := input_limit D B
  obtain ⟨j,x,z,hz,hx⟩ := ht.limit y
  have hV : (B.chart j).ι z ∉ V := fun hV => by
    obtain ⟨i,hi,hx,hy⟩ := (((h j x z hz).mp hV).and (hx.and hy)).exists
    exact hy (hx ▸ hi)
  obtain ⟨r,hr⟩ := (G.local_iso j z).mp (hi _ hV)
  have hu : ∀ᶠ i in U, ∀ l, ((inputs D i).chart j).Regular (x i) ((M i).t l / (M i).t r) := by
    apply eventually_all.mpr
    intro l
    have hq := hr l
    rw [show coordinates U _ (fun i => (M i).t) l / coordinates U _ (fun i => (M i).t) r = _
      from congrFun (ratio_star (U := U) (fun i => (M i).nz) r) l] at hq
    exact hz.regular (ratio_star ht.nz j) (fun i => (M i).t l / (M i).t r) hq
  filter_upwards [hx,hu] with i hi hu
  rw [← hi]
  exact ((M i).graph.local_iso j (x i)).mpr ⟨r,hu⟩

theorem joined_star (j : Fin n) (l : Fin m) :
    joined (coordinates U _ (fun i => (D i).s)) (coordinates U _ (fun i => (M i).t)) j l =
      coordinates U _ (fun i => joined (D i).s (M i).t j l) := by
  have hn (i a) := ((D i).degree.1.2.1 a).1
  funext z
  refine Fin.addCases (fun a => ?_) (fun a => ?_) z
  · simpa only [joined,Fin.append_left,coordinates] using congrFun (ratio_star (U := U) hn j) a
  simpa only [joined,Fin.append_right,coordinates] using congrFun (ratio_star (U := U) (fun i => (M i).nz) l) a

theorem model_equations (hc : 0 < c) (j : Fin n) (l : Fin m) :
    ∀ i, Equations (relations (K := k i) (joined (D i).s (M i).t j l))
      (graph_equations.{u} d m c hc).choose :=
  fun i => (graph_equations.{u} d m c hc).choose_spec _ _ _ _ _ (D i).size (D i).degree
    (M i).t (M i).nz (M i).power j l

end BCHM.Bounded.Resolve
end

/-! # The local algebra of reduced normal crossings divisors -/
@[expose] public noncomputable section
open scoped Classical
open IsLocalRing
universe u
namespace BCHM.Bounded.Resolve
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {ι σ : Type} [Fintype ι] [Fintype σ]

theorem Independent.map {v : ι → R} (h : Independent v) (e : R ≃+* S) :
    Independent (e ∘ v) := by
  intro a ha i
  have hm := map_maximalIdeal_of_surjective e.symm.toRingHom e.symm.surjective
  have hn := Ideal.mem_map_of_mem e.symm.toRingHom ha
  rw [Ideal.map_pow,hm] at hn
  simp only [map_sum,map_mul,Function.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,RingEquiv.symm_apply_apply] at hn
  have ht := h _ hn i
  change e.symm.toRingHom (a i) ∈ maximalIdeal R at ht
  rw [mem_maximalIdeal,mem_nonunits_iff] at ht ⊢
  exact fun hu => ht (hu.map e.symm.toRingHom)

theorem Independent.scale {v : ι → R} (h : Independent v)
    (u : ι → R) (hu : ∀ i, IsUnit (u i)) :
    Independent (fun i => u i * v i) := by
  intro a ha i
  simp only [← mul_assoc] at ha
  exact ((inferInstance : (maximalIdeal R).IsPrime).mem_or_mem (h _ ha i)).resolve_right
    (fun h => (mem_nonunits_iff.mp h) (hu i))

theorem Independent.restrict {v : ι → R} (h : Independent v) (e : σ ↪ ι) :
    Independent (v ∘ e) := by
  intro a ha i
  let b (j : ι) := ∑ i, if e i = j then a i else 0
  have hh (i) : b (e i) = a i := by simp [b,e.injective.eq_iff]
  rw [← hh i]
  apply h
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
    (fun j _ hj => by
      have hz : ∀ i, e i ≠ j := by simpa using hj
      simp [b,hz]),Finset.sum_map]
  simpa only [hh,Function.comp_apply] using ha

theorem Independent.nodvd {v : ι → R} (h : Independent v) {i j : ι} (hne : i ≠ j) :
    ¬ v i ∣ v j := by
  rintro ⟨a,ha⟩
  let b (q : ι) := (if j = q then (1 : R) else 0) - if i = q then a else 0
  have hb : ∑ q, b q * v q = 0 := by
    simp only [b,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,one_mul]
    rw [ha,mul_comm,sub_self]
  have ht := h b (by rw [hb]; exact zero_mem _) j
  exact (inferInstance : (maximalIdeal R).IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa [b,hne] using ht))

theorem Independent.radical {v : ι → R} (h : Independent v) (hp : ∀ i, _root_.Prime (v i)) :
    (Ideal.span {∏ i, v i}).radical = Ideal.span {∏ i, v i} := by
  have hd (s : Finset ι) (a : R) (ha : ∀ i ∈ s, v i ∣ a) : (∏ i ∈ s, v i) ∣ a := by
    induction s using Finset.induction_on generalizing a with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨b,rfl⟩ := ha i (Finset.mem_insert_self _ _)
      rw [Finset.prod_insert hi]
      exact mul_dvd_mul_left _ (ih b fun j hj => ((hp j).dvd_or_dvd
        (ha j (Finset.mem_insert_of_mem hj))).resolve_left
        (h.nodvd (fun he => hi (he ▸ hj))))
  apply le_antisymm _ Ideal.le_radical
  rintro a ⟨n,hn⟩
  rw [Ideal.mem_span_singleton] at hn ⊢
  exact hd _ _ fun i hi => (hp i).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem v hi).trans hn)

def Crossing (I : Ideal R) : Prop :=
  IsRegularLocalRing R ∧ ∃ (n : ℕ) (t : Fin n → R) (J : Finset (Fin n)),
    ringKrullDim R = n ∧ Ideal.span (Set.range t) = maximalIdeal R ∧
    I = Ideal.span {∏ i ∈ J, t i}

theorem Crossing.map {I : Ideal R} (h : Crossing I) (e : R ≃+* S) :
    Crossing (I.map e.toRingHom) := by
  obtain ⟨hr,n,t,J,hn,hg,rfl⟩ := h
  have : IsRegularLocalRing S := IsRegularLocalRing.of_ringEquiv e
  refine ⟨this,n,e ∘ t,J,?_,?_,?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e).symm.trans hn
  · change Ideal.span (Set.range (e.toRingHom ∘ t)) = _
    rw [Set.range_comp,← Ideal.map_span,hg,map_maximalIdeal_of_surjective _ e.surjective]
  rw [Ideal.map_span,Set.image_singleton,map_prod]
  rfl

theorem Crossing.independent {I : Ideal R} (h : Crossing I) :
    ∃ (J : Type) (_ : Fintype J) (v : J → R), (∀ j, v j ∈ maximalIdeal R) ∧
      Independent v ∧ I = Ideal.span {∏ i, v i} := by
  obtain ⟨hr,n,t,J,hn,hg,hI⟩ := h
  let xs := List.ofFn t
  have hgen : Ideal.ofList xs = maximalIdeal R := by
    unfold Ideal.ofList
    rw [← hg]
    congr 1
    ext z
    simp [xs,List.mem_ofFn]
  have hlen : xs.length = (maximalIdeal R).spanFinrank := by
    rw [List.length_ofFn]
    exact_mod_cast hn.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  let v : Fin xs.length → maximalIdeal R := fun i => ⟨xs[i.val],by
    rw [← hgen]
    exact Ideal.subset_span (List.getElem_mem _)⟩
  have hi := (independent_iff v).mpr
    (Stacks.RegularLocalRing.KernelRegularity.linearIndependent_mkQ_of_length_eq_spanFinrank xs hgen hlen v (fun _ => rfl))
  let e : J ↪ Fin xs.length := (Function.Embedding.subtype _).trans
    (finCongr (show n = xs.length by simp [xs])).toEmbedding
  have he : (fun i => (v i).val) ∘ e = (fun j : J => t j.val) := by
    funext j
    simp [v,e,xs]
  refine ⟨J,inferInstance,fun j => t j.val,fun j => by
    rw [← hg]; exact Ideal.subset_span (Set.mem_range_self _),he ▸ hi.restrict e,?_⟩
  rw [hI,Finset.prod_coe_sort]

theorem crossing_of_independent [IsRegularLocalRing R] (v : ι → R) (hm : ∀ i, v i ∈ maximalIdeal R)
    (h : Independent v) : Crossing ((Ideal.span {∏ i, v i}).radical) := by
  obtain ⟨n,t,e,hn,hg,he⟩ := extendParams (fun i => ⟨v i,hm i⟩) ((independent_iff _).mp h)
  have hp (i) : _root_.Prime (v i) := by
    rw [← show t (e i) = v i from he i]
    let xs := List.ofFn t
    have hgen : Ideal.ofList xs = maximalIdeal R := by
      unfold Ideal.ofList
      rw [← hg]
      congr 1
      ext z
      simp [xs,List.mem_ofFn]
    have hlen : xs.length = (maximalIdeal R).spanFinrank := by
      rw [List.length_ofFn]
      exact_mod_cast hn.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
    exact IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen hlen
      (List.mem_ofFn.mpr ⟨e i,rfl⟩)
  refine ⟨inferInstance,n,t,Finset.univ.map e,hn,hg,?_⟩
  rw [h.radical hp,Finset.prod_map]
  simp only [he]

end BCHM.Bounded.Resolve
end

/-! # Chart test for simple normal crossings -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory PrimeSpectrum IsLocalRing TopologicalSpace
universe u
namespace BCHM.Bounded.Resolve
variable {R S : Type u} [CommRing R] [CommRing S]

theorem vanishing_map (t : R →+* S) (C : Set (PrimeSpectrum R)) (hC : IsClosed C)
    (h : ∀ I : Ideal R, I.radical.map t = (I.map t).radical) :
    (vanishingIdeal C).map t = vanishingIdeal (PrimeSpectrum.comap t ⁻¹' C) := by
  obtain ⟨I,rfl⟩ := (isClosed_iff_zeroLocus_ideal C).mp hC
  rw [vanishingIdeal_zeroLocus_eq_radical,h,preimage_comap_zeroLocus,
    ← zeroLocus_span,← Ideal.map,vanishingIdeal_zeroLocus_eq_radical]

theorem vanishing_loc [Algebra R S] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p]
    (C : Set (PrimeSpectrum R)) (hC : IsClosed C) :
    (vanishingIdeal C).map (algebraMap R S) =
      vanishingIdeal (PrimeSpectrum.comap (algebraMap R S) ⁻¹' C) :=
  vanishing_map _ C hC (IsLocalization.map_radical p.primeCompl S)

theorem crossing_equiv [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S)
    (C : Set (PrimeSpectrum R)) (hC : IsClosed C) :
    Crossing (vanishingIdeal C) ↔ Crossing (vanishingIdeal (PrimeSpectrum.comap e.toRingHom ⁻¹' C)) := by
  have he : RingHom.ker e.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp e.injective
  rw [← vanishing_map _ _ hC (fun I => Ideal.map_radical_of_surjective e.surjective (he.le.trans bot_le))]
  refine ⟨fun h => h.map e,fun h => ?_⟩
  have ht := h.map e.symm
  rwa [Ideal.map_map,show e.symm.toRingHom.comp e.toRingHom = RingHom.id R from
    RingHom.ext e.symm_apply_apply,Ideal.map_id] at ht

def localBoundary (C : Set (PrimeSpectrum R)) (x : PrimeSpectrum R) :
    Ideal (Localization.AtPrime x.asIdeal) :=
  (vanishingIdeal C).map (algebraMap R _)

theorem strict_germ (X : Scheme.{u}) (B : Closeds X) (x : X) :
    StrictAt X B x ↔ Crossing (vanishingIdeal (X.fromSpecStalk x ⁻¹' (B : Set X))) := by
  have hi (V : X.affineOpens) (hv : x ∈ V.1) :
      ((Scheme.IdealSheafData.vanishingIdeal B).ideal V).map (X.presheaf.germ V.1 x hv).hom =
        vanishingIdeal (X.fromSpecStalk x ⁻¹' (B : Set X)) := by
    let : Algebra Γ(X,V.1) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x,hv⟩
    let p := (V.2.primeIdealOf ⟨x,hv⟩).asIdeal
    have : IsLocalization.AtPrime (X.presheaf.stalk x) p := V.2.isLocalization_stalk ⟨x,hv⟩
    rw [← V.2.fromSpecStalk_eq_fromSpecStalk hv]
    exact vanishing_loc (S := X.presheaf.stalk x) p _ (B.isClosed.preimage V.2.fromSpec.continuous)
  constructor
  · rintro ⟨h,V,hV,n,t,J,hn,hg,he⟩
    exact ⟨h,n,t,J,hn,hg,(hi V hV).symm.trans he⟩
  rintro ⟨h,n,t,J,hn,hg,he⟩
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨h,⟨V,hV⟩,hv,n,t,J,hn,hg,(hi ⟨V,hV⟩ hv).trans he⟩

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}
    {X : Scheme.{u}} {w : Fin n → F} {b : Spec (.of F) ⟶ X}

theorem strict_chart (C : Chart k w b) (B : Closeds X) (x : PrimeSpectrum C.A) :
    StrictAt X B (C.ι x) ↔ Crossing (localBoundary (C.ι ⁻¹' (B : Set X)) x) := by
  obtain ⟨e,he⟩ := chart_stalk C x
  erw [strict_germ,crossing_equiv e.commRingCatIsoToRingEquiv _
    (B.isClosed.preimage (X.fromSpecStalk (C.ι x)).continuous),localBoundary,
    vanishing_loc x.asIdeal _ (B.isClosed.preimage C.ι.continuous)]
  change Crossing (vanishingIdeal ((Spec.map e.hom ≫ X.fromSpecStalk (C.ι x)) ⁻¹' (B : Set X))) ↔ _
  rw [he]
  rfl

end BCHM.Bounded.Resolve
end

/-! # A neighbourhood test using independent local functions -/
@[expose] public noncomputable section
open scoped Classical
open PrimeSpectrum IsLocalRing TopologicalSpace
universe u
namespace BCHM.Bounded.Resolve
variable {A : Type u} [CommRing A] {σ : Type} [Fintype σ]
    {C : Set (PrimeSpectrum A)} {x : PrimeSpectrum A}

theorem spread_boundary [IsNoetherianRing A] (hC : IsClosed C) (a : A)
    (he : localBoundary C x = Ideal.span {algebraMap A (Localization.AtPrime x.asIdeal) a}) :
    ∃ d ∉ x.asIdeal, ∀ y : PrimeSpectrum A, d ∉ y.asIdeal → (y ∈ C ↔ a ∈ y.asIdeal) := by
  let l := algebraMap A (Localization.AtPrime x.asIdeal)
  let I := vanishingIdeal C
  have h : I.map l = (Ideal.span {a}).map l := by rw [Ideal.map_span,Set.image_singleton];exact he
  obtain ⟨d,hd,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    x.asIdeal.primeCompl _ I a).mp (h.symm ▸ Ideal.mem_map_of_mem l (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (Ideal.fg_of_isNoetherianRing I)
  have ht (i) : ∃ s ∉ x.asIdeal, s * g i ∈ Ideal.span {a} := by
    have h0 : l (g i) ∈ I.map l :=
      Ideal.mem_map_of_mem l (hg ▸ Ideal.subset_span (Set.mem_range_self i))
    rw [h] at h0
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff x.asIdeal.primeCompl _ _ _).mp h0
  choose s hs hs' using ht
  refine ⟨d * ∏ i, s i,fun h => ?_,fun y hy => ?_⟩
  · rcases x.isPrime.mem_or_mem h with hh | hh
    · exact hd hh
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hh
    exact hs i hi
  constructor
  · intro h'
    exact (y.isPrime.mem_or_mem ((mem_vanishingIdeal _ _).mp he y h')).resolve_left
      fun hd => hy (y.asIdeal.mul_mem_right _ hd)
  intro ha
  rw [← hC.closure_eq,← zeroLocus_vanishingIdeal_eq_closure]
  change I ≤ y.asIdeal
  rw [← hg,Ideal.span_le,Set.range_subset_iff]
  intro i
  have hm : Ideal.span {a} ≤ y.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  exact (y.isPrime.mem_or_mem (hm (hs' i))).resolve_left fun hi => hy
    (y.asIdeal.mul_mem_left _ (Ideal.IsPrime.prod_mem_iff.mpr ⟨i,Finset.mem_univ _,hi⟩))

def DefinesAt (C : Set (PrimeSpectrum A)) (x : PrimeSpectrum A) (v : σ → A) : Prop :=
  Parameters x v ∧ (∀ j, v j ∈ x.asIdeal) ∧ ∃ d ∉ x.asIdeal, ∀ y : PrimeSpectrum A,
    d ∉ y.asIdeal → (y ∈ C ↔ ∃ j, v j ∈ y.asIdeal)

theorem local_equations [IsNoetherianRing A] (hC : IsClosed C) (h : Crossing (localBoundary C x)) :
    ∃ (σ : Type) (_ : Fintype σ) (v : σ → A), DefinesAt C x v := by
  let R := Localization.AtPrime x.asIdeal
  let l := algebraMap A R
  obtain ⟨σ,t,v,hv,hi,he⟩ := h.independent
  have hs (j) : ∃ a : A, ∃ s : R, IsUnit s ∧ l a = s * v j := by
    obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj x.asIdeal.primeCompl (v j)
    exact ⟨a,l s.val,IsLocalization.map_units R s,(mul_comm _ _).trans ha |>.symm⟩
  choose a s hs ha using hs
  have hp : Parameters x a := ⟨h.1,by
    rw [show l ∘ a = (fun j => s j * v j) from funext ha]
    exact hi.scale s hs⟩
  refine ⟨σ,t,a,hp,fun j => ?_,?_⟩
  · apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R x.asIdeal _).mp
    rw [ha]
    exact (maximalIdeal R).mul_mem_left _ (hv j)
  have hu : IsUnit (∏ j, s j) := Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one
    (fun j _ => hs j)
  have he' : localBoundary C x = Ideal.span {l (∏ j, a j)} := by
    rw [he,map_prod]
    simp_rw [ha]
    rw [Finset.prod_mul_distrib,Ideal.span_singleton_mul_left_unit hu]
  obtain ⟨d,hd,hu⟩ := spread_boundary hC (∏ j, a j) he'
  exact ⟨d,hd,fun y hy => (hu y hy).trans (by simp [Ideal.IsPrime.prod_mem_iff])⟩

theorem DefinesAt.crossing (hC : IsClosed C) (v : σ → A) (h : DefinesAt C x v) :
    Crossing (localBoundary C x) := by
  let R := Localization.AtPrime x.asIdeal
  let l := algebraMap A R
  obtain ⟨⟨hr,hi⟩,hv,d,hd,he⟩ := h
  have ht : PrimeSpectrum.comap l ⁻¹' C = zeroLocus {∏ j, l (v j)} := by
    ext y
    have h : d ∉ (PrimeSpectrum.comap l y).asIdeal :=
      fun h => y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
        (IsLocalization.map_units R (⟨d,hd⟩ : x.asIdeal.primeCompl)))
    rw [Set.mem_preimage,he _ h,mem_zeroLocus,Set.singleton_subset_iff]
    change _ ↔ ∏ j, l (v j) ∈ y.asIdeal
    rw [Ideal.IsPrime.prod_mem_iff]
    simp only [Finset.mem_univ,true_and]
    rfl
  rw [localBoundary,vanishing_loc x.asIdeal _ hC,ht,← zeroLocus_span,
    vanishingIdeal_zeroLocus_eq_radical]
  exact crossing_of_independent (l ∘ v)
    (fun j => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mpr (hv j)) hi

end BCHM.Bounded.Resolve
end

/-! # Transfer of reduced normal crossings in graph charts -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Filter IsLocalRing TopologicalSpace
universe u
namespace BCHM.Bounded.Resolve
open Ultra
variable {n m d p r : ℕ} {U : Ultrafilter ℕ} {k F : ℕ → Type u}
    [∀ i, Field (k i)] [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)]
    {Z : Scheme.{u}} {Y : ℕ → Scheme.{u}}
local instance : Algebra (Star U k) (Star U F) := starScalars U k F
variable {b : Spec (.of (Star U F)) ⟶ Z} {a : ∀ i, Spec (.of (F i)) ⟶ Y i}
    {w : ∀ i, Fin n → F i} {v : Fin n → Star U F}

theorem strict_limit (C : Chart (Star U k) v b) (D : ∀ i, Chart (k i) (w i) (a i))
    (hv : v = coordinates U F w)
    (h : ∀ᶠ i in U, Equations (relations (K := k i) (w i)) d)
    (hp : p.Prime) [∀ i, CharP (k i) p] (hr : ∀ i, pRankBound (k i) p r)
    (B : Closeds Z) (W : ∀ i, Closeds (Y i))
    (hb : ∀ (x : ∀ i, PrimeSpectrum (D i).A) (z : PrimeSpectrum C.A), Tends C D x z →
      (C.ι z ∈ B ↔ ∀ᶠ i in U, (D i).ι (x i) ∈ W i))
    (ht : ∀ z, StrictAt Z B (C.ι z)) :
    ∀ᶠ i in U, ∀ x, StrictAt (Y i) (W i) ((D i).ι x) := by
  have : IsNoetherianRing C.A := isNoetherianRing_of_surjective _ _ C.eval C.eval_surj
  refine (all_iff _).mpr fun x => ?_
  obtain ⟨z,hz⟩ := tends_limit C D hv h x
  obtain ⟨σ,t,g,⟨hg,hg',e,he,he'⟩⟩ := local_equations (B.isClosed.preimage C.ι.continuous)
    ((strict_chart C B z).mp (ht z))
  choose f hf using fun j => C.eval_surj (g j)
  obtain ⟨q,hq⟩ := C.eval_surj e
  choose r hr' using fun j => onto U _ (embed U k (Fin n) (f j))
  obtain ⟨s,hs⟩ := onto U _ (embed U k (Fin n) q)
  let u (i j) := (D i).eval (r j i)
  have hm (j) : C.eval (f j) ∈ z.asIdeal := by rw [hf];exact hg' j
  have hg0 : C.eval ∘ f = g := funext hf
  have ha : ∀ᶠ i in U, Parameters (x i) (u i) :=
    ((chartFamily C D hv h).parameters x ((tends_iff C D hv h x z).mp hz) hp hr
      f r (fun j => (hr' j).symm) hm).mp (by change Parameters z (C.eval ∘ f);rw [hg0];exact hg)
  have hh : ∀ᶠ i in U, ∀ j, u i j ∈ (x i).asIdeal :=
    eventually_all.mpr fun j => (hz _ _ (hr' j).symm).mp (hm j)
  have hd : ∀ᶠ i in U, (D i).eval (s i) ∉ (x i).asIdeal :=
    Ultrafilter.eventually_not.mpr (mt (hz _ _ hs.symm).mpr (by rwa [hq]))
  have H : ∀ᶠ i in U, ∀ y : PrimeSpectrum (D i).A, (D i).eval (s i) ∉ y.asIdeal →
      ((D i).ι y ∈ W i ↔ ∃ j, u i j ∈ y.asIdeal) := by
    refine (all_iff _).mpr fun y => ?_
    obtain ⟨l,hl⟩ := tends_limit C D hv h y
    rw [Ultrafilter.eventually_imp,Ultrafilter.eventually_not,← hl _ _ hs.symm,hq]
    intro hq'
    simp only [iff_iff_implies_and_implies,eventually_and,Ultrafilter.eventually_imp,
      Ultrafilter.eventually_exists_iff,← hb y _ hl]
    have hx (j) : (∀ᶠ i in U, u i j ∈ (y i).asIdeal) ↔ g j ∈ l.asIdeal := by
      rw [← hf j]
      exact (hl _ _ (hr' j).symm).symm
    simp_rw [hx]
    exact iff_iff_implies_and_implies.mp (he' l hq')
  filter_upwards [ha,hh,hd,H] with i hi hi' hs' ht'
  apply (strict_chart (D i) (W i) (x i)).mpr
  exact DefinesAt.crossing ((W i).isClosed.preimage (D i).ι.continuous)
    (u i) ⟨hi,hi',_,hs',ht'⟩

end BCHM.Bounded.Resolve
end

/-! # Absolute projective coordinates from a relative atlas -/
@[expose] public noncomputable section
open scoped Classical Pointwise
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
namespace BCHM.Bounded.Resolve
variable {k : Type u} [Field k] {X Y : Variety k} {n m : ℕ} {s : Fin n → X.F} {t : Fin m → X.F}
attribute [local instance] Variety.scalars

def segre {F : Type u} [Field F] (s : Fin n → F) (t : Fin m → F) (z : Fin (n*m)) :=
  s (finProdFinEquiv.symm z).1 * t (finProdFinEquiv.symm z).2

theorem segre_nz (hs : ∀ i, s i ≠ 0) (ht : ∀ j, t j ≠ 0) (z) : segre s t z ≠ 0 :=
  mul_ne_zero (hs _) (ht _)

theorem segre_image (hs : ∀ i, s i ≠ 0) (ht : ∀ j, t j ≠ 0) (a : Fin n) (b : Fin m) :
    Algebra.adjoin k (Set.range (joined s t a b)) =
    Algebra.adjoin k (Set.range fun z => segre s t z / segre s t (finProdFinEquiv (a,b))) := by
  have he (i : Fin n) (j : Fin m) :
      segre s t (finProdFinEquiv (i,j)) = s i*t j := by simp [segre]
  apply le_antisymm
  · apply Algebra.adjoin_mono
    rintro _ ⟨u,rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · exact ⟨finProdFinEquiv (i,b),by simp only [joined,Fin.append_left,he,mul_div_mul_right _ _ (ht b)]⟩
    exact ⟨finProdFinEquiv (a,j),by simp only [joined,Fin.append_right,he,mul_div_mul_left _ _ (hs a)]⟩
  apply Algebra.adjoin_le
  rintro _ ⟨z,rfl⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
  simp only [he,← div_mul_div_comm]
  exact mul_mem (Algebra.subset_adjoin ⟨_,Fin.append_left _ _ i⟩)
    (Algebra.subset_adjoin ⟨_,Fin.append_right _ _ j⟩)

theorem graph_generic {B : Atlas X s} {a : Modification Y X} (G : GraphAtlas B a t)
    (hb : B.b = X.S.fromSpecStalk (genericPoint X.S)) (h : IsoAt a.f (genericPoint X.S)) :
    Spec.map (CommRingCat.ofHom a.pull.toRingHom) ≫ G.b = Y.S.fromSpecStalk (genericPoint Y.S) := by
  obtain ⟨V,hV,hi⟩ := h
  have he : (Spec.map (CommRingCat.ofHom a.pull.toRingHom) ≫ G.b) ≫ a.f =
      Y.S.fromSpecStalk (genericPoint Y.S) ≫ a.f := by rw [Category.assoc,G.over,hb,a.generic]
  refine equal_over a V hi _ _ he fun z => ?_
  rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,
    show z = closedPoint Y.F from Subsingleton.elim _ _,Scheme.fromSpecStalk_closedPoint,genImage]
  exact hV

theorem segre_atlas {B : Atlas X s} {a : Modification Y X} (G : GraphAtlas B a t)
    (hb : B.b = X.S.fromSpecStalk (genericPoint X.S)) (h : IsoAt a.f (genericPoint X.S))
    (hs : ∀ i, s i ≠ 0) (ht : ∀ j, t j ≠ 0) :
    ∃ E : Atlas Y (a.pull ∘ segre s t), E.b = Y.S.fromSpecStalk (genericPoint Y.S) := by
  let p : X.F ≃ₐ[k] Y.F := AlgEquiv.ofCommutes a.pull (pull_scalar a)
  have hc (z : Fin (n*m)) :
      ∃ C : Chart k (fun j => a.pull (segre s t j)/a.pull (segre s t z))
          (Y.S.fromSpecStalk (genericPoint Y.S)),
        Set.range C.ι = Set.range (G.chart (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2).ι := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
    let C := G.chart i j
    refine ⟨⟨_,C.ι,inferInstance,a.pull.toRingHom.comp C.f,a.pull.injective.comp C.inj,?_,?_⟩,
      by rw [finProdFinEquiv.symm_apply_apply]⟩
    · change Spec.map (CommRingCat.ofHom C.f ≫ CommRingCat.ofHom a.pull.toRingHom) ≫ C.ι = _
      rw [Spec.map_comp,Category.assoc,C.generic,graph_generic G hb h]
    change Set.range (p.toAlgHom ∘ C.f) = _
    rw [Set.range_comp,C.image,segre_image hs ht,← Subalgebra.coe_map,AlgHom.map_adjoin,← Set.range_comp]
    simp only [Function.comp_def,map_div₀] <;> rfl
  choose C hC using hc
  refine ⟨⟨_,Scheme.fromSpecStalk_closedPoint,C,fun y => ?_⟩,rfl⟩
  obtain ⟨i,hi⟩ := B.cover (a.f y)
  obtain ⟨j,hj⟩ := G.cover i y hi
  exact ⟨finProdFinEquiv (i,j),by rw [hC,finProdFinEquiv.symm_apply_apply]; exact hj⟩

theorem segre_embedding {B : Atlas X s} {a : Modification Y X} (G : GraphAtlas B a t)
    (hb : B.b = X.S.fromSpecStalk (genericPoint X.S)) (h : IsoAt a.f (genericPoint X.S))
    (hs : ∀ i, s i ≠ 0) (ht : ∀ j, t j ≠ 0) :
    ∃ J : Divisor Y, Embedding J (a.pull ∘ segre s t) := by
  obtain ⟨E,hE⟩ := segre_atlas G hb h hs ht
  exact embedded (fun z => (map_ne_zero_iff _ a.pull.injective).mpr (segre_nz hs ht z)) E hE

end BCHM.Bounded.Resolve
end

/-! # Uniform size of the Segre coordinates and graph -/
@[expose] public noncomputable section
open scoped Classical Pointwise
open AlgebraicGeometry CategoryTheory Submodule Module
universe u
namespace BCHM.Bounded.Resolve
variable {k : Type u} [Field k] {X Y : Variety k} {n m c d r : ℕ} {s : Fin n → X.F}
    {t : Fin m → X.F} {H : Divisor X} {G : Divisor Y}
attribute [local instance] Variety.scalars

theorem transport (a : Modification Y X) (V : Set X.F) (c : ℕ) :
    let e : X.F ≃ₐ[k] Y.F := AlgEquiv.ofCommutes a.pull (pull_scalar a)
    (span k (V ^ c)).map e.toLinearEquiv.toLinearMap = span k ((a.pull '' V) ^ c) := by
  intro e
  rw [Submodule.map_span,← Set.image_pow]
  rfl

theorem transport_degree (a : Modification Y X) (w : Fin r → X.F) {f : ℕ} {v : ℝ}
    (hv : MovingDegree X (Set.range w) f v) : MovingDegree Y (Set.range (a.pull ∘ w)) f v := by
  let e : X.F ≃ₐ[k] Y.F := AlgEquiv.ofCommutes a.pull (pull_scalar a)
  have h (j : ℕ) : finrank k (span k (products (Set.range (a.pull ∘ w)) j)) =
      finrank k (span k (products (Set.range w) j)) := by
    rw [Loss.products_pow,Loss.products_pow,Set.range_comp,← transport]
    exact e.toLinearEquiv.finrank_map_eq _
  unfold MovingDegree
  simp_rw [h]
  exact hv

theorem transport_equations (a : Modification Y X) (w : Fin r → X.F) :
    relations (K := k) (a.pull ∘ w) = relations (K := k) w := by
  let e : X.F ≃ₐ[k] Y.F := AlgEquiv.ofCommutes a.pull (pull_scalar a)
  ext p
  change MvPolynomial.aeval (fun i => e.toAlgHom (w i)) p = 0 ↔ MvPolynomial.aeval w p = 0
  rw [← show e.toAlgHom (MvPolynomial.aeval w p) = _ from MvPolynomial.comp_aeval_apply w e.toAlgHom p]
  exact map_eq_zero_iff _ e.injective

theorem segre_power (ht : ∀ j, t j ∈ (span k (Set.range s))^c) (z : Fin (n*m)) :
    segre s t z ∈ (span k (Set.range s))^(c+1) := by
  rw [pow_succ']
  exact Submodule.mul_mem_mul (subset_span (Set.mem_range_self _)) (ht _)

theorem dominated (a : Modification Y X) (hy : IsNormal Y.S) (he : Embedding H s)
    {w : Fin r → X.F} (hw : ∀ j, w j ∈ (span k (Set.range s))^c) (hg : Embedding G (a.pull ∘ w)) :
    ∃ M, RestrictsCartier a.f H M ∧ (∃ z ∈ complete (c • M - G) 1, z ≠ 0) ∧
      (∀ i, a.pull (s i) ∈ complete M 1) ∧
      (∀ j, a.pull (w j) ∈ (span k (Set.range (a.pull ∘ s)))^c) := by
  obtain ⟨M,hM,h⟩ := pull a hy he
  have ha (j) : a.pull (w j) ∈ complete (c • M) 1 := by
    apply Session1.section_span_mem hy
    apply Submodule.span_mono (Loss.sections_pow (V := a.pull '' Set.range s)
      (D := M) (by rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;exact h i) c)
    rw [← transport,← Submodule.span_pow]
    exact ⟨w j,hw j,rfl⟩
  have ht (j) : a.pull (w j) ∈ (span k (Set.range (a.pull ∘ s)))^c := by
    rw [Set.range_comp,Submodule.span_pow,← transport,← Submodule.span_pow]
    exact ⟨w j,hw j,rfl⟩
  refine ⟨M,hM,⟨1,(unroundedSectionTest _ _ _ _ one_ne_zero).mpr ?_,one_ne_zero⟩,h,ht⟩
  intro P _
  obtain ⟨j,hj,U,hU,hj'⟩ := hg.2.2.1 P.val
  have h₁ := (unroundedSectionTest _ _ _ _ hj).mp (ha j) P trivial
  have h₂ := hj' P hU
  rw [Finsupp.sub_apply,ord,Scheme.ord_one]
  simp only [Function.comp_apply,Nat.cast_one,one_mul,Pi.zero_apply,Int.cast_zero] at *
  linarith only [h₁,h₂]

theorem bounded (a : Modification Y X) (he : EmbeddedDegree H s d) (hn : n ≤ d)
    (hc : 0 < c) (w : Fin r → X.F) (hw : ∀ j, w j ∈ (span k (Set.range s))^c)
    (ht : ∀ j, w j ≠ 0) (hg : Embedding G (a.pull ∘ w)) :
    EmbeddedDegree G (a.pull ∘ w) (c^d*d) ∧
      BoundedGraph a s (a.pull ∘ w) (graph_equations.{u} d r c hc).choose := by
  obtain ⟨f,v,hd,hv,hv'⟩ := degree_dominated he hn hc w 1 one_ne_zero (by simpa using hw)
  let e : X.F ≃ₐ[k] Y.F := AlgEquiv.ofCommutes a.pull (pull_scalar a)
  refine ⟨⟨hg,f,v,?_,transport_degree a w hv,hv'⟩,fun i j => ?_⟩
  · rw [Y.genericDimension.2,← e.trdeg_eq,← X.genericDimension.2,hd]
  refine ⟨a.pull ∘ joined s w i j,fun l => by rw [Function.comp_apply,joined,Fin.append_left],
    fun l => by simp only [Function.comp_apply,joined,Fin.append_right,map_div₀],?_⟩
  change Equations (relations (K := k) (a.pull ∘ joined s w i j)) _
  rw [transport_equations]
  exact (graph_equations.{u} d r c hc).choose_spec k X n H s hn he w ht hw i j

end BCHM.Bounded.Resolve
end

/-! # Extraction of the marked regular models -/
@[expose] public noncomputable section
open scoped Classical Pointwise
open AlgebraicGeometry CategoryTheory Filter IsLocalRing TopologicalSpace Stacks.HProjective
universe u
namespace BCHM.Bounded.Resolve
open Ultra
attribute [local instance] Variety.scalars
variable {n m l d p r c : ℕ}

section Output
variable {k : Type u} [Field k] (D : Input k n l d)

def Good (B : ℕ) : Prop :=
  ∃ (Y : Variety k) (a : Modification Y D.X) (m : ℕ) (G M S : Divisor Y)
    (t : Fin m → Y.F) (c : ℕ), IsHProjective Y.toSpec ∧
    m ≤ B ∧ EmbeddedDegree G t B ∧ BoundedGraph a D.s t B ∧
    (∃ V : D.X.S.Opens, (V : Set D.X.S) = (bad D.X D.Z)ᶜ ∧ IsIso (a.f ∣_ V)) ∧
    (∀ y : Y.S, SNCAt S y) ∧ (∀ E, S E = 0 ∨ S E = 1) ∧
    support S = a.f ⁻¹' bad D.X D.Z ∧ RestrictsCartier a.f D.H M ∧
    0 < c ∧ c ≤ B ∧ (∃ z ∈ complete (c • M - G) 1, z ≠ 0) ∧
    (∀ i, a.pull (D.s i) ∈ complete M 1) ∧
    (∀ j, t j ∈ (Submodule.span k (Set.range (a.pull ∘ D.s)))^c)

theorem graph_le {X Y : Variety k} {a : Modification Y X} {s : Fin n → X.F} {t : Fin m → Y.F}
    {i j : ℕ} (h : BoundedGraph a s t i) (hle : i ≤ j) : BoundedGraph a s t j := by
  intro u v
  obtain ⟨q,hq,hq',f,hf,hI⟩ := h u v
  refine ⟨q,hq,hq',?_⟩
  rw [hI]
  exact Ultra.pad f (fun z => (hf z).trans hle) hle

theorem degree_le {X : Variety k} {H : Divisor X} {s : Fin n → X.F}
    {i j : ℕ} (h : EmbeddedDegree H s i) (hle : i ≤ j) : EmbeddedDegree H s j := by
  obtain ⟨he,f,v,hd,hv,hv'⟩ := h
  exact ⟨he,f,v,hd,hv,hv'.trans (Nat.cast_le.mpr hle)⟩

theorem Good.increase {i j : ℕ} (h : Good D i) (hle : i ≤ j) : Good D j := by
  obtain ⟨Y,a,m,G,M,S,t,c,hp,hm,he,hg,hi,hs,hs',hs'',hM,hc,hc',hz⟩ := h
  exact ⟨Y,a,m,G,M,S,t,c,hp,hm.trans hle,degree_le he hle,graph_le hg hle,hi,hs,hs',hs'',hM,hc,
    hc'.trans hle,hz⟩

theorem Input.closed (j : Fin l) : IsClosed (D.Z j) := by
  obtain ⟨T,i,a,t,m,v,hi,_,he,_⟩ := (D.marked j).1
  rw [← he]
  exact i.isClosedEmbedding.isClosed_range

theorem Input.boundary :
    ∃ B : Closeds D.X.S, (B : Set D.X.S) = bad D.X D.Z ∧ genericPoint D.X.S ∉ B := by
  obtain ⟨B,hB,hn,_⟩ := Resolve.boundary D.X D.Z (Input.closed D) (fun j => (D.marked j).2)
  exact ⟨B,hB,hn⟩

def Input.badClosed := (Input.boundary D).choose
theorem Input.coe_badClosed : (D.badClosed : Set D.X.S) = bad D.X D.Z :=
  (Input.boundary D).choose_spec.1

def sizeBound (n m c d : ℕ) : ℕ :=
  n*m + (c+1)^d*d + (c+1) + (graph_equations.{u} d (n*m) (c+1) (Nat.succ_pos _)).choose

theorem extract (M : Model D m c)
    (hi : ∀ x, x ∉ bad D.X D.Z → IsoAt M.a.f x)
    (h : ∀ y, StrictAt M.Y.S (D.badClosed.preimage M.a.f.continuous) y) :
    Good D (sizeBound.{u} n m c d) := by
  have hy : IsNormal M.Y.S := Resolution.normal_of_regular fun y => (h y).1
  have hn : genericPoint D.X.S ∉ D.badClosed := (Input.boundary D).choose_spec.2
  have ha : genericPoint D.X.S ∉ bad D.X D.Z := by rw [← D.coe_badClosed]; exact hn
  obtain ⟨S,hS,he,hb⟩ := reduced hy (D.badClosed.preimage M.a.f.continuous)
    (show M.a.f (genericPoint M.Y.S) ∉ D.badClosed by rw [genImage];exact hn) h
  have hs (i) : D.s i ≠ 0 := (D.degree.1.2.1 i).1
  obtain ⟨G,hG⟩ := segre_embedding M.graph (input_atlas D.degree.1).choose_spec.1 (hi _ ha) hs M.nz
  have hw := segre_power M.power
  obtain ⟨J,hJ,hz⟩ := dominated M.a hy D.degree.1 hw hG
  obtain ⟨hD,hg⟩ := Resolve.bounded M.a D.degree D.size (Nat.succ_pos _) _ hw (segre_nz hs M.nz) hG
  refine ⟨M.Y,M.a,n*m,G,J,S,_,c+1,?_,?_,degree_le hD ?_,graph_le hg ?_,
    ⟨D.badClosed.compl,?_,Resolution.iso_of_local _ _ ?_⟩,hS,he,?_,hJ,Nat.succ_pos _,?_,hz⟩
  · rw [← M.a.projective.2]
    exact IsProjectiveMorphism.comp M.a.projective.1 D.projective
  · unfold sizeBound;omega
  · unfold sizeBound;simp only [Nat.succ_eq_add_one];omega
  · unfold sizeBound;omega
  · rw [← D.coe_badClosed]
    rfl
  · exact fun x hx => hi x (by rw [← D.coe_badClosed]; exact hx)
  · rw [← D.coe_badClosed]
    exact hb
  unfold sizeBound
  omega

end Output

variable {U : Ultrafilter ℕ} {k : ℕ → Type u} [∀ i, Field (k i)]
    (D : ∀ i, Input (k i) n l d)
local instance : Algebra (Star U k) (Star U (fun i => (D i).X.F)) :=
  starScalars U k (fun i => (D i).X.F)
variable {Z W : Variety (Star U k)}
    (B : Atlas Z (coordinates U (fun i => (D i).X.F) (fun i => (D i).s)))
    (a : Modification W Z) (M : ∀ i, Model (D i) m c)
    (G : GraphAtlas B a (coordinates U _ (fun i => (M i).t)))

include G in
theorem transfer_resolution (hc : 0 < c) (hp : p.Prime) [∀ i, CharP (k i) p]
    (hr : ∀ i, pRankBound (k i) p r)
    (V : Closeds Z.S) (h : Tracks D B V)
    (hi : ∀ x, x ∉ V → IsoAt a.f x)
    (ht : ∀ y, StrictAt W.S (V.preimage a.f.continuous) y) :
    ∀ᶠ i in U, Good (D i) (sizeBound.{u} n m c d) := by
  let L (i) := (D i).badClosed.preimage (M i).a.f.continuous
  have hs : ∀ᶠ i in U, ∀ j l, ∀ x, StrictAt (M i).Y.S (L i) (((M i).graph.chart j l).ι x) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    refine strict_limit (G.chart j l) (fun i => (M i).graph.chart j l)
      (joined_star D M j l) (Eventually.of_forall (model_equations D M hc j l))
      hp hr (V.preimage a.f.continuous) L (fun x z hz => ?_) (fun z => ht _)
    have H := transfer_mark D B a M G h j l x z hz
    refine H.trans (eventually_congr (Eventually.of_forall fun i => ?_))
    rw [← (D i).coe_badClosed]
    rfl
  filter_upwards [hs,transfer_iso D B a M G h hi] with i hi' hv
  apply extract (D i) (M i) hv
  intro y
  obtain ⟨j,hj⟩ := (inputs D i).cover ((M i).a.f y)
  obtain ⟨l,x,hx⟩ := (M i).graph.cover j y hj
  rw [← hx]
  exact hi' j l x

end BCHM.Bounded.Resolve
end

/-! # Uniform regular models by contradiction over a single ultraproduct -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Filter IsLocalRing TopologicalSpace Stacks.HProjective
universe u
namespace BCHM.Bounded.Resolve
open Ultra
attribute [local instance] Variety.scalars
variable {n m l d p r c : ℕ}

theorem eventually_good (U : Ultrafilter ℕ) {k : ℕ → Type u} [∀ i, Field (k i)]
    [∀ i, CharP (k i) p] (hp : p.Prime) (hr : ∀ i, pRankBound (k i) p r)
    (D : ∀ i, Input (k i) (n+1) l d) :
    ∃ C : ℕ, ∀ᶠ i in U, Good (D i) C := by
  letI := starScalars U k (fun i => (D i).X.F)
  letI := star_char U k hp
  let s := coordinates U (fun i => (D i).X.F) (fun i => (D i).s)
  have hs (j) : s j ≠ 0 := (mk_ne_zero_iff U).mpr
    (Eventually.of_forall fun i => ((D i).degree.1.2.1 j).1)
  obtain ⟨Z,hZ,⟨B⟩⟩ := coordinate_atlas (Star U k) s hs
  obtain ⟨W,hw,hn,ht⟩ := bad_limit D B hp hr
  obtain ⟨V,hV,hη,hreg⟩ := boundary Z W hw hn
  obtain ⟨Y,a,_,hi,hy⟩ := regular_model hp (star_rank U k hr) hZ V hη hreg
  obtain ⟨m,c,hc,M,⟨G⟩⟩ := realize D B a 0
  have hv : Tracks D B V := by rw [hV];exact ht
  exact ⟨_,transfer_resolution D B a M G hc hp hr V hv hi hy⟩

theorem fixed (p r n l d : ℕ) (hp : p.Prime) :
    ∃ C : ℕ, ∀ (k : Type u) [Field k] [CharP k p], pRankBound k p r →
      ∀ D : Input k n l d, Good D C := by
  cases n with
  | zero =>
    refine ⟨0,fun k _ _ _ D => ?_⟩
    obtain ⟨j,_⟩ := D.degree.1.2.2.1 (genericPoint D.X.S)
    exact Fin.elim0 j
  | succ n =>
    by_contra h
    simp only [not_exists,not_forall,not_imp] at h
    choose k hk hch hr D hD using h
    letI : ∀ i, Field (k i) := hk
    letI : ∀ i, CharP (k i) p := hch
    obtain ⟨U,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    obtain ⟨C,hC⟩ := eventually_good U hp hr D
    obtain ⟨i,hi,hg⟩ := (hC.and ((eventually_ge_atTop C).filter_mono hu)).exists
    exact hD i (Good.increase _ hi hg)

theorem uniform (p r d : ℕ) (hp : p.Prime) :
    ∃ C : ℕ, ∀ (k : Type u) [Field k] [CharP k p], pRankBound k p r →
      ∀ (n l : ℕ) (_ : n ≤ d) (_ : l ≤ d) (D : Input k n l d), Good D C := by
  choose f hf using fun i : Fin (d+1) × Fin (d+1) => fixed.{u} p r i.1.val i.2.val d hp
  refine ⟨Finset.univ.sup f,fun k _ _ hr n l hn hl D => ?_⟩
  let i : Fin (d+1) × Fin (d+1) := (⟨n,Nat.lt_succ_of_le hn⟩,⟨l,Nat.lt_succ_of_le hl⟩)
  exact Good.increase D (hf i k hr D) (Finset.le_sup (f := f) (Finset.mem_univ i))

end BCHM.Bounded.Resolve
end
