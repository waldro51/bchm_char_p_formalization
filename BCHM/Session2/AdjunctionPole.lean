module
public import BCHM.Adjunction
import BCHM.Session3.Crossings
import BCHM.Session3.ParameterForms
import BCHM.Session2.AdjunctionBoundary
import BCHM.Session2.AdjunctionFraction
import BCHM.Session2.AdjunctionSmall
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Local canonical sections on a model separating two marked primes.
A codimension-two centre away from the zero-discrepancy open allows
only the strict poles. On the normalized branch one can arrange a
single simple pole after testing finitely many coefficients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X W : Variety k}
variable {a : Modification W X} {E : Prime W}

theorem localPullNonnegative (hx : IsNormal X.S) {A : Divisor X} {d : ℝ}
    (h : PullbackCoeff a A E d) (ha : ∀ P : Prime X, P.val ⤳ a.f E.val → 0 ≤ A P) : 0 ≤ d := by
  let D := A.mapRange (fun r => max 0 r) (by simp)
  have hs : LocalEquation (D-A) (a.f E.val) 1 := by
    apply equation_of_generization _ _ one_ne_zero
    intro P hP
    simp [D,ord,max_eq_right (ha P hP)]
  obtain ⟨U,hu,h₁⟩ := hs
  have he := h.add_smul (h₁.pullCoeff a E hu) 1
  rw [one_smul,add_sub_cancel,ord,map_one,Scheme.ord_one,Pi.zero_apply,Int.cast_zero,mul_zero,add_zero] at he
  exact he.nonneg hx (fun P => le_max_left _ _)

private theorem positiveDiscrepancy [IsAlgClosed k] (hw : IsNormal W.S)
    {K B : Divisor X} (h : SubLC K B) {U : X.S.Opens} (hv : ContainsZeroCentres K B U)
    (hn : a.f E.val ∉ U) (L : Divisor W) (hl : IsCanonical L) (hp : PushesTo a L K)
    {t : X.F} (ht : Local (K+B) (a.f E.val) t) (ht₀ : t ≠ 0) :
    -1 < (ord E (a.pull t) : ℝ)+L E := by
  obtain ⟨d,hlog,hd⟩ := h.2 W hw a E
  have hd' := hd.lt_of_ne (fun e => hn (hv W hw a E (e.symm ▸ hlog)))
  obtain ⟨N,hN,hp',hc⟩ := hlog
  obtain rfl : N = L := (canonicalLift a h.1.1 hw K h.1.2.1).unique ⟨hN,hp'⟩ ⟨hl,hp⟩
  obtain ⟨D,hD,_⟩ := principalExists t ht₀
  have he : EquationOn D ⊤ t := ⟨hD.1,fun P _ => hD.2 P⟩
  have hm := hc.add_smul (he.pullCoeff a E (Opens.mem_top _)) 1
  rw [one_smul,one_mul] at hm
  have hpull := localPullNonnegative h.1.1 hm (fun P hP => by
    rw [Finsupp.add_apply,hD.2,add_comm]
    exact ht.resolve_left ht₀ P hP)
  linarith

private theorem imagePrime (a : Modification W X) (E : Prime W)
    {x : X.S} (hc : Order.coheight x = 2) (hs : a.f E.val ⤳ x) (hn : a.f E.val ≠ x) :
    Order.coheight (a.f E.val) = 1 := by
  have hlt : x < a.f E.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs) fun hle =>
    hn (hs.antisymm (Scheme.le_iff_specializes.mp hle)).eq
  have hle := (Order.coheight_add_one_le hlt).trans_eq hc
  have hzle : Order.coheight (a.f E.val) ≤ 2 := le_trans le_self_add hle
  obtain ⟨n,hn',-⟩ := (ENat.le_natCast_iff (k := 2) (n := Order.coheight (a.f E.val))).mp
    (by exact_mod_cast hzle)
  have hlo := coheight_le a E.val
  rw [E.property,hn'] at hlo
  rw [hn'] at hle ⊢
  have h₂ : n+1 ≤ 2 := by exact_mod_cast hle
  have h₁ : 1 ≤ n := by exact_mod_cast hlo
  exact_mod_cast (show n = 1 from by omega)

theorem transformedSection [IsAlgClosed k] (hw : IsNormal W.S)
    {K B : Divisor X} (h : SubLC K B) {U : X.S.Opens} (hv : ContainsZeroCentres K B U)
    {x : X.S} (hc : Order.coheight x = 2) (hn : x ∉ U) (y : W.S) (hy : a.f y = x)
    (P R : Prime X) (hle : P.divisor+R.divisor ≤ B)
    (he : a.f E.val = P.val) (hs : ∀ T : Prime W, a.f T.val = R.val → T.val ⤳ y → False)
    {d : ℕ} (L : Frame W d) (hp : PushesTo a L.K K)
    {t : X.F} (ht : Local (K+P.divisor+R.divisor) x t) :
    Local (L.K+E.divisor) y (a.pull t) := by
  by_cases ht₀ : t = 0
  · exact .inl (by rw [ht₀,map_zero])
  refine .inr fun T hT => ?_
  rw [Finsupp.add_apply,← add_assoc]
  have hs' := (hT.map a.f.continuous).trans (specializes_of_eq hy)
  by_cases htx : a.f T.val = x
  · apply add_nonneg _ (primeEffective E T)
    have hl : IsCanonical L.K := ⟨_,L.dim,_,L.nz,L.coeff⟩
    have hh : Local (K+B) (a.f T.val) t := by
      rw [htx]
      exact localMono (by rw [add_assoc]; exact add_le_add le_rfl hle) ht
    have hu := positiveDiscrepancy hw h hv (htx ▸ hn) L.K hl hp hh ht₀
    obtain ⟨i,hi,_⟩ := L.coeff T
    rw [hi,← Int.cast_add,Int.cast_nonneg_iff]
    rw [hi,← Int.cast_add,← Int.cast_one (R := ℝ),← Int.cast_neg,Int.cast_lt] at hu
    omega
  let Q : Prime X := ⟨_,imagePrime a T hc hs' htx⟩
  have hQR : R ≠ Q := fun e => hs T (congrArg Subtype.val e.symm) hT
  have hEP : (E = T) ↔ P = Q :=
    ⟨fun e => Subtype.ext (he.symm.trans (congrArg (fun N : Prime W => a.f N.val) e)),
     fun e => (a.primeOver h.1.1 P).unique he (congrArg Subtype.val e.symm)⟩
  have ht' := ht.resolve_left ht₀ Q hs'
  rw [hp Q T rfl,a.ord_pull h.1.1 hw T Q rfl]
  simpa [Prime.divisor,Finsupp.single_apply,hQR,hEP,add_assoc] using ht'

end BCHM.Adjunction
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X W : Variety k}

variable {P : Prime X} {Y : Variety k}

theorem restrictionVanishes (hx : IsNormal X.S) (ν : Normalization P Y)
    (A : Prime X) (Q : Prime Y) (hA : ν.ι Q.val ∈ A.locus) {t : X.F} {w : Y.F}
    (ht : Local (-A.divisor) (ν.ι Q.val) t) (hr : RestrictsFunction ν.ι t w) (hw : w ≠ 0) :
    1 ≤ ord Q w := by
  have ht₀ : t ≠ 0 := fun e => hw (restrictUnique hr ⟨0,(map_zero _).trans e.symm,
    map_zero (ν.ι.stalkMap _).hom⟩)
  obtain ⟨s,hs⟩ := regOfLocal hx (localMono (neg_nonpos.mpr (primeEffective A)) ht)
  have h := Session1.restrict_germ ν.ι Q.val s
  rw [hs] at h
  have he := restrictUnique h hr
  have := primeStalkDVR ν.normal Q
  have hs' : ν.ι.stalkMap Q.val s ≠ 0 := fun e => hw (he.symm.trans (by simp [e]))
  rw [← he]
  apply (Scheme.mem_maximalIdeal_iff_one_le_ord hs').mp
  intro hu
  have hs₀ := (isUnit_map_iff (ν.ι.stalkMap Q.val).hom _).mp hu
  have hsp := specializes_iff_mem_closure.mpr hA
  have h₀ := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := A.val)
    (hs₀.map (X.S.presheaf.stalkSpecializes hsp).hom)
  rw [Session3.compatibleGerm A hsp,hs] at h₀
  have hm := ht.resolve_left ht₀ A hsp
  norm_num [Prime.divisor,ord,h₀] at hm

theorem choosePole (ν : Normalization P Y) (G : Divisor Y) (hg : IntegralDiv G)
    (Q : Prime Y) (S : Finset Y.F) (hS : ∀ b ∈ S, 0 ≤ ord Q b) :
    ∃ z : Y.F, z ≠ 0 ∧ (ord Q z:ℝ)+G Q < 0 ∧
      ∀ b ∈ S, ∀ T : Prime Y, ν.ι T.val = ν.ι Q.val → 0 < 2+(ord T z:ℝ)+ord T b+G T := by
  have bound (b : Y.F) : ∃ D : Divisor Y, 0 ≤ D ∧ (b ∈ S → D Q = 0) ∧
      ∀ T : Prime Y, -(ord T b:ℝ) ≤ D T := by
    by_cases hb : b = 0
    · exact ⟨0,le_rfl,fun _ => rfl,fun T => by simp [ord,hb]⟩
    obtain ⟨B,hB,_⟩ := principalExists b hb
    refine ⟨B.mapRange (fun r => max 0 (-r)) (by simp),fun T => le_max_left _ _,
      fun h => ?_,fun T => ?_⟩
    · rw [Finsupp.mapRange_apply,hB.2,max_eq_left]
      exact neg_nonpos.mpr (Int.cast_nonneg (hS b h))
    rw [Finsupp.mapRange_apply,hB.2]
    exact le_max_right _ _
  choose D hD hd h using bound
  let H := G + Q.divisor - ∑ b ∈ S, D b
  obtain ⟨z,hz,ho,hpos⟩ := prescribedOrder ν Q H
  obtain ⟨i,hi⟩ := hg Q
  have he : H Q = ((i+1 : ℤ) : ℝ) := by
    simp only [H,Finsupp.sub_apply,Finsupp.add_apply,hi,Int.cast_add,Int.cast_one,Finset.sum_apply']
    rw [Finset.sum_eq_zero (fun b hb => hd b hb)]
    simp [Prime.divisor]
  rw [he,Int.ceil_intCast] at ho
  refine ⟨z,hz,by rw [ho,hi,Int.cast_neg,Int.cast_add,Int.cast_one];linarith,fun b hb T hT => ?_⟩
  have ht := hpos T hT
  have hsum := (h b T).trans (Finset.single_le_sum (f := fun a => D a T) (fun a _ => hD a T) hb)
  have hQ : Q.divisor T ≤ 1 := by simp [Prime.divisor,Finsupp.single_apply];split <;> simp
  simp only [H,Finsupp.sub_apply,Finsupp.add_apply,Finset.sum_apply'] at ht
  linarith only [ht,hsum,hQ]

theorem poleProduct (hx : IsNormal X.S) (ν : Normalization P Y)
    (G : Divisor Y) (hg : IntegralDiv G) (A : Prime X)
    (Q : Prime Y) (hA : ν.ι Q.val ∈ A.locus) (z b : Y.F)
    (h : ∀ T : Prime Y, ν.ι T.val = ν.ι Q.val → 0 < 2+(ord T z:ℝ)+ord T b+G T)
    (t : X.F) (ht : Local (-A.divisor) (ν.ι Q.val) t) (w : Y.F) (hw : RestrictsFunction ν.ι t w)
    (T : Prime Y) (hT : ν.ι T.val = ν.ι Q.val) : Local G T.val (z*b*w) := by
  by_cases hz : z*b*w = 0
  · exact .inl hz
  have hzb := left_ne_zero_of_mul hz
  have hw₀ := right_ne_zero_of_mul hz
  have hpos := restrictionVanishes hx ν A T (hT ▸ hA) (hT ▸ ht) hw hw₀
  refine .inr fun R hR => ?_
  obtain rfl : R = T := Comparison.samePrime hR
  obtain ⟨i,hi⟩ := hg R
  have h' := h R hT
  rw [hi] at h'
  have hh : 0 < 2+ord R z+ord R b+i := by exact_mod_cast h'
  rw [hi,← Int.cast_add,Int.cast_nonneg_iff]
  unfold ord at *
  rw [Scheme.ord_mul hzb hw₀,Scheme.ord_mul (left_ne_zero_of_mul hzb) (right_ne_zero_of_mul hzb)]
  omega

end BCHM.Adjunction
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X W : Variety k}

variable {Y T : Variety k} {P : Prime X} {d : ℕ}
attribute [local instance] Variety.scalars

theorem strictBranch [IsAlgClosed k] (hx : IsNormal X.S) (hw : IsNormal W.S)
    (a : Modification W X) (ν : Normalization P Y)
    (K : Frame X (d+1)) (R : Frame Y d) (hr : Residue ν K R)
    (Q : Prime Y) :
    ∃ (E : Prime W) (T : Variety k) (b : Modification T Y) (μ : Normalization E T)
      (F : Prime T) (L : Frame W (d+1)) (G : Frame T d),
      a.f E.val = P.val ∧ b.f F.val = Q.val ∧ μ.ι ≫ a.f = b.f ≫ ν.ι ∧
      PushesTo a L.K K.K ∧ PushesTo b G.K R.K ∧ Residue μ L G := by
  obtain ⟨T,b,j,ht,hsq,hj⟩ := liftToAmbientFinite a hx ν.ι ν.finite P ν.generic
  obtain ⟨F,hF,_⟩ := b.primeOver ν.normal Q
  obtain ⟨E,hE,hjE⟩ := strictImage a hx j P (by
    change (j ≫ a.f) (genericPoint T.S) = P.val
    rw [hsq,Scheme.Hom.comp_apply,mapGeneric,ν.generic])
  have hjo : j ≫ W.toSpec = T.toSpec := by
    rw [← a.projective.2,← Category.assoc,hsq,Category.assoc,ν.overK,b.projective.2]
  have hgen (s : T.F) : ∃ t : W.F, RestrictsFunction j t s := by
    obtain ⟨t,ht⟩ := ν.birational (b.pull.symm s)
    exact ⟨a.pull t,by simpa using restrictionSquare b a hsq ht⟩
  let μ : Normalization E T := ⟨j,hj,ht,hjo,hjE,hgen⟩
  obtain ⟨hK₀,e,u,t,v,s,he₀,he,hu,ht',hK,hR⟩ := hr
  obtain ⟨L,hL,hform⟩ := liftForm a hx hw K (Fin.cons e t) (u/e) hK
  obtain ⟨G,hG,hres⟩ := liftForm b ν.normal ht R s v hR
  rw [map_div₀,show a.pull ∘ (Fin.cons (α := fun _ => X.F) e t) =
      Fin.cons (α := fun _ => W.F) (a.pull e) (a.pull ∘ t) by
        funext i; cases i using Fin.cases <;> simp] at hform
  exact ⟨E,T,b,μ,F,L,G,hE,hF,hsq,hL,hG,(hL P E hE).trans hK₀,
    a.pull e,a.pull u,a.pull ∘ t,b.pull v,b.pull ∘ s,(map_ne_zero _).mpr he₀,
    (a.ord_pull hx hw E P hE e).trans he,restrictionSquare b a hsq hu,
    fun i => restrictionSquare b a hsq (ht' i),hform,hres⟩

theorem simpleResidue [IsAlgClosed k] (hx : IsNormal X.S) (K : Divisor X)
    (hk : IsCanonical K) (N : PrimeNormalization P) :
    ∃ (n : ℕ) (F : Frame X (n+1)) (G : Frame N.T n),
      LinEq F.K K ∧ Residue N.comparison F G := by
  obtain ⟨K',L,hl,hres,_⟩ := simpleFrame K hx hk N
  let p := ringChar k
  have : CharP k p := ringChar.charP k
  have hz := adjointOrder hx 0 rfl N K' L hres
  obtain ⟨n,e,u,v,t,s,he,hu,_,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hres
  let F : Frame X (n+1) := ⟨hX,(u/e) • Adjunction.wedge X (Fin.cons e t),hw,K',hK⟩
  let G : Frame N.T n := ⟨hY,v • Adjunction.wedge N.T s,hs,L,hL⟩
  have hK' : K' P = -1 := by
    simp [Prime.divisor] at hz
    linarith
  refine ⟨n,F,G,hl,hK',e,u,t,v,s,?_,he,hu,ht,rfl,rfl⟩
  intro h; simp [h,ord] at he

end BCHM.Adjunction
end
