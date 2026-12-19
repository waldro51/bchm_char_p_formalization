module

public import BCHM.Session3.GStepsCompare
public import BCHM.Session3.GStepsNormalized
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Sections
import BCHM.Session2.Shifts
import BCHM.Session4.StageEquivalence
import BCHM.Session5.Principal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The actual comparison setup of a negative chart. Its dimension
is one less than the ambient one. A small rank-one contraction forces
this smaller dimension to be at least two. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison
variable {k : Type u} [Field k] {X T : Variety k} {S : Prime X}
    {Y : Chart T} {p n : ℕ}

def normalization (N : PrimeNormalization S) : Normalization S N.T where
  ι := N.ν
  finite := by
    have := N.closed
    have := N.finite
    unfold PrimeNormalization.ν
    infer_instance
  normal := N.normal
  overK := by rw [PrimeNormalization.ν,Category.assoc,N.overK,N.n.projective.2]
  generic := (generic_prime N).1
  birational := fun s => by
    obtain ⟨a,ha⟩ := (generic_prime N).2 s
    exact ⟨_,a,rfl,ha⟩

private theorem order_two [IsAlgClosed k] (Y : Chart T)
    (hd : topologicalKrullDim Y.Y.S = ((n+1:ℕ) : WithBot ℕ∞)) : 2 ≤ n := by
  obtain ⟨_,hplt,_,_,_,hs,hc,⟨H,hH,hne,_⟩,_⟩ := Y.data
  by_contra h
  apply hne
  refine ⟨by rwa [sub_zero],fun C hv => ?_⟩
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  let z := Y.a.f (C.f x)
  have hz : Order.coheight z ≤ 2 := by
    have hu := Order.coheight_le_krullDim z
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y.W.S))] at hu
    change (Order.coheight z : WithBot ℕ∞) ≤ topologicalKrullDim Y.W.S at hu
    rw [Session4.dimensionOfModification Y.a] at hd
    have h2 : topologicalKrullDim Y.W.S ≤ 2 := hd.trans_le
      (by exact_mod_cast (show n+1 ≤ 2 by omega))
    exact WithBot.coe_le_coe.mp (hu.trans (h2.trans (by norm_num)))
  obtain ⟨V,hV,hi⟩ := smallIsoAt Y.a hplt.1.2.1.1 hc.2.1 hs z (.inl hz)
  let x' : Y.a.f ⁻¹ᵁ V := ⟨C.f x,hV⟩
  let y' : Y.a.f ⁻¹ᵁ V := ⟨C.f y,show Y.a.f (C.f y) ∈ V by rw [hv y x]; exact hV⟩
  have he : x' = y' := by
    apply (Y.a.f ∣_ V).isOpenEmbedding.injective
    exact Subtype.ext ((morphismRestrict_base_coe Y.a.f V x').trans
      ((hv x y).trans (morphismRestrict_base_coe Y.a.f V y').symm))
  exact (hxy (congrArg (fun t : Y.a.f ⁻¹ᵁ V => t.val) he)).elim

private theorem translate_q {D H : Divisor X} {f : X.F}
    (hd : QPrincipal D) (hf : Principal H f) (q : ℚ) : QPrincipal (D+(q:ℝ) • H) := by
  obtain ⟨m,u,hm,hu⟩ := hd
  have he : q.den • ((q:ℝ) • H) = q.num • H := by
    have hn : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Rat.cast_def,mul_div_cancel₀ _ hn,
      Int.cast_smul_eq_zsmul]
  refine ⟨q.den*m,u^q.den*(f^q.num)^m,Nat.mul_pos q.den_pos hm,?_⟩
  rw [smul_add,mul_smul,mul_smul,smul_comm q.den m ((q:ℝ) • H),he]
  exact principalMul (principalPow hu _) (principalPow (principalZPow hf _) _)

private theorem relation (Y : Chart T) {J P : Divisor Y.Y} {t : Y.Y.F}
    (hk : LinEq J Y.K) (ht : Principal (Y.S.divisor - P) t) :
    QPrincipal (J+Y.S.divisor+0-(Y.q:ℝ) • P) := by
  obtain ⟨u,hu⟩ := hk
  obtain ⟨_,m,hm,v,hv⟩ := Y.slope
  have h : QPrincipal (Y.K+Y.S.divisor+0-(Y.q:ℝ) • Y.S.divisor) := ⟨_,_,hm,hv⟩
  have he := translate_q (translate_q h hu 1) ht Y.q
  rw [Rat.cast_one,one_smul,smul_sub] at he
  convert he using 1
  abel

structure ChartFrame (Y : Chart T) where
  N : PrimeNormalization Y.S
  U : PrimeNormalization Y.D
  g : Modification N.T U.T
  square : N.ν ≫ Y.a.f = g.f ≫ U.ν
  n : ℕ
  lower : 2 ≤ n
  K : Frame Y.Y (n+1)
  R : Frame N.T n
  Δ : Divisor N.T
  different : IsDifferent N Y.K 0 R.K Δ
  adj : Adjoins (normalization N) K R 0 Δ
  klt : KltPair R.K Δ
  t : Y.Y.F
  P : Divisor Y.Y
  equation : Principal (Y.S.divisor-P) t
  avoids : P Y.S = 0
  integral : IntegralDiv P
  ample : Ample Y.a.f (-P)
  relation : QPrincipal (K.K+Y.S.divisor+0-(Y.q:ℝ) • P)

abbrev ChartFrame.setup (C : ChartFrame Y) : Setup k C.n :=
  ⟨Y.Y,Y.W,Y.a,Y.data.2.2.2.2.2.1,Y.data.2.1.1.2.1.1,Y.data.2.2.2.2.2.2.1.2.1,
    Y.affine,Y.S,C.N.T,normalization C.N,C.U.T,C.U.normal,C.g,C.U.ν,
    (normalization C.U).finite,C.square,C.K,C.R,C.P,0,C.avoids,C.integral,
    Y.data.1 _ C.integral,C.ample,Y.data.2.2.1,Y.data.2.2.2.2.1,Y.q,
    Y.slope.1,C.relation,C.Δ,C.adj,C.klt⟩

theorem chart_frame [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p Y.Y)
    (snc : ∀ R : Prime Y.Y, ∃ V : Y.Y.S.Opens, R.val ∈ V ∧
      ∀ x ∈ V, SNCAt (Y.S.divisor+0) x) : Nonempty (ChartFrame Y) := by
  have hx := Y.data.2.1.1.2.1.1
  obtain ⟨N,_⟩ := normalizeFloor Y.S
  obtain ⟨U,_⟩ := normalizeFloor Y.D
  obtain ⟨g,hg⟩ := normalized_square (a := Y.a) Y.data.2.2.2.2.2.2.1.2.1 Y.image N U
  obtain ⟨L,Δ,hdif,_⟩ := lcAdjunction hp hd Y.K 0 Y.data.2.1.1 rfl N
  have hk := (dltAdjunction hp hd _ _ (plt_dlt Y.data.2.1 snc) rfl Y.data.1 N L Δ hdif).2.1
    Y.data.2.1
  have hcopy := hdif
  obtain ⟨_,J,hJ,hres,hpr⟩ := hdif
  have hz := adjoint_zero hx N hres (show (0 : Divisor Y.Y) Y.S = 0 from rfl)
  obtain ⟨n,t,u,v,a,b,ho,hu,hv,ha,⟨hX,hw,hK⟩,⟨hS,hs,hL⟩⟩ := hres
  let K : Frame Y.Y (n+1) := ⟨hX,(u/t) • wedge Y.Y (Fin.cons t a),hw,J,hK⟩
  let R : Frame N.T n := ⟨hS,v • wedge N.T b,hs,L,hL⟩
  have ht : t ≠ 0 := fun h => hw (by simp [h])
  obtain ⟨F,hF,-⟩ := principalExists _ ht
  let P := Y.S.divisor-F
  have hP : Principal (Y.S.divisor-P) t := by simpa [P] using hF
  have hi : IntegralDiv P := by
    intro Q
    obtain ⟨z,hz⟩ := primeIntegral Y.S Q
    exact ⟨z-ord Q t,by rw [show P = _ - F from rfl,Finsupp.sub_apply,hz,hF.2,Int.cast_sub]⟩
  have hi' : IntegralDiv (J+Y.S.divisor+0) := by
    intro Q
    obtain ⟨z,hz,-⟩ := hK Q
    obtain ⟨w,hw⟩ := primeIntegral Y.S Q
    exact ⟨z+w,by rw [add_zero,Finsupp.add_apply,hz,hw,Int.cast_add]⟩
  obtain ⟨A,hA,_⟩ := restrictionExists hx (normalization N) (Y.data.1 _ hi') hz
  have e : L+Δ = A := proper_unique hx hpr (proper_of_restriction hA)
  refine ⟨⟨N,U,g,hg,n,order_two Y hX,K,R,Δ,hcopy,⟨⟨?_,t,u,a,v,b,ht,ho,hu,ha,rfl,rfl⟩,
    rfl,le_rfl,e.symm ▸ hA⟩,hk,t,P,hP,?_,hi,?_,relation Y hJ hP⟩⟩
  · change J Y.S = -1
    simp [Prime.divisor] at hz
    linarith
  · simp [P,Prime.divisor,hF.2,ho]
  · refine BPF.ampleOfRealEquivalent hx Y.a.projective (realCartierOfFactorial Y.data.1 _)
      Y.data.2.2.2.2.2.2.2.2.1 ?_
    exact ⟨1,fun _ => 1,fun _ => Y.S.divisor-P,
      fun _ => Session5.principalTwist hP _,by rw [Fin.sum_univ_one,one_smul]; abel⟩

end BCHM.Graphs.SystemGap
end
